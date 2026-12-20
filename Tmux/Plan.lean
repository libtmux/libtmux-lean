module

public import Tmux.Operations
import all Tmux.Scope

/-! Validate complete plans before dispatch. Results describe an attempted prefix and
preserve every successful split even if a later action fails. -/

public section
namespace Tmux
open Internal

/-- Handling of an error in a batch of independent requests. -/
inductive OnFailure where
  /-- Attempt only the prefix through the first failed target. -/
  | stop
  /-- Attempt each independent target within the same request budget. -/
  | continueBatch
deriving DecidableEq, Repr

/-- One step in a dependent pane plan. -/
inductive PaneStep where
  /-- Create a pane and use it for all subsequent steps until the next split. -/
  | split (opts : SplitOptions)
  /-- Set a literal pane title. -/
  | title (value : String)
  /-- Send literal input. -/
  | text (value : String)
  /-- Send explicit key tokens. -/
  | keys (values : Array Key)
  /-- Resize the current pane along a direction by a positive cell count. -/
  | resize (direction : ResizeDirection) (amount : Cells)
  /-- Restart the current pane's command cleanly. -/
  | respawn (opts : RespawnOptions := {})
  /-- Clear the current pane's scrollback history. -/
  | clearHistory
  /-- Attach or stop a shell output pipe on the current pane. -/
  | pipe (shellCommand : Option String) (onlyIfClosed := false)
deriving Repr

/-- A dependent action sequence. Steps are never deduplicated or retried. -/
structure Plan where
  /-- Initial pane, issued by the connection executing this plan. -/
  start : PaneRef
  /-- Actions in dispatch order. -/
  steps : Array PaneStep

/-- One step's target and confirmed result or typed error. -/
structure StepResult where
  /-- Zero-based index into the plan. -/
  index : Nat
  /-- Target used for the action. -/
  target : PaneRef
  /-- Current target after success, including the ID returned by a split. -/
  outcome : Except Error PaneRef

/-- Attempted prefix of a plan. A failure ends this sequence. -/
structure PlanReport where
  /-- Initial target before any splits. -/
  start : PaneRef
  /-- One record per attempted step. -/
  results : Array StepResult
  /-- The last confirmed target, even if the final action failed. -/
  current : PaneRef

/-- The first failure, absent when all steps succeeded. -/
def PlanReport.failure? (r : PlanReport) : Option Error := do
  let last ← r.results.back?
  match last.outcome with
  | .ok _ => none
  | .error e => some e

end Tmux
end

namespace Tmux.Internal

/-- Bind one step to the current pane while retaining any ID returned by a split. -/
def compileStep (p : PaneId) (step : PaneStep) :
    Except Error (Command (Option PaneId)) := do
  match step with
  | .split opts => return (← Command.splitPane p opts).map some
  | .title t => return (← Command.setPaneTitle p t).map (fun _ => none)
  | .text t => return (Command.sendText p t).map (fun _ => none)
  | .keys ks => return (← Command.sendKeys p ks).map (fun _ => none)
  | .resize dir amount => return (Command.resizePane p dir amount).map (fun _ => none)
  | .respawn opts => return (← Command.respawnPane p opts).map (fun _ => none)
  | .clearHistory => return (Command.clearHistory p).map (fun _ => none)
  | .pipe cmd onlyIfClosed =>
    return (← Command.pipePane p cmd onlyIfClosed).map (fun _ => none)

/-- Preflight every step against the same daemon before the first operation can run. -/
def validatePlan (c : Connection) (plan : Plan) : TmuxIO Unit := do
  checkRef c plan.start
  if plan.steps.isEmpty then throw (.invalid "empty plan")
  for step in plan.steps do
    let cmd ← TmuxIO.ofExcept (compileStep plan.start.id step)
    let _ ← TmuxIO.ofExcept (Native.prepare c.daemon.version cmd.words)

end Tmux.Internal

public section
namespace Tmux
open Internal

/-- Advance the current target only after a successful split and stop at the first failed step. -/
private def dispatch (c : Connection) (b : Budget) (plan : Plan) : TmuxIO PlanReport := do
  let mut current := plan.start
  let mut results := #[]
  for step in plan.steps do
    let cmd ← TmuxIO.ofExcept (Internal.compileStep current.id step)
    let result ← (submitOptRef c b cmd (some current.id.render)).toBaseIO
    let outcome := result.map (·.getD current)
    results := results.push (StepResult.mk results.size current outcome)
    match outcome with
    | .ok next => current := next
    | .error _ => break
  return ⟨plan.start, results, current⟩

/-- Execute one plan, serially with respect to other plans on this connection. A rejected
plan has no effects. An accepted plan can return partial success and is never atomic. -/
def Plan.run (plan : Plan) (c : Connection) (options : RequestOptions := {}) :
    TmuxIO PlanReport := do
  let b ← budget options
  Internal.validatePlan c plan
  serialized c b (dispatch c b plan)

namespace Connection

/--
Split once, then send literal input. If the split succeeds, keep the returned {name}`PaneRef`
even if the send fails. Repeating a split after a lost reply can create another pane.
For a longer dependent sequence, use {name}`Plan.run` and inspect {name}`PlanReport.failure?`.
-/
def splitAndSend (c : Connection) (pane : PaneRef) (opts : SplitOptions) (value : String)
    (options : RequestOptions := {}) : TmuxIO (PaneRef × Except Error Unit) := do
  let report ← Plan.run ⟨pane, #[.split opts, .text value]⟩ c options
  let some first := report.results[0]? | throw (.protocol "missing split outcome")
  let next ← TmuxIO.ofExcept first.outcome
  let some second := report.results[1]? | throw (.protocol "missing send outcome")
  return (next, second.outcome.map (fun _ => ()))

/-- Resolve and freeze each selected ID once in first occurrence order. Validate every
step before acting. The stop policy returns only attempted targets. Each dependent plan
stops at its first failure, independent of the batch policy. -/
def applyTo (c : Connection) (rows : Selection Pane) (steps : Array PaneStep)
    (onFailure := OnFailure.stop) (options : RequestOptions := {}) :
    TmuxIO (Array PlanReport) := do
  let b ← budget options
  let mut plans := #[]
  let mut seen : Std.HashSet PaneId := {}
  for row in rows.toArray do
    if seen.contains row.id then continue
    seen := seen.insert row.id
    let plan := Plan.mk (← c.paneRef rows.snapshot row.id) steps
    Internal.validatePlan c plan
    plans := plans.push plan
  serialized c b do
    let mut reports := #[]
    for plan in plans do
      let report ← dispatch c b plan
      reports := reports.push report
      if report.failure?.isSome && onFailure == .stop then break
    return reports

/-- Preflight all native items before running any of them. Each item has an independent
status and separate output. The stop policy returns a prefix ending at the failed item. -/
def rawBatch (c : Connection) (items : Array (Array String)) (onFailure := OnFailure.stop)
    (options : RequestOptions := {}) : TmuxIO (Array (Except Error NativeOutput)) := do
  let b ← budget options
  let commands ← TmuxIO.ofExcept <|
    items.mapM fun words => Native.prepare c.daemon.version words true
  serialized c b do
    let mut results := #[]
    for item in commands do
      let result ← (execute c b #[item] true).toBaseIO
      results := results.push (result.map NativeOutput.mk)
      if !result.isOk && onFailure == .stop then break
    return results

end Connection
end Tmux
