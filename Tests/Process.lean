module

public import Tests.Check

/-! Real process supervision with no tmux dependency. -/

open Tmux Tmux.Internal
namespace Tests

/-- Launch a controlled shell fixture through the same binary transport used for tmux clients. -/
private def pipe (script : String) (options : RequestOptions := {}) (effect := false) :
    TmuxIO Output := do
  run "/bin/sh" #["-c", script] "fixture" (← budget options) effect

/-- Exercise EOF, pipe bounds, deadlines and cancellation at both dispatch boundaries. -/
public def process : Suite Unit := do
  let stdin ← TmuxIO.run <| pipe "if read -r input; then exit 2; fi; printf '\\377\\000A'"
  check (stdin.status == 0 && stdin.stdout.data == #[255, 0, 65]) "EOF or raw stdout"
  let pressure ← TmuxIO.run <| pipe
    "head -c 262144 /dev/zero >&2; head -c 262144 /dev/zero; exit 23"
    { stdoutLimit := 262144, stderrLimit := 262144 }
  check (pressure.status == 23 && pressure.stdout.size == 262144 &&
    pressure.stderr.size == 262144) "concurrent drains"
  rejects (pipe "yes xyz >&2" { stderrLimit := 132 } true)
    (fun | .overflow f => f.stderr.size == 132 && f.uncertain && f.exitCode.isSome | _ => false)
    "bounded diagnostics"
  rejects (pipe "yes x" { stdoutLimit := 32 })
    (fun | .overflow f => !f.uncertain && f.exitCode.isSome | _ => false) "bounded stdout"
  let start ← IO.monoMsNow
  rejects (pipe "sleep 12 & exit 0" { timeoutMs := 200 })
    (fun | .deadline f => f.exitCode == some 0 | _ => false) "inherited pipe"
  check ((← IO.monoMsNow) - start < 3200) "pipe holder cleanup took too long"
  let early ← CancelToken.new
  early.cancel
  rejects (pipe "exit 2" { cancel := some early } true)
    (fun | .cancelled f => !f.uncertain && f.exitCode.isNone | _ => false) "early cancellation"
  let late ← CancelToken.new
  let dir ← IO.FS.createTempDir
  try
    let path := dir / "count"
    let request ← BaseIO.asTask (do
      let b ← budget { cancel := some late }
      (run "/bin/sh" #["-c", "printf x >> \"$1\"; exec sleep 12", "_", path.toString]
        "mutation" b true).toBaseIO) .dedicated
    let untilMs := (← IO.monoMsNow) + 2000
    while !(← path.pathExists) && (← IO.monoMsNow) < untilMs do IO.sleep 2
    late.cancel
    match request.get with
    | .error (.cancelled f) =>
      check (f.uncertain && f.exitCode.isSome) "cancelled mutation lost dispatch information"
    | _ => check false "late cancellation did not interrupt request"
    check ((← IO.FS.readFile path) == "x") "missing or replayed mutation"
  finally
    IO.FS.removeDirAll dir

end Tests
