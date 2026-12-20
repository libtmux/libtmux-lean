module

public import Tests.Core

/-! Saved query fixtures include independent, noncanonical JSON spellings. -/

open Tmux
namespace Tests

/-- Embed one wire predicate in an independent versioned pane request. -/
private def document (pred : String) : String :=
  "{\"model\":\"pane\",\"pred\":" ++ pred ++ ",\"v\":1}"

/-- Require the decoder to reject a malformed request before any fetch can occur. -/
private def reject (wire : String) : Suite Unit := do
  match Query.decodePanes wire with
  | .error (.invalid msg) => check (msg.startsWith "$") "missing error path"
  | _ => check false s!"expected invalid query {wire.take 70}"

/-- Challenge the wire schema with unknown fields, ambiguous names and resource limits. -/
private def invalid : Suite Unit := do
  for bad in ["", "{}", "[]", "{\"v\":1,\"v\":1}", "{\"v\":1,\"\\u0076\":1}",
      "{\"v\":1,\"model\":\"pane\",\"pred\":[],\"host\":\"elsewhere\"}",
      "{\"v\":2,\"model\":\"pane\",\"pred\":[\"links\",\"none\",false]}",
      "{\"v\":1,\"model\":\"win\",\"pred\":[\"links\",\"none\",false]}",
      (document "[\"links\",\"none\",false]") ++ "x"] do
    reject bad
  let repeated := "{\"v\":1,\"\\u0076\":1,\"model\":\"pane\",\"pred\":[\"links\",\"some\",true]}"
  let .error (.invalid reason) := Query.decodePanes repeated
    | throw (IO.userError "duplicate accepted")
  check (reason.contains "duplicate key") "escaped duplicate diagnosed before object construction"
  for p in ["[]", "[\"eval\",\"title\",\"x\"]", "[\"textEq\",\"path\",\"a\"]",
      "[\"textPrefix\",\"width\",\"100\"]", "[\"natAtLeast\",\"width\",true]",
      "[\"natAtLeast\",\"width\",-1]", "[\"natAtLeast\",\"width\",4294967296]",
      "[\"natAtLeast\",\"width\",01]", "[\"natAtLeast\",\"width\",1.1]",
      "[\"boolIs\",\"active\",1]", "[\"links\",\"some\",false,{}]",
      "[\"clients\",\"exists\",\"x\"]", "[\"textEq\",\"title\",\"\\uDC00\"]",
      "[\"textEq\",\"title\",\"\\uD800\\u0041\"]", "[\"textEq\",\"title\",\"a\n\"]",
      "[\"negate\"]", "[\"both\",[\"links\",\"none\",true]]"] do
    reject (document p)
  let large := String.ofList (List.replicate 4097 'a')
  reject (document ("[\"textEq\",\"title\",\"" ++ large ++ "\"]"))
  reject (String.ofList (List.replicate 65537 ' '))
  let mut deep := "[\"links\",\"every\",true]"
  for _ in [:32] do deep := "[\"negate\"," ++ deep ++ "]"
  reject (document deep)
  let mut wide := "[\"links\",\"every\",true]"
  let mut tree := PanePred.links .all true
  for _ in [:8] do
    tree := .both tree tree
    wide := "[\"both\"," ++ wide ++ "," ++ wide ++ "]"
  reject (document wide)
  check (Query.panes tree).encode.toOption.isNone "encoder node limit"
  check (Query.panes (PanePred.widthAtLeast 4294967296)).validate.toOption.isNone "encoder range"

/--
Read the guide from the package root on each run. Check both the complete request
and the predicate arrays in the prose against independent typed expectations.
A valid JSON example can still select the wrong panes.
-/
private def guideRequests : Suite Unit := do
  let path := "docs/queries.md"
  let [_, block] := (← IO.FS.readFile path).splitOn "```json\n"
    | throw (IO.userError s!"{path}: expected one JSON example")
  let [request, body] := block.splitOn "\n```"
    | throw (IO.userError s!"{path}: expected the closing fence")
  let examples := (body.splitOn "`").filter (·.startsWith "[\"")
  let inputs := request :: examples.map document
  let expected : List PanePred := [
    PanePred.widthAtLeast 100, PanePred.textPrefix .title "dev", PanePred.boolIs .dead false,
    PanePred.links .any true, .negate (PanePred.boolIs .dead true)]
  check (inputs.length == expected.length) s!"{path}: query example count"
  for wire in inputs, pred in expected do
    let decoded ← must (Query.decodePanes wire)
    check ((← must decoded.encode) == (← must (Query.panes pred).encode))
      s!"{path}: unexpected predicate in {wire}"

/-- Check encoding, local interpretation and normalization against the same stored observation. -/
private def roundTrips (s : Snapshot) : Suite Unit := do
  let predicates : List PanePred := [
    PanePred.textEq .title "quote \"\\\t\r\n\x00,🙂", PanePred.textPrefix .title "d",
    PanePred.textEq .title "", PanePred.natAtLeast .width 100, PanePred.natAtLeast .height 24,
    PanePred.boolIs .active true, PanePred.boolIs .dead false, PanePred.sessions .any "dev",
    PanePred.links .all true, PanePred.clients .noneMatch "client-",
    .negate (.negate (PanePred.widthAtLeast 0)),
    .both (PanePred.active) (PanePred.widthAtLeast 100),
    .either (PanePred.titleStartsWith "log") (PanePred.clients .any "tty")]
  for p in predicates do
    let encoded ← must (Query.panes p).encode
    let decoded ← must (Query.decodePanes encoded)
    check ((← must decoded.encode) == encoded) "v1 round trip"
    let original := (s.panes.matching p).toArray
    check ((decoded.evaluate s).toArray == original) "round trip meaning"
    check ((s.panes.matching p.normalize).toArray == original) "normalization"
  let q ← must (Query.decodePanes (document " [ \"natAtLeast\", \"width\", 100 ] "))
  check ((q.evaluate s).one matches .ok { title := "dev", .. }) "independent fixture"
  let unicode ← must (Query.decodePanes (document "[\"textEq\",\"title\",\"\\ud83d\\ude42\"]"))
  check ((← must unicode.encode).contains "🙂") "surrogate pair"
  check (q.explain.launches == 1 && q.explain.maximumLaunches == 10 &&
    q.explain.remoteSteps.isEmpty && q.explain.fields.contains "pane_title") "acquisition cost"

/-- Check relation semantics, bounds, wire decoding and local interpretation. -/
public def queries : Suite Unit := do
  let s ← must (Snapshot.ofListings fixture)
  invalid
  guideRequests
  roundTrips s
  let panes := s.panes
  check ((panes.matching (PanePred.sessions .all "guest")).size == 1) "session quantifier"
  check ((panes.matching (PanePred.links .any false)).size == 1) "slot quantifier"
  check ((panes.matching (PanePred.links .noneMatch false)).size == 1) "negated slot quantifier"
  check ((panes.matching (PanePred.clients .any "")).isEmpty &&
    (panes.matching (PanePred.clients .all "")).size == 2 &&
    (panes.matching (PanePred.clients .noneMatch "")).size == 2) "observed empty relation"
  let detached : AttachedClient := ⟨"detached", 10, none⟩
  let linked : AttachedClient := ⟨"tty", 20, some ⟨0⟩⟩
  let observed ← must (Snapshot.ofListings { fixture with clients := #[detached, linked] })
  check ((observed.panes.matching (PanePred.clients .any "tt")).size == 1) "client relationship"
  check ((observed.panes.matching (PanePred.textContains .title "ev")).size == 1 &&
    (observed.panes.matching (PanePred.windowId ⟨4⟩)).size == 1 &&
    (observed.panes.matching (PanePred.natAtMost .width 100)).size == 1) "enriched PanePred"
  let parent := observed.sessionFor? detached
  check (!parent.any (·.name != "dev") && !parent.any (·.name == "dev")) "optional absence"
  check ((observed.sessionFor? linked).any (·.name == "dev")) "present relation"
  let sessPred : SessionPred :=
    .both (SessionPred.nameContains "ev") (.negate (.negate (SessionPred.clients .any "tt")))
  let sessEnc ← must (Query.sessions sessPred).encode
  let sessDec ← must (Query.decodeSessions sessEnc)
  check ((sessDec.evaluate observed).toArray ==
    (observed.sessions.matching sessPred).toArray) "session query round trip"
  check (((Query.sessions sessPred).normalize.evaluate observed).toArray ==
    ((Query.sessions sessPred).evaluate observed).toArray) "session normalization"
  let winPred : WindowPred :=
    .both (WindowPred.natAtLeast .width 100)
      (.either (WindowPred.textContains .name "ool") (WindowPred.panes .any true))
  let winEnc ← must (Query.windows winPred).encode
  let winDec ← must (Query.decodeWindows winEnc)
  check ((winDec.evaluate observed).toArray ==
    (observed.windows.matching winPred).toArray) "window query round trip"
  let cliPred : ClientPred := .both (ClientPred.attached true) (ClientPred.sessionNamePrefix "de")
  let cliEnc ← must (Query.clients cliPred).encode
  let cliDec ← must (Query.decodeClients cliEnc)
  check ((cliDec.evaluate observed).toArray ==
    (observed.attachedClients.matching cliPred).toArray) "client query round trip"
  check (Query.decodeSessions cliEnc matches .error (.invalid "$.model: expected session"))
    "reject mismatched query model"
  check (Query.decodeSessions
    "{\"v\":1,\"model\":\"session\",\"pred\":[\"windowId\",\"windowId\",0]}"
    matches .error (.invalid _)) "reject pane operator in SessionPred"
  check (Query.decodeWindows
    "{\"v\":1,\"model\":\"window\",\"pred\":[\"windowId\",\"windowId\",0]}"
    matches .error (.invalid _)) "reject pane operator in WindowPred"
  check (Query.decodeClients
    "{\"v\":1,\"model\":\"client\",\"pred\":[\"links\",\"some\",true]}"
    matches .error (.invalid _)) "reject window operator in ClientPred"

/-- Count the processes used by a fresh request and verify the origin of its result. -/
private def fresh (c : Connection) : TmuxIO Nat := do
  let start ← c.clientCount
  let bad := Query.panes (PanePred.widthAtLeast 4294967296)
  let .error (.invalid _) ← (bad.fetch c).toBaseIO | throw (.invalid "query bounds ignored")
  unless (← c.clientCount) == start do throw (.invalid "invalid request launched a client")
  let request := Query.panes ((PanePred.widthAtLeast 100).and PanePred.active)
  let rows ← request.fetch c
  let row ← rows.one
  let target ← c.paneRef (rows.filter (·.active)).snapshot row.id
  unless (← c.clientCount) == start + request.explain.launches do
    throw (.invalid "unexpected fetch cost")
  let offline ← TmuxIO.ofExcept (Snapshot.ofListings fixture)
  let .error .wrongConnection ← (c.paneRef offline row.id).toBaseIO
    | throw (.invalid "offline reference accepted")
  c.setPaneTitle target "from-query"
  let after ← c.fetch request
  unless after.first?.map (·.title) == some "from-query" &&
      rows.first?.map (·.title) == some row.title && row.title != "from-query" do
    throw (.invalid "fetch reused or changed a snapshot")
  let _ ← c.raw #["set-hook", "-g", "after-display-message", "display-message -p hook-noise"]
  let hookedStart ← c.clientCount
  let _ ← request.fetch c
  let hookedLaunches := (← c.clientCount) - hookedStart
  let _ ← c.raw #["set-hook", "-u", "-g", "after-display-message"]
  unless hookedLaunches == 5 && hookedLaunches ≤ request.explain.maximumLaunches do
    throw (.invalid s!"hooked fetch used {hookedLaunches}, max {request.explain.maximumLaunches}")
  let guest ← c.createSession { name := "guest-q", command := .program "/bin/cat" #["-u"] }
  let snap ← c.snapshot
  let w0 ← c.windowRef snap ⟨0⟩
  c.linkWindow w0 guest.session 1
  let winQ := Query.windows (WindowPred.natAtLeast .width 10)
  let narrowStart ← c.clientCount
  let narrow ← winQ.fetchRows c
  let narrowLaunches := (← c.clientCount) - narrowStart
  unless narrowLaunches == 1 && narrowLaunches ≤ winQ.explainRows.maximumLaunches do
    throw (.invalid s!"narrow query used {narrowLaunches} launches")
  unless narrow.size == (← winQ.fetch c).size do
    throw (.invalid s!"narrow query returned {narrow.size} rows on linked window (expected dedup)")
  return after.size

/-- Run one request twice around a mutation made through its first result. -/
public def liveQuery : Suite Unit := do
  let count ← TmuxIO.run (withPrivateServer { command := .program "/bin/cat" #["-u"] } fresh)
  check (count == 1) "fresh fetch and checked target"

end Tests
