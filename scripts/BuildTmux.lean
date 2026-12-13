/-! Build an exact upstream tmux revision in a new directory without installing it. -/

open System

/--
Reads one release from {lit}`tmux-versions.txt`. Rejects missing, repeated or short pins.
-/
private def pinned (release : String) : IO String := do
  let rows := (← IO.FS.readFile "scripts/tmux-versions.txt").splitOn "\n"
  let [commit] := rows.filterMap fun line => do
      let [tag, commit] := line.splitOn " " | none
      guard (tag == release)
      some commit
    | throw (IO.userError s!"expected a single pin for {release}")
  unless commit.length == 40 && commit.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw (IO.userError "expected a full lowercase SHA")
  return commit

/-- Fetch one pinned commit into an empty directory and verify its reported release. -/
def main (args : List String) : IO Unit := do
  let [release, dest] := args | throw (IO.userError "expected RELEASE DIRECTORY")
  let rev ← pinned release
  discard (IO.Process.run { cmd := "mkdir", args := #["-m", "700", "--", dest] })
  let cwd := some (FilePath.mk dest)
  let run := fun cmd args => do
    let status ← (← IO.Process.spawn { cmd, args, cwd, stdin := .null }).wait
    unless status == 0 do throw (IO.userError s!"{cmd} {args} exited with {status}")
  run "git" #["init", "-q"]
  run "git" #["fetch", "-q", "--depth=1", "https://github.com/tmux/tmux.git", rev]
  run "git" #["checkout", "-q", "--detach", "FETCH_HEAD"]
  unless (← IO.Process.run { cmd := "git", args := #["rev-parse", "HEAD"], cwd }) == rev ++ "\n" do
    throw (IO.userError "unexpected source revision")
  run "sh" #["autogen.sh"]
  run "./configure" #["--disable-utf8proc"]
  run "make" #["-j3"]
  let version ← IO.Process.run { cmd := "./tmux", args := #["-V"], cwd }
  unless version == s!"tmux {release}\n" do throw (IO.userError s!"unexpected {repr version}")
  IO.print version
