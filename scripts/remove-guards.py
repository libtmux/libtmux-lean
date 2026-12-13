"""Test the refusal witnesses against a deliberately unguarded, offline copy."""

import json
from pathlib import Path
import shutil
import subprocess
import tempfile


def disable(path, start, end):
    source = path.read_text()
    if source.count(start) != 1 or source.count(end) != 1:
        raise ValueError(f"review the guard mutation in {path}")
    pos = source.index(start)
    begin = source.index(":= do", pos)
    stop = source.index(end, begin)
    # Keep the argument uses for the unused-variable linter in this temporary copy.
    args = {"def qualify ": "v", "def avoid ": "(v, defect)", "def Version.require ": "(v, cap)"}
    body = f":= do\n  let _ := {args[start]}\n  return ()\n\n"
    path.write_text(source[:begin] + body + source[stop:])


def main():
    data = json.loads(Path("capabilities.json").read_text())
    expected = {"floor"} | {item["id"] for item in data["capabilities"] + data["workarounds"]}
    subprocess.run(["lake", "env", "lean", "--run", "scripts/Guards.lean"], check=True)
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        for source in (
            "lean-toolchain", "lakefile.toml", "lake-manifest.json", "Tmux/Error.lean",
            "Tmux/Support.lean", "Tmux/Support/Native.lean", "Tmux/Support/Versions.lean",
            "scripts/Guards.lean",
        ):
            target = root / source
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
        disable(root / "Tmux/Support/Versions.lean", "def qualify ", "end Version")
        disable(root / "Tmux/Support.lean", "def avoid ", "end Internal")
        disable(root / "Tmux/Support.lean", "def Version.require ", "end Tmux")
        subprocess.run(["lake", "build", "+Tmux.Support.Native"], cwd=root, check=True)
        run = subprocess.run(
            ["lake", "env", "lean", "--run", "scripts/Guards.lean"],
            cwd=root, text=True, capture_output=True,
        )
        missed = {line[10:] for line in run.stdout.splitlines() if line.startswith("UNGUARDED ")}
        if run.returncode != 1 or missed != expected:
            raise RuntimeError(f"expected {sorted(expected)}\n{run.stdout}\n{run.stderr}")
        print(f"Removing guards made all {len(missed)} negative cases fail")


if __name__ == "__main__":
    main()
