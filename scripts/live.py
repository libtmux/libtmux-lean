#!/usr/bin/env python3
"""Run one test command under a Linux subreaper, using only private -S fixtures."""

import argparse
import ctypes
import os
from pathlib import Path
import shutil
import signal
import subprocess
import tempfile
import time

SELECTORS = (
    "TMUX",
    "TMUX_PANE",
    "LIBTMUX_SOCKET",
    "LIBTMUX_SOCKET_PATH",
    "LIBTMUX_SOCKET_NAME",
)


def children():
    """Wait for exited grandchildren and return any live adopted processes."""
    while True:
        try:
            if os.waitpid(-1, os.WNOHANG)[0] == 0:
                break
        except ChildProcessError:
            return []
    return Path("/proc/thread-self/children").read_text().split()


def reap():
    deadline = time.monotonic() + 2
    while children() and time.monotonic() < deadline:
        time.sleep(0.02)
    leaked = children()
    if not leaked:
        return
    # An unreaped child cannot have its PID reused. No unowned PID is signalled.
    while (pids := children()) and time.monotonic() < deadline + 2:
        for pid in pids:
            try:
                os.kill(int(pid), signal.SIGKILL)
            except ProcessLookupError:
                pass
        time.sleep(0.02)
    raise RuntimeError(f"surviving processes {leaked}, after cleanup {children()}")


def run(work, args):
    env = os.environ.copy()
    name = env.pop("LIBTMUX_TEST_TMUX", "").strip() or "tmux"
    resolved = shutil.which(name)
    if not resolved:
        raise SystemExit(f"no test executable {name!r}")
    executable = Path(resolved).resolve(strict=True)
    for key in SELECTORS:
        env.pop(key, None)
    # Also isolate the default socket in case a test regresses and drops -S.
    sandbox = work / "tmp"
    sandbox.mkdir(mode=0o700)
    if sandbox.stat().st_mode & 0o777 != 0o700 or sandbox.stat().st_uid != os.getuid():
        raise RuntimeError("expected a private, owned sandbox")
    (work / "tmux").symlink_to(executable)
    env.update(
        PATH=str(work) + os.pathsep + env["PATH"],
        TMPDIR=str(sandbox),
        TMUX_TMPDIR=str(sandbox),
        LIBTMUX_TEST_SANDBOX=str(sandbox),
        SHELL="/bin/sh",
        LC_ALL="C.UTF-8",
    )
    version = subprocess.check_output([executable, "-V"], env=env, timeout=5).decode("ascii")
    if not version.startswith("tmux ") or not version.endswith("\n"):
        raise RuntimeError(f"unexpected client release {version!r}")
    version = version[5:-1]
    if args.expect and args.expect != version:
        raise RuntimeError(f"{version} does not match {args.expect}")
    print(f"Testing {executable} ({version})", flush=True)
    command = args.command
    if command[:1] == ["--"]:
        command = command[1:]
    if not command:
        command = [".lake/build/bin/tmuxTests"]
        command += ["unsupported"] if version == "3.3" else ["live", version]
    try:
        subprocess.run(command, env=env, timeout=args.seconds, check=True)
    finally:
        reap()
        if left := list(sandbox.iterdir()):
            raise RuntimeError(f"leaked files {left}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expect")
    parser.add_argument("--seconds", type=int, default=90)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    # PR_SET_CHILD_SUBREAPER. Reparent orphans to this test rather than PID 1.
    if ctypes.CDLL(None).prctl(36, 1, 0, 0, 0) != 0:
        raise RuntimeError("cannot supervise test descendants")
    with tempfile.TemporaryDirectory(prefix="lt.", dir="/tmp") as directory:
        run(Path(directory), args)


if __name__ == "__main__":
    main()
