"""Independent server, hook and replacement witnesses. Always run under live.py."""

import contextlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time


@contextlib.contextmanager
def server(exe, socket):
    def call(*args):
        return subprocess.check_output(
            [exe, "-u", "-N", "-S", socket, *args], timeout=4, stderr=subprocess.PIPE
        )

    daemon = subprocess.Popen(
        [exe, "-u", "-D", "-f", "/dev/null", "-S", socket],
        stdin=subprocess.DEVNULL,
        stdout=subprocess.DEVNULL,
    )
    try:
        deadline = time.monotonic() + 4
        while True:
            try:
                if int(call("display-message", "-p", "#{pid}")) != daemon.pid:
                    raise RuntimeError("unexpected tmux PID")
                break
            except subprocess.CalledProcessError:
                if time.monotonic() > deadline or daemon.poll() is not None:
                    raise
                time.sleep(0.02)
        assert call("new-session", "-d", "-P", "-F", "#{pane_id}", "exec cat") == b"%0\n"
        yield call
        assert daemon.poll() is None
    finally:
        daemon.terminate()
        try:
            daemon.wait(4)
        except subprocess.TimeoutExpired:
            daemon.kill()
            daemon.wait(2)
            raise


def switches(directory):
    wrapper = directory / "client"
    wrapper.write_text(
        """#!/bin/sh
set -eu
for arg; do
  if [ "$arg" = select-pane ]; then
    mv -T "$SWAP/staged" "$SWAP/address"
  fi
done
exec "$CLIENT" "$@"
"""
    )
    wrapper.chmod(0o700)
    return wrapper


def witness(directory, newer):
    exe = Path(shutil.which("tmux")).resolve()
    release = subprocess.check_output([exe, "-V"], text=True, timeout=5).split()[1]
    unsupported = release == "3.3"
    if unsupported and not newer:
        raise RuntimeError("supply a supported cross-version client for 3.3")
    client = Path(newer).resolve() if newer else exe
    address = directory / "address"
    wrapper = switches(directory)

    def check(mode):
        subprocess.run(
            [".lake/build/bin/tmuxTests", "borrow", mode, address, wrapper, release],
            env=dict(os.environ, CLIENT=str(client), SWAP=str(directory)),
            check=True,
            timeout=15,
        )

    with server(exe, directory / "a") as a:
        os.link(directory / "a", address)
        a("set-option", "-g", "@invalid", b"\xff\x80")
        for scope in (["-g"], ["-t", "$0"]):
            a("set-hook", *scope, "after-display-message", "set-option -g @fired yes")
            check("old" if unsupported else "identity")
            assert a("show-options", "-gqv", "@fired") == b""
            assert a("list-sessions", "-F", "#{session_id}") == b"$0\n"
            a("display-message", "-t", "%0", "-p", "positive")
            assert a("show-options", "-gqv", "@fired") == b"yes\n"
            a("set-hook", "-u", *scope, "after-display-message")
            a("set-option", "-gu", "@fired")
        if unsupported:
            print("3.3 refused under", client)
            return
        with server(exe, directory / "b") as b:
            os.link(directory / "b", directory / "staged")
            b("select-pane", "-t", "%0", "-T", "replacement")
            check("swap")
            assert address.samefile(directory / "b")
            assert a("list-panes", "-F", "#{pane_title}") == b"original-only\n"
            assert b("list-panes", "-F", "#{pane_title}") == b"replacement\n"
            assert a("list-clients") == b"" and b("list-clients") == b""
            print("Replacement untouched, borrowed daemons alive")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        witness(Path(tmp), sys.argv[1] if len(sys.argv) == 2 else None)
