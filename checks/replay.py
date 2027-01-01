"""Replay each library module with Lean's kernel, one fresh process per module."""

from pathlib import Path
import subprocess
import sys


def main():
    # MitterLean.lean is only a list of imports. Passing the package prefix to
    # leanchecker would replay all modules together in the same process.
    paths = sorted(Path("MitterLean").rglob("*.lean"))
    if not paths:
        sys.exit("Run from the root of the repository.")
    for i, path in enumerate(paths, 1):
        module = ".".join(path.with_suffix("").parts)
        print(f"[{i}/{len(paths)}] {module}", flush=True)
        result = subprocess.run(["leanchecker", module])
        if result.returncode:
            sys.exit(f"Kernel replay failed for {module} (exit {result.returncode}).")
    print(f"Kernel replay succeeded for {len(paths)} library modules.")


if __name__ == "__main__":
    main()
