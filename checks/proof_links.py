"""Resolve the Lean declaration links in both editions of the proof guide."""

from functools import cache
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
GUIDES = ("docs/proof-map.md", "docs/proof-map.ja.md")
LINK = re.compile(r"\[`([^`]+)`\]\((\.\./(?:MitterLean|examples)/[\w/]+\.lean)(?:#L\d+)?\)")
DECL = re.compile(r"^(?:@\[[^]]*\]\s+)?(?:(?:noncomputable|protected|public) )*"
                  r"(?:theorem|lemma|def|abbrev|structure|class|inductive)\s+([^\s(=:]+)")


@cache
def declaration_line(path, name):
    """Match a declaration, optionally qualified by its enclosing namespace."""
    lines = path.read_text(encoding="utf-8").splitlines()
    start, stop = 0, len(lines)
    if "." in name:
        prefix, short = name.rsplit(".", 1)
        if f"namespace {prefix}" in lines:
            start = lines.index(f"namespace {prefix}") + 1
            stop = lines.index(f"end {prefix}", start)
            name = short
    matches = [i for i, line in enumerate(lines[start:stop], start+1)
               if (m := DECL.match(line)) and m[1] == name]
    if len(matches) != 1:
        sys.exit(f"Expected one declaration of {name} in {path}, found {matches}")
    return matches[0]


def proof_links(write=False):
    targets = []
    for fname in GUIDES:
        path = ROOT / fname
        original = path.read_text(encoding="utf-8")
        refs = []

        def anchored(match):
            name, rel = match.groups()
            line = declaration_line((path.parent / rel).resolve(), name)
            refs.append((name, rel))
            return f"[`{name}`]({rel}#L{line})"

        revised = LINK.sub(anchored, original)
        if not refs:
            sys.exit(f"No Lean declaration links in {fname}")
        if revised != original:
            if not write:
                sys.exit(f"Stale Lean links in {fname}. Run make proof-links.")
            path.write_text(revised, encoding="utf-8")
        targets.append(refs)
    if targets[0] != targets[1]:
        sys.exit("The proof guides link to different declarations.")
    print(f"Both proof guides point to {len(targets[0])} Lean declarations at their source lines.")


if __name__ == "__main__":
    if sys.argv[1:] != ["--write"]:
        sys.exit("Use make proof-links to refresh the links, or make audit to check them.")
    proof_links(write=True)
