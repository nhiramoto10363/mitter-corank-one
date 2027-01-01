"""Check module reachability, manuscript numbering, build logs and local links."""

from pathlib import Path
import re
import sys

from proof_links import proof_links

ROOT = Path(__file__).resolve().parents[1]


def require(condition, message):
    if not condition:
        sys.exit(message)


def lean_modules():
    entry = ROOT / "MitterLean.lean"
    sources = set((ROOT / "MitterLean").rglob("*.lean")) | {entry}
    visited = set()
    pending = [entry]
    while pending:
        path = pending.pop()
        if path in visited:
            continue
        require(path in sources, f"Missing local module {path}")
        visited.add(path)
        source = path.read_text(encoding="utf-8")
        # Quick source check. Axioms.lean also inspects the actual proof dependencies.
        pattern = r"(?m)^\s*(?:private\s+)?(?:axiom|unsafe)\s|\b(sorry|admit|native_decide)\b"
        require(not re.search(pattern, source), f"Review {path} for proof placeholders")
        for name in re.findall(r"(?m)^(?:public )?import (MitterLean\.[\w.]+)$", source):
            pending.append(ROOT / (name.replace(".", "/") + ".lean"))
    require(not sources - visited, f"Unreachable modules {sources - visited}")
    print(f"All {len(sources)} Lean source files are reachable from {entry.name}.")


def edition(lang):
    path = ROOT / "build"
    log = (path / f"{lang}.log").read_text(encoding="utf-8", errors="replace")
    problem = re.search(r"(?m)^.*(?:Warning:|Overfull |Missing character:|^!).*$", log)
    if problem:
        sys.exit(f"{lang}.log — {problem.group()}")
    require((path / f"{lang}.pdf").read_bytes().startswith(b"%PDF-"), f"No {lang} PDF")
    aux = (path / f"{lang}.aux").read_text(encoding="utf-8")
    labels = re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}", aux)
    require(len(dict(labels)) == len(labels), f"Repeated label in {lang}.aux")
    require(dict(labels).get("thm:main") == "1", f"Missing main theorem in {lang}.aux")
    references = re.findall(r"\\bibcite\{([^}]+)\}\{([^}]+)\}", aux)
    return dict(labels), dict(references)


def manuscript():
    labels, references = edition("en")
    require((labels, references) == edition("ja"), "The two editions disagree on numbering")
    notes = (ROOT / "proof/notes.tex").read_text(encoding="utf-8")
    sections = sorted((ROOT / "proof/sections").glob("*.tex"))
    included = re.findall(r"\\input\{(proof/sections/[^}]+)\}", notes)
    require([ROOT / (name + ".tex") for name in included] == sections,
            "Check the order and inclusion of the manuscript sections")
    require(len(sections) == sum(key.startswith("sec:") for key in labels),
            "Provide a label for each main section")
    print(f"The editions agree on {len(labels)} labels and {len(references)} references.")


def local_links():
    documents = sorted(ROOT.glob("README*.md")) + sorted((ROOT / "docs").rglob("*.md"))
    for path in documents:
        for url in re.findall(r"\]\(([^)\s]+)\)", path.read_text(encoding="utf-8")):
            if url.startswith(("#", "https://", "http://")):
                continue
            dest = (path.parent / url.split("#")[0]).resolve()
            require(dest.is_relative_to(ROOT) and dest.exists(), f"Broken link in {path} — {url}")
    print(f"Local links checked in {len(documents)} Markdown documents.")


if __name__ == "__main__":
    lean_modules()
    manuscript()
    local_links()
    proof_links()
