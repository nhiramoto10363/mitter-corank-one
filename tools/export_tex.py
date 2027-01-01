"""Export one editable LuaLaTeX file per language from this manuscript."""

from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "build/standalone"
PAIR = re.compile(r"\\(bi|step)(?=\s*\{)")


def group(source, start):
    """Read one braced argument, including nested groups and escaped braces."""
    while start < len(source) and source[start].isspace():
        start += 1
    if source[start:start+1] != "{":
        raise ValueError(f"Expected a braced argument at {source[start:start+45]!r}")
    i, depth = start + 1, 1
    while i < len(source):
        char = source[i]
        if char == "\\":
            i += 2
            continue
        if char == "%":
            i = source.index("\n", i)
            continue
        depth += (char == "{") - (char == "}")
        if depth == 0:
            return source[start+1:i], i+1
        i += 1
    raise ValueError(f"Unclosed argument at {source[start:start+45]!r}")


def select(source, lang):
    """Expand only the manuscript's two paired text commands."""
    parts, start = [], 0
    while match := PAIR.search(source, start):
        parts.append(source[start:match.start()])
        en, i = group(source, match.end())
        ja, start = group(source, i)
        chosen = select(en if lang == "en" else ja, lang)
        # Keep a preceding TeX control word separate from the selected text.
        if re.search(r"\\[A-Za-z]+$", parts[-1]) and chosen[:1].isalpha():
            parts.append(" ")
        parts.append(chosen if match[1] == "bi" else r"\step{" + chosen + "}")
    return "".join(parts) + source[start:]


def export(lang):
    source = (ROOT / "proof/notes.tex").read_text(encoding="utf-8")
    before, block = source.split("\\ifja\n")
    ja, block = block.split("\\else\n")
    en, after = block.split("\\fi\n", 1)
    preamble = ja if lang == "ja" else en
    preamble = re.sub(r"(?m)^ *\\newcommand\{\\bi\}.*\n", "", preamble)
    source = before + preamble + after
    source = source.replace(r"\newcommand{\step}[2]", r"\newcommand{\step}[1]")
    source = source.replace(r"\bi{#1}{#2}", "#1")
    source = re.sub(r"\\input\{(proof/[\w/-]+)\}",
                    lambda m: (ROOT / (m[1]+".tex")).read_text(encoding="utf-8").rstrip(),
                    source)
    body = select(source, lang)
    if re.search(r"\\(?:input|include|bi|ifja)\b", body):
        raise ValueError("Unresolved language or file command in the standalone manuscript")
    if lang == "en" and re.search("[\u3040-\u30ff\u3400-\u9fff]", body):
        raise ValueError("Japanese text found in the English edition")
    body = "% !TeX program = lualatex\n" + body[body.index(r"\pdfvariable"):]
    path = OUTPUT / (lang + ".tex")
    path.write_text(body, encoding="utf-8")
    print(path.relative_to(ROOT))


if __name__ == "__main__":
    OUTPUT.mkdir(parents=True, exist_ok=True)
    for language in ("en", "ja"):
        export(language)
