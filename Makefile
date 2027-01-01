PYTHON ?= python3
export SOURCE_DATE_EPOCH ?= 1798588800
export FORCE_SOURCE_DATE = 1

.PHONY: all verify notes lean check audit proof-links replay fresh release-pdfs check-pdfs standalone check-standalone clean

all: verify

verify: lean check audit check-standalone

notes: build/en.pdf build/ja.pdf

build/%.pdf: proof/%.tex proof/notes.tex proof/references.tex $(wildcard proof/sections/*.tex) Makefile
	mkdir -p build
	latexmk -lualatex -halt-on-error -interaction=nonstopmode -outdir=build $<

lean:
	lake build
	lake env lean checks/Axioms.lean
	lake env lean checks/Statement.lean
	lake env lean examples/Separated.lean

check:
	$(PYTHON) -m unittest discover -s checks -v

audit: notes
	$(PYTHON) checks/audit.py

proof-links:
	$(PYTHON) checks/proof_links.py --write

replay: lean
	lake env $(PYTHON) checks/replay.py

fresh: lean
	lake env leanchecker --fresh MitterLean

release-pdfs: notes
	mkdir -p pdf
	cp build/en.pdf pdf/mitter-corank-one-en.pdf
	cp build/ja.pdf pdf/mitter-corank-one-ja.pdf

check-pdfs: notes
	cmp build/en.pdf pdf/mitter-corank-one-en.pdf
	cmp build/ja.pdf pdf/mitter-corank-one-ja.pdf

standalone:
	$(PYTHON) tools/export_tex.py

check-standalone: notes standalone
	cd build/standalone && latexmk -lualatex -halt-on-error -interaction=nonstopmode en.tex ja.tex
	cmp build/en.pdf build/standalone/en.pdf
	cmp build/ja.pdf build/standalone/ja.pdf

clean:
	latexmk -C -outdir=build proof/en.tex proof/ja.tex
	if test -d build/standalone; then cd build/standalone && latexmk -C en.tex ja.tex; fi
