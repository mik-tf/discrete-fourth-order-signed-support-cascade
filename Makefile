PYTHON ?= python3
CC ?= gcc
MDTEXPDF ?= mdtexpdf
PAPER_PDF := discrete-fourth-order-signed-support-cascade.pdf

.PHONY: all check verify boundary c99 figures pdf lean sums verify-sums clean

all: check c99 figures pdf

check: verify boundary

verify:
	@mkdir -p results
	$(PYTHON) -B code/verify.py > results/verify.txt
	@tail -n 1 results/verify.txt

boundary:
	@mkdir -p results
	$(PYTHON) -B code/boundary_scan.py > results/boundary_scan.txt
	@tail -n 1 results/boundary_scan.txt

c99: code/certify_fourth_order_cascade.c code/run_c99.sh
	@mkdir -p results
	bash code/run_c99.sh > results/certify_c99.txt.part || { rm -f results/certify_c99.txt.part; exit 1; }
	mv results/certify_c99.txt.part results/certify_c99.txt
	cp results/certify_c99.txt code/certify_c99_parity.txt
	@tail -n 2 results/certify_c99.txt

figures:
	$(PYTHON) -B code/make_figures.py

pdf: $(PAPER_PDF) intro/intro.pdf

$(PAPER_PDF): paper.md $(wildcard figures/*.png)
	$(MDTEXPDF) convert --read-metadata $< $@

intro/intro.pdf: intro/intro.md $(wildcard figures/*.png)
	cd intro && $(MDTEXPDF) convert --read-metadata intro.md intro.pdf

lean:
	cd lean && lake exe cache get && lake build && lake env lean AxiomsCheck.lean

sums:
	find README.md paper.md $(PAPER_PDF) intro code figures lean/FourthOrderCascade lean/FourthOrderCascade.lean lean/Challenge.lean lean/AxiomsCheck.lean lean/lakefile.lean lean/lean-toolchain lean/lake-manifest.json results PROVENANCE.md CITATION.cff LICENSE LICENSE-paper.md Makefile -maxdepth 2 -type f ! -name SHA256SUMS ! -name 'mdtexpdf_*.log' ! -name '*.pyc' | LC_ALL=C sort | xargs sha256sum > results/SHA256SUMS

verify-sums:
	sha256sum -c --quiet results/SHA256SUMS

clean:
	rm -f $(PAPER_PDF) intro/intro.pdf
