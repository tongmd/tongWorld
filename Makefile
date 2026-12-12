PAPER_SOURCES := ObserverConstraints.tex OrderSelection.tex ConfigurationStatisticalMechanics.tex TongWorld.tex
LATEX_BUILD := build/latex-intermediates

.PHONY: lean paper check clean

lean:
	bash scripts/check-lean.sh

paper:
	mkdir -p $(LATEX_BUILD)
	cd paper && latexmk -pdf -outdir=../$(LATEX_BUILD) -interaction=nonstopmode -halt-on-error $(PAPER_SOURCES)
	cp $(addprefix $(LATEX_BUILD)/,$(PAPER_SOURCES:.tex=.pdf)) paper/

check: lean paper

clean:
	cd paper && latexmk -c -outdir=../$(LATEX_BUILD) $(PAPER_SOURCES)
	rm -rf .lake/build
