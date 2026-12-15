PAPER_SOURCES := ObserverConstraints.tex OrderSelection.tex ConfigurationStatisticalMechanics.tex TongWorld.tex
NOTE_SOURCES := RecordDenominators.tex RankBudgets.tex ArithmeticMerge.tex ExactDenominators.tex TournamentWindow.tex RecordGeometry.tex ObserverSelection.tex SparsePressure.tex
LATEX_BUILD := build/latex-intermediates

.PHONY: lean paper verified check clean

lean:
	bash scripts/check-lean.sh

paper:
	mkdir -p $(LATEX_BUILD)
	cd paper && latexmk -pdf -outdir=../$(LATEX_BUILD) -interaction=nonstopmode -halt-on-error $(PAPER_SOURCES)
	cp $(addprefix $(LATEX_BUILD)/,$(PAPER_SOURCES:.tex=.pdf)) paper/

verified:
	python3 scripts/theorem-inventory.py
	python3 scripts/check-note-references.py
	mkdir -p $(LATEX_BUILD)
	cd paper/verified && latexmk -pdf -outdir=../../$(LATEX_BUILD) -interaction=nonstopmode -halt-on-error $(NOTE_SOURCES)
	cp $(addprefix $(LATEX_BUILD)/,$(NOTE_SOURCES:.tex=.pdf)) paper/verified/

check: lean paper verified

clean:
	cd paper && latexmk -c -outdir=../$(LATEX_BUILD) $(PAPER_SOURCES)
	cd paper/verified && latexmk -c -outdir=../../$(LATEX_BUILD) $(NOTE_SOURCES)
	rm -rf .lake/build
