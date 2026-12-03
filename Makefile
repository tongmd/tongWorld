PAPER_SOURCES := OrderSelection.tex MultiscaleVariational.tex LawSelection.tex TongWorld.tex
LATEX_BUILD := build/latex-intermediates

.PHONY: lean paper check clean

lean:
	bash scripts/check-lean.sh

paper:
	mkdir -p $(LATEX_BUILD)
	cd paper && latexmk -pdf -outdir=../$(LATEX_BUILD) -interaction=nonstopmode -halt-on-error $(PAPER_SOURCES)
	# Preserve both released PDFs when the checkout already supplies them.
	test -f paper/OrderSelection.pdf || cp $(LATEX_BUILD)/OrderSelection.pdf paper/
	test -f paper/MultiscaleVariational.pdf || cp $(LATEX_BUILD)/MultiscaleVariational.pdf paper/
	cp $(LATEX_BUILD)/LawSelection.pdf $(LATEX_BUILD)/TongWorld.pdf paper/

check: lean paper

clean:
	cd paper && latexmk -c -outdir=../$(LATEX_BUILD) $(PAPER_SOURCES)
	rm -rf .lake/build
