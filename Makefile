PAPER_SOURCES := OrderSelection.tex MultiscaleVariational.tex TongWorld.tex
LATEX_BUILD := build/latex-intermediates

.PHONY: lean paper check clean

lean:
	bash scripts/check-lean.sh

paper:
	mkdir -p $(LATEX_BUILD)
	cd paper && latexmk -pdf -outdir=../$(LATEX_BUILD) -interaction=nonstopmode -halt-on-error $(PAPER_SOURCES)
	# Compile and check the released OrderSelection alongside the other two papers.
	# Preserve the published PDF bytes when the checkout already supplies them.
	test -f paper/OrderSelection.pdf || cp $(LATEX_BUILD)/OrderSelection.pdf paper/
	cp $(LATEX_BUILD)/MultiscaleVariational.pdf $(LATEX_BUILD)/TongWorld.pdf paper/

check: lean paper

clean:
	cd paper && latexmk -c -outdir=../$(LATEX_BUILD) $(PAPER_SOURCES)
	rm -rf .lake/build
