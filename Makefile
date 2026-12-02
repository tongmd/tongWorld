.PHONY: lean paper check clean

lean:
	bash scripts/check-lean.sh

paper:
	mkdir -p build/latex-intermediates
	cd paper && latexmk -pdf -outdir=../build/latex-intermediates -interaction=nonstopmode -halt-on-error OrderSelection.tex TongWorld.tex
	cp build/latex-intermediates/OrderSelection.pdf build/latex-intermediates/TongWorld.pdf paper/

check: lean paper

clean:
	cd paper && latexmk -c -outdir=../build/latex-intermediates OrderSelection.tex TongWorld.tex
	rm -rf .lake/build
