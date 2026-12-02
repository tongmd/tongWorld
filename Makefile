.PHONY: lean paper check clean

lean:
	bash scripts/check-lean.sh

paper:
	cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error OrderSelection.tex TongWorld.tex

check: lean paper

clean:
	cd paper && latexmk -c OrderSelection.tex TongWorld.tex
	rm -rf .lake/build
