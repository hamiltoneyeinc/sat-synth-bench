.PHONY: all figures clean

SOURCE_DATE_EPOCH ?= 1797465600
export SOURCE_DATE_EPOCH

FIGURES = figures/fig1_means_and_contrasts.pdf figures/fig2_synthesizer_breakdown.pdf

all: main.pdf

figures: $(FIGURES)

$(FIGURES): make_figures.py
	cd .. && python3 paper/make_figures.py

main.pdf: main.tex references.bib $(FIGURES)
	pdflatex -interaction=nonstopmode -halt-on-error main.tex
	bibtex main
	pdflatex -interaction=nonstopmode -halt-on-error main.tex
	pdflatex -interaction=nonstopmode -halt-on-error main.tex

clean:
	rm -f main.aux main.bbl main.blg main.log main.out main.toc main.pdf
