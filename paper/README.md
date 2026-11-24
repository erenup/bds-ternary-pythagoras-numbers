# Pythagoras Numbers of Ternary Forms

Build the paper from this directory with `pdflatex` and `bibtex` (three LaTeX passes):

```sh
pdflatex -interaction=nonstopmode -halt-on-error -file-line-error -no-shell-escape main.tex
bibtex main
pdflatex -interaction=nonstopmode -halt-on-error -file-line-error -no-shell-escape main.tex
pdflatex -interaction=nonstopmode -halt-on-error -file-line-error -no-shell-escape main.tex
```

The manuscript is licensed under CC BY-SA 4.0; see `LICENSE`.
