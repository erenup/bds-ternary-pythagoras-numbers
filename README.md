# Pythagoras Numbers of Ternary Forms

Authors: to be decided (provisionally Wenqi Zhu, Jingjing Wei and Ping Nie).

The [paper](paper/main.pdf) and its [LaTeX source](paper/main.tex) prove the uniform ternary Pythagoras theorem and record the model four-fold extension.

## Main theorem
For every integer $d\geq2$,

```math
\mathrm{py}(3,2d)=d+1.
```

Thus every real ternary form of degree $2d$ that is a sum of squares of forms of degree $d$ is a sum of $d+1$
such squares, and $d+1$ is sharp.

## Model four-fold
For the model four-fold

```math
X=\{(x,y)\in\mathbb P^2\times\mathbb P^3:x_1y_1+x_2y_2+x_3y_3=0\},
\qquad \mathrm{py}(X)=7,
```

every sum of squares of bilinear forms is a sum of at most seven squares. The paper proves the lower bound by an
exact four-point unique-Gram argument, so the equality is proved in the paper.

## Discussion and open questions
The theorem resolves the Blekherman–Dunbar–Sinn conjecture for all degrees. The paper does not claim a new result
beyond this theorem or the model four-fold extension.

## Evidence status
- Exact computation: the copied standard-library checkers verify the finite linear-algebra, Hilbert-function, factorization, index, and model-four-fold identities listed in `verification/README.md`.
- Proved in the paper only: the boundary argument, the Tor calculation, the Buchsbaum–Eisenbud contradiction, the
  four-point lower bound, and the geometric dimension argument.
- Open: no Lean formalization is included; no Lean evidence is claimed. A plan for a formalization is in `FORMALIZATION.md`.

## Where to read
Start with `paper/main.pdf`, or read the source in `paper/main.tex` and `paper/sections/`.

## Reproduce the checks
Run `python3 -I verification/run.py` and `python3 -I -O verification/run.py`. Both commands must print PASS for every
checker and end with `RESULT: PASS`; the checked item list is in `VERIFICATION.md`.

## Layout
The paper is in `paper/`. The formalization plan is in `FORMALIZATION.md`. Exact proofs, checkers, recorded outputs, and public review copies are in `verification/`. The Markdown math checker is in `tools/`.

## License and citation
Files outside `paper/` are MIT licensed. The manuscript and its source are CC BY-SA 4.0. Citation metadata is in `CITATION.cff`.

## Acknowledgements
We thank [NetMind.AI](https://www.netmind.ai/), [AI4ALPHA](https://www.ai4alpha.ca/) and [SoTALab](https://sotalab.ai/) for their support of this project. The research of Wenqi Zhu was also supported by the Engineering and Physical Sciences Research Council under grant EP/Y028872/1, *Mathematical Foundations of Intelligence: An "Erlangen Programme" for AI*.
