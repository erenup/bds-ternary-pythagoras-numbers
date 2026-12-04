# Pythagoras Numbers of Ternary Forms

Authors: Wenqi Zhu, Sizhe Cui, Jingjing Wei, Kai Zou and Ping Nie.

The [paper](paper/main.pdf) and its [LaTeX source](paper/main.tex) prove the uniform ternary Pythagoras theorem and record the model four-fold extension.
The paper is also available on arXiv: [arXiv:2612.05189](https://arxiv.org/abs/2612.05189).

## Main theorem
For every integer $d\geq2$,

```math
\mathrm{py}(3,2d)=d+1.
```

Thus every real ternary form of degree $2d$ that is a sum of squares of forms of degree $d$ is a sum of $d+1$
such squares, and $d+1$ is sharp.

Formalization: proved in Lean 4 with Mathlib as `PNTF.py_eq` in `lean/PNTF/MainTheorem.lean`; see `FORMALIZATION.md`.

## Model four-fold
For the model four-fold

```math
X=\{(x,y)\in\mathbb P^2\times\mathbb P^3:x_1y_1+x_2y_2+x_3y_3=0\},
\qquad \mathrm{py}(X)=7,
```

every sum of squares of bilinear forms is a sum of at most seven squares. The paper proves the lower bound by an
exact four-point unique-Gram argument, so the equality is proved in the paper.

Formalization: proved in Lean 4 with Mathlib as `PNTF.Fourfold.model_fourfold` in `lean/PNTF/FourfoldMain.lean`. The
formal statement is about the diagonal part of the quotient of the bigraded polynomial ring in x and y by
`q = x₁y₁ + x₂y₂ + x₃y₃`; that this ring is the homogeneous coordinate ring of X under the Segre embedding is the
standard identification, used as the definition and not proved in Lean.

## Discussion and open questions
The theorem resolves the Blekherman–Dunbar–Sinn conjecture for all degrees. The paper does not claim a new result
beyond this theorem or the model four-fold extension.

## Evidence status
- Formal proof: Theorems 1.1 and 1.2 are formalized in Lean 4 with Mathlib (`lean/`); see `FORMALIZATION.md`. The
  Lean kernel accepts `PNTF.py_eq` and `PNTF.Fourfold.model_fourfold`; they depend only on the axioms `propext`,
  `Classical.choice` and `Quot.sound`, the project contains no `sorry` and declares no axiom, and `lean/Audit.lean`
  checks this. No result from the literature is an input of the formal proofs. The build and audit commands, the trust
  base, a theorem-by-theorem correspondence with the paper, and the points where the formal proof differs from the
  paper's proof are in `FORMALIZATION.md`.
- Exact computation: the copied standard-library checkers verify the finite linear-algebra, Hilbert-function, factorization, index, and model-four-fold identities listed in `verification/README.md`.
- Proved in the paper but not formalized as written: several arguments are formalized by different proofs, among them
  the Tor calculation in Lemma 2.7, the Buchsbaum–Eisenbud argument for Proposition 2.3 (formalized only with
  Buchsbaum–Eisenbud and Eagon–Northcott as explicit hypotheses; the main theorem uses only (a) and (b) of Remark 2.9,
  with the proof given there), the genericity arguments of Section 2.1 and Proposition 2.6, and steps F1 and F3–F8 of
  Section 4; the complete list is in `FORMALIZATION.md`. Remarks 2.10 and 4.4, which no theorem uses, are not
  formalized.

## Where to read
Start with `paper/main.pdf`, or read the source in `paper/main.tex` and `paper/sections/`.

## Reproduce the checks
Run `python3 -I verification/run.py` and `python3 -I -O verification/run.py`. Both commands must print PASS for every
checker and end with `RESULT: PASS`; the checked item list is in `VERIFICATION.md`.

## Layout
The paper is in `paper/`. The Lean 4 formalization is in `lean/` and is described in `FORMALIZATION.md`. Exact proofs, checkers, recorded outputs, and public review copies are in `verification/`. The Markdown math checker is in `tools/`.

## License and citation
Files outside `paper/` are MIT licensed. The manuscript and its source are CC BY-SA 4.0. Citation metadata is in `CITATION.cff`.

## Acknowledgements
We thank [NetMind.AI](https://www.netmind.ai/), [AI4ALPHA](https://www.ai4alpha.ca/) and [SoTALab](https://sotalab.ai/) for their support of this project. The research of Wenqi Zhu was also supported by the Engineering and Physical Sciences Research Council under grant EP/Y028872/1, *Mathematical Foundations of Intelligence: An "Erlangen Programme" for AI*.
