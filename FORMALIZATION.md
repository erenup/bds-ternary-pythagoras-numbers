# Formalization plan

Status: not started. This repository contains no Lean code yet. This file records what a formalization of the main
theorem would need, taken from the dependency section of the plain-text proof
(`verification/core/proofs/MAIN_PROOF.md`, sections 0, 1 and 8).

## The statement
For every integer $d\geq2$: if a real homogeneous polynomial $p$ in three variables of degree $2d$ is a sum of squares of
forms of degree $d$, then there are forms $`h_0,\ldots,h_d`$ of degree $d$ with

```math
p=h_0^2+\cdots+h_d^2 .
```

That $d+1$ squares are sometimes needed is Scheiderer's lower bound. The statement uses only real polynomials,
homogeneity and sums of squares.

## Structure of the proof
- Theorem 1 (binary index lemma), with Lemma A in Appendix A (a factorization of positive definite matrices of binary
  forms).
- Theorem 2 (index bound): a statement of linear algebra.
- Proposition 3: Gorenstein ideals of socle degree $2d$; it uses the Buchsbaum–Eisenbud structure theorem.
- Theorem 4 (main): it uses the boundary framework (B1)–(B4) of Blekherman–Dunbar–Sinn, and Lemma 3.1, Proposition B and
  Theorem C of the companion extension proof (`verification/core/proofs/EXTENSION_PROOF.md`).

## Inputs that a first formalization could state as hypotheses
- The Buchsbaum–Eisenbud structure theorem for ideals of codimension three (Amer. J. Math. 99 (1977)).
- Items (B1)–(B4) of Blekherman–Dunbar–Sinn, *Pythagoras numbers for ternary forms*, arXiv:2410.17123 (Proc. AMS 2025).
- Scheiderer's lower bound (Math. Z. 286 (2017)). It is needed for sharpness only.
- Hilbert's theorem for ternary quartics (the case $2d=4$).
- Proposition B of the companion extension proof. It is proved in this repository; its semialgebraic and differential part
  is the natural candidate for a hypothesis in a first pass.
- Standard facts: graded Nakayama lemma, Tor via the Koszul complex, dimension of fibres and preimages, and irreducibility
  and codimension of determinantal varieties.

## Suggested stages
1. Definitions, the statement, and the finite identities checked in `verification/`.
2. Theorems 1 and 2 and Proposition 3, with the Buchsbaum–Eisenbud theorem as a hypothesis.
3. Theorem 4, conditional on the inputs listed above.
4. Removal of hypotheses one at a time, for example the Buchsbaum–Eisenbud theorem.
