import Mathlib

/-!
# Common zeros of the maximal minors of a graded `(m+1) × m` matrix (Eagon–Northcott)

The ideal of maximal minors of an `(m+1) × m` matrix of ternary forms of positive degree is proper,
homogeneous and of height `≤ 2`, so the minors have a common zero in `ℙ²(ℂ)`.

The result is **not formalized and not asserted** in this library: it is stated here as a
proposition, `EagonNorthcottStatement`, which the paper's route to Proposition 2.3 through the
Buchsbaum–Eisenbud structure theorem (`PNTF/BuchsbaumEisenbud.lean`) takes as an explicit
hypothesis. The main theorems use the elementary proof in `PNTF/HilbertMiddle/` of the two
consequences of Proposition 2.3 that they need, and do not depend on it.
-/

noncomputable section

open MvPolynomial

namespace PNTF

/-- **Maximal minors of a graded `(m+1) × m` matrix** (Eagon–Northcott), as a statement: if every
entry of `Y` is zero or a form of positive degree `a i + b j`, the `m × m` minors of `Y` have a
common zero in `ℙ²(ℂ)`. (The ideal of maximal minors is proper, homogeneous and of height `≤ 2`.)
RESULT FROM THE LITERATURE, NOT FORMALIZED: only stated, used as a hypothesis. -/
def EagonNorthcottStatement : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (Y : Matrix (Fin (m + 1)) (Fin m) (MvPolynomial (Fin 3) ℂ))
    (a : Fin (m + 1) → ℤ) (b : Fin m → ℤ),
    (∀ i j, Y i j = 0 ∨ (0 < a i + b j ∧ (Y i j).IsHomogeneous (a i + b j).toNat)) →
    ∃ z : Fin 3 → ℂ, z ≠ 0 ∧ ∀ i : Fin (m + 1), eval z (Y.submatrix i.succAbove id).det = 0

end PNTF
