import PNTF.Apolar
import PNTF.HilbertMiddle.Main

/-!
# The Hilbert-function identity (Proposition 2.3)

For `0 ≠ L ∈ S_{2d}^*`, `J = I(L)` is a codimension-three Gorenstein ideal with socle degree `2d`.
The main proof uses the two consequences of Proposition 2.3 stated below: `DT(d) ≥ 0`, and if
`DT(d) = 0` the forms of `J_d` have a common zero in `ℙ²(ℂ)`.

They are proved in `PNTF/HilbertMiddle/` by an elementary argument: restricting to a line
`{ℓ = 0}` and using Gorenstein duality in degrees `d - 1, d, d + 1`, one gets
`dim ρ(J_{d+1}) = dim ρ(J_d) + 1 + DT(d)` for the spaces of binary forms `ρ(J_k)` cut out on the
line; the growth of subspaces of binary forms gives `DT(d) ≥ 0`, and in the case of equality, on a
line on which multiplication `A_{d-1} → A_d` is singular (which exists over `ℂ`), the forms
`ρ(J_d)` have a common zero.

FORMALIZATION NOTE: the paper derives Proposition 2.3 from the Buchsbaum–Eisenbud structure theorem
and the Eagon–Northcott bound; that derivation is formalized in `PNTF/BuchsbaumEisenbud.lean`
(`DT_nonneg_via_BE`, `hasCommonComplexZero_via_BE`), with the two results from the literature
(stated in `PNTF/Literature/BuchsbaumEisenbud.lean` and `PNTF/Literature/EagonNorthcott.lean`)
as explicit hypotheses. The main theorems do not depend on it.
-/

noncomputable section

namespace PNTF

variable {d : ℕ}

/-- **Proposition 2.3**, first consequence: `DT(d) ≥ 0`. -/
theorem DT_nonneg (L : Functional d) (hL : L ≠ 0) : 0 ≤ DT L d :=
  HilbertMiddle.DT_nonneg L hL

/-- **Proposition 2.3**, second consequence: if `DT(d) = 0`, the forms in `J_d` have a common zero
in `ℙ²(ℂ)`. -/
theorem hasCommonComplexZero_of_DT_eq_zero (L : Functional d) (hL : L ≠ 0) (h : DT L d = 0) :
    HasCommonComplexZero {f | ∃ u : J L d, f = ((u : Sk d) : S)} :=
  HilbertMiddle.hasCommonComplexZero_of_DT_eq_zero L hL h

end PNTF
