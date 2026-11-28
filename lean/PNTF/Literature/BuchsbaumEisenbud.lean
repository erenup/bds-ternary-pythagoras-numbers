import PNTF.BEData

/-!
# The Buchsbaum–Eisenbud structure theorem (graded form)

[2] D. A. Buchsbaum, D. Eisenbud, *Algebra structures for finite free resolutions, and some
structure theorems for ideals of codimension 3*, Amer. J. Math. 99 (1977).

The data `PNTF.BEData L` is defined in `PNTF/BEData.lean`. The theorem is **not formalized and not
asserted** in this library: it is stated here as a proposition, `BuchsbaumEisenbudStatement`, which
the paper's route to Proposition 2.3 (`PNTF/BuchsbaumEisenbud.lean`) takes as an explicit
hypothesis. The main theorems use the elementary proof in `PNTF/HilbertMiddle/` of the two
consequences of Proposition 2.3 that they need, and do not depend on it.
-/

noncomputable section

open MvPolynomial

namespace PNTF

/-- **Buchsbaum–Eisenbud structure theorem** (graded form) [2], as a statement: for every
`0 ≠ L ∈ S_{2d}^*`, the codimension-three Gorenstein ideal `J = I(L)` with socle degree `2d` admits
the data `BEData L`. RESULT FROM THE LITERATURE, NOT FORMALIZED: only stated, used as a hypothesis. -/
def BuchsbaumEisenbudStatement : Prop :=
  ∀ (d : ℕ) (L : Functional d), L ≠ 0 → Nonempty (BEData L)

end PNTF
