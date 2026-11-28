import PNTF.RealAlgebraic.DimUnionClosure
import PNTF.RealAlgebraic.DimImage
import PNTF.RealAlgebraic.FrontierDim

/-!
# Dimension of semialgebraic sets: unions, images, closures

Four textbook theorems on the dimension `PNTF.Semialgebraic.dim` of semialgebraic sets
([BCR, §2.8]). They are used by the dimension count of Theorem 1.2; the proof of Theorem 1.1 does
not depend on them.

* `dim_union` and `dim_closure` are proved from the projection theorem
  (`PNTF/RealAlgebraic/DimUnionClosure.lean`);
* `dim_image_le` is proved with smooth local sections and the inverse function theorem
  (`PNTF/RealAlgebraic/DimImage.lean`);
* `dim_closure_diff_lt` is proved by straightening a smooth section and a Baire argument
  (`PNTF/RealAlgebraic/FrontierDim.lean`).

References: [BCR] J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer 1998.
-/

noncomputable section

namespace PNTF.Semialgebraic

open scoped ContDiff

variable {n m : ℕ}

/-- Dimension of a finite union. [BCR, §2.8]. -/
theorem dim_union {S T : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) (hT : IsSemialgebraic T) :
    dim (S ∪ T) = max (dim S) (dim T) :=
  dim_union_of_isSemialgebraic hS hT

/-- Semialgebraic maps do not increase dimension. [BCR, Thm. 2.8.8]. -/
theorem dim_image_le {X : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    (hX : IsSemialgebraic X) (hf : IsSemialgebraicOn f X) : dim (f '' X) ≤ dim X :=
  dim_image_le_of_isSemialgebraic hX hf

/-- The closure of a semialgebraic set has the same dimension. [BCR, §2.8]. -/
theorem dim_closure {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) : dim (closure S) = dim S :=
  dim_closure_of_isSemialgebraic hS

/-- The points added by the closure form a set of strictly smaller dimension.
[BCR, §2.8]. Not to be confused with the topological boundary,
which need not drop dimension. -/
theorem dim_closure_diff_lt {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) (hne : S.Nonempty) :
    dim (closure S \ S) < dim S :=
  dim_closure_diff_lt_of_isSemialgebraic hS hne

end PNTF.Semialgebraic
