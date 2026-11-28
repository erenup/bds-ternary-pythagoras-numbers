import PNTF.Apolar
import PNTF.HomogeneousProper

/-!
# Shared ternary square-map coordinates and topology

The spaces of forms remain algebraic; topology is supplied by finite-dimensional
real coordinates. This module provides the common definitions used by the
good-set existence proof and the local boundary-family construction.
-/

noncomputable section
open Filter Topology Set

namespace PNTF.TernarySumSqDraft

open MvPolynomial

/-- FORMALIZATION NOTE: evaluation on all real points and positivity show that
a zero sum of polynomial squares has every summand zero. -/
lemma eq_zero_of_sum_sq_eq_zero {ι : Type*} [Fintype ι]
    (h : ι → S) (hsum : ∑ i, h i ^ 2 = 0) : ∀ i, h i = 0 := by
  have hpoint (x : Fin 3 → ℝ) (i : ι) : aeval x (h i) = 0 := by
    have hx : ∑ i : ι, aeval x (h i) ^ 2 = 0 := by
      have := congr_arg (aeval x) hsum
      simpa using this
    have hsq : aeval x (h i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (aeval x (h j)))).mp hx
        i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq
  intro i
  apply MvPolynomial.funext
  intro x
  simpa using hpoint x i

/-- FORMALIZATION NOTE: the zero-fibre conclusion in the tuple space of forms. -/
lemma tuple_eq_zero_of_sum_sq_eq_zero {d r : ℕ}
    (h : Fin r → Sk d) (hsum : ∑ i, (h i : S) ^ 2 = 0) : h = 0 := by
  funext i
  exact Subtype.ext (eq_zero_of_sum_sq_eq_zero (fun j => (h j : S)) hsum i)

/-- FORMALIZATION NOTE: the sum-of-squares map lands in the expected homogeneous
degree, for its subsequent finite-dimensional coordinate realization. -/
lemma sum_sq_mem {d r : ℕ} (h : Fin r → Sk d) :
    (∑ i, (h i : S) ^ 2) ∈ Sk (2 * d) := by
  apply Submodule.sum_mem
  intro i _
  have hi : (h i : S) ∈ Sk d := (h i).2
  have hsq : (h i : S) ^ 2 ∈ Sk (d + d) := by
    simpa [pow_two] using mul_mem_Sk hi hi
  simpa [two_mul] using hsq

/-- FORMALIZATION NOTE: multiplication in degree d, projected to degree 2d,
as an algebraic bilinear map before coordinates are chosen. -/
def formProduct (d : ℕ) : Sk d →ₗ[ℝ] Sk d →ₗ[ℝ] Sk (2 * d) :=
  ((LinearMap.mul ℝ S).compl₁₂ (Sk d).subtype (Sk d).subtype).compr₂ (proj (2 * d))

/-- FORMALIZATION NOTE: the projection in `formProduct` does not change a
product of homogeneous forms of degree d. -/
lemma formProduct_coe {d : ℕ} (u v : Sk d) :
    (formProduct d u v : S) = (u : S) * (v : S) := by
  change MvPolynomial.homogeneousComponent (2 * d) ((u : S) * (v : S)) = _
  have hm : (u : S) * (v : S) ∈ Sk (2 * d) := by
    simpa only [two_mul] using mul_mem_Sk u.property v.property
  simp [MvPolynomial.homogeneousComponent_of_mem hm]

/-- FORMALIZATION NOTE: the sum of componentwise products of tuples of forms. -/
def tupleProduct (d r : ℕ) :
    (Fin r → Sk d) →ₗ[ℝ] (Fin r → Sk d) →ₗ[ℝ] Sk (2 * d) :=
  ∑ i, (formProduct d).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

/-- FORMALIZATION NOTE: identify the tuple bilinear map with polynomial multiplication. -/
lemma tupleProduct_coe {d r : ℕ} (u v : Fin r → Sk d) :
    (tupleProduct d r u v : S) = ∑ i, (u i : S) * (v i : S) := by
  simp [tupleProduct, formProduct_coe]

/-- FORMALIZATION NOTE: coordinate tuples decoded componentwise into forms. -/
def decodeTuple {d n : ℕ} (b : Module.Basis (Fin n) ℝ (Sk d)) (r : ℕ) :
    (Fin r → Fin n → ℝ) →ₗ[ℝ] (Fin r → Sk d) :=
  LinearMap.pi (fun i => b.equivFun.symm.toLinearMap.comp (LinearMap.proj i))

/-- FORMALIZATION NOTE: finite-dimensional coordinates turn the algebraic
tuple product into a continuous bilinear map. -/
def coordinateBilinear {d n m : ℕ}
    (bE : Module.Basis (Fin n) ℝ (Sk d))
    (bY : Module.Basis (Fin m) ℝ (Sk (2 * d))) (r : ℕ) :
    (Fin r → Fin n → ℝ) →L[ℝ] (Fin r → Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (((tupleProduct d r).compl₁₂ (decodeTuple bE r) (decodeTuple bE r)).compr₂
        bY.equivFun.toLinearMap))

/-- FORMALIZATION NOTE: the concrete value of the coordinate bilinear map. -/
lemma coordinateBilinear_apply {d n m r : ℕ}
    (bE : Module.Basis (Fin n) ℝ (Sk d))
    (bY : Module.Basis (Fin m) ℝ (Sk (2 * d)))
    (u v : Fin r → Fin n → ℝ) :
    coordinateBilinear bE bY r u v =
      bY.equivFun (tupleProduct d r
        (fun i => bE.equivFun.symm (u i)) (fun i => bE.equivFun.symm (v i))) := rfl

/-- FORMALIZATION NOTE: the sum-of-squares map on finite-dimensional real coordinates. -/
def sumSqCoordinates {d n m : ℕ}
    (bE : Module.Basis (Fin n) ℝ (Sk d))
    (bY : Module.Basis (Fin m) ℝ (Sk (2 * d))) (r : ℕ)
    (u : Fin r → Fin n → ℝ) : Fin m → ℝ := coordinateBilinear bE bY r u u

/-- FORMALIZATION NOTE: decoding the coordinate map gives the original polynomial squares. -/
lemma sumSqCoordinates_coe {d n m r : ℕ}
    (bE : Module.Basis (Fin n) ℝ (Sk d))
    (bY : Module.Basis (Fin m) ℝ (Sk (2 * d))) (u : Fin r → Fin n → ℝ) :
    (bY.equivFun.symm (sumSqCoordinates bE bY r u) : S) =
      ∑ i, (bE.equivFun.symm (u i) : S) ^ 2 := by
  rw [sumSqCoordinates, coordinateBilinear_apply, LinearEquiv.symm_apply_apply,
    tupleProduct_coe]
  simp only [pow_two]

/-- FORMALIZATION NOTE: continuity follows from the continuous bilinear realization. -/
lemma continuous_sumSqCoordinates {d n m r : ℕ}
    (bE : Module.Basis (Fin n) ℝ (Sk d))
    (bY : Module.Basis (Fin m) ℝ (Sk (2 * d))) :
    Continuous (sumSqCoordinates bE bY r) :=
  (coordinateBilinear bE bY r).continuous.clm_apply continuous_id

/-- FORMALIZATION NOTE: the coordinate square map is homogeneous of degree two. -/
lemma sumSqCoordinates_smul {d n m r : ℕ}
    (bE : Module.Basis (Fin n) ℝ (Sk d))
    (bY : Module.Basis (Fin m) ℝ (Sk (2 * d)))
    (t : ℝ) (u : Fin r → Fin n → ℝ) :
    sumSqCoordinates bE bY r (t • u) = t ^ 2 • sumSqCoordinates bE bY r u := by
  simp [sumSqCoordinates, smul_smul, pow_two]

/-- FORMALIZATION NOTE: the polynomial zero-fibre theorem transports through
the chosen coordinate isomorphisms without adding norms to spaces of forms. -/
lemma eq_zero_of_sumSqCoordinates_eq_zero {d n m r : ℕ}
    (bE : Module.Basis (Fin n) ℝ (Sk d))
    (bY : Module.Basis (Fin m) ℝ (Sk (2 * d)))
    (u : Fin r → Fin n → ℝ) (hu : sumSqCoordinates bE bY r u = 0) : u = 0 := by
  have hsum := sumSqCoordinates_coe bE bY u
  rw [hu, map_zero, Submodule.coe_zero] at hsum
  have hz := tuple_eq_zero_of_sum_sq_eq_zero
    (fun i => bE.equivFun.symm (u i)) hsum.symm
  funext i
  apply bE.equivFun.symm.injective
  simpa only [Pi.zero_apply, map_zero] using congrFun hz i

/-- FORMALIZATION NOTE: a uniform quadratic lower bound for the ternary
sum-of-squares map in any fixed finite-dimensional real coordinates. -/
lemma exists_pos_mul_norm_sq_le_sumSqCoordinates {d n m r : ℕ}
    (bE : Module.Basis (Fin n) ℝ (Sk d))
    (bY : Module.Basis (Fin m) ℝ (Sk (2 * d))) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Fin r → Fin n → ℝ,
      c * ‖u‖ ^ 2 ≤ ‖sumSqCoordinates bE bY r u‖ := by
  exact HomogeneousProper.exists_pos_mul_norm_sq_le _
    (continuous_sumSqCoordinates bE bY) (sumSqCoordinates_smul bE bY)
    (eq_zero_of_sumSqCoordinates_eq_zero bE bY)

/-- The fixed-length ternary sum-of-squares map is proper in real coordinates. -/
lemma isProperMap_sumSqCoordinates {d n m r : ℕ}
    (bE : Module.Basis (Fin n) ℝ (Sk d))
    (bY : Module.Basis (Fin m) ℝ (Sk (2 * d))) :
    IsProperMap (sumSqCoordinates bE bY r) := by
  exact HomogeneousProper.isProperMap _
    (continuous_sumSqCoordinates bE bY) (sumSqCoordinates_smul bE bY)
    (eq_zero_of_sumSqCoordinates_eq_zero bE bY)

/-- The fixed-length ternary sum-of-squares map is a closed map. -/
lemma isClosedMap_sumSqCoordinates {d n m r : ℕ}
    (bE : Module.Basis (Fin n) ℝ (Sk d))
    (bY : Module.Basis (Fin m) ℝ (Sk (2 * d))) :
    IsClosedMap (sumSqCoordinates bE bY r) :=
  (isProperMap_sumSqCoordinates bE bY).isClosedMap

/-- The set of fixed-length ternary sums of squares is closed in coordinates. -/
lemma isClosed_range_sumSqCoordinates {d n m r : ℕ}
    (bE : Module.Basis (Fin n) ℝ (Sk d))
    (bY : Module.Basis (Fin m) ℝ (Sk (2 * d))) :
    IsClosed (Set.range (sumSqCoordinates bE bY r)) :=
  (isClosedMap_sumSqCoordinates bE bY).isClosed_range

/-- FORMALIZATION NOTE: the coordinate range is exactly the existing
`IsSumSqLen` predicate, rather than a separate notion of representability. -/
lemma mem_range_sumSqCoordinates_iff {d n m r : ℕ}
    (bE : Module.Basis (Fin n) ℝ (Sk d))
    (bY : Module.Basis (Fin m) ℝ (Sk (2 * d))) (v : Fin m → ℝ) :
    v ∈ Set.range (sumSqCoordinates bE bY r) ↔
      IsSumSqLen d r (bY.equivFun.symm v : S) := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨fun i => (bE.equivFun.symm (u i) : S),
      fun i => (bE.equivFun.symm (u i)).property, sumSqCoordinates_coe bE bY u⟩
  · rintro ⟨h, hh, hv⟩
    let u : Fin r → Fin n → ℝ := fun i => bE.equivFun ⟨h i, hh i⟩
    refine ⟨u, ?_⟩
    apply bY.equivFun.symm.injective
    apply Subtype.ext
    rw [sumSqCoordinates_coe]
    simpa only [u, LinearEquiv.symm_apply_apply] using hv.symm

/-- Closedness stated directly using the project's fixed-length
sum-of-squares predicate in any coordinates on the target space of forms. -/
lemma isClosed_isSumSqLen_coordinates {d m r : ℕ}
    (bY : Module.Basis (Fin m) ℝ (Sk (2 * d))) :
    IsClosed {v : Fin m → ℝ | IsSumSqLen d r (bY.equivFun.symm v : S)} := by
  let bE := Module.finBasis ℝ (Sk d)
  have heq : {v : Fin m → ℝ | IsSumSqLen d r (bY.equivFun.symm v : S)} =
      Set.range (sumSqCoordinates bE bY r) := by
    ext v
    exact (mem_range_sumSqCoordinates_iff bE bY v).symm
  rw [heq]
  exact isClosed_range_sumSqCoordinates bE bY

end PNTF.TernarySumSqDraft

namespace PNTF.BoundarySecondOrderDraft

open TernarySumSqDraft

/-- FORMALIZATION NOTE: componentwise polynomial multiplication is symmetric. -/
lemma tupleProduct_symm {d r : ℕ} (a b : Fin r → Sk d) :
    tupleProduct d r a b = tupleProduct d r b a := by
  apply Subtype.ext
  simp only [tupleProduct_coe, mul_comm]

end PNTF.BoundarySecondOrderDraft

namespace PNTF.BoundaryNearestPointDraft

open TernarySumSqDraft

/-- FORMALIZATION NOTE: the part of S not approximated by its interior.
The closure is essential: S minus its interior also contains the main boundary. -/
def thinPart {E : Type*} [TopologicalSpace E] (S : Set E) : Set E :=
  S \ closure (interior S)

/-- FORMALIZATION NOTE: the thin part has empty interior. In finite-dimensional
semialgebraic coordinates this is the input for its ambient dimension bound. -/
lemma interior_thinPart_eq_empty {E : Type*} [TopologicalSpace E]
    (S : Set E) : interior (thinPart S) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hpB : p ∈ thinPart S := interior_subset hp
  have hpI : p ∈ interior S := interior_mono (show thinPart S ⊆ S from fun _ h => h.1) hp
  exact hpB.2 (subset_closure hpI)

/-- FORMALIZATION NOTE: for a closed set the boundary of its interior is
contained in S minus its interior, so that larger difference cannot be used
as a bad set disjoint from the main boundary. -/
lemma frontier_interior_subset_diff {E : Type*} [TopologicalSpace E]
    (S : Set E) (hS : IsClosed S) : frontier (interior S) ⊆ S \ interior S := by
  intro p hp
  change p ∈ closure (interior S) ∧ p ∉ interior (interior S) at hp
  exact ⟨closure_minimal interior_subset hS hp.1, by simpa using hp.2⟩

/-- FORMALIZATION NOTE: intersection of the closure of the thin part with
the main boundary lies in the closure defect. This is the precise set to which
the semialgebraic closure-defect dimension estimate applies. -/
lemma closure_thinPart_inter_frontier_subset {E : Type*} [TopologicalSpace E]
    (S : Set E) : closure (thinPart S) ∩ frontier (interior S) ⊆
      closure (thinPart S) \ thinPart S := by
  rintro p ⟨hp, hfront⟩
  refine ⟨hp, ?_⟩
  intro hthin
  exact hthin.2 hfront.1

/-- FORMALIZATION NOTE: away from the closure of the thin part, a closed set
locally agrees with the closure of its interior. -/
lemma eventually_mem_iff_closure_interior {E : Type*} [TopologicalSpace E]
    (S : Set E) (hS : IsClosed S) (p : E) (hp : p ∉ closure (thinPart S)) :
    ∀ᶠ y in 𝓝 p, y ∈ S ↔ y ∈ closure (interior S) := by
  have hU : (closure (thinPart S))ᶜ ∈ 𝓝 p := isClosed_closure.isOpen_compl.mem_nhds hp
  filter_upwards [hU] with y hy
  constructor
  · intro hyS
    by_contra hn
    exact hy (subset_closure (show y ∈ thinPart S from ⟨hyS, hn⟩))
  · intro hycl
    exact closure_minimal interior_subset hS hycl

/-- FORMALIZATION NOTE: a local linear coordinate equivalence defines the
fixed-length square image without norms on spaces of forms. -/
def squareImage {d : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (e : Sk (2 * d) ≃ₗ[ℝ] Y) : Set Y :=
  Set.range (fun h : Fin (d + 1) → Sk d => e (tupleProduct d (d + 1) h h))

/-- FORMALIZATION NOTE: the closed square image (proved above) remains
closed after any finite-dimensional linear change of target coordinates. -/
lemma isClosed_squareImage {d : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (e : Sk (2 * d) ≃ₗ[ℝ] Y) : IsClosed (squareImage e) := by
  let bE := Module.finBasis ℝ (Sk d)
  let bY := Module.finBasis ℝ (Sk (2 * d))
  let c : (Fin (Module.finrank ℝ (Sk (2 * d))) → ℝ) ≃L[ℝ] Y :=
    (bY.equivFun.symm.trans e).toContinuousLinearEquiv
  have hrange : squareImage e = c '' Set.range (sumSqCoordinates bE bY (d + 1)) := by
    ext y
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨bY.equivFun (tupleProduct d (d + 1) h h), ?_, ?_⟩
      · refine ⟨fun k => bE.equivFun (h k), ?_⟩
        simp only [sumSqCoordinates, coordinateBilinear_apply, LinearEquiv.symm_apply_apply]
      · change e (bY.equivFun.symm (bY.equivFun (tupleProduct d (d + 1) h h))) = _
        rw [LinearEquiv.symm_apply_apply]
    · rintro ⟨v, ⟨u, rfl⟩, rfl⟩
      refine ⟨fun k => bE.equivFun.symm (u k), ?_⟩
      change e (tupleProduct d (d + 1) _ _) =
        e (bY.equivFun.symm (sumSqCoordinates bE bY (d + 1) u))
      rw [sumSqCoordinates, coordinateBilinear_apply, LinearEquiv.symm_apply_apply]
  rw [hrange]
  exact c.toHomeomorph.isClosedMap _ (isClosed_range_sumSqCoordinates bE bY)

end PNTF.BoundaryNearestPointDraft

namespace PNTF.BoundaryNormalDraft

open TernarySumSqDraft BoundarySecondOrderDraft BoundaryNearestPointDraft

/-- FORMALIZATION NOTE: realize tuple multiplication in arbitrary finite-dimensional
ambient coordinates, keeping the spaces of homogeneous forms purely algebraic. -/
def coordinateTupleProduct {d n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : Module.Basis (Fin n) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] Y) (r : ℕ) :
    (Fin r → Fin n → ℝ) →L[ℝ] (Fin r → Fin n → ℝ) →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (((tupleProduct d r).compl₁₂ (decodeTuple b r) (decodeTuple b r)).compr₂ e.toLinearMap))

/-- FORMALIZATION NOTE: the concrete coordinate bilinear map is the transported
sum of componentwise products. -/
lemma coordinateTupleProduct_apply {d n r : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : Module.Basis (Fin n) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] Y)
    (u v : Fin r → Fin n → ℝ) :
    coordinateTupleProduct b e r u v =
      e (tupleProduct d r (fun i => b.equivFun.symm (u i))
        (fun i => b.equivFun.symm (v i))) := rfl

/-- FORMALIZATION NOTE: symmetry survives the change of coordinates. -/
lemma coordinateTupleProduct_symm {d n r : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : Module.Basis (Fin n) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] Y)
    (u v : Fin r → Fin n → ℝ) :
    coordinateTupleProduct b e r u v = coordinateTupleProduct b e r v u := by
  simp only [coordinateTupleProduct_apply]
  exact congrArg e (tupleProduct_symm _ _)

/-- FORMALIZATION NOTE: coordinate representations describe exactly the same
square image as algebraic tuples of forms. -/
lemma range_coordinate_square {d n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : Module.Basis (Fin n) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] Y) :
    range (fun u => coordinateTupleProduct b e (d + 1) u u) = squareImage e := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨fun i => b.equivFun.symm (u i), rfl⟩
  · rintro ⟨h, rfl⟩
    refine ⟨fun i => b.equivFun (h i), ?_⟩
    simp only [coordinateTupleProduct_apply, LinearEquiv.symm_apply_apply]

end PNTF.BoundaryNormalDraft

namespace PNTF.BoundaryIndexDraft

/-- FORMALIZATION NOTE: the full square cone in finite-dimensional ambient
coordinates, with no topology imposed on the algebraic spaces of forms. -/
def sosConeCoordinates {d : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (e : Sk (2 * d) ≃ₗ[ℝ] Y) : Set Y :=
  e '' {p : Sk (2 * d) | (p : S) ∈ sosCone d}

/-- FORMALIZATION NOTE: coordinate cone membership is exactly polynomial
sum-of-squares membership. -/
lemma mem_sosConeCoordinates {d : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (e : Sk (2 * d) ≃ₗ[ℝ] Y) (p : Sk (2 * d)) :
    e p ∈ sosConeCoordinates e ↔ (p : S) ∈ sosCone d := by
  simp only [sosConeCoordinates, Set.mem_image, Set.mem_ofPred_eq,
    e.injective.eq_iff, exists_eq_right]

end PNTF.BoundaryIndexDraft
