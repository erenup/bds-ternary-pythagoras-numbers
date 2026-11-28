import PNTF.TernaryBoundaryFamily

/-!
# From a smooth good boundary chart in real coordinates to boundary data

Coordinate transport: a smooth chart of the main boundary in ordinary real coordinates
`Fin n → ℝ`, with a smooth family of representations of expected rank, feeds the proved
boundary-family and lifting construction (`exists_boundaryData_of_coordinate_good_chart`).

Such a chart is produced in `PNTF/TernaryGoodChart.lean` (the route of the main theorem, which
proves `PNTF.exists_boundaryData`) and, alternatively, from semialgebraic choice and the classical
smooth-chart theorem in `PNTF/TernaryBoundarySelectionDim.lean`.
-/


/-!
# Transport along continuous linear equivalences

Generic lemmas transporting frontier/interior structure, thin parts, derivative-range
dimension, and `ContDiffOn` regularity along a continuous linear equivalence
`c : Y ≃L[ℝ] Z`. These are used later to convert `Fin n → ℝ` coordinates to
`EuclideanSpace ℝ (Fin n)`.

All results depend only on Mathlib.
-/

noncomputable section

open Set

namespace PNTF.BoundarySelectionDraft

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- FORMALIZATION NOTE: a continuous linear equivalence transports the frontier of the
interior of a set. -/
theorem image_frontier_interior (c : Y ≃L[ℝ] Z) (S : Set Y) :
    c '' frontier (interior S) = frontier (interior (c '' S)) := by
  have hf : c '' frontier (interior S) = frontier (c '' interior S) :=
    c.toHomeomorph.image_frontier (interior S)
  have hi : c '' interior S = interior (c '' S) := c.toHomeomorph.image_interior S
  rw [hf, hi]

/-- FORMALIZATION NOTE: a continuous linear equivalence transports the thin part
`S \ closure (interior S)`. -/
theorem image_thin_part (c : Y ≃L[ℝ] Z) (S : Set Y) :
    c '' (S \ closure (interior S)) = (c '' S) \ closure (interior (c '' S)) := by
  have hc : c '' closure (interior S) = closure (c '' interior S) :=
    c.toHomeomorph.image_closure (interior S)
  have hi : c '' interior S = interior (c '' S) := c.toHomeomorph.image_interior S
  rw [Set.image_sdiff c.injective, hc, hi]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- FORMALIZATION NOTE: postcomposition with a continuous linear equivalence preserves
the finrank of the range of the derivative. -/
theorem finrank_range_fderiv_comp_equiv (c : Y ≃L[ℝ] Z) (f : V → Y) (x : V)
    (hf : DifferentiableAt ℝ f x) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (fun v => c (f v)) x).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) := by
  have hcomp : fderiv ℝ (c ∘ f) x = c.toContinuousLinearMap ∘L fderiv ℝ f x :=
    c.toContinuousLinearMap.fderiv_comp_left hf
  have hlin : (fderiv ℝ (fun v => c (f v)) x).toLinearMap =
      c.toLinearMap.comp (fderiv ℝ f x).toLinearMap := by
    change (fderiv ℝ (c ∘ f) x).toLinearMap = _
    rw [hcomp]
    rfl
  rw [hlin, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective c.toLinearMap c.injective _).finrank_eq.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped ContDiff

/-- FORMALIZATION NOTE: precomposition with the inverse of a continuous linear
equivalence preserves `ContDiffOn` regularity, transporting the domain to the image. -/
theorem contDiffOn_equiv_comp_inverse (c : Y ≃L[ℝ] Z) (ψ : Y → E) (W : Set Y) {k : ℕ∞ω}
    (hψ : ContDiffOn ℝ k ψ W) :
    ContDiffOn ℝ k (fun z => ψ (c.symm z)) (c '' W) :=
  hψ.comp (c.symm.contDiff.contDiffOn) (by
    rintro z ⟨y, hy, rfl⟩
    simpa using hy)

end PNTF.BoundarySelectionDraft

/-!
# Scalarwise smooth decoding in arbitrary flattened coordinates

This part decouples the boundary
representation from any particular flattening implementation: the flattening
is an arbitrary linear equivalence

  `a : (Fin t → ℝ) ≃ₗ[ℝ] (Fin r → Fin m → ℝ)`,

and only the decoding direction `a` (from flat coordinates to tuples) is used.
A user may instantiate `a := (Ternary.flatTuple (d + 1) m).symm` (`PNTF/TernaryGoodSet.lean`)
without this part depending on that definition.

The spaces of forms `Sk d` stay purely algebraic: no topology is imposed on
them. Smoothness of scalar decoding is obtained by composing the algebraic
decoder with a dual functional `ν : Module.Dual ℝ (Sk d)` into a single
continuous linear map on finite-dimensional real coordinate spaces.

The definitions used are from `PNTF/TernaryCoordinates.lean`
(`PNTF.TernarySumSqDraft.tupleProduct`, `decodeTuple`, and
`PNTF.BoundaryNormalDraft.coordinateTupleProduct`, `coordinateTupleProduct_apply`).
-/

noncomputable section

open scoped ContDiff

namespace PNTF.BoundarySelectionDraft

open PNTF.TernarySumSqDraft PNTF.BoundaryNormalDraft

/-- FORMALIZATION NOTE: scalarwise decoding of a smooth coordinate map is smooth
on the same set, for any flattening equivalence `a`. The functional `ν`, the
basis decoding `b.equivFun.symm`, the component projection, and `a` are combined
into one continuous linear map on coordinates, so no topology on `Sk d` is
needed. -/
lemma contDiffOn_decode_scalar {d m r t : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin m) ℝ (Sk d))
    (a : (Fin t → ℝ) ≃ₗ[ℝ] (Fin r → Fin m → ℝ))
    (v : E → Fin t → ℝ) (U : Set E) {k : ℕ∞ω}
    (hv : ContDiffOn ℝ k v U) (i : Fin r) (ν : Module.Dual ℝ (Sk d)) :
    ContDiffOn ℝ k (fun x => ν (b.equivFun.symm (a (v x) i))) U := by
  let L : (Fin t → ℝ) →L[ℝ] ℝ :=
    (ν.comp b.equivFun.symm.toLinearMap).toContinuousLinearMap.comp
      ((LinearMap.proj i : (Fin r → Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).toContinuousLinearMap.comp
        a.toLinearMap.toContinuousLinearMap)
  change ContDiffOn ℝ k (fun x => L (v x)) U
  exact L.contDiff.fun_comp_contDiffOn hv

/-- FORMALIZATION NOTE: whole-space smoothness variant of scalarwise decoding. -/
lemma contDiff_decode_scalar {d m r t : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin m) ℝ (Sk d))
    (a : (Fin t → ℝ) ≃ₗ[ℝ] (Fin r → Fin m → ℝ))
    (v : E → Fin t → ℝ) {k : ℕ∞ω}
    (hv : ContDiff ℝ k v) (i : Fin r) (ν : Module.Dual ℝ (Sk d)) :
    ContDiff ℝ k (fun x => ν (b.equivFun.symm (a (v x) i))) :=
  contDiffOn_univ.1 (contDiffOn_decode_scalar b a v Set.univ hv.contDiffOn i ν)

/-- FORMALIZATION NOTE: encoding the decoded components recovers the original
coordinate tuple; decoding followed by encoding is the identity, independently
of the flattening. -/
lemma decode_encode {d m r t : ℕ} (b : Module.Basis (Fin m) ℝ (Sk d))
    (a : (Fin t → ℝ) ≃ₗ[ℝ] (Fin r → Fin m → ℝ)) (w : Fin t → ℝ) :
    (fun i => b.equivFun (b.equivFun.symm (a w i))) = a w := by
  funext i
  exact b.equivFun.apply_symm_apply (a w i)

/-- FORMALIZATION NOTE: pointwise form of `decode_encode`, convenient for
rewriting single components. -/
lemma decode_encode_apply {d m r t : ℕ} (b : Module.Basis (Fin m) ℝ (Sk d))
    (a : (Fin t → ℝ) ≃ₗ[ℝ] (Fin r → Fin m → ℝ)) (w : Fin t → ℝ) (i : Fin r) :
    b.equivFun (b.equivFun.symm (a w i)) = a w i :=
  b.equivFun.apply_symm_apply (a w i)

/-- FORMALIZATION NOTE: the canonical tuple decoder applied to unflattened
coordinates is componentwise basis decoding; the flattening itself is
irrelevant. -/
lemma decodeTuple_flattened {d m r t : ℕ} (b : Module.Basis (Fin m) ℝ (Sk d))
    (a : (Fin t → ℝ) ≃ₗ[ℝ] (Fin r → Fin m → ℝ)) (w : Fin t → ℝ) :
    decodeTuple b r (a w) = fun i => b.equivFun.symm (a w i) := by
  funext i
  rfl

/-- FORMALIZATION NOTE: the coordinate square map evaluated on flattened
coordinates equals the transported algebraic tuple product of the decoded
components. This is `coordinateTupleProduct_apply` (`PNTF/TernaryCoordinates.lean`) specialized
to the diagonal, and it removes any dependence on the flattening from the
representation relation. -/
lemma representation_eq {d m t : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : Module.Basis (Fin m) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] Y)
    (a : (Fin t → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → Fin m → ℝ)) (w : Fin t → ℝ) :
    coordinateTupleProduct b e (d + 1) (a w) (a w) =
      e (tupleProduct d (d + 1) (fun i => b.equivFun.symm (a w i))
        (fun i => b.equivFun.symm (a w i))) :=
  coordinateTupleProduct_apply b e (a w) (a w)

/-- FORMALIZATION NOTE: function-level representation equality, for rewriting
the whole flattened square map at once. -/
lemma representation_eq_fun {d m t : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : Module.Basis (Fin m) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] Y)
    (a : (Fin t → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → Fin m → ℝ)) :
    (fun w => coordinateTupleProduct b e (d + 1) (a w) (a w)) =
      fun w => e (tupleProduct d (d + 1) (fun i => b.equivFun.symm (a w i))
        (fun i => b.equivFun.symm (a w i))) := by
  funext w
  exact representation_eq b e a w

end PNTF.BoundarySelectionDraft

end

/-! Transport the common geometric sets through a change of ambient coordinates. -/

noncomputable section
open Set Topology

namespace PNTF.BoundarySelectionDraft

open TernarySumSqDraft BoundaryNearestPointDraft BoundaryNormalDraft BoundaryIndexDraft

/-- FORMALIZATION NOTE: fixed-length square images commute with target coordinates. -/
lemma squareImage_trans {d : ℕ} {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Sk (2 * d) ≃ₗ[ℝ] Y) (c : Y ≃L[ℝ] Z) :
    squareImage (e.trans c.toLinearEquiv) = c '' squareImage e := by
  ext z
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨_, ⟨h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, rfl⟩

/-- FORMALIZATION NOTE: the full cone commutes with the same coordinates. -/
lemma sosConeCoordinates_trans {d : ℕ} {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Sk (2 * d) ≃ₗ[ℝ] Y) (c : Y ≃L[ℝ] Z) :
    sosConeCoordinates (e.trans c.toLinearEquiv) = c '' sosConeCoordinates e := by
  rw [sosConeCoordinates, sosConeCoordinates, image_image]
  rfl

/-- FORMALIZATION NOTE: the excluded closure of the thin part commutes as well. -/
lemma closure_thinPart_squareImage_trans {d : ℕ} {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Sk (2 * d) ≃ₗ[ℝ] Y) (c : Y ≃L[ℝ] Z) :
    closure (thinPart (squareImage (e.trans c.toLinearEquiv))) =
      c '' closure (thinPart (squareImage e)) := by
  have hc : c '' closure (thinPart (squareImage e)) =
      closure (c '' thinPart (squareImage e)) := c.toHomeomorph.image_closure _
  rw [hc, thinPart, thinPart, image_thin_part,
    squareImage_trans]

/-- FORMALIZATION NOTE: the concrete quadratic map respects target coordinates. -/
lemma coordinateTupleProduct_trans {d m r : ℕ} {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (b : Module.Basis (Fin m) ℝ (Sk d))
    (e : Sk (2 * d) ≃ₗ[ℝ] Y) (c : Y ≃L[ℝ] Z)
    (u v : Fin r → Fin m → ℝ) :
    coordinateTupleProduct b (e.trans c.toLinearEquiv) r u v =
      c (coordinateTupleProduct b e r u v) := rfl

end PNTF.BoundarySelectionDraft

/-! Ordinary real-coordinate charts feed the inner-product boundary-family construction. -/

noncomputable section
open Set Topology

namespace PNTF.BoundarySelectionDraft

open TernarySumSqDraft BoundaryNearestPointDraft BoundaryNormalDraft BoundaryIndexDraft

/-- FORMALIZATION NOTE: transport only the ambient target to Euclidean space.
The domain and the algebraic representation family keep their original coordinates. -/
lemma exists_boundaryData_of_coordinate_good_chart
    {d m n q : ℕ} (b : Module.Basis (Fin m) ℝ (Sk d))
    (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ))
    (φ : (Fin q → ℝ) → (Fin n → ℝ)) (ψ : (Fin n → ℝ) → (Fin q → ℝ))
    (U : Set (Fin q → ℝ)) (W : Set (Fin n → ℝ))
    (hU : IsOpen U) (hne : U.Nonempty) (hW : IsOpen W)
    (himage : φ '' U = frontier (interior (squareImage e)) ∩ W)
    (hleft : ∀ x ∈ U, ψ (φ x) = x)
    (hφ : ContDiffOn ℝ 2 φ U) (hψ : ContDiffOn ℝ 2 ψ W)
    (hdim : q + 1 = n)
    (h : (Fin q → ℝ) → Fin (d + 1) → Sk d)
    (hh : ∀ k (ν : Module.Dual ℝ (Sk d)), ContDiffOn ℝ 1 (fun x => ν (h x k)) U)
    (hthin : ∀ x ∈ U, φ x ∉ closure (thinPart (squareImage e)))
    (hrep : ∀ x ∈ U, φ x = e (tupleProduct d (d + 1) (h x) (h x)))
    (hp : ∀ x ∈ U, φ x ∈ interior (sosConeCoordinates e))
    (hrank : ∀ x ∈ U, Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun u => coordinateTupleProduct b e (d + 1) u u)
        (fun i => b.equivFun (h x i))).toLinearMap) + 1 = n) :
    ∃ x ∈ U, ∃ D : BoundaryData d, D.h = h x := by
  let c : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let e' := e.trans c.toLinearEquiv
  have hY : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp
  have himage' : (fun x => c (φ x)) '' U =
      frontier (interior (squareImage e')) ∩ (c '' W) := by
    calc
      (fun x => c (φ x)) '' U = c '' (φ '' U) := (image_image c φ U).symm
      _ = c '' (frontier (interior (squareImage e)) ∩ W) := by rw [himage]
      _ = (c '' frontier (interior (squareImage e))) ∩ (c '' W) := image_inter c.injective
      _ = frontier (interior (squareImage e')) ∩ (c '' W) := by
        rw [image_frontier_interior, ← squareImage_trans]
  apply BoundaryFamilyDraft.exists_boundaryData_of_smooth_good_chart b e'
    (fun x => c (φ x)) (fun y => ψ (c.symm y)) U (c '' W) hU hne
    (c.toHomeomorph.isOpenMap W hW) himage'
    (fun x hx => by simpa using hleft x hx)
    (c.contDiff.comp_contDiffOn hφ) (contDiffOn_equiv_comp_inverse c ψ W hψ)
    (by simpa [hY] using hdim) h hh
  · intro x hx hbad
    rw [closure_thinPart_squareImage_trans] at hbad
    rcases hbad with ⟨y, hy, heq⟩
    exact hthin x hx (c.injective heq ▸ hy)
  · intro x hx
    exact congrArg c (hrep x hx)
  · intro x hx
    have hi : c '' interior (sosConeCoordinates e) =
        interior (c '' sosConeCoordinates e) := c.toHomeomorph.image_interior _
    rw [sosConeCoordinates_trans, ← hi]
    exact mem_image_of_mem c (hp x hx)
  · intro x hx
    have hf : DifferentiableAt ℝ
        (fun u => coordinateTupleProduct b e (d + 1) u u)
        (fun i => b.equivFun (h x i)) :=
      ((coordinateTupleProduct b e (d + 1)).differentiable.clm_apply
        differentiable_id).differentiableAt
    have hfr := finrank_range_fderiv_comp_equiv c
      (fun u => coordinateTupleProduct b e (d + 1) u u)
      (fun i => b.equivFun (h x i)) hf
    change Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun u => c (coordinateTupleProduct b e (d + 1) u u))
        (fun i => b.equivFun (h x i))).toLinearMap) + 1 = _
    rw [hfr, hY]
    exact hrank x hx

end PNTF.BoundarySelectionDraft
