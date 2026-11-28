import PNTF.TernaryBoundarySelection
import PNTF.TernaryGoodSetDim
import PNTF.RealAlgebraic.Choice
import PNTF.RealAlgebraic.SmoothChart

/-!
# Selection of a smooth good boundary family: the dimension-count route

The good-set theorem (`PNTF/TernaryGoodSetDim.lean`) supplies geometry in ordinary real
coordinates; semialgebraic choice and the classical smooth-chart theorem supply a smooth
representation on one nonempty chart; coordinate transport then feeds the proved boundary-family
and lifting construction.

This is a second route to boundary data, through the eight classical semialgebraic theorems of
`PNTF/RealAlgebraic/`. The main theorem does not use it: `PNTF.exists_boundaryData` is proved in
`PNTF/TernaryGoodChart.lean` from the projection theorem alone.
-/

/-! Semialgebraic choice and a smooth top-dimensional chart feed the proved lift. -/

noncomputable section
open Set Topology
open scoped ContDiff

namespace PNTF.BoundarySelectionDraft

open Semialgebraic TernarySumSqDraft BoundaryNearestPointDraft BoundaryNormalDraft BoundaryIndexDraft

/-- FORMALIZATION NOTE: all geometric existence is isolated in the good-set
inputs. Only semialgebraic choice and the classical smooth-chart theorem are
used to pass from that set to the already proved boundary-family construction. -/
lemma exists_boundaryData_of_semialgebraic_goodSet
    {d m n q t : ℕ} (b : Module.Basis (Fin m) ℝ (Sk d))
    (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ))
    (a : (Fin t → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → Fin m → ℝ))
    (O : Set (Fin n → ℝ)) (hO : IsOpen O)
    (hcone : O ⊆ interior (sosConeCoordinates e))
    (havoid : Disjoint O (closure (thinPart (squareImage e))))
    (hG : IsSemialgebraic (frontier (interior (squareImage e)) ∩ O))
    (hne : (frontier (interior (squareImage e)) ∩ O).Nonempty)
    (hdim : dim (frontier (interior (squareImage e)) ∩ O) = (q : WithBot ℕ))
    (hcodim : q + 1 = n)
    (hR : IsSemialgebraicRel {z : (Fin n → ℝ) × (Fin t → ℝ) |
      coordinateTupleProduct b e (d + 1) (a z.2) (a z.2) = z.1})
    (hrank : ∀ p ∈ frontier (interior (squareImage e)) ∩ O,
      ∀ h : Fin (d + 1) → Sk d, e (tupleProduct d (d + 1) h h) = p →
        Module.finrank ℝ (LinearMap.range (fderiv ℝ
          (fun u => coordinateTupleProduct b e (d + 1) u u)
          (fun i => b.equivFun (h i))).toLinearMap) + 1 = n) :
    Nonempty (BoundaryData d) := by
  let G := frontier (interior (squareImage e)) ∩ O
  let R : Set ((Fin n → ℝ) × (Fin t → ℝ)) :=
    {z | coordinateTupleProduct b e (d + 1) (a z.2) (a z.2) = z.1}
  have hfib : ∀ p ∈ G, ∃ w, (p, w) ∈ R := by
    intro p hp
    have hpSq : p ∈ squareImage e :=
      closure_minimal interior_subset (isClosed_squareImage e) hp.1.1
    obtain ⟨h, hh⟩ := hpSq
    refine ⟨a.symm (fun i => b.equivFun (h i)), ?_⟩
    change coordinateTupleProduct b e (d + 1)
      (a (a.symm (fun i => b.equivFun (h i))))
      (a (a.symm (fun i => b.equivFun (h i)))) = p
    simpa only [LinearEquiv.apply_symm_apply, coordinateTupleProduct_apply,
      LinearEquiv.symm_apply_apply] using hh
  obtain ⟨s, hs, hsection⟩ := exists_isSemialgebraicOn_section hG hR hfib
  obtain ⟨U, W, x₀, φ, ψ, hU, _, hx₀, hW, _, himage, _, hleft, _, hφ, hψ, _, _, hv⟩ :=
    exists_smooth_chart_with_section hG hne hdim hs
  have hpoint (x : Fin q → ℝ) (hx : x ∈ U) : φ x ∈ G :=
    (himage ▸ mem_image_of_mem φ hx).1
  have himage' : φ '' U = frontier (interior (squareImage e)) ∩ (W ∩ O) := by
    rw [himage]
    ext p
    simp only [mem_inter_iff]
    tauto
  let h : (Fin q → ℝ) → Fin (d + 1) → Sk d :=
    fun x i => b.equivFun.symm (a (s (φ x)) i)
  have hrep (x : Fin q → ℝ) (hx : x ∈ U) :
      φ x = e (tupleProduct d (d + 1) (h x) (h x)) := by
    have hr := hsection (φ x) (hpoint x hx)
    change coordinateTupleProduct b e (d + 1) (a (s (φ x))) (a (s (φ x))) = φ x at hr
    simpa only [coordinateTupleProduct_apply] using hr.symm
  obtain ⟨x, hx, D, _⟩ := exists_boundaryData_of_coordinate_good_chart b e φ ψ U (W ∩ O)
    hU ⟨x₀, hx₀⟩ (hW.inter hO) himage' hleft
    (hφ.of_le (by norm_num)) ((hψ.of_le (by norm_num)).mono inter_subset_left)
    hcodim h
    (fun i ν => contDiffOn_decode_scalar b a (s ∘ φ) U (hv.of_le (by norm_num)) i ν)
    (fun x hx hbad => Set.disjoint_left.mp havoid (hpoint x hx).2 hbad)
    hrep (fun x hx => hcone (hpoint x hx).2)
    (fun x hx => hrank (φ x) (hpoint x hx) (h x) (hrep x hx).symm)
  exact ⟨D⟩

end PNTF.BoundarySelectionDraft

/-! Boundary data from a counterexample, through the good-set theorem. -/

noncomputable section

namespace PNTF.BoundarySelectionDraft

/-- FORMALIZATION NOTE: choose ordinary coordinates once, invoke the good-set
existence theorem, then select and smooth representations before applying the lift.
The only semialgebraic results used are the classical theorems of `PNTF/RealAlgebraic/`. -/
lemma boundaryData_from_counterexample (d : ℕ) (hd : 2 ≤ d)
    (hbad : ∃ f ∈ sosCone d, ¬ IsSumSqLen d (d + 1) f) :
    Nonempty (BoundaryData d) := by
  let b := Module.finBasis ℝ (Sk d)
  let n := Module.finrank ℝ (Sk (2 * d))
  let e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ (Sk (2 * d))).equivFun
  have hn : 0 < n := by
    dsimp [n]
    rw [finrank_Sk]
    apply Nat.div_pos <;> nlinarith
  obtain ⟨O, hO, _, hcone, havoid, hG, hne, hdim, hrank⟩ :=
    Ternary.exists_goodSet hd b e hbad
  exact exists_boundaryData_of_semialgebraic_goodSet b e
    (Ternary.flatTuple (d + 1) (Module.finrank ℝ (Sk d))).symm
    O hO hcone havoid hG hne hdim (by omega)
    (Ternary.isSemialgebraicRel_repr b e) hrank

end PNTF.BoundarySelectionDraft

namespace PNTF

/-- Boundary data from a counterexample: the good boundary point, Proposition 2.6,
and the lifting step are proved by the boundary-family and selection construction.
The classical semialgebraic results it uses are all proved in
`PNTF/RealAlgebraic/`. -/
theorem exists_boundaryData_of_dimension_count (d : ℕ) (hd : 2 ≤ d)
    (hbad : ∃ f ∈ sosCone d, ¬ IsSumSqLen d (d + 1) f) : Nonempty (BoundaryData d) := by
  exact BoundarySelectionDraft.boundaryData_from_counterexample d hd hbad

end PNTF
