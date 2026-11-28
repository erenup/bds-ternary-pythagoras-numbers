import PNTF.TernaryGoodSet
import PNTF.TernaryBoundarySelection
import PNTF.RealAlgebraic.GoodChart

/-!
# A good boundary chart for the sums of `d + 1` squares, and boundary data

If some sum of squares of ternary forms of degree `d ≥ 2` is not a sum of `d + 1` squares, the
boundary framework applies: `PNTF.exists_boundaryData` produces a `BoundaryData d`.

In coordinates `e : S_{2d} ≅ ℝⁿ`, the square map `Φ_{d+1}` is a proper polynomial map whose image
`Sq` is strictly smaller than the convex cone `Σ`, so the main boundary `∂(int Sq)` meets `int Σ`.
The abstract construction `PNTF.Semialgebraic.exists_good_chart` then gives a box in which the main
boundary is a smooth graph, away from the thin part, with a smooth family of representations of
rank `n - 1`; coordinate transport (`exists_boundaryData_of_coordinate_good_chart`) feeds the
boundary-family and lifting construction.

Of the classical results of real algebraic geometry, only the projection theorem
(Tarski–Seidenberg) is used.

FORMALIZATION NOTE: this makes "a generic point of `M`" of §2.1 of the paper explicit.
-/

noncomputable section

open MvPolynomial Set PNTF.Semialgebraic PNTF.PolyMap
open PNTF.TernarySumSqDraft PNTF.BoundarySecondOrderDraft PNTF.BoundaryNearestPointDraft
  PNTF.BoundaryNormalDraft PNTF.BoundaryIndexDraft
open scoped ContDiff

namespace PNTF.TernaryGoodChart

/-- If not every sum of squares is a sum of `d + 1` squares, the main boundary of the sums of
`d + 1` squares meets the interior of the cone of sums of squares. -/
lemma frontier_inter_interior_nonempty {d k : ℕ} (hd : 2 ≤ d)
    (e : Sk (2 * d) ≃ₗ[ℝ] (Fin (k + 1) → ℝ))
    (hbad : ∃ f ∈ sosCone d, ¬ IsSumSqLen d (d + 1) f) :
    (frontier (interior (squareImage e)) ∩ interior (sosConeCoordinates e)).Nonempty := by
  have hSqc : IsClosed (squareImage e) := isClosed_squareImage e
  have hSigc : Convex ℝ (sosConeCoordinates e) := Ternary.convex_sosConeCoordinates e
  have hSqSig : squareImage e ⊆ sosConeCoordinates e :=
    Ternary.squareImage_subset_sosConeCoordinates e
  have hint : (interior (squareImage e)).Nonempty := Ternary.interior_squareImage_nonempty hd e
  have hin : (interior (closure (interior (squareImage e))) ∩
      interior (sosConeCoordinates e)).Nonempty := by
    obtain ⟨p, hp⟩ := hint
    exact ⟨p, interior_maximal subset_closure isOpen_interior hp, interior_mono hSqSig hp⟩
  have hSigne : (interior (sosConeCoordinates e)).Nonempty := hin.mono inter_subset_right
  have hout : (interior (sosConeCoordinates e) \ closure (interior (squareImage e))).Nonempty := by
    by_contra hne
    have hsub : interior (sosConeCoordinates e) ⊆ squareImage e := by
      intro y hy
      by_contra hyS
      exact hne ⟨y, hy, fun hy' => hyS (closure_minimal interior_subset hSqc hy')⟩
    have hcl : closure (interior (sosConeCoordinates e)) = closure (sosConeCoordinates e) :=
      hSigc.closure_interior_eq_closure_of_nonempty_interior hSigne
    have h1 : sosConeCoordinates e ⊆ squareImage e := calc
      sosConeCoordinates e ⊆ closure (sosConeCoordinates e) := subset_closure
      _ = closure (interior (sosConeCoordinates e)) := hcl.symm
      _ ⊆ squareImage e := closure_minimal hsub hSqc
    obtain ⟨f, hf, hnf⟩ := hbad
    have hfmem : f ∈ Sk (2 * d) := by
      obtain ⟨r, g, hg, rfl⟩ := hf
      exact sum_sq_mem (d := d) (fun i => ⟨g i, hg i⟩)
    obtain ⟨h, hh⟩ := h1 ((mem_sosConeCoordinates e ⟨f, hfmem⟩).mpr hf)
    have hfeq : tupleProduct d (d + 1) h h = ⟨f, hfmem⟩ := e.injective hh
    apply hnf
    refine ⟨fun i => (h i : S), fun i => (h i).2, ?_⟩
    have := congrArg Subtype.val hfeq
    rw [tupleProduct_coe] at this
    simp only [pow_two]
    exact this.symm
  have hlow : ((k : ℕ) : WithBot ℕ) ≤
      dim (frontier (interior (squareImage e)) ∩ interior (sosConeCoordinates e)) :=
    (le_dim_frontier_inter (k := k) (S := closure (interior (squareImage e)))
      (U := interior (sosConeCoordinates e)) isClosed_closure isOpen_interior hSigc.interior
      hin hout).trans (dim_mono (inter_subset_inter_left _ frontier_closure_subset))
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  rw [hne, sad_dim_empty, Nat.cast_withBot] at hlow
  exact (not_le.mpr (WithBot.bot_lt_coe k)) hlow

/-- Boundary data from a counterexample, in given coordinates on `S_d` and `S_{2d}`. -/
theorem exists_boundaryData_of_coordinates {d m k : ℕ} (hd : 2 ≤ d)
    (b : Module.Basis (Fin m) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] (Fin (k + 1 + 1) → ℝ))
    (hbad : ∃ f ∈ sosCone d, ¬ IsSumSqLen d (d + 1) f) : Nonempty (BoundaryData d) := by
  classical
  obtain ⟨N, F, L, hF, hrange⟩ := Ternary.tgr_polyMap b e
  -- the image of the polynomial map is the square image
  have hrangeF : range (polyMap F) = squareImage e := by
    rw [← range_coordinate_square b e]
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨L u, (hF u).symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨L.symm v, ?_⟩
      rw [hF, ContinuousLinearEquiv.apply_symm_apply]
  -- properness
  have hproper : IsProperMap (polyMap F) := by
    let bY := Module.Basis.ofEquivFun e
    have heq : polyMap F = sumSqCoordinates b bY (d + 1) ∘ L := by
      funext y
      rw [hF]
      simp [sumSqCoordinates, coordinateBilinear_apply, coordinateTupleProduct_apply, bY]
    rw [heq]
    exact (isProperMap_sumSqCoordinates b bY).comp L.toHomeomorph.isProperMap
  -- the differential and its rank loci
  have hdiff : Differentiable ℝ (polyMap F) := (contDiff_polyMap F).differentiable (by simp)
  have hD : ∀ u, HasFDerivAt (polyMap F) (fderiv ℝ (polyMap F) u) u :=
    fun u => (hdiff u).hasFDerivAt
  have hZeq : {u : Fin N → ℝ | Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (polyMap F) u).toLinearMap) + 2 ≤ k + 1 + 1} =
      {y : Fin N → ℝ | Module.finrank ℝ (LinearMap.range
        ((coordinateTupleProduct b e (d + 1) (L y) :
          (Fin (d + 1) → Fin m → ℝ) →L[ℝ] (Fin (k + 1 + 1) → ℝ)) :
            (Fin (d + 1) → Fin m → ℝ) →ₗ[ℝ] (Fin (k + 1 + 1) → ℝ))) ≤ k} := by
    ext y
    simp only [Set.mem_ofPred_eq]
    rw [hrange y]
    omega
  have hZs : IsSemialgebraic {u : Fin N → ℝ | Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (polyMap F) u).toLinearMap) + 2 ≤ k + 1 + 1} := by
    rw [hZeq]
    exact Ternary.isSemialgebraic_rankLocus b e L k
  have hZc : IsClosed {u : Fin N → ℝ | Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (polyMap F) u).toLinearMap) + 2 ≤ k + 1 + 1} := by
    rw [hZeq]
    exact Ternary.isClosed_rankLocus b e L k
  have hopen : ∀ u, Function.Surjective (fderiv ℝ (polyMap F) u) →
      polyMap F u ∈ interior (range (polyMap F)) := by
    intro u hsurj
    have htop : LinearMap.range (fderiv ℝ (polyMap F) u).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    rw [hrange u] at htop
    have hs : Function.Surjective (coordinateTupleProduct b e (d + 1) (L u)) :=
      LinearMap.range_eq_top.mp htop
    have := QuadraticOpen.mem_interior_range_of_surjective (coordinateTupleProduct b e (d + 1))
      (coordinateTupleProduct_symm b e) (L u) hs
    rw [hF u, hrangeF, ← range_coordinate_square b e]
    exact this
  have hne : (frontier (interior (range (polyMap F))) ∩
      interior (sosConeCoordinates e)).Nonempty := by
    rw [hrangeF]
    exact frontier_inter_interior_nonempty hd e hbad
  -- the good chart
  obtain ⟨U, W, φ, ψ, s, hU, hUne, hW, hWO, hWT, himage, hleft, hφ, hψ, hs, hsec, hrk⟩ :=
    exists_good_chart F hproper (fun u => fderiv ℝ (polyMap F) u) hD hZs hZc hopen
      (O := interior (sosConeCoordinates e)) isOpen_interior hne
  have himage' : φ '' U = frontier (interior (squareImage e)) ∩ W := by
    rw [himage, hrangeF]
  have hWT' : Disjoint W (closure (thinPart (squareImage e))) := by
    rw [hrangeF] at hWT
    exact hWT
  have hpt : ∀ x ∈ U, φ x ∈ frontier (interior (squareImage e)) ∩ W := fun x hx => by
    rw [← himage']
    exact mem_image_of_mem φ hx
  -- the family of representations
  let h : (Fin (k + 1) → ℝ) → Fin (d + 1) → Sk d := fun x i => b.equivFun.symm (L (s x) i)
  have hu : ∀ x, (fun i => b.equivFun (h x i)) = L (s x) := by
    intro x
    funext i
    exact b.equivFun.apply_symm_apply _
  obtain ⟨x, -, Dt, -⟩ := BoundarySelectionDraft.exists_boundaryData_of_coordinate_good_chart
    b e φ ψ U W hU hUne hW himage' hleft (hφ.of_le (by norm_num))
    ((hψ.of_le (by norm_num)).contDiffOn) rfl h
    (fun i ν => BoundarySelectionDraft.contDiffOn_decode_scalar b L.toLinearEquiv s U
      (hs.of_le (by norm_num)) i ν)
    (fun x hx hbadx => Set.disjoint_left.mp hWT' (hpt x hx).2 hbadx)
    (fun x hx => by
      rw [← hsec x hx, hF]
      exact coordinateTupleProduct_apply b e (L (s x)) (L (s x)))
    (fun x hx => hWO (hpt x hx).2)
    (fun x hx => by
      rw [hu x, Ternary.finrank_range_fderiv_eq b e (L (s x)), ← hrange (s x)]
      exact hrk x hx (s x) (hsec x hx))
  exact ⟨Dt⟩

end PNTF.TernaryGoodChart

namespace PNTF

/-- **Boundary data from a counterexample.** If, for some `d ≥ 2`, a sum of squares of ternary
forms of degree `d` is not a sum of `d + 1` squares, there is a `BoundaryData d`: a generic point of
the main boundary with properties (B1)–(B4) and the lifting property (Proposition 2.6 and the
lifting step of §2.6). -/
theorem exists_boundaryData (d : ℕ) (hd : 2 ≤ d)
    (hbad : ∃ f ∈ sosCone d, ¬ IsSumSqLen d (d + 1) f) : Nonempty (BoundaryData d) := by
  have hn : 2 ≤ Module.finrank ℝ (Sk (2 * d)) := by
    rw [finrank_Sk, Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank ℝ (Sk (2 * d)) = k + 1 + 1 :=
    ⟨Module.finrank ℝ (Sk (2 * d)) - 2, by omega⟩
  have hfin : Module.finrank ℝ (Sk (2 * d)) = Module.finrank ℝ (Fin (k + 1 + 1) → ℝ) := by
    rw [Module.finrank_fin_fun]
    exact hk
  exact TernaryGoodChart.exists_boundaryData_of_coordinates hd (Module.finBasis ℝ (Sk d))
    (LinearEquiv.ofFinrankEq _ _ hfin) hbad

end PNTF
