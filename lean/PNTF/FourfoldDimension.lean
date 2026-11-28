import PNTF.SemialgebraicTS
import PNTF.SemialgebraicDim
import PNTF.RealAlgebraic.Sard
import PNTF.FourfoldGoodPoint

/-!
# §4.1 and F6–F8: the dimension count, and the good boundary point

`PNTF.exists_boundary_point` is proved here from the
semialgebraic interface (`PNTF/Semialgebraic.lean`, `PNTF/SemialgebraicTS.lean`, and the four
textbook theorems in `PNTF/External.lean`):

* `dim (∂S₇ ∩ int Σ_X) ≥ 47` (`le_dim_frontier_inter`; the hypotheses from `FourfoldGoodPoint`);
* `dim (sardBad 7) ≤ 46` (semialgebraic Sard, transported to `Φ₇`);
* `coordR2 '' Z_X ⊆ zxBad`, a finite union of images of polynomial maps from at most `46`
  parameters (`FourfoldParam`), so `dim zxBad ≤ 46`;
* a point of `∂S₇ ∩ int Σ_X` outside `zxBad` and `sardBad 7` exists (finite unions), and
  `exists_boundary_point_of_mem` finishes.

FORMALIZATION NOTE: not statements of the paper; they replace the paper's "`dim M′_X = 47`" and the
family/fibre dimension count of F6–F8 by one dimension inequality.
-/

noncomputable section

open MvPolynomial Matrix PNTF.PolyMap PNTF.Semialgebraic

namespace PNTF.Fourfold

/-- A semialgebraic superset of the image of `Z_X` in coordinates: the chart maps. -/
def zxBad : Set (Fin 48 → ℝ) :=
  (⋃ i : {i : Fin 3 × (Fin 8 → Fin 11) × (Fin 4 → Fin 8) // Function.Injective i.2.2},
      Set.range (coordR2 ∘ paramS i.1.1 i.1.2.1 i.1.2.2)) ∪
    (⋃ i : {i : (Fin 3 × Fin 3) × (Fin 5 → Fin 11) × (Fin 1 → Fin 5) // Function.Injective i.2.2},
      Set.range (coordR2 ∘ paramG2 i.1.1 i.1.2.1 i.1.2.2)) ∪
    (⋃ i : {i : Fin 3 × Fin 3 × Fin 6 × (Fin 6 → Fin 11) × (Fin 2 → Fin 6) //
        Function.Injective i.2.2.2.2},
      Set.range (coordR2 ∘ paramG1 i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2.1 i.1.2.2.2.2))

lemma dsa_image_ZX_subset : coordR2 '' ZX ⊆ zxBad := by
  rintro _ ⟨P, hP, rfl⟩
  rcases zx_subset hP with (h | h) | h
  · obtain ⟨t, τ, σ, hσ, x, rfl⟩ := by simpa only [Set.mem_iUnion, Set.mem_range] using zxSetS_subset h
    exact Or.inl (Or.inl (Set.mem_iUnion.2 ⟨⟨(t, τ, σ), hσ⟩, x, rfl⟩))
  · obtain ⟨s, τ, σ, hσ, x, rfl⟩ := by simpa only [Set.mem_iUnion, Set.mem_range] using zxSetG2_subset h
    exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨⟨(s, τ, σ), hσ⟩, x, rfl⟩))
  · obtain ⟨t₁, t₂, i₀, τ, σ, hσ, x, rfl⟩ := by simpa only [Set.mem_iUnion, Set.mem_range] using zxSetG1_subset h
    exact Or.inr (Set.mem_iUnion.2 ⟨⟨(t₁, t₂, i₀, τ, σ), hσ⟩, x, rfl⟩)

lemma dsa_zxBad : IsSemialgebraic zxBad ∧ dim zxBad ≤ 46 := by
  have hS := iUnion_fintype (n := 48)
    (S := fun i : {i : Fin 3 × (Fin 8 → Fin 11) × (Fin 4 → Fin 8) // Function.Injective i.2.2} =>
      Set.range (coordR2 ∘ paramS i.1.1 i.1.2.1 i.1.2.2))
    (fun i => (range_isPolyIn ((isPolyIn_paramS _ _ _).map coordR2.toLinearMap)).1) 46
    (fun i => by
      have := (range_isPolyIn ((isPolyIn_paramS i.1.1 i.1.2.1 i.1.2.2).map coordR2.toLinearMap)).2
      rw [card_freeS _ i.2] at this
      exact this)
  have hG2 := iUnion_fintype (n := 48)
    (S := fun i : {i : (Fin 3 × Fin 3) × (Fin 5 → Fin 11) × (Fin 1 → Fin 5) // Function.Injective i.2.2} =>
      Set.range (coordR2 ∘ paramG2 i.1.1 i.1.2.1 i.1.2.2))
    (fun i => (range_isPolyIn ((isPolyIn_paramG2 _ _ _).map coordR2.toLinearMap)).1) 46
    (fun i => by
      have := (range_isPolyIn ((isPolyIn_paramG2 i.1.1 i.1.2.1 i.1.2.2).map coordR2.toLinearMap)).2
      rw [card_freeG2 _ i.2] at this
      exact this.trans (by norm_cast))
  have hG1 := iUnion_fintype (n := 48)
    (S := fun i : {i : Fin 3 × Fin 3 × Fin 6 × (Fin 6 → Fin 11) × (Fin 2 → Fin 6) //
        Function.Injective i.2.2.2.2} =>
      Set.range (coordR2 ∘ paramG1 i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2.1 i.1.2.2.2.2))
    (fun i => (range_isPolyIn ((isPolyIn_paramG1 _ _ _ _ _).map coordR2.toLinearMap)).1) 46
    (fun i => by
      have := (range_isPolyIn
        ((isPolyIn_paramG1 i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2.1 i.1.2.2.2.2).map coordR2.toLinearMap)).2
      rw [card_freeG1 _ _ i.2] at this
      exact this.trans (by norm_cast))
  refine ⟨(hS.1.union hG2.1).union hG1.1, ?_⟩
  have h12 := dim_union hS.1 hG2.1
  have h123 := dim_union (hS.1.union hG2.1) hG1.1
  unfold zxBad
  rw [h123, h12]
  exact max_le (max_le hS.2 hG2.2) hG1.2

/-- Semialgebraic Sard for `Φ₇`. -/
lemma dsa_dim_sardBad : dim (sardBad 7) ≤ 46 := by
  obtain ⟨F, hF⟩ := exists_polyMap_of_isPolyIn (isPolyIn_sumSqC 7)
  let L : (Fin (Fintype.card (Fin 7 × Fin 11)) → ℝ) ≃L[ℝ] (Fin 7 × Fin 11 → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin (Fin 7 × Fin 11))).toContinuousLinearEquiv
  have hPF : polyMap F = sumSqC 7 ∘ L := funext fun y => by rw [hF]; rfl
  have hD : ∀ y, fderiv ℝ (polyMap F) y =
      (fderiv ℝ (sumSqC 7) (L y)).comp (L : _ →L[ℝ] (Fin 7 × Fin 11 → ℝ)) := by
    intro y
    rw [hPF, fderiv_comp y ((differentiable_sumSqC 7) _) L.differentiableAt, L.fderiv]
  refine le_trans (dim_mono ?_) (dim_image_finrank_range_le F 46)
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨L.symm x, ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hD, L.apply_symm_apply, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.range_comp_of_range_eq_top]
    · exact hx
    · exact LinearMap.range_eq_top.mpr L.surjective
  · rw [hPF, Function.comp_apply, L.apply_symm_apply]

lemma dsa_isSemialgebraic_SrC (r : ℕ) : IsSemialgebraic (SrC r) := by
  rw [← range_sumSqC]
  exact (range_isPolyIn (isPolyIn_sumSqC r)).1

/-- `M_X = ∂S₇ ∩ int Σ_X` is semialgebraic. -/
lemma dsa_isSemialgebraic_M : IsSemialgebraic (frontier (SrC 7) ∩ interior SigmaC) := by
  have h1 : IsSemialgebraic (SrC 7) := dsa_isSemialgebraic_SrC 7
  have h2 : IsSemialgebraic SigmaC := by
    rw [SigmaC_eq]; exact dsa_isSemialgebraic_SrC 48
  have : frontier (SrC 7) = closure (SrC 7) ∩ (interior (SrC 7))ᶜ := by
    rw [← closure_sdiff_interior]; rfl
  rw [this]
  exact (h1.closure.inter h1.interior.compl).inter h2.interior

/-- `dim M_X ≥ 47`. -/
lemma dsa_le_dim_M (hbad : ∃ f ∈ sosCone, ¬ IsSumSqLen 7 f) :
    (47 : WithBot ℕ) ≤ dim (frontier (SrC 7) ∩ interior SigmaC) := by
  have := le_dim_frontier_inter (k := 47) (S := SrC 7) (U := interior SigmaC) (isClosed_SrC 7)
    isOpen_interior convex_SigmaC.interior inter_interior_nonempty
    (exists_mem_interior_SigmaC_diff hbad)
  simpa using this

/-- **The good boundary point of §4.1**: if `S₇ ≠ Σ_X`, there are
`r₀ ≥ 7` and `h ∈ R₁^{r₀}` such that `P = ∑ h_k²` lies on the boundary of `S_{r₀}`, in the interior of
`Σ_X`, the differential of `Φ_{r₀}` at `h` has rank `47`, and `P ∉ Z_X`. Here `r₀ = 7`. -/
theorem _root_.PNTF.exists_boundary_point (hbad : ∃ f ∈ sosCone, ¬ IsSumSqLen 7 f) :
    ∃ (r₀ : ℕ) (h : Fin r₀ → R1), 7 ≤ r₀ ∧
      coordR2 (∑ k, mul (h k) (h k)) ∉ interior (SrC r₀) ∧
      coordR2 (∑ k, mul (h k) (h k)) ∈ interior SigmaC ∧
      Module.finrank ℝ (Submodule.span ℝ {f | ∃ k b, f = mul (h k) b}) = 47 ∧
      ∑ k, mul (h k) (h k) ∉ ZX := by
  set M := frontier (SrC 7) ∩ interior SigmaC with hM
  have hMs : IsSemialgebraic M := dsa_isSemialgebraic_M
  have hB := dsa_zxBad
  have hu : M = (M \ zxBad) ∪ (M ∩ zxBad) := (Set.sdiff_union_inter _ _).symm
  have h1 : IsSemialgebraic (M \ zxBad) := hMs.inter hB.1.compl
  have h2 : IsSemialgebraic (M ∩ zxBad) := hMs.inter hB.1
  have h47 := dsa_le_dim_M hbad
  rw [← hM, hu, dim_union h1 h2] at h47
  have h3 : dim (M ∩ zxBad) ≤ 46 := (dim_mono Set.inter_subset_right).trans hB.2
  have h5 : ¬ ((47 : WithBot ℕ) ≤ 46) := by decide
  have h4 : (47 : WithBot ℕ) ≤ dim (M \ zxBad) := by
    rcases le_max_iff.1 h47 with h | h
    · exact h
    · exact absurd (h.trans h3) h5
  have h6 : ¬ (M \ zxBad ⊆ sardBad 7) := by
    intro hs
    exact h5 ((h4.trans (dim_mono hs)).trans dsa_dim_sardBad)
  obtain ⟨P, hP, hPs⟩ := Set.not_subset.1 h6
  have hZ : P ∉ coordR2 '' ZX := fun h => hP.2 (dsa_image_ZX_subset h)
  exact exists_boundary_point_of_mem hP.1.1 hP.1.2 hPs hZ

end PNTF.Fourfold
