import PNTF.RealAlgebraic.FrontierDim

/-!
# A smooth top-dimensional chart with a smooth section

Let `S` be semialgebraic of dimension `q` and `s` semialgebraic on `S`. A linear `π : ℝⁿ → ℝ^q`
maps `S` onto a set with interior points, so it has a smooth semialgebraic section `σ` over a ball
`B₁` on which `s ∘ σ` is smooth as well (`exists_smooth_local_section_sa`,
`exists_sqBall_contDiffOn`). Its image `G = σ (B₁)` has dimension `q`; since the points that the
closure adds to `S \ G` form a set of dimension `< q` (`dim_closure_diff_lt_of_isSemialgebraic`),
some point `σ v` of `G` lies outside `closure (S \ G)`. Near it `S` coincides with `G`: the chart is
`φ = σ` on `U = B₁ ∩ σ⁻¹ (closure (S \ G))ᶜ`, with inverse `ψ = π` on
`W = (closure (S \ G))ᶜ ∩ π⁻¹ B₁`.

FORMALIZATION NOTE: not a statement of the paper. This is the proof of
`exists_smooth_chart_with_section` (`PNTF/RealAlgebraic/SmoothChart.lean`).
-/

noncomputable section

open MvPolynomial Set
open scoped ContDiff

namespace PNTF.Semialgebraic

variable {n m : ℕ}

/-- Preimages under a map semialgebraic on `X`, intersected with `X`, are semialgebraic. -/
lemma IsSemialgebraicOn.isSemialgebraic_inter_preimage {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {X : Set (Fin n → ℝ)} (hf : IsSemialgebraicOn f X) {O : Set (Fin m → ℝ)}
    (hO : IsSemialgebraic O) : IsSemialgebraic (X ∩ f ⁻¹' O) := by
  have h := IsSemialgebraic.image_linearMap
    (hf.isSemialgebraic_graphSet.inter (hO.preimage_linearMap (sndLM n m))) (fstLM n m)
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx, hxO⟩
    refine ⟨Fin.append x (f x), ⟨mem_graphSet.2 ⟨hx, rfl⟩, ?_⟩, fstLM_append _ _⟩
    rw [mem_preimage, sndLM_append]
    exact hxO
  · rintro ⟨w, ⟨hw, hwO⟩, rfl⟩
    obtain ⟨h1, h2⟩ := mem_graphSet'.1 hw
    refine ⟨h1, ?_⟩
    rw [mem_preimage, ← h2]
    exact hwO

/-- **A smooth chart of top dimension, with a section smooth in it.** -/
theorem exists_smooth_chart_with_section_of {q : ℕ} {S : Set (Fin n → ℝ)}
    {s : (Fin n → ℝ) → (Fin m → ℝ)} (hS : IsSemialgebraic S) (hne : S.Nonempty)
    (hdim : dim S = (q : WithBot ℕ)) (hs : IsSemialgebraicOn s S) :
    ∃ (U : Set (Fin q → ℝ)) (W : Set (Fin n → ℝ)) (x₀ : Fin q → ℝ)
      (φ : (Fin q → ℝ) → (Fin n → ℝ)) (ψ : (Fin n → ℝ) → (Fin q → ℝ)),
      IsOpen U ∧ IsSemialgebraic U ∧ x₀ ∈ U ∧
      IsOpen W ∧ IsSemialgebraic W ∧
      φ '' U = S ∩ W ∧
      Set.MapsTo ψ (S ∩ W) U ∧
      (∀ x ∈ U, ψ (φ x) = x) ∧
      (∀ y ∈ S ∩ W, φ (ψ y) = y) ∧
      ContDiffOn ℝ ∞ φ U ∧ ContDiffOn ℝ ∞ ψ W ∧
      IsSemialgebraicOn φ U ∧ IsSemialgebraicOn ψ W ∧
      ContDiffOn ℝ ∞ (s ∘ φ) U := by
  obtain ⟨k, π, hk, hπ⟩ := exists_linearMap_dim_eq hne
  have hkq : k = q := WithBot.coe_injective (hk.symm.trans hdim)
  subst hkq
  have hπc : Continuous π := π.continuous_of_finiteDimensional
  -- a smooth semialgebraic section `σ` of `π` over `S`, with `s ∘ σ` smooth on a ball `B₁`
  obtain ⟨F, hF⟩ := exists_polyMap_eq_linearMap π
  obtain ⟨v₀, ε, σ, hε, hσsm, hσsa, hσ⟩ :=
    exists_smooth_local_section_sa hS F (by rw [← hF]; exact hπ)
  have hσS : ∀ v ∈ sqBall v₀ ε, σ v ∈ S := fun v hv => (hσ v hv).1
  have hπσ : ∀ v ∈ sqBall v₀ ε, π (σ v) = v := fun v hv => by rw [hF]; exact (hσ v hv).2
  have hsσ : IsSemialgebraicOn (s ∘ σ) (sqBall v₀ ε) := hs.comp hσsa hσS
  obtain ⟨v₁, ε₁, hε₁, hB₁B, hsσsm⟩ :=
    exists_sqBall_contDiffOn (isOpen_sqBall v₀ ε) ⟨v₀, mem_sqBall_self hε⟩ hsσ
  set B₁ := sqBall v₁ ε₁ with hB₁def
  have hB₁o : IsOpen B₁ := isOpen_sqBall v₁ ε₁
  have hB₁s : IsSemialgebraic B₁ := isSemialgebraic_sqBall v₁ ε₁
  have hv₁ : v₁ ∈ B₁ := mem_sqBall_self hε₁
  have hσsa₁ : IsSemialgebraicOn σ B₁ := hσsa.mono hB₁s hB₁B
  set G := σ '' B₁ with hGdef
  have hGs : IsSemialgebraic G := hσsa₁.isSemialgebraic_image
  set S'' := S \ G with hS''def
  have hS''s : IsSemialgebraic S'' := hS.inter hGs.compl
  -- some point of `G` lies outside the closure of `S \ G`
  have hex : ∃ v ∈ B₁, σ v ∉ closure S'' := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have hGsub : G ⊆ closure S'' \ S'' := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨hcon v hv, fun h => h.2 ⟨v, hv, rfl⟩⟩
    have hdimG : (k : WithBot ℕ) ≤ dim G := by
      refine le_dim_of_interior_image π ?_
      have himg : π '' G = B₁ := by
        ext v
        constructor
        · rintro ⟨_, ⟨v', hv', rfl⟩, rfl⟩
          rw [hπσ v' (hB₁B hv')]
          exact hv'
        · intro hv
          exact ⟨σ v, ⟨v, hv, rfl⟩, hπσ v (hB₁B hv)⟩
      rw [himg, hB₁o.interior_eq]
      exact ⟨v₁, hv₁⟩
    rcases S''.eq_empty_or_nonempty with h0 | hne''
    · rw [h0, closure_empty, empty_sdiff] at hGsub
      exact hGsub ⟨v₁, hv₁, rfl⟩
    · have h1 := dim_closure_diff_lt_of_isSemialgebraic hS''s hne''
      have h2 : dim S'' ≤ k := (dim_mono sdiff_subset).trans hk.le
      exact lt_irrefl _ (hdimG.trans_lt ((dim_mono hGsub).trans_lt (h1.trans_le h2)))
  obtain ⟨vx, hvxB₁, hvx⟩ := hex
  -- the chart
  set O := (closure S'')ᶜ with hOdef
  have hOo : IsOpen O := isClosed_closure.isOpen_compl
  have hOs : IsSemialgebraic O := hS''s.closure.compl
  set U := B₁ ∩ σ ⁻¹' O with hUdef
  set W := O ∩ π ⁻¹' B₁ with hWdef
  have hUB₁ : U ⊆ B₁ := inter_subset_left
  have hUB : U ⊆ sqBall v₀ ε := hUB₁.trans hB₁B
  have hmem : ∀ y ∈ S ∩ W, ∃ v ∈ U, σ v = y := by
    rintro y ⟨hyS, hyO, hyB₁⟩
    have hyG : y ∈ G := by
      by_contra h
      exact hyO (subset_closure ⟨hyS, h⟩)
    obtain ⟨v, hv, rfl⟩ := hyG
    exact ⟨v, ⟨hv, hyO⟩, rfl⟩
  refine ⟨U, W, vx, σ, π, ?_, ?_, ⟨hvxB₁, hvx⟩, hOo.inter (hB₁o.preimage hπc),
    hOs.inter (hB₁s.preimage_linearMap π), ?_, ?_, ?_, ?_, hσsm.mono hUB, ?_,
    hσsa.mono ?_ hUB, IsSemialgebraicOn.of_linearMap (hOs.inter (hB₁s.preimage_linearMap π)) π,
    hsσsm.mono hUB₁⟩
  · exact (hσsm.continuousOn.mono hB₁B).isOpen_inter_preimage hB₁o hOo
  · exact hσsa₁.isSemialgebraic_inter_preimage hOs
  · ext y
    constructor
    · rintro ⟨v, ⟨hvB₁, hvO⟩, rfl⟩
      refine ⟨hσS v (hB₁B hvB₁), hvO, ?_⟩
      rw [mem_preimage, hπσ v (hB₁B hvB₁)]
      exact hvB₁
    · intro hy
      obtain ⟨v, hv, rfl⟩ := hmem y hy
      exact ⟨v, hv, rfl⟩
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := hmem y hy
    rw [hπσ v (hUB hv)]
    exact hv
  · intro v hv
    exact hπσ v (hUB hv)
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := hmem y hy
    rw [hπσ v (hUB hv)]
  · have h := (LinearMap.toContinuousLinearMap π).contDiff (n := ∞)
    exact h.contDiffOn
  · exact hσsa₁.isSemialgebraic_inter_preimage hOs

end PNTF.Semialgebraic
