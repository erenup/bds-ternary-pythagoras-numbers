import PNTF.RealAlgebraic.ClosedProj
import PNTF.RealAlgebraic.DimImage

/-!
# The points added by the closure form a set of smaller dimension

`dim (closure S \ S) < dim S` for a nonempty semialgebraic `S` (`dim_closure_diff_lt_of_isSemialgebraic`).

Proof. Let `d = dim S` and `T = closure S \ S`; `dim T ≤ d`, suppose `dim T = d`.

* A linear `π : ℝⁿ → ℝᵈ` maps `T` onto a set with interior points, so `π` has a smooth
  semialgebraic section `σ : B → T` over a ball (`exists_smooth_local_section_sa`).
* Straighten: `Θ x = (π x, x - σ (π x))` maps `S ∩ π⁻¹ B` onto `S' ⊆ ℝᵈ⁺ⁿ` with `dim S' ≤ d`;
  each `(v, 0)`, `v ∈ B`, lies in `closure S' \ S'`.
* Baire: for some `v ∈ B` the fibre `S'_v` accumulates at `0 ∉ S'_v`, so it is infinite and one of
  its coordinate projections `W_j` (a semialgebraic subset of `ℝ^(1+d)` read over `v`) has an
  infinite fibre over `v`; and `v` avoids the zero sets of the leading coefficients `c_j` attached to
  the `W_j` with empty interior (`fd_exists_coeff`). Hence some `W_j` has interior points, and
  `d + 1 ≤ dim W_j ≤ dim S' ≤ d`: a contradiction.

FORMALIZATION NOTE: not statements of the paper. This is the proof of `dim_closure_diff_lt`
(`PNTF/RealAlgebraic/Dimension.lean`, [BCR, Prop. 2.8.13]).
-/

noncomputable section

open MvPolynomial Set Filter
open scoped ContDiff Topology

namespace PNTF.Semialgebraic

variable {n : ℕ}

/-- If a semialgebraic `W ⊆ ℝ^(1+d)` has empty interior, a nonzero polynomial `c` in the last `d`
variables vanishes at every `v` over which the fibre of `W` is infinite. -/
lemma fd_exists_coeff {d : ℕ} {W : Set (Fin (d + 1) → ℝ)} (hW : IsSemialgebraic W)
    (hint : interior W = ∅) :
    ∃ c : MvPolynomial (Fin d) ℝ, c ≠ 0 ∧
      ∀ v : Fin d → ℝ, {t : ℝ | (Fin.cons t v : Fin (d + 1) → ℝ) ∈ W}.Infinite →
        eval v c = 0 := by
  obtain ⟨P, hP0, hPW⟩ := hW.exists_subset_zeroSet hint
  set Q := finSuccEquiv ℝ d P with hQdef
  have hQ : Q ≠ 0 := by
    intro h
    apply hP0
    have := congrArg (finSuccEquiv ℝ d).symm h
    simpa [hQdef] using this
  refine ⟨Q.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hQ, fun v hv => ?_⟩
  have hq : Q.map (eval v) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono (fun t ht => ?_) hv)
    have h0 : eval (Fin.cons t v : Fin (d + 1) → ℝ) P = 0 := hPW ht
    rw [eval_eq_eval_mv_eval'] at h0
    exact h0
  have h := congrArg (fun q : Polynomial ℝ => q.coeff Q.natDegree) hq
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h
  exact h

lemma continuousAt_append {X : Type*} [TopologicalSpace X] {a b : ℕ} {f : X → Fin a → ℝ}
    {g : X → Fin b → ℝ} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => Fin.append (f y) (g y)) x := by
  refine continuousAt_pi.2 fun i => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa only [Fin.append_left] using continuousAt_pi.1 hf i
  · simpa only [Fin.append_right] using continuousAt_pi.1 hg i

/-- **The points added by the closure form a set of smaller dimension.** -/
theorem dim_closure_diff_lt_of_isSemialgebraic {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S)
    (hne : S.Nonempty) : dim (closure S \ S) < dim S := by
  obtain ⟨d, π₀, hd, -⟩ := exists_linearMap_dim_eq hne
  set T := closure S \ S with hTdef
  have hT : IsSemialgebraic T := hS.closure.inter hS.compl
  rcases T.eq_empty_or_nonempty with hT0 | hTne
  · rw [hT0, sad_dim_empty, hd]
    exact WithBot.bot_lt_coe d
  rw [hd]
  by_contra hlt
  have hle : dim T ≤ d := by
    rw [← hd, ← dim_closure_of_isSemialgebraic hS]
    exact dim_mono sdiff_subset
  obtain ⟨k, π, hk, hπ⟩ := exists_linearMap_dim_eq hTne
  have hkd : k = d := by
    rw [hk] at hle hlt
    have h1 : k ≤ d := by exact_mod_cast hle
    have h2 : ¬ k < d := fun h => hlt (by exact_mod_cast h)
    omega
  subst hkd
  -- a smooth semialgebraic section `σ : B → T` of `π`
  obtain ⟨F, hF⟩ := exists_polyMap_eq_linearMap π
  obtain ⟨v₀, ε, σ, hε, hσsm, hσsa, hσ⟩ :=
    exists_smooth_local_section_sa hT F (by rw [← hF]; exact hπ)
  set B := sqBall v₀ ε with hBdef
  have hBo : IsOpen B := isOpen_sqBall v₀ ε
  have hBs : IsSemialgebraic B := isSemialgebraic_sqBall v₀ ε
  have hσT : ∀ v ∈ B, σ v ∈ T := fun v hv => (hσ v hv).1
  have hπσ : ∀ v ∈ B, π (σ v) = v := fun v hv => by rw [hF]; exact (hσ v hv).2
  have hπc : Continuous π := π.continuous_of_finiteDimensional
  -- straightening: `Θ x = (π x, x - σ (π x))`
  let A : (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin (k + n) → ℝ) :=
    appendLM (π ∘ₗ fstLM n n) (fstLM n n - sndLM n n)
  let Θ : (Fin n → ℝ) → (Fin (k + n) → ℝ) := fun x => A (Fin.append x (σ (π x)))
  have hΘ : ∀ x, Θ x = Fin.append (π x) (x - σ (π x)) := fun x => by simp [Θ, A]
  set X := S ∩ π ⁻¹' B with hXdef
  have hX : IsSemialgebraic X := hS.inter (hBs.preimage_linearMap π)
  have hΘsa : IsSemialgebraicOn Θ X := by
    have h1 : IsSemialgebraicOn (σ ∘ π) X :=
      hσsa.comp (IsSemialgebraicOn.of_linearMap hX π) (fun x hx => hx.2)
    exact (IsSemialgebraicOn.of_linearMap isSemialgebraic_univ A).comp h1.graphMap
      (mapsTo_univ _ _)
  set S' := Θ '' X with hS'def
  have hS' : IsSemialgebraic S' := hΘsa.isSemialgebraic_image
  have hdimS' : dim S' ≤ k :=
    (dim_image_le_of_isSemialgebraic hX hΘsa).trans ((dim_mono inter_subset_left).trans hd.le)
  have hΘv : ∀ v ∈ B, Θ (σ v) = Fin.append v 0 := by
    intro v hv
    rw [hΘ, hπσ v hv, sub_self]
  -- `(v, 0) ∈ closure S' \ S'` for `v ∈ B`
  have hnotin : ∀ v ∈ B, Fin.append v (0 : Fin n → ℝ) ∉ S' := by
    rintro v hv ⟨x, ⟨hxS, hxB⟩, hx⟩
    rw [hΘ] at hx
    obtain ⟨h1, h2⟩ := cs_append_inj hx
    have hxσ : x = σ v := by
      rw [← h1]
      exact sub_eq_zero.mp h2
    exact (hσT v hv).2 (hxσ ▸ hxS)
  have hcontΘ : ∀ v ∈ B, ContinuousAt Θ (σ v) := by
    intro v hv
    have hσc : ContinuousAt σ (π (σ v)) := by
      rw [hπσ v hv]
      exact hσsm.continuousOn.continuousAt (hBo.mem_nhds hv)
    have h1 : ContinuousAt (fun x => σ (π x)) (σ v) := hσc.comp hπc.continuousAt
    have h2 : ContinuousAt (fun x => Fin.append (π x) (x - σ (π x))) (σ v) :=
      continuousAt_append hπc.continuousAt (continuousAt_id.sub h1)
    have hΘeq : Θ = fun x => Fin.append (π x) (x - σ (π x)) := funext hΘ
    rw [hΘeq]
    exact h2
  have hin : ∀ v ∈ B, Fin.append v (0 : Fin n → ℝ) ∈ closure S' := by
    intro v hv
    have hcl : σ v ∈ closure X := by
      rw [mem_closure_iff]
      intro O hO hvO
      have hopen : IsOpen (O ∩ π ⁻¹' B) := hO.inter (hBo.preimage hπc)
      have hmem : σ v ∈ O ∩ π ⁻¹' B := ⟨hvO, by rw [mem_preimage, hπσ v hv]; exact hv⟩
      obtain ⟨y, ⟨hyO, hyB⟩, hyS⟩ := mem_closure_iff.1 (hσT v hv).1 _ hopen hmem
      exact ⟨y, hyO, hyS, hyB⟩
    rw [← hΘv v hv]
    exact mem_closure_image (hcontΘ v hv) hcl
  -- the sets `V j` of `v` over which `S'` has points of norm `< 1 / (j + 1)`
  let V : ℕ → Set (Fin k → ℝ) := fun j =>
    {v | ∃ w : Fin n → ℝ, Fin.append v w ∈ S' ∧ sqNorm w < 1 / ((j : ℝ) + 1)}
  have hV : ∀ j, IsSemialgebraic (V j) := by
    intro j
    have hT' : IsSemialgebraic (S' ∩ {z : Fin (k + n) → ℝ | 0 < eval z
        (C (1 / ((j : ℝ) + 1)) - ∑ i : Fin n, MvPolynomial.X (Fin.natAdd k i) ^ 2)}) :=
      hS'.inter (.posSet _)
    convert sat_exists hT' using 1
    ext v
    simp only [V, mem_ofPred_eq, mem_inter_iff, map_sub, eval_C, map_sum, map_pow, eval_X,
      Fin.append_right, sub_pos, sqNorm]
  have hVdense : ∀ j (O : Set (Fin k → ℝ)), IsOpen O → (O ∩ B).Nonempty →
      (O ∩ V j).Nonempty := by
    rintro j O hO ⟨v, hvO, hvB⟩
    have hr : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    let N : Set (Fin (k + n) → ℝ) :=
      {z | fstLM k n z ∈ O ∧ sqNorm (sndLM k n z) < 1 / ((j : ℝ) + 1)}
    have hN : IsOpen N :=
      (hO.preimage (fstLM k n).continuous_of_finiteDimensional).inter
        (isOpen_lt (continuous_sqNorm.comp (sndLM k n).continuous_of_finiteDimensional)
          continuous_const)
    have hvN : Fin.append v (0 : Fin n → ℝ) ∈ N := by
      refine ⟨by rw [fstLM_append]; exact hvO, ?_⟩
      rw [sndLM_append]
      simpa [sqNorm] using hr
    obtain ⟨z, hzN, hzS⟩ := mem_closure_iff.1 (hin v hvB) N hN hvN
    obtain ⟨v', w, rfl⟩ : ∃ v' w, z = Fin.append v' w := ⟨_, _, (append_castAdd_natAdd' z).symm⟩
    obtain ⟨h1, h2⟩ := hzN
    rw [fstLM_append] at h1
    rw [sndLM_append] at h2
    exact ⟨v', h1, w, hzS, h2⟩
  -- the interiors of the `V j`, together with the outside of `B`, are dense open sets
  have hD : ∀ j, IsOpen (interior (V j) ∪ (closure B)ᶜ) ∧
      Dense (interior (V j) ∪ (closure B)ᶜ) := by
    intro j
    refine ⟨isOpen_interior.union isClosed_closure.isOpen_compl, ?_⟩
    rw [dense_iff_inter_open]
    intro O hO hOne
    by_cases hc : (O ∩ (closure B)ᶜ).Nonempty
    · obtain ⟨x, hxO, hx⟩ := hc
      exact ⟨x, hxO, Or.inr hx⟩
    have hOB : (O ∩ B).Nonempty := by
      obtain ⟨x, hx⟩ := hOne
      have hxB : x ∈ closure B := by
        by_contra h
        exact hc ⟨x, hx, h⟩
      exact mem_closure_iff.1 hxB O hO hx
    set N := B ∩ (V j)ᶜ with hNdef
    have hNs : IsSemialgebraic N := hBs.inter (hV j).compl
    have hNi : interior N = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨x, hx⟩
      obtain ⟨y, hyO, hyV⟩ :=
        hVdense j (interior N) isOpen_interior ⟨x, hx, (interior_subset hx).1⟩
      exact (interior_subset hyO).2 hyV
    have hcl : interior (closure N) = ∅ := hNs.interior_closure_eq_empty hNi
    have hO' : IsOpen (O ∩ B) := hO.inter hBo
    have hnsub : ¬ (O ∩ B ⊆ closure N) := by
      intro h
      have h' := interior_mono h
      rw [hO'.interior_eq, hcl] at h'
      exact hOB.ne_empty (subset_empty_iff.mp h')
    obtain ⟨x, ⟨hxO, hxB⟩, hxN⟩ := not_subset.mp hnsub
    refine ⟨x, hxO, Or.inl ?_⟩
    have hU : IsOpen (O ∩ B ∩ (closure N)ᶜ) := hO'.inter isClosed_closure.isOpen_compl
    refine interior_maximal ?_ hU ⟨⟨hxO, hxB⟩, hxN⟩
    rintro y ⟨⟨-, hyB⟩, hyN⟩
    by_contra hyV
    exact hyN (subset_closure ⟨hyB, hyV⟩)
  -- the coordinate projections `W j = {(w j, v) | (v, w) ∈ S'}`
  let G : Fin n → Fin (k + 1) → MvPolynomial (Fin (k + n)) ℝ := fun j =>
    Fin.cons (MvPolynomial.X (Fin.natAdd k j)) (fun i => MvPolynomial.X (Fin.castAdd n i))
  have hG : ∀ j (v : Fin k → ℝ) (w : Fin n → ℝ),
      polyMap (G j) (Fin.append v w) = (Fin.cons (w j) v : Fin (k + 1) → ℝ) := by
    intro j v w
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [polyMap, G]
  let W : Fin n → Set (Fin (k + 1) → ℝ) := fun j => polyMap (G j) '' S'
  have hWs : ∀ j, IsSemialgebraic (W j) := fun j => hS'.image_polyMap (G j)
  have hWi : ∀ j, interior (W j) = ∅ := by
    intro j
    by_contra h
    have hne' : (interior ((LinearMap.id : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ)) ''
        W j)).Nonempty := by
      rw [LinearMap.id_coe, image_id]
      exact Set.ne_empty_iff_nonempty.mp h
    have h1 := le_dim_of_interior_image (LinearMap.id : (Fin (k + 1) → ℝ) →ₗ[ℝ] _) hne'
    have h2 : dim (W j) ≤ dim S' :=
      dim_image_le_of_isSemialgebraic hS' (isSemialgebraicOn_polyMap hS' (G j))
    have h3 : k + 1 ≤ k := by exact_mod_cast h1.trans (h2.trans hdimS')
    omega
  choose c hc0 hc using fun j => fd_exists_coeff (hWs j) (hWi j)
  -- Baire: a point `v ∈ B` in every `V j` and outside the zero sets of the `c j`
  let f : ℕ ⊕ Fin n → Set (Fin k → ℝ) :=
    Sum.elim (fun j => interior (V j) ∪ (closure B)ᶜ) (fun j => {v | eval v (c j) ≠ 0})
  have hfo : ∀ i, IsOpen (f i) := by
    rintro (j | j)
    · exact (hD j).1
    · exact isOpen_ne_fun (contDiff_eval _).continuous continuous_const
  have hfd : ∀ i, Dense (f i) := by
    rintro (j | j)
    · exact (hD j).2
    · have h := interior_zeroSet_eq_empty (hc0 j)
      rw [interior_eq_empty_iff_dense_compl] at h
      have heq : f (Sum.inr j) = {x | eval x (c j) = 0}ᶜ := by
        ext v
        simp [f]
      rw [heq]
      exact h
  obtain ⟨v, hvB, hv⟩ :=
    (dense_iInter_of_isOpen hfo hfd).inter_open_nonempty B hBo ⟨v₀, mem_sqBall_self hε⟩
  rw [mem_iInter] at hv
  have hvV : ∀ j, v ∈ V j := fun j => by
    rcases hv (Sum.inl j) with h | h
    · exact interior_subset h
    · exact absurd (subset_closure hvB) h
  have hvc : ∀ j, eval v (c j) ≠ 0 := fun j => hv (Sum.inr j)
  -- the fibre of `S'` over `v` accumulates at `0` but does not contain it
  set Av := {w : Fin n → ℝ | Fin.append v w ∈ S'} with hAvdef
  have h0cl : (0 : Fin n → ℝ) ∈ closure Av := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (pow_pos hδ 2)
    obtain ⟨w, hw, hwn⟩ := hvV j
    refine ⟨w, hw, ?_⟩
    rw [dist_comm, dist_zero_right]
    calc ‖w‖ ≤ Real.sqrt (sqNorm w) := norm_le_sqrt_sqNorm w
      _ < Real.sqrt (δ ^ 2) :=
          Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (w i)) (hwn.trans hj)
      _ = δ := Real.sqrt_sq hδ.le
  have h0 : (0 : Fin n → ℝ) ∉ Av := hnotin v hvB
  have hinf : Av.Infinite := fun hfin => h0 (by rwa [hfin.isClosed.closure_eq] at h0cl)
  have hj : ∃ j, ((fun w : Fin n → ℝ => w j) '' Av).Infinite := by
    by_contra hcon
    simp only [not_exists, Set.not_infinite] at hcon
    apply hinf
    refine (Set.Finite.pi (t := fun j => (fun w : Fin n → ℝ => w j) '' Av) hcon).subset ?_
    intro w hw
    exact Set.mem_univ_pi.2 fun j => ⟨w, hw, rfl⟩
  obtain ⟨j, hj⟩ := hj
  refine hvc j (hc j v (Set.Infinite.mono ?_ hj))
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨Fin.append v w, hw, hG j v w⟩

end PNTF.Semialgebraic
