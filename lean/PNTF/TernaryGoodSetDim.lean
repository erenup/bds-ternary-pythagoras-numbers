import PNTF.TernaryGoodSet
import PNTF.SemialgebraicDim
import PNTF.RealAlgebraic.Dimension
import PNTF.RealAlgebraic.Sard

/-!
# The good set on the boundary, by the dimension count

The dimension-count version of the selection of good boundary points: if `Sq ≠ Σ` there is an open
semialgebraic `O ⊆ int Σ` avoiding the closure of the thin part of `Sq` such that
`G = ∂(int Sq) ∩ O` is semialgebraic, nonempty, of dimension `n - 1`, and every representation of
every point of `G` has differential of rank `n - 1` (`exists_goodSet`).

This route uses the dimension theorems and the semialgebraic Sard theorem of
`PNTF/RealAlgebraic/`. The main theorem does not use it: it goes through
`PNTF/TernaryGoodChart.lean`, which only needs the projection theorem.

FORMALIZATION NOTE: not statements of the paper.
-/

noncomputable section

open MvPolynomial Set PNTF.Semialgebraic PNTF.PolyMap
open PNTF.TernarySumSqDraft PNTF.BoundarySecondOrderDraft PNTF.BoundaryNearestPointDraft
  PNTF.BoundaryNormalDraft PNTF.BoundaryIndexDraft

namespace PNTF.Ternary

lemma dim_critVal_le {d m n : ℕ} (b : Module.Basis (Fin m) ℝ (Sk d))
    (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ)) (k : ℕ) : dim (critVal b e k) ≤ k := by
  obtain ⟨N, F, L, hF, hD⟩ := tgr_polyMap b e
  refine le_trans (dim_mono ?_) (dim_image_finrank_range_le F k)
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨L.symm u, ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq] at hu ⊢
    rw [hD, ContinuousLinearEquiv.apply_symm_apply]
    exact hu
  · rw [hF, ContinuousLinearEquiv.apply_symm_apply]

/-! ### The good set -/

/-- A value below `k + 1` in `WithBot ℕ` is at most `k`. -/
lemma tgx_le_of_lt_succ {a : WithBot ℕ} {k : ℕ} (h : a < ((k + 1 : ℕ) : WithBot ℕ)) :
    a ≤ ((k : ℕ) : WithBot ℕ) := by
  induction a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe j =>
    rw [Nat.cast_withBot] at h ⊢
    exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp h))

/-- A subset of `ℝ^{k+1}` with empty interior has dimension at most `k`. -/
lemma tgx_dim_le_of_interior_empty {k : ℕ} {S : Set (Fin (k + 1) → ℝ)} (h : interior S = ∅) :
    dim S ≤ ((k : ℕ) : WithBot ℕ) := by
  apply tgx_le_of_lt_succ
  refine lt_of_le_of_ne (dim_le S) ?_
  intro h'
  have := (dim_eq_iff_interior_nonempty S).mp h'
  rw [h] at this
  exact Set.not_nonempty_empty this

/-- Pointwise rank: at a value `B(u, u)` outside the interior of the square image and outside the
critical values of rank `≤ k`, the rank of `B(u, ·)` is `k + 1` (ambient dimension `k + 2`). -/
lemma tgx_rank {d m k : ℕ} (b : Module.Basis (Fin m) ℝ (Sk d))
    (e : Sk (2 * d) ≃ₗ[ℝ] (Fin (k + 1 + 1) → ℝ)) (u : Fin (d + 1) → Fin m → ℝ)
    (hnot : coordinateTupleProduct b e (d + 1) u u ∉ interior (squareImage e))
    (hC : coordinateTupleProduct b e (d + 1) u u ∉ critVal b e k) :
    Module.finrank ℝ (LinearMap.range
      ((coordinateTupleProduct b e (d + 1) u : (Fin (d + 1) → Fin m → ℝ) →L[ℝ]
        (Fin (k + 1 + 1) → ℝ)) : (Fin (d + 1) → Fin m → ℝ) →ₗ[ℝ] (Fin (k + 1 + 1) → ℝ))) + 1 =
      k + 1 + 1 := by
  set L : (Fin (d + 1) → Fin m → ℝ) →ₗ[ℝ] (Fin (k + 1 + 1) → ℝ) :=
    ((coordinateTupleProduct b e (d + 1) u : (Fin (d + 1) → Fin m → ℝ) →L[ℝ]
      (Fin (k + 1 + 1) → ℝ)) : (Fin (d + 1) → Fin m → ℝ) →ₗ[ℝ] (Fin (k + 1 + 1) → ℝ)) with hL
  have hle : Module.finrank ℝ (LinearMap.range L) ≤ k + 1 + 1 := by
    have := Submodule.finrank_le (LinearMap.range L)
    rwa [Module.finrank_fin_fun] at this
  have hne : Module.finrank ℝ (LinearMap.range L) ≠ k + 1 + 1 := by
    intro heq
    have htop : LinearMap.range L = ⊤ :=
      Submodule.eq_top_of_finrank_eq (heq.trans (Module.finrank_fin_fun ℝ).symm)
    have hsurj : Function.Surjective (coordinateTupleProduct b e (d + 1) u) :=
      LinearMap.range_eq_top.mp htop
    have hmem := QuadraticOpen.mem_interior_range_of_surjective
      (coordinateTupleProduct b e (d + 1)) (coordinateTupleProduct_symm b e) u hsurj
    rw [range_coordinate_square] at hmem
    exact hnot hmem
  have hge : ¬ Module.finrank ℝ (LinearMap.range L) ≤ k := fun hk => hC ⟨u, hk, rfl⟩
  omega

/-- **The good set** on the main boundary of the sums of `d + 1` squares. -/
theorem exists_goodSet {d m n : ℕ} (hd : 2 ≤ d)
    (b : Module.Basis (Fin m) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] (Fin n → ℝ))
    (hbad : ∃ f ∈ sosCone d, ¬ IsSumSqLen d (d + 1) f) :
    ∃ O : Set (Fin n → ℝ), IsOpen O ∧ IsSemialgebraic O ∧
      O ⊆ interior (sosConeCoordinates e) ∧
      Disjoint O (closure (thinPart (squareImage e))) ∧
      IsSemialgebraic (frontier (interior (squareImage e)) ∩ O) ∧
      (frontier (interior (squareImage e)) ∩ O).Nonempty ∧
      dim (frontier (interior (squareImage e)) ∩ O) = ((n - 1 : ℕ) : WithBot ℕ) ∧
      ∀ p ∈ frontier (interior (squareImage e)) ∩ O, ∀ h : Fin (d + 1) → Sk d,
        e (tupleProduct d (d + 1) h h) = p →
        Module.finrank ℝ (LinearMap.range (fderiv ℝ
          (fun u => coordinateTupleProduct b e (d + 1) u u)
          (fun i => b.equivFun (h i))).toLinearMap) + 1 = n := by
  -- `n = dim S_{2d} ≥ 2`
  have hn2 : 2 ≤ n := by
    have h1 : Module.finrank ℝ (Sk (2 * d)) = n := by
      rw [e.finrank_eq, Module.finrank_fin_fun]
    rw [← h1, finrank_Sk, Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 1 := ⟨n - 2, by omega⟩
  have hSqs : IsSemialgebraic (squareImage e) := isSemialgebraic_squareImage e
  have hSqc : IsClosed (squareImage e) := isClosed_squareImage e
  have hSigs : IsSemialgebraic (sosConeCoordinates e) := isSemialgebraic_sosConeCoordinates e
  have hSigc : Convex ℝ (sosConeCoordinates e) := convex_sosConeCoordinates e
  have hSqSig : squareImage e ⊆ sosConeCoordinates e := squareImage_subset_sosConeCoordinates e
  have hint : (interior (squareImage e)).Nonempty := interior_squareImage_nonempty hd e
  set Sq := squareImage e with hSq
  set Sig := sosConeCoordinates e with hSig
  set T := thinPart Sq with hTdef
  set C := critVal b e k with hCdef
  set M := frontier (interior Sq) with hMdef
  -- semialgebraicity
  have hTs : IsSemialgebraic T := by
    rw [hTdef, thinPart, Set.sdiff_eq]
    exact hSqs.inter hSqs.interior.closure.compl
  have hCs : IsSemialgebraic C := isSemialgebraic_critVal b e k
  have hMs : IsSemialgebraic M := by
    rw [hMdef, isOpen_interior.frontier_eq, Set.sdiff_eq]
    exact hSqs.interior.closure.inter hSqs.interior.compl
  have hOs : IsSemialgebraic (interior Sig \ (closure T ∪ closure C)) := by
    rw [Set.sdiff_eq]
    exact hSigs.interior.inter (hTs.closure.union hCs.closure).compl
  set O := interior Sig \ (closure T ∪ closure C) with hOdef
  have hMOs : IsSemialgebraic (M ∩ O) := hMs.inter hOs
  have hpO : ∀ p ∈ O, p ∉ closure T ∧ p ∉ closure C := by
    intro p hp
    rw [hOdef, Set.mem_sdiff, Set.mem_union, not_or] at hp
    exact hp.2
  -- the frontier of an open set has empty interior
  have hintM : interior M = ∅ := by
    rw [hMdef, ← frontier_compl]
    exact interior_frontier isOpen_interior.isClosed_compl
  -- lower bound on `M ∩ int Σ`
  have hin : (interior (closure (interior Sq)) ∩ interior Sig).Nonempty := by
    obtain ⟨p, hp⟩ := hint
    exact ⟨p, interior_maximal subset_closure isOpen_interior hp, interior_mono hSqSig hp⟩
  have hSigne : (interior Sig).Nonempty := hin.mono inter_subset_right
  have hout : (interior Sig \ closure (interior Sq)).Nonempty := by
    by_contra hne
    have hsub : interior Sig ⊆ Sq := by
      intro y hy
      by_contra hyS
      exact hne ⟨y, hy, fun hy' => hyS (closure_minimal interior_subset hSqc hy')⟩
    have hcl : closure (interior Sig) = closure Sig :=
      hSigc.closure_interior_eq_closure_of_nonempty_interior hSigne
    have h1 : Sig ⊆ Sq := calc
      Sig ⊆ closure Sig := subset_closure
      _ = closure (interior Sig) := hcl.symm
      _ ⊆ Sq := closure_minimal hsub hSqc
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
  have hlow : ((k + 1 : ℕ) : WithBot ℕ) ≤ dim (M ∩ interior Sig) :=
    (le_dim_frontier_inter (k := k + 1) (S := closure (interior Sq)) (U := interior Sig)
      isClosed_closure isOpen_interior hSigc.interior hin hout).trans
      (dim_mono (inter_subset_inter_left _ frontier_closure_subset))
  -- the two small pieces
  have hTMs : IsSemialgebraic (closure T ∩ M) := hTs.closure.inter hMs
  have hdimT : dim (closure T ∩ M) ≤ ((k : ℕ) : WithBot ℕ) := by
    rcases T.eq_empty_or_nonempty with hT0 | hT0
    · rw [hT0, closure_empty, empty_inter, sad_dim_empty]
      exact bot_le
    · have h1 := dim_closure_diff_lt hTs hT0
      have h2 : dim T ≤ ((k + 1 : ℕ) : WithBot ℕ) :=
        tgx_dim_le_of_interior_empty (interior_thinPart_eq_empty Sq)
      exact (dim_mono (closure_thinPart_inter_frontier_subset Sq)).trans
        (tgx_le_of_lt_succ (h1.trans_le h2))
  have hdimC : dim (closure C) ≤ ((k : ℕ) : WithBot ℕ) := by
    rw [dim_closure hCs]
    exact dim_critVal_le b e k
  have hcover : M ∩ interior Sig ⊆ (M ∩ O) ∪ ((closure T ∩ M) ∪ closure C) := by
    rintro x ⟨hxM, hxS⟩
    by_cases hxT : x ∈ closure T
    · exact Or.inr (Or.inl ⟨hxT, hxM⟩)
    by_cases hxC : x ∈ closure C
    · exact Or.inr (Or.inr hxC)
    refine Or.inl ⟨hxM, ?_⟩
    rw [hOdef]
    exact ⟨hxS, fun hx => hx.elim hxT hxC⟩
  have hlowMO : ((k + 1 : ℕ) : WithBot ℕ) ≤ dim (M ∩ O) := by
    have h := hlow.trans (dim_mono hcover)
    rw [dim_union hMOs (hTMs.union hCs.closure), dim_union hTMs hCs.closure] at h
    rcases le_max_iff.mp h with h' | h'
    · exact h'
    · exfalso
      have h'' := h'.trans (max_le hdimT hdimC)
      have : ¬ (k + 1 ≤ k) := by omega
      exact this (by exact_mod_cast h'')
  -- upper bound
  have hintMO : interior (M ∩ O) = ∅ := by
    have := interior_mono (inter_subset_left : M ∩ O ⊆ M)
    rw [hintM] at this
    exact subset_empty_iff.mp this
  have hdimMO : dim (M ∩ O) = ((k + 1 : ℕ) : WithBot ℕ) :=
    le_antisymm (tgx_dim_le_of_interior_empty hintMO) hlowMO
  refine ⟨O, isOpen_interior.sdiff (isClosed_closure.union isClosed_closure), hOs,
    sdiff_subset, ?_, hMOs, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun x hx hxT => (hpO x hx).1 hxT
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, sad_dim_empty, Nat.cast_withBot] at hdimMO
    exact WithBot.bot_ne_coe hdimMO
  · rw [show k + 1 + 1 - 1 = k + 1 from rfl]
    exact hdimMO
  · rintro p ⟨hpM, hpO'⟩ h hph
    rw [finrank_range_fderiv_eq]
    have hBuu : coordinateTupleProduct b e (d + 1) (fun i => b.equivFun (h i))
        (fun i => b.equivFun (h i)) = p := by
      rw [coordinateTupleProduct_apply]
      simp only [LinearEquiv.symm_apply_apply]
      exact hph
    apply tgx_rank b e
    · rw [hBuu]
      exact (frontier_interior_subset_diff Sq hSqc hpM).2
    · rw [hBuu]
      intro hpC
      exact (hpO p hpO').2 (subset_closure hpC)

end PNTF.Ternary
