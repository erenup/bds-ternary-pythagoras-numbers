import PNTF.FourfoldPairing

/-!
# F1: the boundary data, first consequences

`Q_Λ` is indefinite, the `h_k` are linearly independent, `K R₁ = ker Λ`, `r ≤ 11 - r₀` and `r ≥ 2`.
The independence of the `h_k` is proved without the paper's "rotation": a dependence `∑ c_k h_k = 0`
gives the syzygies `(c_k b)_k`, hence `Λ(b²) ≤ 0` for every `b`.
-/

noncomputable section

open MvPolynomial Matrix

namespace PNTF.Fourfold

namespace BoundaryDataX

variable (B : BoundaryDataX)

lemma Λ_mul_h (k : Fin B.r₀) (b : R1) : B.Λ (mul (B.h k) b) = 0 := by
  have : mul (B.h k) b ∈ LinearMap.ker B.Λ := by
    rw [B.ker_eq]; exact Submodule.subset_span ⟨k, b, rfl⟩
  exact this

lemma Λ_P : B.Λ (∑ k, mul (B.h k) (B.h k)) = 0 := by
  rw [map_sum]; exact Finset.sum_eq_zero fun k _ => B.Λ_mul_h k _

lemma Λ_mul_Kker {k : R1} (hk : k ∈ Kker B.Λ) (b : R1) : B.Λ (mul k b) = 0 := by
  have h : QL B.Λ k = 0 := hk
  have := congrArg (fun φ => φ b) h
  simpa [QL] using this

lemma Λ_mul_Kker' {k : R1} (hk : k ∈ Kker B.Λ) (b : R1) : B.Λ (mul b k) = 0 := by
  rw [mul_symm]; exact B.Λ_mul_Kker hk b

lemma Λ_sos_nonneg (H : ∀ b, 0 ≤ B.Λ (mul b b)) {f : R2} (hf : f ∈ sosCone) : 0 ≤ B.Λ f := by
  obtain ⟨r, g, rfl⟩ := hf
  rw [map_sum]; exact Finset.sum_nonneg fun i _ => H _

lemma Λ_sos_nonpos (H : ∀ b, B.Λ (mul b b) ≤ 0) {f : R2} (hf : f ∈ sosCone) : B.Λ f ≤ 0 := by
  obtain ⟨r, g, rfl⟩ := hf
  rw [map_sum]; exact Finset.sum_nonpos fun i _ => H _

theorem exists_neg_and_pos : (∃ b, B.Λ (mul b b) < 0) ∧ ∃ b, 0 < B.Λ (mul b b) := by
  constructor
  · by_contra hc
    have H : ∀ b, 0 ≤ B.Λ (mul b b) := fun b => not_lt.1 fun h => hc ⟨b, h⟩
    apply B.Λ_ne_zero
    have key : ∀ f : R2, 0 ≤ B.Λ f := by
      intro f
      obtain ⟨ε, hε, hm⟩ := B.interior f
      have := B.Λ_sos_nonneg H hm
      rw [map_add, B.Λ_P, map_smul, zero_add, smul_eq_mul] at this
      exact nonneg_of_mul_nonneg_right this hε
    refine LinearMap.ext fun f => ?_
    have h1 := key f
    have h2 := key (-f)
    rw [map_neg] at h2
    simp only [LinearMap.zero_apply]
    linarith
  · by_contra hc
    have H : ∀ b, B.Λ (mul b b) ≤ 0 := fun b => not_lt.1 fun h => hc ⟨b, h⟩
    apply B.Λ_ne_zero
    have key : ∀ f : R2, B.Λ f ≤ 0 := by
      intro f
      obtain ⟨ε, hε, hm⟩ := B.interior f
      have := B.Λ_sos_nonpos H hm
      rw [map_add, B.Λ_P, map_smul, zero_add, smul_eq_mul] at this
      exact nonpos_of_mul_nonpos_right this hε
    refine LinearMap.ext fun f => ?_
    have h1 := key f
    have h2 := key (-f)
    rw [map_neg] at h2
    simp only [LinearMap.zero_apply]
    linarith

theorem linearIndependent_h : LinearIndependent ℝ B.h := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ := hne
  have H : ∀ b, B.Λ (mul b b) ≤ 0 := by
    intro b
    have hsyz : ∑ k, mul (c k • b) (B.h k) = 0 := by
      have : ∑ k, mul (c k • b) (B.h k) = mul b (∑ k, c k • B.h k) := by
        simp [map_sum, map_smul, LinearMap.smul_apply]
      rw [this, hc, map_zero]
    have h2 := B.syz_nonpos _ hsyz
    have : ∑ k, mul (c k • b) (c k • b) = (∑ k, c k * c k) • mul b b := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]
    rw [this, map_smul, smul_eq_mul] at h2
    have hpos : 0 < ∑ k, c k * c k :=
      lt_of_lt_of_le (mul_self_pos.2 hi)
        (Finset.single_le_sum (f := fun k => c k * c k) (fun k _ => mul_self_nonneg _)
          (Finset.mem_univ i))
    exact nonpos_of_mul_nonpos_right h2 hpos
  obtain ⟨b, hb⟩ := B.exists_neg_and_pos.2
  linarith [H b]

theorem ker_eq_span_Kker :
    LinearMap.ker B.Λ = Submodule.span ℝ {f | ∃ k ∈ Kker B.Λ, ∃ b, f = mul k b} := by
  apply le_antisymm
  · rw [B.ker_eq]
    apply Submodule.span_mono
    rintro f ⟨k, b, rfl⟩
    refine ⟨B.h k, ?_, b, rfl⟩
    show QL B.Λ (B.h k) = 0
    refine LinearMap.ext fun b' => ?_
    simpa [QL] using B.Λ_mul_h k b'
  · rw [Submodule.span_le]
    rintro f ⟨k, hk, b, rfl⟩
    exact B.Λ_mul_Kker hk b

theorem finrank_V_add_le : Module.finrank ℝ (Vsub B.Λ) + B.r₀ ≤ 11 := by
  have : FiniteDimensional ℝ R1 := Module.finite_of_finrank_pos (by rw [finrank_R1]; norm_num)
  have hle : Submodule.span ℝ (Set.range B.h) ≤ Kker B.Λ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    show QL B.Λ (B.h k) = 0
    refine LinearMap.ext fun b' => ?_
    simpa [QL] using B.Λ_mul_h k b'
  have h1 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card B.linearIndependent_h, Fintype.card_fin] at h1
  have := finrank_Vsub_add_finrank_Kker B.Λ
  omega

theorem two_le_finrank_V : 2 ≤ Module.finrank ℝ (Vsub B.Λ) := by
  have : FiniteDimensional ℝ R1 := Module.finite_of_finrank_pos (by rw [finrank_R1]; norm_num)
  by_contra hlt
  push Not at hlt
  have h11 := finrank_Vsub_add_finrank_Kker B.Λ
  obtain ⟨p, hp⟩ := Submodule.exists_isCompl (Kker B.Λ)
  have hpk := Submodule.finrank_add_eq_of_isCompl hp.symm
  rw [finrank_R1] at hpk
  have hp1 : Module.finrank ℝ p ≤ 1 := by omega
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hp1
  have hdec : ∀ b : R1, ∃ k ∈ Kker B.Λ, ∃ t : ℝ, b = k + t • (v : R1) := by
    intro b
    have : b ∈ Kker B.Λ ⊔ p := by rw [hp.sup_eq_top]; trivial
    obtain ⟨k, hk, q, hq, rfl⟩ := Submodule.mem_sup.1 this
    obtain ⟨t, ht⟩ := hv ⟨q, hq⟩
    exact ⟨k, hk, t, by rw [← Subtype.coe_mk q hq, ← ht]; rfl⟩
  have hsq : ∀ b, ∃ t : ℝ, B.Λ (mul b b) = t ^ 2 * B.Λ (mul (v : R1) (v : R1)) := by
    intro b
    obtain ⟨k, hk, t, rfl⟩ := hdec b
    refine ⟨t, ?_⟩
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      B.Λ_mul_Kker hk, B.Λ_mul_Kker' hk]
    ring
  obtain ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩ := B.exists_neg_and_pos
  obtain ⟨t1, h1⟩ := hsq b1
  obtain ⟨t2, h2⟩ := hsq b2
  rcases lt_trichotomy (B.Λ (mul (v : R1) (v : R1))) 0 with h | h | h
  · nlinarith [sq_nonneg t2]
  · rw [h] at h1; simp at h1; linarith
  · nlinarith [sq_nonneg t1]

end BoundaryDataX

end PNTF.Fourfold
