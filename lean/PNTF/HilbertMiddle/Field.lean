import Mathlib
import PNTF.HilbertMiddle.Line

/-!
# The two theorems over a general field

For a linear functional `Λ` on `K[x₁, x₂, x₃]` and `e : ℕ` put `J₋ = ann Λ e (e + 2)`,
`J₀ = ann Λ (e + 1) (e + 1)`, `J₊ = ann Λ (e + 2) e` and `T₋ = N e - dim J₋`,
`T₀ = N (e + 1) - dim J₀`, `T₊ = N (e + 2) - dim J₊`.

* `theoremA` (`K` infinite): if `T₊ = T₋` then `T₋ ≤ T₀`.
* `theoremB` (`K` algebraically closed): if `T₋ = T₀ = T₊ ≥ 1` then the forms in `J₀` have a
  common zero in `ℙ²(K)`.

All hypotheses are stated additively in `ℕ`.
-/

noncomputable section

open Module

open scoped Polynomial

namespace PNTF.HilbertMiddle

variable {K : Type*} [Field K]

/-! ### Existence of line data -/

namespace LineData

/-- Permute the coordinates of a `LineData`. -/
def reindex (D : LineData K) (σ : Equiv.Perm (Fin 3)) : LineData K where
  P := D.P ∘ σ
  Q := D.Q ∘ σ
  a := D.a ∘ σ
  b := D.b ∘ σ
  c := D.c ∘ σ
  aP := (Equiv.sum_comp σ (fun i => D.a i * D.P i)).trans D.aP
  aQ := (Equiv.sum_comp σ (fun i => D.a i * D.Q i)).trans D.aQ
  bP := (Equiv.sum_comp σ (fun i => D.b i * D.P i)).trans D.bP
  bQ := (Equiv.sum_comp σ (fun i => D.b i * D.Q i)).trans D.bQ
  cP := (Equiv.sum_comp σ (fun i => D.c i * D.P i)).trans D.cP
  cQ := (Equiv.sum_comp σ (fun i => D.c i * D.Q i)).trans D.cQ
  c_ne := by
    intro h
    apply D.c_ne
    ext i
    have h1 := congrFun h (σ.symm i)
    simpa using h1

lemma exists_of_P_zero_ne {P : Fin 3 → K} (h : P 0 ≠ 0) : ∃ D : LineData K, D.P = P := by
  have hinv : (P 0)⁻¹ * P 0 = 1 := inv_mul_cancel₀ h
  refine ⟨{ P := P,
            Q := ![0, 1, 0],
            a := ![(P 0)⁻¹, 0, 0],
            b := ![-(P 1) * (P 0)⁻¹, 1, 0],
            c := ![-(P 2) * (P 0)⁻¹, 0, 1],
            aP := ?_, aQ := ?_, bP := ?_, bQ := ?_, cP := ?_, cQ := ?_, c_ne := ?_ }, rfl⟩
  · rw [Fin.sum_univ_three]
    show (P 0)⁻¹ * P 0 + 0 * P 1 + 0 * P 2 = 1
    linear_combination hinv
  · rw [Fin.sum_univ_three]
    show (P 0)⁻¹ * 0 + 0 * 1 + 0 * 0 = (0 : K)
    ring
  · rw [Fin.sum_univ_three]
    show -(P 1) * (P 0)⁻¹ * P 0 + 1 * P 1 + 0 * P 2 = 0
    linear_combination (-(P 1)) * hinv
  · rw [Fin.sum_univ_three]
    show -(P 1) * (P 0)⁻¹ * 0 + 1 * 1 + 0 * 0 = (1 : K)
    ring
  · rw [Fin.sum_univ_three]
    show -(P 2) * (P 0)⁻¹ * P 0 + 0 * P 1 + 1 * P 2 = 0
    linear_combination (-(P 2)) * hinv
  · rw [Fin.sum_univ_three]
    show -(P 2) * (P 0)⁻¹ * 0 + 0 * 1 + 1 * 0 = (0 : K)
    ring
  · intro hc
    have h2 : (1 : K) = 0 := congrFun hc 2
    exact one_ne_zero h2

lemma exists_of_c_zero_ne {c : Fin 3 → K} (h : c 0 ≠ 0) : ∃ D : LineData K, D.c = c := by
  have hinv : (c 0)⁻¹ * c 0 = 1 := inv_mul_cancel₀ h
  refine ⟨{ P := ![-(c 1) * (c 0)⁻¹, 1, 0],
            Q := ![-(c 2) * (c 0)⁻¹, 0, 1],
            a := ![0, 1, 0],
            b := ![0, 0, 1],
            c := c,
            aP := ?_, aQ := ?_, bP := ?_, bQ := ?_, cP := ?_, cQ := ?_, c_ne := ?_ }, rfl⟩
  · rw [Fin.sum_univ_three]
    show 0 * (-(c 1) * (c 0)⁻¹) + 1 * 1 + 0 * 0 = (1 : K)
    ring
  · rw [Fin.sum_univ_three]
    show 0 * (-(c 2) * (c 0)⁻¹) + 1 * 0 + 0 * 1 = (0 : K)
    ring
  · rw [Fin.sum_univ_three]
    show 0 * (-(c 1) * (c 0)⁻¹) + 0 * 1 + 1 * 0 = (0 : K)
    ring
  · rw [Fin.sum_univ_three]
    show 0 * (-(c 2) * (c 0)⁻¹) + 0 * 0 + 1 * 1 = (1 : K)
    ring
  · rw [Fin.sum_univ_three]
    show c 0 * (-(c 1) * (c 0)⁻¹) + c 1 * 1 + c 2 * 0 = 0
    linear_combination (-(c 1)) * hinv
  · rw [Fin.sum_univ_three]
    show c 0 * (-(c 2) * (c 0)⁻¹) + c 1 * 0 + c 2 * 1 = 0
    linear_combination (-(c 2)) * hinv
  · intro hc
    apply h
    rw [hc]
    rfl

/-- Every nonzero point `P` can be completed to a `LineData`. -/
lemma exists_of_P {P : Fin 3 → K} (hP : P ≠ 0) : ∃ D : LineData K, D.P = P := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hP
  have hi' : (P ∘ Equiv.swap 0 i) 0 ≠ 0 := by simpa using hi
  obtain ⟨D, hD⟩ := exists_of_P_zero_ne hi'
  refine ⟨D.reindex (Equiv.swap 0 i), ?_⟩
  show D.P ∘ Equiv.swap 0 i = P
  rw [hD]
  ext j
  simp

/-- Every nonzero linear form `c` is the equation of the line of some `LineData`. -/
lemma exists_of_c {c : Fin 3 → K} (hc : c ≠ 0) : ∃ D : LineData K, D.c = c := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  have hi' : (c ∘ Equiv.swap 0 i) 0 ≠ 0 := by simpa using hi
  obtain ⟨D, hD⟩ := exists_of_c_zero_ne hi'
  refine ⟨D.reindex (Equiv.swap 0 i), ?_⟩
  show D.c ∘ Equiv.swap 0 i = c
  rw [hD]
  ext j
  simp

end LineData

/-! ### Theorem A -/

/-- **Theorem A.** Over an infinite field, if `T₊ = T₋` then `T₋ ≤ T₀`. -/
theorem theoremA [Infinite K] (Λ : MvPolynomial (Fin 3) K →ₗ[K] K) (e : ℕ)
    (hsymm : finrank K (ann Λ (e + 2) e) + N e = finrank K (ann Λ e (e + 2)) + N (e + 2)) :
    finrank K (ann Λ (e + 1) (e + 1)) + N e ≤ finrank K (ann Λ e (e + 2)) + N (e + 1) := by
  have hN1 : N (e + 1) = N e + (e + 2) := N_succ e
  have hN2 : N (e + 2) = N (e + 1) + (e + 3) := N_succ (e + 1)
  have hne : ann Λ (e + 2) e ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsymm
    omega
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨P, hP⟩ : ∃ P : Fin 3 → K, MvPolynomial.eval P f ≠ 0 := by
    by_contra hcon
    apply hf0
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    by_contra hx
    exact hcon ⟨x, hx⟩
  have hfhom : f.IsHomogeneous (e + 2) := hf.1
  have hP0 : P ≠ 0 := by
    rintro rfl
    apply hP
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    exact hfhom.coeff_eq_zero (by simp)
  obtain ⟨D, rfl⟩ := LineData.exists_of_P hP0
  have hVp : (ann Λ (e + 2) e).map D.ρ.toLinearMap ≤ Polynomial.degreeLT K (e + 3) :=
    D.map_ρ_le_degreeLT (ann_le _ _ _)
  have hV0 : (ann Λ (e + 1) (e + 1)).map D.ρ.toLinearMap ≤ Polynomial.degreeLT K (e + 2) :=
    D.map_ρ_le_degreeLT (ann_le _ _ _)
  have := Submodule.finiteDimensional_of_le hVp
  have hVp_ne : (ann Λ (e + 2) e).map D.ρ.toLinearMap ≠ ⊥ := by
    intro h
    have h1 : D.ρ.toLinearMap f ∈ (ann Λ (e + 2) e).map D.ρ.toLinearMap :=
      Submodule.mem_map_of_mem hf
    rw [h, Submodule.mem_bot] at h1
    have h2 : D.ρ f = 0 := h1
    apply hP
    rw [← (D.ρ_spec hf.1).2, h2, Polynomial.coeff_zero]
  have hr : finrank K ((ann Λ (e + 1) (e + 1)).map D.ρ.toLinearMap) + 1 ≤
      finrank K ((ann Λ (e + 2) e).map D.ρ.toLinearMap) := by
    by_cases h0 : (ann Λ (e + 1) (e + 1)).map D.ρ.toLinearMap = ⊥
    · rw [h0, finrank_bot]
      have h1 : finrank K ((ann Λ (e + 2) e).map D.ρ.toLinearMap) ≠ 0 := by
        rw [Ne, Submodule.finrank_eq_zero]
        exact hVp_ne
      omega
    · have h1 := finrank_lt_finrank_map_mulX_sup hV0 h0
      have h2 := Submodule.finrank_mono (D.C2 Λ e)
      omega
  have hC1 := D.C1 Λ e
  omega

/-! ### Theorem B -/

/-- Step 1: a line `ℓ = 0` and a form `u ∈ S_e ∖ J₋` with `ℓ u ∈ J₀`. -/
lemma exists_singular_line [IsAlgClosed K] (Λ : MvPolynomial (Fin 3) K →ₗ[K] K) (e n : ℕ)
    (hn : 1 ≤ n) (hm : finrank K (ann Λ e (e + 2)) + n = N e)
    (h0 : finrank K (ann Λ (e + 1) (e + 1)) + n = N (e + 1)) :
    ∃ c : Fin 3 → K, c ≠ 0 ∧ ∃ u ∈ Hk K e, u ∉ ann Λ e (e + 2) ∧
      linForm c * u ∈ ann Λ (e + 1) (e + 1) := by
  have hX : ∀ i : Fin 3, ∀ x ∈ Hk K e,
      LinearMap.mulLeft K (MvPolynomial.X i) x ∈ Hk K (e + 1) :=
    fun i x hx => mul_mem_Hk_succ (MvPolynomial.isHomogeneous_X K i) hx
  have hE : finrank K (↥(Hk K e) ⧸ (ann Λ e (e + 2)).comap (Hk K e).subtype) = n := by
    have h1 := Submodule.finrank_quotient_add_finrank ((ann Λ e (e + 2)).comap (Hk K e).subtype)
    rw [(Submodule.comapSubtypeEquivOfLe (ann_le Λ e (e + 2))).finrank_eq, finrank_Hk] at h1
    omega
  have hF : finrank K
      (↥(Hk K (e + 1)) ⧸ (ann Λ (e + 1) (e + 1)).comap (Hk K (e + 1)).subtype) = n := by
    have h1 := Submodule.finrank_quotient_add_finrank
      ((ann Λ (e + 1) (e + 1)).comap (Hk K (e + 1)).subtype)
    rw [(Submodule.comapSubtypeEquivOfLe (ann_le Λ (e + 1) (e + 1))).finrank_eq, finrank_Hk] at h1
    omega
  have hmul : ∀ i : Fin 3, ∀ x : ↥(Hk K e), (x : MvPolynomial (Fin 3) K) ∈ ann Λ e (e + 2) →
      MvPolynomial.X i * (x : MvPolynomial (Fin 3) K) ∈ ann Λ (e + 1) (e + 1) :=
    fun i x hx => mul_mem_ann (MvPolynomial.isHomogeneous_X K i) hx
  obtain ⟨α, β, hαβ, u, hu, hmem⟩ := exists_singular_pencil
    ((ann Λ e (e + 2)).comap (Hk K e).subtype)
    ((ann Λ (e + 1) (e + 1)).comap (Hk K (e + 1)).subtype)
    ((LinearMap.mulLeft K (MvPolynomial.X 0)).restrict (hX 0))
    ((LinearMap.mulLeft K (MvPolynomial.X 1)).restrict (hX 1))
    (fun x hx => hmul 0 x hx) (fun x hx => hmul 1 x hx) (hE.trans hF.symm) (by omega)
  refine ⟨![α, β, 0], ?_, (u : MvPolynomial (Fin 3) K), u.2, hu, ?_⟩
  · intro hc
    have h1 : α = 0 := congrFun hc 0
    have h2 : β = 0 := congrFun hc 1
    rcases hαβ with h | h
    · exact h h1
    · exact h h2
  · have h3 : linForm ![α, β, 0] * (u : MvPolynomial (Fin 3) K) =
        α • (MvPolynomial.X 0 * (u : MvPolynomial (Fin 3) K)) +
          β • (MvPolynomial.X 1 * (u : MvPolynomial (Fin 3) K)) := by
      rw [linForm, Fin.sum_univ_three]
      show (MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 +
        MvPolynomial.C 0 * MvPolynomial.X 2) * (u : MvPolynomial (Fin 3) K) = _
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_zero]
      ring
    rw [h3]
    exact hmem

/-- **Theorem B.** Over an algebraically closed field, if `T₋ = T₀ = T₊ = n ≥ 1` then the forms
in `J₀ = ann Λ (e + 1) (e + 1)` have a common zero in the projective plane. -/
theorem theoremB [IsAlgClosed K] (Λ : MvPolynomial (Fin 3) K →ₗ[K] K) (e n : ℕ) (hn : 1 ≤ n)
    (hm : finrank K (ann Λ e (e + 2)) + n = N e)
    (h0 : finrank K (ann Λ (e + 1) (e + 1)) + n = N (e + 1))
    (hp : finrank K (ann Λ (e + 2) e) + n = N (e + 2)) :
    ∃ z : Fin 3 → K, z ≠ 0 ∧ ∀ f ∈ ann Λ (e + 1) (e + 1), MvPolynomial.eval z f = 0 := by
  have hN1 : N (e + 1) = N e + (e + 2) := N_succ e
  have hN2 : N (e + 2) = N (e + 1) + (e + 3) := N_succ (e + 1)
  obtain ⟨c, hc, u, hu, huJ, hℓu⟩ := exists_singular_line Λ e n hn hm h0
  obtain ⟨D, rfl⟩ := LineData.exists_of_c hc
  obtain ⟨V, hVdef⟩ : ∃ V, V = (ann Λ (e + 1) (e + 1)).map D.ρ.toLinearMap := ⟨_, rfl⟩
  have hVdeg : V ≤ Polynomial.degreeLT K (e + 2) := by
    rw [hVdef]
    exact D.map_ρ_le_degreeLT (ann_le _ _ _)
  have hVp : (ann Λ (e + 2) e).map D.ρ.toLinearMap ≤ Polynomial.degreeLT K (e + 3) :=
    D.map_ρ_le_degreeLT (ann_le _ _ _)
  have := Submodule.finiteDimensional_of_le hVp
  have hmemV : ∀ f ∈ ann Λ (e + 1) (e + 1), D.ρ f ∈ V := fun f hf => by
    rw [hVdef]
    exact Submodule.mem_map_of_mem hf
  have hVne : V ≠ Polynomial.degreeLT K (e + 2) := by
    intro hV
    have h1 := D.finrank_map_ρ_add (ann_le Λ (e + 1) (e + 1))
    rw [← hVdef, hV, finrank_degreeLT] at h1
    have hle : ann Λ e (e + 2) ≤
        Hk K e ⊓ (ann Λ (e + 1) (e + 1)).comap (LinearMap.mulLeft K (linForm D.c)) :=
      fun x hx => ⟨hx.1, show linForm D.c * x ∈ ann Λ (e + 1) (e + 1) from
        mul_mem_ann (linForm_mem D.c) hx⟩
    have : FiniteDimensional K
        ↥(Hk K e ⊓ (ann Λ (e + 1) (e + 1)).comap (LinearMap.mulLeft K (linForm D.c))) :=
      Submodule.finiteDimensional_of_le inf_le_left
    have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
    apply huJ
    rw [heq]
    exact ⟨hu, hℓu⟩
  have hC1 := D.C1 Λ e
  have hC2 := Submodule.finrank_mono (D.C2 Λ e)
  rw [← hVdef] at hC1 hC2
  have hgrow : finrank K ↥(V.map (mulX K) ⊔ V) ≤ finrank K V + 1 := by omega
  by_cases hV0 : V = ⊥
  · refine ⟨D.P, D.P_ne_zero, fun f hf => ?_⟩
    have h1 : D.ρ f = 0 := by
      have h2 := hmemV f hf
      rwa [hV0, Submodule.mem_bot] at h2
    rw [← (D.ρ_spec hf.1).2, h1, Polynomial.coeff_zero]
  · rcases binary_lemma (e + 1) V hVdeg hV0 hVne hgrow with ⟨t, ht⟩ | hd
    · refine ⟨fun i => t * D.P i + D.Q i, ?_, fun f hf => ?_⟩
      · intro hz
        have h1 : ∑ i, D.b i * (t * D.P i + D.Q i) =
            t * ∑ i, D.b i * D.P i + ∑ i, D.b i * D.Q i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        have h2 : ∑ i, D.b i * (t * D.P i + D.Q i) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have h3 : t * D.P i + D.Q i = 0 := congrFun hz i
            rw [h3, mul_zero]
        rw [h2, D.bP, D.bQ, mul_zero, zero_add] at h1
        exact zero_ne_one h1
      · rw [← D.eval_ρ]
        exact ht _ (hmemV f hf)
    · refine ⟨D.P, D.P_ne_zero, fun f hf => ?_⟩
      rw [← (D.ρ_spec hf.1).2]
      exact mem_degreeLT_iff_coeff.mp (hd _ (hmemV f hf)) (e + 1) le_rfl

end PNTF.HilbertMiddle
