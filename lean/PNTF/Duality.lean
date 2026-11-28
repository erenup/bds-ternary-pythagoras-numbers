import PNTF.Apolar

/-!
# Gorenstein duality for `A = S/J`

§1 of the paper: for `0 ≤ i ≤ 2d` the pairing `S_i × S_{2d-i} → ℝ, (f, g) ↦ L(fg)` descends to a
perfect pairing `A_i × A_{2d-i} → ℝ`; consequently `T(i) = T(2d - i)`.

* `PNTF.pairAe L e he`: the induced pairing `A_e × A_{2d-e} → ℝ` for `e ≤ 2d`.
* `PNTF.pairAe_left_nondegenerate`, `PNTF.pairAe_right_nondegenerate`: it is perfect.
* `PNTF.finrank_A_eq`: `dim A_e = dim A_{2d-e}`.
* `PNTF.T_symm`: `T(i) = T(2d - i)` for every integer `i`.
-/

noncomputable section

open MvPolynomial

namespace PNTF

variable {d : ℕ}

/-- For `e > 2d`, `J_e = S_e`. -/
lemma J_eq_top_of_lt {L : Functional d} {e : ℕ} (he : 2 * d < e) : J L e = ⊤ :=
  eq_top_iff.mpr fun _ _ => mem_J.mpr fun h => absurd h (by omega)

/-- For `e > 2d`, `A_e = 0`. -/
lemma finrank_A_of_lt {L : Functional d} {e : ℕ} (he : 2 * d < e) :
    Module.finrank ℝ (A L e) = 0 := by
  have : Subsingleton (A L e) :=
    Submodule.Quotient.subsingleton_iff.mpr (J_eq_top_of_lt he)
  exact Module.finrank_zero_of_subsingleton

lemma pair_eq_zero_of_mem_J_left {L : Functional d} {e : ℕ} (he : e ≤ 2 * d) {f : Sk e}
    (hf : f ∈ J L e) (g : Sk (2 * d - e)) : pair L e (2 * d - e) f g = 0 :=
  hf he g g.2

lemma pair_eq_zero_of_mem_J_right {L : Functional d} {e : ℕ} (he : e ≤ 2 * d) (f : Sk e)
    {g : Sk (2 * d - e)} (hg : g ∈ J L (2 * d - e)) : pair L e (2 * d - e) f g = 0 := by
  have hf : (f : S) ∈ Sk (2 * d - (2 * d - e)) := by
    rw [show 2 * d - (2 * d - e) = e by omega]
    exact f.2
  rw [pair_apply, mul_comm]
  exact hg (by omega) _ hf

/-- The pairing `A_e × A_{2d-e} → ℝ` induced by `L`, for `e ≤ 2d`. -/
def pairAe (L : Functional d) (e : ℕ) (he : e ≤ 2 * d) :
    A L e →ₗ[ℝ] A L (2 * d - e) →ₗ[ℝ] ℝ :=
  let p₁ : A L e →ₗ[ℝ] Sk (2 * d - e) →ₗ[ℝ] ℝ :=
    (J L e).liftQ (pair L e (2 * d - e)) fun f hf => by
      ext g
      exact pair_eq_zero_of_mem_J_left he hf g
  ((J L (2 * d - e)).liftQ p₁.flip fun g hg => by
    ext f
    exact pair_eq_zero_of_mem_J_right he f hg).flip

@[simp] lemma pairAe_mk (L : Functional d) {e : ℕ} (he : e ≤ 2 * d) (f : Sk e)
    (g : Sk (2 * d - e)) :
    pairAe L e he (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) = pair L e (2 * d - e) f g :=
  rfl

variable {L : Functional d} {e : ℕ} (he : e ≤ 2 * d)

include he in
/-- The pairing `A_e × A_{2d-e} → ℝ` is nondegenerate on the left. -/
lemma pairAe_left_nondegenerate (x : A L e) (hx : ∀ y, pairAe L e he x y = 0) : x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    rw [Submodule.Quotient.mk_eq_zero]
    intro _ g hg
    simpa using hx (Submodule.Quotient.mk ⟨g, hg⟩)

include he in
/-- The pairing `A_e × A_{2d-e} → ℝ` is nondegenerate on the right. -/
lemma pairAe_right_nondegenerate (y : A L (2 * d - e)) (hy : ∀ x, pairAe L e he x y = 0) :
    y = 0 := by
  induction y using Submodule.Quotient.induction_on with
  | H g =>
    rw [Submodule.Quotient.mk_eq_zero]
    intro _ f hf
    rw [show 2 * d - (2 * d - e) = e by omega] at hf
    have := hy (Submodule.Quotient.mk ⟨f, hf⟩)
    rw [pairAe_mk, pair_apply, mul_comm] at this
    exact this

include he in
/-- `dim A_e = dim A_{2d-e}` for `e ≤ 2d`. -/
theorem finrank_A_eq : Module.finrank ℝ (A L e) = Module.finrank ℝ (A L (2 * d - e)) := by
  apply le_antisymm
  · have hinj : Function.Injective (pairAe L e he) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      exact pairAe_left_nondegenerate he x fun y => by simp [hx]
    calc Module.finrank ℝ (A L e)
        ≤ Module.finrank ℝ (Module.Dual ℝ (A L (2 * d - e))) :=
          LinearMap.finrank_le_finrank_of_injective hinj
      _ = Module.finrank ℝ (A L (2 * d - e)) := Subspace.dual_finrank_eq
  · have hinj : Function.Injective (pairAe L e he).flip := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro y hy
      exact pairAe_right_nondegenerate he y fun x => by
        simpa using LinearMap.congr_fun hy x
    calc Module.finrank ℝ (A L (2 * d - e))
        ≤ Module.finrank ℝ (Module.Dual ℝ (A L e)) :=
          LinearMap.finrank_le_finrank_of_injective hinj
      _ = Module.finrank ℝ (A L e) := Subspace.dual_finrank_eq

omit he in
/-- Symmetry of the Hilbert function: `T(i) = T(2d - i)` for every integer `i`. -/
theorem T_symm (L : Functional d) (i : ℤ) : T L i = T L (2 * d - i) := by
  unfold T
  by_cases h1 : i < 0
  · have h2 : ¬ (2 * (d : ℤ) - i < 0) := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [finrank_A_of_lt (show 2 * d < (2 * (d : ℤ) - i).toNat by omega)]
    simp
  by_cases h2 : 2 * (d : ℤ) - i < 0
  · simp only [h1, h2, ↓reduceIte]
    rw [finrank_A_of_lt (show 2 * d < i.toNat by omega)]
    simp
  simp only [h1, h2, ↓reduceIte]
  have he : i.toNat ≤ 2 * d := by omega
  rw [show (2 * (d : ℤ) - i).toNat = 2 * d - i.toNat by omega, finrank_A_eq he]

end PNTF
