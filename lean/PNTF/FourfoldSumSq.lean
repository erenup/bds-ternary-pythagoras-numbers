import PNTF.FourfoldF2

/-!
# The sum-of-squares maps `Φ_r` of the model four-fold (§4.1)

`Φ_r : R₁^r → R₂`, `Φ_r(h) = ∑ hₖ²`, `S_r = im Φ_r` (§4.1). This file collects the algebraic facts
about `Φ_r` used in §4.1:

* `eq_zero_of_forall_evalR1`: the real points of `X` separate `R₁`;
* `eq_zero_of_sum_mul_self_eq_zero`: `Φ_r(h) = 0` only for `h = 0` (with
  `PNTF/HomogeneousProper.lean`, this makes `Φ_r` proper and `S_r` closed);
* `isSumSqLen_48`: Carathéodory, `Σ_X = S₄₈`, so `py(X)` is finite;
* `exists_surjective_differential`: an explicit seven-tuple has a surjective differential
  `a ↦ 2 ∑ hₖ aₖ`, so `S₇` has interior points.

The separation and the differential are proved by exact certificates (evaluation at finitely many
rational points of `X`).
-/

noncomputable section

open MvPolynomial

namespace PNTF.Fourfold

lemma ss_evalR1_uxy (z : Fin 3 ⊕ Fin 4 → ℝ) (hz : eval z q = 0) (i : Fin 3) (j : Fin 4) :
    evalR1 z hz (uxy i j) = z (Sum.inl i) * z (Sum.inr j) := by
  simp [uxy]

lemma ss_key (b : R1) (c : Matrix (Fin 3) (Fin 4) ℝ) (hb : b = ∑ i, ∑ j, c i j • uxy i j)
    (hv : ∀ (z : Fin 3 ⊕ Fin 4 → ℝ) (hz : eval z q = 0), evalR1 z hz b = 0)
    (x : Fin 3 → ℝ) (y : Fin 4 → ℝ) (hxy : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0) :
    ∑ i, ∑ j, c i j * (x i * y j) = 0 := by
  have hz : eval (Sum.elim x y) q = 0 := by
    simp [q, Fin.sum_univ_succ]
    linarith
  have := hv _ hz
  rw [hb] at this
  simpa [map_sum, map_smul, ss_evalR1_uxy] using this

/-- The real points of `X` separate `R₁`: an element of `R₁` vanishing at every real point of the
cone over `X` is zero.

FORMALIZATION NOTE: not a statement of the paper; it is what "`Φ_r` is proper" needs besides
homogeneity (`eq_zero_of_sum_mul_self_eq_zero`). The four points of Proposition 4.3 do not suffice
(they cut out the seven-dimensional `W`). -/
lemma eq_zero_of_forall_evalR1 (b : R1) (h : ∀ (z : Fin 3 ⊕ Fin 4 → ℝ) (hz : eval z q = 0),
    evalR1 z hz b = 0) : b = 0 := by
  obtain ⟨c, hb⟩ := f2_exists_eq_sum_uxy b
  have K := ss_key b c hb h
  have h1 := K ![1,0,0] ![0,1,0,0] (by simp)
  have h2 := K ![1,0,0] ![0,0,1,0] (by simp)
  have h3 := K ![1,0,0] ![0,0,0,1] (by simp)
  have h4 := K ![0,1,0] ![1,0,0,0] (by simp)
  have h5 := K ![0,1,0] ![0,0,1,0] (by simp)
  have h6 := K ![0,1,0] ![0,0,0,1] (by simp)
  have h7 := K ![0,0,1] ![1,0,0,0] (by simp)
  have h8 := K ![0,0,1] ![0,1,0,0] (by simp)
  have h9 := K ![0,0,1] ![0,0,0,1] (by simp)
  have h10 := K ![1,1,0] ![1,-1,0,0] (by simp)
  have h11 := K ![0,1,1] ![0,1,-1,0] (by simp)
  simp [Fin.sum_univ_succ] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have : b = c 0 0 • (uxy 0 0 + uxy 1 1 + uxy 2 2) := by
    rw [hb]
    simp [Fin.sum_univ_succ, h1, h2, h3, h4, h5, h6, h7, h8, h9, smul_add]
    have a : c 1 1 = c 0 0 := by linarith
    have b2 : c 2 2 = c 0 0 := by linarith
    simp only [a, b2]
    exact (add_assoc _ _ _).symm
  rw [this, f2_uxy_trace, smul_zero]

/-- `Φ_r(h) = ∑ hₖ² = 0` only for `h = 0`.

FORMALIZATION NOTE: not a statement of the paper; with `HomogeneousProper.isClosed_range` it gives
"the maps `Φ_r` are proper, so `S_r` is closed" (§4.1). -/
lemma eq_zero_of_sum_mul_self_eq_zero {r : ℕ} (h : Fin r → R1) (hh : ∑ k, mul (h k) (h k) = 0) :
    h = 0 := by
  funext k
  have hk := eq_zero_of_forall_evalR1 (h k) fun z hz =>
    evalR1_eq_zero_of_sum z hz h (by rw [hh, map_zero]) k
  simpa using hk

lemma sc_fin : Module.Finite ℝ R2 := Module.finite_of_finrank_pos (by rw [finrank_R2]; norm_num)

lemma sc_step (m : ℕ) (hm : 48 ≤ m) (f : R2) (hf : IsSumSqLen (m + 1) f) : IsSumSqLen m f := by
  have := sc_fin
  obtain ⟨g, rfl⟩ := hf
  set v : Fin (m + 1) → R2 := fun i => mul (g i) (g i) with hv
  have hnl : ¬ LinearIndependent ℝ v := by
    intro h
    have := h.fintype_card_le_finrank
    rw [finrank_R2] at this
    simp at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hnl
  obtain ⟨c0, hc0, j, hj⟩ := hnl
  obtain ⟨c, hc, hpos⟩ : ∃ c : Fin (m + 1) → ℝ, ∑ i, c i • v i = 0 ∧ ∃ i, 0 < c i := by
    rcases lt_or_gt_of_ne hj with h | h
    · refine ⟨fun i => - c0 i, ?_, j, by simpa using h⟩
      simp only [neg_smul, Finset.sum_neg_distrib, hc0, neg_zero]
    · exact ⟨c0, hc0, j, h⟩
  obtain ⟨k, hk⟩ := hpos
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ c ⟨k, Finset.mem_univ _⟩
  have hci : 0 < c i₀ := lt_of_lt_of_le hk (hi₀ k (Finset.mem_univ _))
  set a : Fin (m + 1) → ℝ := fun i => 1 - c i / c i₀ with ha
  have ha0 : ∀ i, 0 ≤ a i := by
    intro i
    have : c i / c i₀ ≤ 1 := by
      rw [div_le_one hci]; exact hi₀ i (Finset.mem_univ _)
    simp only [ha]; linarith
  have hai : a i₀ = 0 := by simp [ha, div_self hci.ne']
  have hsum : ∑ i, mul (g i) (g i) = ∑ i, mul (Real.sqrt (a i) • g i) (Real.sqrt (a i) • g i) := by
    have h1 : ∑ i, (c i / c i₀) • v i = 0 := by
      simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, hc, smul_zero]
    have h2 : ∑ i, a i • v i = ∑ i, v i := by
      simp only [ha, sub_smul, one_smul, Finset.sum_sub_distrib, h1, sub_zero]
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hv, map_smul, LinearMap.smul_apply, smul_smul, Real.mul_self_sqrt (ha0 i)]
  refine ⟨fun j => Real.sqrt (a (i₀.succAbove j)) • g (i₀.succAbove j), ?_⟩
  rw [hsum, Fin.sum_univ_succAbove _ i₀, hai]
  simp

lemma sc_aux : ∀ n f, IsSumSqLen (n + 48) f → IsSumSqLen 48 f := by
  intro n
  induction n with
  | zero => intro f h; simpa using h
  | succ n ih =>
    intro f h
    exact ih f (sc_step (n + 48) (by omega) f (by simpa [add_assoc, add_comm, add_left_comm] using h))

/-- Carathéodory: every element of `Σ_X` is a sum of at most `dim R₂ = 48` squares; in particular
`py(X)` is finite.

FORMALIZATION NOTE: not stated in the paper; §4.1 uses it implicitly when it takes "the largest
`r₀ ≥ 7` with `S_{r₀} ≠ Σ_X`". -/
lemma isSumSqLen_48 : ∀ f ∈ sosCone, IsSumSqLen 48 f := by
  rintro f ⟨r, hr⟩
  by_cases h : r ≤ 48
  · exact hr.mono h
  · obtain ⟨n, rfl⟩ : ∃ n, r = n + 48 := ⟨r - 48, by omega⟩
    exact sc_aux n f hr

/-! ### Sparse bilinear forms -/

/-- `∑ c x_i y_j` for a list of triples `(c, i, j)`. -/
def sd_bfT : List (ℤ × Fin 3 × Fin 4) → T
  | [] => 0
  | (c, i, j) :: l => (c : T) * (X (Sum.inl i) * X (Sum.inr j)) + sd_bfT l

lemma sd_bfT_mem (l : List (ℤ × Fin 3 × Fin 4)) : sd_bfT l ∈ Bihom 1 1 := by
  induction l with
  | nil => exact zero_mem _
  | cons e l ih =>
    obtain ⟨c, i, j⟩ := e
    refine add_mem ?_ ih
    rw [← zsmul_eq_mul]
    exact zsmul_mem (xy_mem i j) c

/-- `sd_bfT l` as an element of `T_{(1,1)}`. -/
def sd_bf (l : List (ℤ × Fin 3 × Fin 4)) : Bihom 1 1 := ⟨sd_bfT l, sd_bfT_mem l⟩

lemma sd_q : q = X (Sum.inl 0) * X (Sum.inr 0) + X (Sum.inl 1) * X (Sum.inr 1) +
    X (Sum.inl 2) * X (Sum.inr 2) := by
  simp only [q, Fin.sum_univ_three]
  rfl

/-! ### The seven-tuple and the differential -/

/-- The seven forms: `x₁y₄`, `x₂y₃ - x₃y₂`, `x₁y₄ - x₃y₃`, `x₂y₁ + x₂y₄`, `x₂y₁ - x₁y₂`,
`x₁y₃ + x₃y₄`, `x₃y₁` (indices from `1`). -/
def sd_hL : Fin 7 → List (ℤ × Fin 3 × Fin 4) :=
  ![[(1, 0, 3)], [(1, 1, 2), (-1, 2, 1)], [(1, 0, 3), (-1, 2, 2)], [(1, 1, 0), (1, 1, 3)],
    [(-1, 0, 1), (1, 1, 0)], [(1, 0, 2), (1, 2, 3)], [(1, 2, 0)]]

/-- The seven-tuple `h` in `R₁`. -/
def sd_h (t : Fin 7) : R1 := Submodule.Quotient.mk (sd_bf (sd_hL t))

/-- The differential `a ↦ ∑ hₖ aₖ` (without the factor `2`), as a linear map. -/
def sd_D : (Fin 7 → R1) →ₗ[ℝ] R2 := ∑ t, (mul (sd_h t)).comp (LinearMap.proj t)

lemma sd_D_apply (a : Fin 7 → R1) : sd_D a = ∑ t, mul (sd_h t) (a t) := by
  simp [sd_D]

/-- One certificate: if `∑ hₜ aₜ = x_i y_j x_k y_l + q g` in `T`, then `x_i y_j · x_k y_l` is in the
range of the differential. -/
lemma sd_mem_of (i k : Fin 3) (j l : Fin 4) (a0 a1 a2 a3 a4 a5 a6 g : List (ℤ × Fin 3 × Fin 4))
    (h : sd_bfT (sd_hL 0) * sd_bfT a0 + sd_bfT (sd_hL 1) * sd_bfT a1 +
      sd_bfT (sd_hL 2) * sd_bfT a2 + sd_bfT (sd_hL 3) * sd_bfT a3 +
      sd_bfT (sd_hL 4) * sd_bfT a4 + sd_bfT (sd_hL 5) * sd_bfT a5 +
      sd_bfT (sd_hL 6) * sd_bfT a6 =
      X (Sum.inl i) * X (Sum.inr j) * (X (Sum.inl k) * X (Sum.inr l)) + q * sd_bfT g) :
    mul (uxy i j) (uxy k l) ∈ LinearMap.range sd_D := by
  refine ⟨fun t => Submodule.Quotient.mk (sd_bf (![a0, a1, a2, a3, a4, a5, a6] t)), ?_⟩
  rw [sd_D_apply]
  simp only [sd_h, uxy, mul_mk]
  change ∑ t, ideal2.mkQ _ = ideal2.mkQ _
  rw [← map_sum, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine ⟨sd_bfT g, sd_bfT_mem g, ?_⟩
  simp only [LinearMap.mulLeft_apply, Submodule.subtype_apply, Submodule.coe_sub,
    mulBihom_apply_coe, sd_bf, Fin.sum_univ_seven]
  rw [eq_sub_iff_add_eq, add_comm, ← h]
  rfl

macro "sd_tac" : tactic =>
  `(tactic| (simp only [sd_hL, sd_bfT, sd_q, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Int.cast_one, Int.cast_neg]; ring))

/-! ### The certificates -/

lemma sd_m0000 : mul (uxy 0 0) (uxy 0 0) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 0 0 0 [(1, 1, 1)] [] [] [(-1, 0, 1)] [] [] [(-1, 0, 2)]
    [(-1, 0, 0)] (by sd_tac)

lemma sd_m0001 : mul (uxy 0 0) (uxy 0 1) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 0 0 1 [(-1, 1, 0)] [] [] [(1, 0, 0)] [(-1, 0, 0)] [] []
    [] (by sd_tac)

lemma sd_m0002 : mul (uxy 0 0) (uxy 0 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 0 0 2 [(-1, 2, 0)] [] [] [] [] [(1, 0, 0)] []
    [] (by sd_tac)

lemma sd_m0003 : mul (uxy 0 0) (uxy 0 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 0 0 3 [(1, 0, 0)] [] [] [] [] [] []
    [] (by sd_tac)

lemma sd_m0011 : mul (uxy 0 1) (uxy 0 1) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 0 1 1 [(-1, 1, 1)] [] [] [(1, 0, 1)] [(-1, 0, 1)] [] []
    [] (by sd_tac)

lemma sd_m0012 : mul (uxy 0 1) (uxy 0 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 0 1 2 [(-1, 2, 1)] [] [] [] [] [(1, 0, 1)] []
    [] (by sd_tac)

lemma sd_m0013 : mul (uxy 0 1) (uxy 0 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 0 1 3 [(1, 0, 1)] [] [] [] [] [] []
    [] (by sd_tac)

lemma sd_m0022 : mul (uxy 0 2) (uxy 0 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 0 2 2 [(-1, 2, 2)] [] [] [] [] [(1, 0, 2)] []
    [] (by sd_tac)

lemma sd_m0023 : mul (uxy 0 2) (uxy 0 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 0 2 3 [(1, 0, 2)] [] [] [] [] [] []
    [] (by sd_tac)

lemma sd_m0033 : mul (uxy 0 3) (uxy 0 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 0 3 3 [(1, 0, 3)] [] [] [] [] [] []
    [] (by sd_tac)

lemma sd_m0100 : mul (uxy 0 0) (uxy 1 0) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 1 0 0 [(-1, 1, 0)] [] [] [(1, 0, 0)] [] [] []
    [] (by sd_tac)

lemma sd_m0101 : mul (uxy 0 0) (uxy 1 1) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 1 0 1 [(-1, 1, 1)] [] [] [(1, 0, 1)] [] [] []
    [] (by sd_tac)

lemma sd_m0102 : mul (uxy 0 0) (uxy 1 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 1 0 2 [] [(1, 0, 0)] [] [] [] [] [(1, 0, 1)]
    [] (by sd_tac)

lemma sd_m0103 : mul (uxy 0 0) (uxy 1 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 1 0 3 [(1, 1, 0)] [] [] [] [] [] []
    [] (by sd_tac)

lemma sd_m0111 : mul (uxy 0 1) (uxy 1 1) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 1 1 1 [(1, 1, 0)] [] [] [(-1, 0, 0)] [(-1, 1, 1)] [] [(-1, 1, 2)]
    [(-1, 1, 0)] (by sd_tac)

lemma sd_m0112 : mul (uxy 0 1) (uxy 1 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 1 1 2 [] [(1, 0, 1)] [] [] [(-1, 2, 1)] [] [(1, 1, 1)]
    [] (by sd_tac)

lemma sd_m0113 : mul (uxy 0 1) (uxy 1 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 1 1 3 [(1, 1, 1)] [] [] [] [] [] []
    [] (by sd_tac)

lemma sd_m0122 : mul (uxy 0 2) (uxy 1 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 1 2 2 [(1, 0, 1)] [(1, 0, 2)] [(-1, 0, 1)] [] [] [] []
    [] (by sd_tac)

lemma sd_m0123 : mul (uxy 0 2) (uxy 1 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 1 2 3 [(1, 1, 2)] [] [] [] [] [] []
    [] (by sd_tac)

lemma sd_m0133 : mul (uxy 0 3) (uxy 1 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 1 3 3 [(1, 1, 3)] [] [] [] [] [] []
    [] (by sd_tac)

lemma sd_m0200 : mul (uxy 0 0) (uxy 2 0) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 2 0 0 [] [] [] [] [] [] [(1, 0, 0)]
    [] (by sd_tac)

lemma sd_m0201 : mul (uxy 0 0) (uxy 2 1) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 2 0 1 [] [] [] [] [] [] [(1, 0, 1)]
    [] (by sd_tac)

lemma sd_m0202 : mul (uxy 0 0) (uxy 2 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 2 0 2 [] [] [] [] [] [] [(1, 0, 2)]
    [] (by sd_tac)

lemma sd_m0203 : mul (uxy 0 0) (uxy 2 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 2 0 3 [(1, 2, 0)] [] [] [] [] [] []
    [] (by sd_tac)

lemma sd_m0211 : mul (uxy 0 1) (uxy 2 1) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 2 1 1 [] [] [] [] [(-1, 2, 1)] [] [(1, 1, 1)]
    [] (by sd_tac)

lemma sd_m0212 : mul (uxy 0 1) (uxy 2 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 2 1 2 [(1, 0, 1)] [] [(-1, 0, 1)] [] [] [] []
    [] (by sd_tac)

lemma sd_m0213 : mul (uxy 0 1) (uxy 2 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 2 1 3 [(1, 2, 1)] [] [] [] [] [] []
    [] (by sd_tac)

lemma sd_m0222 : mul (uxy 0 2) (uxy 2 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 2 2 2 [(1, 0, 2)] [] [(-1, 0, 2)] [] [] [] []
    [] (by sd_tac)

lemma sd_m0223 : mul (uxy 0 2) (uxy 2 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 2 2 3 [(1, 2, 2)] [] [] [] [] [] []
    [] (by sd_tac)

lemma sd_m0233 : mul (uxy 0 3) (uxy 2 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 0 2 3 3 [(1, 2, 3)] [] [] [] [] [] []
    [] (by sd_tac)

lemma sd_m1100 : mul (uxy 1 0) (uxy 1 0) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 1 0 0 [(-1, 1, 1)] [] [] [(1, 1, 0)] [(-1, 1, 3)] [] []
    [] (by sd_tac)

lemma sd_m1101 : mul (uxy 1 0) (uxy 1 1) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 1 0 1 [(1, 1, 0)] [] [] [(-1, 0, 0)] [] [] [(-1, 1, 2)]
    [(-1, 1, 0)] (by sd_tac)

lemma sd_m1102 : mul (uxy 1 0) (uxy 1 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 1 0 2 [] [(1, 1, 0)] [] [] [] [] [(1, 1, 1)]
    [] (by sd_tac)

lemma sd_m1103 : mul (uxy 1 0) (uxy 1 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 1 0 3 [(1, 1, 1)] [] [] [] [(1, 1, 3)] [] []
    [] (by sd_tac)

lemma sd_m1111 : mul (uxy 1 1) (uxy 1 1) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 1 1 1 [] [] [(1, 1, 1)] [(-1, 0, 1)] [] [] []
    [(-1, 1, 1)] (by sd_tac)

lemma sd_m1112 : mul (uxy 1 1) (uxy 1 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 1 1 2 [(-1, 1, 2)] [(-1, 0, 0)] [(1, 1, 2)] [] [] [] [(-1, 0, 1)]
    [(-1, 1, 2)] (by sd_tac)

lemma sd_m1113 : mul (uxy 1 1) (uxy 1 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 1 1 3 [(-1, 1, 0), (-1, 1, 3)] [] [(1, 1, 3)] [] [] [] []
    [(-1, 1, 3)] (by sd_tac)

lemma sd_m1122 : mul (uxy 1 2) (uxy 1 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 1 2 2 [(1, 1, 1)] [(1, 1, 2)] [(-1, 1, 1)] [] [] [] []
    [] (by sd_tac)

lemma sd_m1123 : mul (uxy 1 2) (uxy 1 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 1 2 3 [] [(1, 1, 3)] [] [(1, 2, 1)] [] [] [(-1, 1, 1)]
    [] (by sd_tac)

lemma sd_m1133 : mul (uxy 1 3) (uxy 1 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 1 3 3 [(-1, 1, 1)] [] [] [(1, 1, 3)] [(-1, 1, 3)] [] []
    [] (by sd_tac)

lemma sd_m1200 : mul (uxy 1 0) (uxy 2 0) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 2 0 0 [] [] [] [] [] [] [(1, 1, 0)]
    [] (by sd_tac)

lemma sd_m1201 : mul (uxy 1 0) (uxy 2 1) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 2 0 1 [] [] [] [] [] [] [(1, 1, 1)]
    [] (by sd_tac)

lemma sd_m1202 : mul (uxy 1 0) (uxy 2 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 2 0 2 [] [] [] [] [] [] [(1, 1, 2)]
    [] (by sd_tac)

lemma sd_m1203 : mul (uxy 1 0) (uxy 2 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 2 0 3 [] [] [] [] [] [] [(1, 1, 3)]
    [] (by sd_tac)

lemma sd_m1211 : mul (uxy 1 1) (uxy 2 1) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 2 1 1 [(-1, 2, 1)] [] [(1, 2, 1)] [] [] [] [(-1, 0, 1)]
    [(-1, 2, 1)] (by sd_tac)

lemma sd_m1212 : mul (uxy 1 1) (uxy 2 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 2 1 2 [(1, 1, 1)] [] [(-1, 1, 1)] [] [] [] []
    [] (by sd_tac)

lemma sd_m1213 : mul (uxy 1 1) (uxy 2 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 2 1 3 [] [] [] [(1, 2, 1)] [] [] [(-1, 1, 1)]
    [] (by sd_tac)

lemma sd_m1222 : mul (uxy 1 2) (uxy 2 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 2 2 2 [(1, 1, 2)] [] [(-1, 1, 2)] [] [] [] []
    [] (by sd_tac)

lemma sd_m1223 : mul (uxy 1 2) (uxy 2 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 2 2 3 [(1, 1, 3)] [] [(-1, 1, 3)] [] [] [] []
    [] (by sd_tac)

lemma sd_m1233 : mul (uxy 1 3) (uxy 2 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 1 2 3 3 [] [] [] [(1, 2, 3)] [] [] [(-1, 1, 3)]
    [] (by sd_tac)

lemma sd_m2200 : mul (uxy 2 0) (uxy 2 0) ∈ LinearMap.range sd_D :=
  sd_mem_of 2 2 0 0 [] [] [] [] [] [] [(1, 2, 0)]
    [] (by sd_tac)

lemma sd_m2201 : mul (uxy 2 0) (uxy 2 1) ∈ LinearMap.range sd_D :=
  sd_mem_of 2 2 0 1 [] [] [] [] [] [] [(1, 2, 1)]
    [] (by sd_tac)

lemma sd_m2202 : mul (uxy 2 0) (uxy 2 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 2 2 0 2 [] [] [] [] [] [] [(1, 2, 2)]
    [] (by sd_tac)

lemma sd_m2203 : mul (uxy 2 0) (uxy 2 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 2 2 0 3 [] [] [] [] [] [] [(1, 2, 3)]
    [] (by sd_tac)

lemma sd_m2211 : mul (uxy 2 1) (uxy 2 1) ∈ LinearMap.range sd_D :=
  sd_mem_of 2 2 1 1 [(1, 1, 1)] [(-1, 2, 1)] [(-1, 1, 1)] [] [] [] []
    [] (by sd_tac)

lemma sd_m2212 : mul (uxy 2 1) (uxy 2 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 2 2 1 2 [(1, 2, 1)] [] [(-1, 2, 1)] [] [] [] []
    [] (by sd_tac)

lemma sd_m2213 : mul (uxy 2 1) (uxy 2 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 2 2 1 3 [(1, 1, 3)] [(-1, 2, 3)] [(-1, 1, 3)] [] [] [] []
    [] (by sd_tac)

lemma sd_m2222 : mul (uxy 2 2) (uxy 2 2) ∈ LinearMap.range sd_D :=
  sd_mem_of 2 2 2 2 [(1, 2, 2)] [] [(-1, 2, 2)] [] [] [] []
    [] (by sd_tac)

lemma sd_m2223 : mul (uxy 2 2) (uxy 2 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 2 2 2 3 [(1, 2, 3)] [] [(-1, 2, 3)] [] [] [] []
    [] (by sd_tac)

lemma sd_m2233 : mul (uxy 2 3) (uxy 2 3) ∈ LinearMap.range sd_D :=
  sd_mem_of 2 2 3 3 [(-1, 2, 2)] [] [] [] [] [(1, 2, 3)] []
    [] (by sd_tac)


/-- Every product `x_i y_j · x_k y_l` is in the range of the differential. -/
lemma sd_mem_range (i k : Fin 3) (j l : Fin 4) :
    mul (uxy i j) (uxy k l) ∈ LinearMap.range sd_D := by
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l
  · exact sd_m0000
  · exact sd_m0001
  · exact sd_m0002
  · exact sd_m0003
  · rw [f2_mul_uxy_swap]; exact sd_m0001
  · exact sd_m0011
  · exact sd_m0012
  · exact sd_m0013
  · rw [f2_mul_uxy_swap]; exact sd_m0002
  · rw [f2_mul_uxy_swap]; exact sd_m0012
  · exact sd_m0022
  · exact sd_m0023
  · rw [f2_mul_uxy_swap]; exact sd_m0003
  · rw [f2_mul_uxy_swap]; exact sd_m0013
  · rw [f2_mul_uxy_swap]; exact sd_m0023
  · exact sd_m0033
  · exact sd_m0100
  · exact sd_m0101
  · exact sd_m0102
  · exact sd_m0103
  · rw [f2_mul_uxy_swap]; exact sd_m0101
  · exact sd_m0111
  · exact sd_m0112
  · exact sd_m0113
  · rw [f2_mul_uxy_swap]; exact sd_m0102
  · rw [f2_mul_uxy_swap]; exact sd_m0112
  · exact sd_m0122
  · exact sd_m0123
  · rw [f2_mul_uxy_swap]; exact sd_m0103
  · rw [f2_mul_uxy_swap]; exact sd_m0113
  · rw [f2_mul_uxy_swap]; exact sd_m0123
  · exact sd_m0133
  · exact sd_m0200
  · exact sd_m0201
  · exact sd_m0202
  · exact sd_m0203
  · rw [f2_mul_uxy_swap]; exact sd_m0201
  · exact sd_m0211
  · exact sd_m0212
  · exact sd_m0213
  · rw [f2_mul_uxy_swap]; exact sd_m0202
  · rw [f2_mul_uxy_swap]; exact sd_m0212
  · exact sd_m0222
  · exact sd_m0223
  · rw [f2_mul_uxy_swap]; exact sd_m0203
  · rw [f2_mul_uxy_swap]; exact sd_m0213
  · rw [f2_mul_uxy_swap]; exact sd_m0223
  · exact sd_m0233
  · rw [mul_symm]; exact sd_m0100
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m0101
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m0102
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m0103
  · rw [mul_symm]; exact sd_m0101
  · rw [mul_symm]; exact sd_m0111
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m0112
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m0113
  · rw [mul_symm]; exact sd_m0102
  · rw [mul_symm]; exact sd_m0112
  · rw [mul_symm]; exact sd_m0122
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m0123
  · rw [mul_symm]; exact sd_m0103
  · rw [mul_symm]; exact sd_m0113
  · rw [mul_symm]; exact sd_m0123
  · rw [mul_symm]; exact sd_m0133
  · exact sd_m1100
  · exact sd_m1101
  · exact sd_m1102
  · exact sd_m1103
  · rw [f2_mul_uxy_swap]; exact sd_m1101
  · exact sd_m1111
  · exact sd_m1112
  · exact sd_m1113
  · rw [f2_mul_uxy_swap]; exact sd_m1102
  · rw [f2_mul_uxy_swap]; exact sd_m1112
  · exact sd_m1122
  · exact sd_m1123
  · rw [f2_mul_uxy_swap]; exact sd_m1103
  · rw [f2_mul_uxy_swap]; exact sd_m1113
  · rw [f2_mul_uxy_swap]; exact sd_m1123
  · exact sd_m1133
  · exact sd_m1200
  · exact sd_m1201
  · exact sd_m1202
  · exact sd_m1203
  · rw [f2_mul_uxy_swap]; exact sd_m1201
  · exact sd_m1211
  · exact sd_m1212
  · exact sd_m1213
  · rw [f2_mul_uxy_swap]; exact sd_m1202
  · rw [f2_mul_uxy_swap]; exact sd_m1212
  · exact sd_m1222
  · exact sd_m1223
  · rw [f2_mul_uxy_swap]; exact sd_m1203
  · rw [f2_mul_uxy_swap]; exact sd_m1213
  · rw [f2_mul_uxy_swap]; exact sd_m1223
  · exact sd_m1233
  · rw [mul_symm]; exact sd_m0200
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m0201
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m0202
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m0203
  · rw [mul_symm]; exact sd_m0201
  · rw [mul_symm]; exact sd_m0211
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m0212
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m0213
  · rw [mul_symm]; exact sd_m0202
  · rw [mul_symm]; exact sd_m0212
  · rw [mul_symm]; exact sd_m0222
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m0223
  · rw [mul_symm]; exact sd_m0203
  · rw [mul_symm]; exact sd_m0213
  · rw [mul_symm]; exact sd_m0223
  · rw [mul_symm]; exact sd_m0233
  · rw [mul_symm]; exact sd_m1200
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m1201
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m1202
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m1203
  · rw [mul_symm]; exact sd_m1201
  · rw [mul_symm]; exact sd_m1211
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m1212
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m1213
  · rw [mul_symm]; exact sd_m1202
  · rw [mul_symm]; exact sd_m1212
  · rw [mul_symm]; exact sd_m1222
  · rw [mul_symm, f2_mul_uxy_swap]; exact sd_m1223
  · rw [mul_symm]; exact sd_m1203
  · rw [mul_symm]; exact sd_m1213
  · rw [mul_symm]; exact sd_m1223
  · rw [mul_symm]; exact sd_m1233
  · exact sd_m2200
  · exact sd_m2201
  · exact sd_m2202
  · exact sd_m2203
  · rw [f2_mul_uxy_swap]; exact sd_m2201
  · exact sd_m2211
  · exact sd_m2212
  · exact sd_m2213
  · rw [f2_mul_uxy_swap]; exact sd_m2202
  · rw [f2_mul_uxy_swap]; exact sd_m2212
  · exact sd_m2222
  · exact sd_m2223
  · rw [f2_mul_uxy_swap]; exact sd_m2203
  · rw [f2_mul_uxy_swap]; exact sd_m2213
  · rw [f2_mul_uxy_swap]; exact sd_m2223
  · exact sd_m2233

/-! ### `R₂` is spanned by the products `x_i y_j · x_k y_l` (Euler's identity) -/

/-- The `x`-degree. -/
def sd_wx : Fin 3 ⊕ Fin 4 → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

/-- The `y`-degree. -/
def sd_wy : Fin 3 ⊕ Fin 4 → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

lemma sd_weight_wx (d : (Fin 3 ⊕ Fin 4) →₀ ℕ) :
    Finsupp.weight sd_wx d = (Finsupp.weight bideg d).1 := by
  rw [dims_weight_bideg, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [sd_wx, Fintype.sum_sum_type]

lemma sd_weight_wy (d : (Fin 3 ⊕ Fin 4) →₀ ℕ) :
    Finsupp.weight sd_wy d = (Finsupp.weight bideg d).2 := by
  rw [dims_weight_bideg, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [sd_wy, Fintype.sum_sum_type]

lemma sd_pderiv_x {a b : ℕ} {p : T} (hp : p ∈ Bihom (a + 1) b) (i : Fin 3) :
    pderiv (Sum.inl i) p ∈ Bihom a b := by
  rw [mem_weightedHomogeneousSubmodule] at hp ⊢
  exact hp.pderiv (by simp [bideg])

lemma sd_pderiv_y {a b : ℕ} {p : T} (hp : p ∈ Bihom a (b + 1)) (j : Fin 4) :
    pderiv (Sum.inr j) p ∈ Bihom a b := by
  rw [mem_weightedHomogeneousSubmodule] at hp ⊢
  exact hp.pderiv (by simp [bideg])

/-- Euler's identity in the `x` variables. -/
lemma sd_euler_x {a b : ℕ} {p : T} (hp : p ∈ Bihom a b) :
    ∑ i : Fin 3, X (Sum.inl i) * pderiv (Sum.inl i) p = (a : T) * p := by
  rw [mem_weightedHomogeneousSubmodule] at hp
  have hx : IsWeightedHomogeneous sd_wx p a := fun d hd => by rw [sd_weight_wx, hp hd]
  have := hx.sum_weight_X_mul_pderiv
  rw [Fintype.sum_sum_type] at this
  simpa [sd_wx, nsmul_eq_mul] using this

/-- Euler's identity in the `y` variables. -/
lemma sd_euler_y {a b : ℕ} {p : T} (hp : p ∈ Bihom a b) :
    ∑ j : Fin 4, X (Sum.inr j) * pderiv (Sum.inr j) p = (b : T) * p := by
  rw [mem_weightedHomogeneousSubmodule] at hp
  have hy : IsWeightedHomogeneous sd_wy p b := fun d hd => by rw [sd_weight_wy, hp hd]
  have := hy.sum_weight_X_mul_pderiv
  rw [Fintype.sum_sum_type] at this
  simpa [sd_wy, nsmul_eq_mul] using this

lemma sd_pderiv_mem {p : T} (hp : p ∈ Bihom 2 2) (i : Fin 3) (j : Fin 4) :
    pderiv (Sum.inr j) (pderiv (Sum.inl i) p) ∈ Bihom 1 1 :=
  sd_pderiv_y (sd_pderiv_x hp i) j

/-- `4 p = ∑ x_i y_j ∂²p/∂x_i∂y_j` for `p` of bidegree `(2, 2)`. -/
lemma sd_four {p : T} (hp : p ∈ Bihom 2 2) :
    (4 : T) * p = ∑ i : Fin 3, ∑ j : Fin 4,
      X (Sum.inl i) * X (Sum.inr j) * pderiv (Sum.inr j) (pderiv (Sum.inl i) p) := by
  have h1 := sd_euler_x hp
  have h2 : ∀ i : Fin 3, ∑ j : Fin 4, X (Sum.inr j) * pderiv (Sum.inr j) (pderiv (Sum.inl i) p) =
      ((2 : ℕ) : T) * pderiv (Sum.inl i) p := fun i => sd_euler_y (sd_pderiv_x hp i)
  calc (4 : T) * p = 2 * (((2 : ℕ) : T) * p) := by push_cast; ring
    _ = ∑ i : Fin 3, X (Sum.inl i) * (((2 : ℕ) : T) * pderiv (Sum.inl i) p) := by
        rw [← h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; ring
    _ = _ := by
        simp_rw [← h2, Finset.mul_sum, mul_assoc]

/-- An element `x_i y_j · b` is in the range of the differential. -/
lemma sd_mem_mul_uxy (i : Fin 3) (j : Fin 4) (b : R1) :
    mul (uxy i j) b ∈ LinearMap.range sd_D := by
  obtain ⟨c, rfl⟩ := f2_exists_eq_sum_uxy b
  simp only [map_sum, map_smul]
  exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ =>
    Submodule.smul_mem _ _ (sd_mem_range i k j l)

lemma sd_range_eq_top : LinearMap.range sd_D = ⊤ := by
  rw [eq_top_iff]
  intro f _
  induction f using Submodule.Quotient.induction_on with
  | H p =>
    have h4 : (4 : ℝ) • (Submodule.Quotient.mk p : R2) = ∑ i : Fin 3, ∑ j : Fin 4,
        mul (uxy i j) (Submodule.Quotient.mk ⟨_, sd_pderiv_mem p.2 i j⟩) := by
      simp only [uxy, mul_mk]
      change ideal2.mkQ _ = ∑ i : Fin 3, ∑ j : Fin 4, ideal2.mkQ _
      simp only [← map_sum]
      congr 1
      apply Subtype.ext
      simp only [Submodule.coe_smul, Submodule.coe_sum, mulBihom_apply_coe, smul_eq_C_mul]
      rw [show (C (4 : ℝ) : T) = 4 from map_ofNat C 4, sd_four p.2]
    have hmem : (4 : ℝ) • (Submodule.Quotient.mk p : R2) ∈ LinearMap.range sd_D := by
      rw [h4]
      exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => sd_mem_mul_uxy i j _
    have := Submodule.smul_mem _ (4 : ℝ)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at this

/-- §4.1: an explicit seven-tuple `h` has a surjective differential `a ↦ 2 ∑ hₖ aₖ` of `Φ₇`
(so `S₇` has interior points). -/
theorem exists_surjective_differential :
    ∃ h : Fin 7 → R1, Function.Surjective fun a : Fin 7 → R1 => ∑ k, mul (h k) (a k) := by
  refine ⟨sd_h, fun f => ?_⟩
  obtain ⟨a, ha⟩ : f ∈ LinearMap.range sd_D := sd_range_eq_top ▸ Submodule.mem_top
  exact ⟨a, by rw [← ha, sd_D_apply]⟩

end PNTF.Fourfold
