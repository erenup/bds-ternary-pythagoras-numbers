import PNTF.BinaryIndex

/-!
# Generators over a pencil (§2.3)

The paper fixes a real point `c ∈ ℙ²(ℝ)` and chooses coordinates with `c = (0 : 0 : 1)`, so that
`R_c = ℝ[x₁, x₂]`, `m = (x₁, x₂) R_c`, `m₁ = ⟨x₁, x₂⟩` and `y = x₃`. We work directly in these
coordinates (`X 0, X 1` are `x₁, x₂` and `X 2` is `y`). The only new object is

* `PNTF.m1J L i`: the subspace `m₁ J_{i-1} = x₁ J_{i-1} + x₂ J_{i-1}` of `S_i` (zero for `i = 0`).

Statements:

* `PNTF.finrank_J_sub_finrank_m1J` (Lemma 2.7):
  `dim J_i / m₁ J_{i-1} = 1 - D²T(i)` when `0 ≤ i ≤ 2d + 2` and some element of `J_{2d-i+2}`
  does not vanish at `c`.
* `PNTF.finrank_m1J_self` (Corollary 2.8(2), dimension): `dim m₁ J_{d-1} = dim J_d - 1 + D²T(d)`.
* `PNTF.exists_pencil_generators` (Corollary 2.8, generators): there are `σ = d - DT(d-1)` forms
  `a_i ∈ J_{d-k_i}` with `1 ≤ k_i ≤ d` such that every element of `m₁ J_{d-1}` is `∑ m_i a_i` with
  `m_i` a binary form (in `x₁, x₂`) of degree `k_i`.

Corollary 2.8 is stated in the elementary form used in the proof of Theorem 2.2, without the
`R_c`-module `M_c`: `(M_c)_d = m₁ J_{d-1}`, and the generators of `M_c` are the `a_i`. The minimality
of the generating set is not needed for Theorem 2.2 (only the count `σ`).
-/

noncomputable section

open MvPolynomial

namespace PNTF

variable {d : ℕ}

/-- The point `c = (0, 0, 1)`. -/
def pt001 : Fin 3 → ℝ := ![0, 0, 1]

/-- `m₁ J_{i-1}`: the span of `x₁ u` and `x₂ u` for `u ∈ J_{i-1}`, as a subspace of `S_i`
(and `0` for `i = 0`). -/
def m1J (L : Functional d) : (i : ℕ) → Submodule ℝ (Sk i)
  | 0 => ⊥
  | i + 1 => Submodule.span ℝ
      {f | ∃ u : J L i, (f : S) = X 0 * ((u : Sk i) : S) ∨ (f : S) = X 1 * ((u : Sk i) : S)}

/-- `x_a J_{i-1} ⊆ J_i`. -/
lemma mem_J_of_eq_X_mul {L : Functional d} {i : ℕ} (a : Fin 3) (u : J L i) {f : Sk (i + 1)}
    (hf : (f : S) = X a * ((u : Sk i) : S)) : f ∈ J L (i + 1) := by
  intro he g hg
  have hXg : X a * g ∈ Sk (2 * d - i) := by
    have := mul_mem_Sk ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X ℝ a)) hg
    rwa [show 1 + (2 * d - (i + 1)) = 2 * d - i by omega] at this
  rw [hf, show X a * ((u : Sk i) : S) * g = ((u : Sk i) : S) * (X a * g) by ring]
  exact u.2 (by omega) _ hXg

/-- `m₁ J_{i-1} ⊆ J_i`. -/
lemma m1J_le_J (L : Functional d) (i : ℕ) : m1J L i ≤ J L i := by
  cases i with
  | zero => exact bot_le
  | succ i =>
    rw [m1J, Submodule.span_le]
    rintro f ⟨u, hf | hf⟩
    · exact mem_J_of_eq_X_mul 0 u hf
    · exact mem_J_of_eq_X_mul 1 u hf

/-! ### Polynomial helpers -/

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- `(x_a p)_{n+1} = x_a p_n` for homogeneous components. -/
lemma homogeneousComponent_succ_X_mul (a : Fin 3) (n : ℕ) (p : S) :
    homogeneousComponent (n + 1) (X a * p) = X a * homogeneousComponent n p := by
  have h := DirectSum.coe_decompose_mul_of_left_mem_of_le (𝒜 := homogeneousSubmodule (Fin 3) ℝ)
    (b := p) (n := n + 1) ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X ℝ a)) (by omega)
  rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
  exact h

lemma X_mul_mem_Sk (a : Fin 3) {n : ℕ} {f : S} (hf : f ∈ Sk n) : X a * f ∈ Sk (n + 1) := by
  have := mul_mem_Sk ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X ℝ a)) hf
  rwa [add_comm] at this

/-- For `h ∈ S_n`, `h(0, 0, 1)` is the coefficient of `y^n`. -/
lemma eval_pt001_eq_coeff {n : ℕ} {h : S} (hh : h ∈ Sk n) :
    eval pt001 h = h.coeff (Finsupp.single 2 n) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 2 n)]
  · simp [pt001, Fin.prod_univ_three]
  · intro t ht hne
    have hdeg : t 0 + t 1 + t 2 = n := by
      have h' : t.degree = n := by
        rw [Finsupp.degree_eq_weight_one]
        exact (mem_homogeneousSubmodule _ _).mp hh (mem_support_iff.mp ht)
      rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three] at h'
    have : t 0 ≠ 0 ∨ t 1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hne
      ext i
      fin_cases i <;> simp [hcon.1, hcon.2]; omega
    rcases this with h0 | h1
    · simp [pt001, Fin.prod_univ_three, zero_pow h0]
    · simp [pt001, Fin.prod_univ_three, zero_pow h1]
  · intro hns
    simp [notMem_support_iff.mp hns]

/-- A form of degree `n + 1` vanishing at `(0, 0, 1)` lies in `x₁ S_n + x₂ S_n`. -/
lemma exists_eq_X0_mul_add_X1_mul {n : ℕ} {h : S} (hh : h ∈ Sk (n + 1))
    (he : eval pt001 h = 0) :
    ∃ a ∈ Sk n, ∃ b ∈ Sk n, h = X 0 * a + X 1 * b := by
  have hmem : h ∈ Ideal.span (X '' ({0, 1} : Set (Fin 3)) : Set S) := by
    rw [mem_ideal_span_X_image]
    intro t ht
    by_contra hcon
    push Not at hcon
    have h0 := hcon 0 (by simp)
    have h1 := hcon 1 (by simp)
    have hdeg : t 0 + t 1 + t 2 = n + 1 := by
      have h' : t.degree = n + 1 := by
        rw [Finsupp.degree_eq_weight_one]
        exact (mem_homogeneousSubmodule _ _).mp hh (mem_support_iff.mp ht)
      rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three] at h'
    have ht2 : t = Finsupp.single 2 (n + 1) := by
      ext i
      fin_cases i <;> simp [h0, h1]; omega
    rw [eval_pt001_eq_coeff hh, ← ht2] at he
    exact (mem_support_iff.mp ht) he
  rw [Set.image_pair, Ideal.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  refine ⟨homogeneousComponent n a, homogeneousComponent_mem n a,
    homogeneousComponent n b, homogeneousComponent_mem n b, ?_⟩
  rw [← homogeneousComponent_succ_X_mul, ← homogeneousComponent_succ_X_mul, ← map_add,
    mul_comm (X 0), mul_comm (X 1), hab,
    homogeneousComponent_eq_self ((mem_homogeneousSubmodule _ _).mp hh)]

/-- A form of degree `0` vanishing at `(0, 0, 1)` is zero. -/
lemma eq_zero_of_mem_Sk_zero {h : S} (hh : h ∈ Sk 0) (he : eval pt001 h = 0) : h = 0 := by
  have hC : h = C (h.coeff 0) := by
    rw [← homogeneousComponent_zero,
      homogeneousComponent_eq_self ((mem_homogeneousSubmodule _ _).mp hh)]
  rw [hC] at he ⊢
  simp only [eval_C] at he
  simp [he]

/-- If `x₁ u + x₂ v = 0` with `u ∈ S_{m+1}`, then `u = x₂ w`, `v = -x₁ w` with `w ∈ S_m`. -/
lemma exists_of_X0_mul_add_X1_mul_eq_zero {m : ℕ} {u v : S} (hu : u ∈ Sk (m + 1))
    (h : X 0 * u + X 1 * v = 0) :
    ∃ w ∈ Sk m, u = X 1 * w ∧ v = -(X 0 * w) := by
  have hdvd : (X 1 : S) ∣ X 0 * u := ⟨-v, by linear_combination h⟩
  rcases (prime_X (R := ℝ) (σ := Fin 3) (i := 1)).dvd_or_dvd hdvd with h01 | ⟨w₀, hw₀⟩
  · exact absurd (X_dvd_X.mp h01) (by decide)
  refine ⟨homogeneousComponent m w₀, homogeneousComponent_mem m w₀, ?_, ?_⟩
  · rw [← homogeneousComponent_succ_X_mul, ← hw₀,
      homogeneousComponent_eq_self ((mem_homogeneousSubmodule _ _).mp hu)]
  · have hu' : u = X 1 * homogeneousComponent m w₀ := by
      rw [← homogeneousComponent_succ_X_mul, ← hw₀,
        homogeneousComponent_eq_self ((mem_homogeneousSubmodule _ _).mp hu)]
    have h2 : (X 1 : S) * (v + X 0 * homogeneousComponent m w₀) = 0 := by
      rw [hu'] at h
      linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (X_ne_zero 1)
    · linear_combination h3

/-- If `x₁ u + x₂ v = 0` with `u ∈ S_0`, then `u = 0`. -/
lemma eq_zero_of_X0_mul_add_X1_mul_eq_zero {u v : S} (hu : u ∈ Sk 0)
    (h : X 0 * u + X 1 * v = 0) : u = 0 := by
  have hdvd : (X 1 : S) ∣ X 0 * u := ⟨-v, by linear_combination h⟩
  rcases (prime_X (R := ℝ) (σ := Fin 3) (i := 1)).dvd_or_dvd hdvd with h01 | ⟨w₀, hw₀⟩
  · exact absurd (X_dvd_X.mp h01) (by decide)
  apply eq_zero_of_mem_Sk_zero hu
  simp [hw₀, pt001]

/-- Key step of Lemma 2.7: if `m + e = 2d`, some element of `J_e` does not vanish at `(0, 0, 1)`,
and `x₁ w, x₂ w ∈ J_{m+1}` for `w ∈ S_m`, then `w ∈ J_m`. -/
lemma mem_J_of_X_mul_mem (L : Functional d) {m e : ℕ} (hme : m + e = 2 * d)
    (hc : ∃ u : J L e, eval pt001 ((u : Sk e) : S) ≠ 0) (w : Sk m)
    (h0 : (⟨X 0 * (w : S), X_mul_mem_Sk 0 w.2⟩ : Sk (m + 1)) ∈ J L (m + 1))
    (h1 : (⟨X 1 * (w : S), X_mul_mem_Sk 1 w.2⟩ : Sk (m + 1)) ∈ J L (m + 1)) :
    w ∈ J L m := by
  rw [mem_J]
  intro hm g hg
  have hge : g ∈ Sk e := by rwa [show 2 * d - m = e by omega] at hg
  obtain ⟨u, hu⟩ := hc
  set c := eval pt001 ((u : Sk e) : S) with hc_def
  set γ := eval pt001 g with hγ_def
  have huw : L.ev (((u : Sk e) : S) * w) = 0 := by
    refine u.2 (by omega) _ ?_
    rw [show 2 * d - e = m by omega]
    exact w.2
  have hh : g - C (γ / c) * ((u : Sk e) : S) ∈ Sk e := by
    rw [C_mul']
    exact Submodule.sub_mem _ hge (Submodule.smul_mem _ _ (u : Sk e).2)
  have heval : eval pt001 (g - C (γ / c) * ((u : Sk e) : S)) = 0 := by
    rw [map_sub, map_mul, eval_C, ← hc_def, ← hγ_def]
    field_simp
    ring
  have hsplit : (w : S) * g = (w : S) * (g - C (γ / c) * ((u : Sk e) : S)) +
      C (γ / c) * (((u : Sk e) : S) * (w : S)) := by ring
  rw [hsplit, map_add, show C (γ / c) * (((u : Sk e) : S) * (w : S)) =
    (γ / c) • (((u : Sk e) : S) * (w : S)) from C_mul', map_smul, huw, smul_zero, add_zero]
  obtain _ | n := e
  · rw [eq_zero_of_mem_Sk_zero hh heval, mul_zero, map_zero]
  · obtain ⟨a, ha, b, hb, hab⟩ := exists_eq_X0_mul_add_X1_mul hh heval
    have ha' : a ∈ Sk (2 * d - (m + 1)) := by rwa [show 2 * d - (m + 1) = n by omega]
    have hb' : b ∈ Sk (2 * d - (m + 1)) := by rwa [show 2 * d - (m + 1) = n by omega]
    have e0 := h0 (by omega) a ha'
    have e1 := h1 (by omega) b hb'
    simp only at e0 e1
    rw [hab, show (w : S) * (X 0 * a + X 1 * b) = X 0 * (w : S) * a + X 1 * (w : S) * b by ring,
      map_add, e0, e1, add_zero]

/-! ### `m₁ J_k = x₁ J_k + x₂ J_k` inside `S` -/

lemma mulLeft_comp_subtype_injective {p : S} (hp : p ≠ 0) (k : ℕ) :
    Function.Injective (LinearMap.mulLeft ℝ p ∘ₗ (Sk k).subtype) := by
  intro f g h
  apply Subtype.ext
  simpa [hp] using h

lemma finrank_map_mulLeft (L : Functional d) {p : S} (hp : p ≠ 0) (k : ℕ) :
    Module.finrank ℝ ((J L k).map (LinearMap.mulLeft ℝ p ∘ₗ (Sk k).subtype)) =
      Module.finrank ℝ (J L k) :=
  (Submodule.equivMapOfInjective _ (mulLeft_comp_subtype_injective hp k) (J L k)).finrank_eq.symm

/-- `m₁ J_k = x₁ J_k + x₂ J_k`, viewed inside `S`. -/
lemma map_m1J_eq_sup (L : Functional d) (k : ℕ) :
    (m1J L (k + 1)).map (Sk (k + 1)).subtype =
      (J L k).map (LinearMap.mulLeft ℝ (X 0 : S) ∘ₗ (Sk k).subtype) ⊔
        (J L k).map (LinearMap.mulLeft ℝ (X 1 : S) ∘ₗ (Sk k).subtype) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, m1J, Submodule.span_le]
    rintro f ⟨u, hf | hf⟩
    · exact Submodule.mem_sup_left ⟨u, u.2, hf.symm⟩
    · exact Submodule.mem_sup_right ⟨u, u.2, hf.symm⟩
  · rw [m1J]
    apply sup_le
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨⟨_, X_mul_mem_Sk 0 u.2⟩, Submodule.subset_span ⟨⟨u, hu⟩, Or.inl rfl⟩, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨⟨_, X_mul_mem_Sk 1 u.2⟩, Submodule.subset_span ⟨⟨u, hu⟩, Or.inr rfl⟩, rfl⟩

/-- `x₁ J_0 ∩ x₂ J_0 = 0`. -/
lemma inf_map_X_mul_zero (L : Functional d) :
    (J L 0).map (LinearMap.mulLeft ℝ (X 0 : S) ∘ₗ (Sk 0).subtype) ⊓
      (J L 0).map (LinearMap.mulLeft ℝ (X 1 : S) ∘ₗ (Sk 0).subtype) = ⊥ := by
  rw [eq_bot_iff]
  rintro f ⟨⟨u, hu, hfu⟩, ⟨v, hv, hfv⟩⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    LinearMap.mulLeft_apply] at hfu hfv
  have h' : X 0 * (u : S) + X 1 * (-(v : S)) = 0 := by
    rw [hfu]
    linear_combination -hfv
  have := eq_zero_of_X0_mul_add_X1_mul_eq_zero u.2 h'
  rw [Submodule.mem_bot, ← hfu, this, mul_zero]

/-- Under the hypothesis of Lemma 2.7, `x₁ J_{m+1} ∩ x₂ J_{m+1} = x₁ x₂ J_m`. -/
lemma inf_map_X_mul_succ (L : Functional d) {m e : ℕ} (hme : m + e = 2 * d)
    (hc : ∃ u : J L e, eval pt001 ((u : Sk e) : S) ≠ 0) :
    (J L (m + 1)).map (LinearMap.mulLeft ℝ (X 0 : S) ∘ₗ (Sk (m + 1)).subtype) ⊓
      (J L (m + 1)).map (LinearMap.mulLeft ℝ (X 1 : S) ∘ₗ (Sk (m + 1)).subtype) =
      (J L m).map (LinearMap.mulLeft ℝ (X 0 * X 1 : S) ∘ₗ (Sk m).subtype) := by
  apply le_antisymm
  · rintro f ⟨⟨u, hu, hfu⟩, ⟨v, hv, hfv⟩⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.mulLeft_apply] at hfu hfv
    have h' : X 0 * (u : S) + X 1 * (-(v : S)) = 0 := by
      rw [hfu]
      linear_combination -hfv
    obtain ⟨w, hw, hwu, hwv⟩ := exists_of_X0_mul_add_X1_mul_eq_zero u.2 h'
    have hwJ : (⟨w, hw⟩ : Sk m) ∈ J L m := by
      apply mem_J_of_X_mul_mem L hme hc
      · have : (⟨X 0 * w, X_mul_mem_Sk 0 hw⟩ : Sk (m + 1)) = v :=
          Subtype.ext (by simp only; linear_combination hwv)
        rw [this]
        exact hv
      · have : (⟨X 1 * w, X_mul_mem_Sk 1 hw⟩ : Sk (m + 1)) = u :=
          Subtype.ext (by simp only; rw [hwu])
        rw [this]
        exact hu
    refine ⟨⟨w, hw⟩, hwJ, ?_⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.mulLeft_apply]
    rw [← hfu, hwu]
    ring
  · rintro f ⟨w, hw, rfl⟩
    refine ⟨⟨⟨X 1 * (w : S), X_mul_mem_Sk 1 w.2⟩, mem_J_of_eq_X_mul 1 ⟨w, hw⟩ rfl, ?_⟩,
      ⟨⟨X 0 * (w : S), X_mul_mem_Sk 0 w.2⟩, mem_J_of_eq_X_mul 0 ⟨w, hw⟩ rfl, ?_⟩⟩
    · simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearMap.mulLeft_apply]
      ring
    · simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearMap.mulLeft_apply]
      ring

/-- `dim m₁ J_0 = 2 dim J_0`. -/
lemma finrank_m1J_one (L : Functional d) :
    Module.finrank ℝ (m1J L 1) = 2 * Module.finrank ℝ (J L 0) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    ((J L 0).map (LinearMap.mulLeft ℝ (X 0 : S) ∘ₗ (Sk 0).subtype))
    ((J L 0).map (LinearMap.mulLeft ℝ (X 1 : S) ∘ₗ (Sk 0).subtype))
  rw [← map_m1J_eq_sup, Submodule.finrank_map_subtype_eq, finrank_map_mulLeft L (X_ne_zero 0),
    finrank_map_mulLeft L (X_ne_zero 1), inf_map_X_mul_zero, finrank_bot, add_zero] at h
  rw [two_mul]
  exact h

/-- Under the hypothesis of Lemma 2.7, `dim m₁ J_{m+1} + dim J_m = 2 dim J_{m+1}`. -/
lemma finrank_m1J_add_finrank_J (L : Functional d) {m e : ℕ} (hme : m + e = 2 * d)
    (hc : ∃ u : J L e, eval pt001 ((u : Sk e) : S) ≠ 0) :
    Module.finrank ℝ (m1J L (m + 1 + 1)) + Module.finrank ℝ (J L m) =
      2 * Module.finrank ℝ (J L (m + 1)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    ((J L (m + 1)).map (LinearMap.mulLeft ℝ (X 0 : S) ∘ₗ (Sk (m + 1)).subtype))
    ((J L (m + 1)).map (LinearMap.mulLeft ℝ (X 1 : S) ∘ₗ (Sk (m + 1)).subtype))
  rw [← map_m1J_eq_sup, Submodule.finrank_map_subtype_eq, finrank_map_mulLeft L (X_ne_zero 0),
    finrank_map_mulLeft L (X_ne_zero 1), inf_map_X_mul_succ L hme hc,
    finrank_map_mulLeft L (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))] at h
  rw [two_mul]
  exact h

/-! ### Lemma 2.7 -/

lemma T_natCast (L : Functional d) (k : ℕ) :
    T L (k : ℤ) = (Module.finrank ℝ (Sk k) : ℤ) - Module.finrank ℝ (J L k) := by
  have h := Submodule.finrank_quotient_add_finrank (J L k)
  change Module.finrank ℝ (A L k) + _ = _ at h
  simp only [T, show ¬ ((k : ℤ) < 0) by omega, ↓reduceIte, Int.toNat_natCast]
  omega

lemma T_of_neg (L : Functional d) {i : ℤ} (hi : i < 0) : T L i = 0 := by
  simp [T, hi]

lemma two_mul_finrank_Sk (k : ℕ) :
    2 * (Module.finrank ℝ (Sk k) : ℤ) = ((k : ℤ) + 1) * ((k : ℤ) + 2) := by
  have h2 : 2 ∣ (k + 1) * (k + 2) := (Nat.even_mul_succ_self (k + 1)).two_dvd
  rw [finrank_Sk]
  exact_mod_cast Nat.mul_div_cancel' h2

/-- **Lemma 2.7**. If `0 ≤ i ≤ 2d + 2` and some element of `J_{2d-i+2}` does not vanish at
`c = (0, 0, 1)`, then `dim J_i / m₁ J_{i-1} = 1 - D²T(i)`. -/
theorem finrank_J_sub_finrank_m1J (L : Functional d) (hL : L ≠ 0) {i : ℕ}
    (hi : i ≤ 2 * d + 2)
    (hc : ∃ u : J L (2 * d + 2 - i), eval pt001 ((u : Sk (2 * d + 2 - i)) : S) ≠ 0) :
    (Module.finrank ℝ (J L i) : ℤ) - Module.finrank ℝ (m1J L i) = 1 - D2T L i := by
  rcases i with _ | _ | m
  · -- `i = 0`: `m₁ J_{-1} = 0`
    have hT0 := T_natCast L 0
    have hN0 := two_mul_finrank_Sk 0
    have hm : Module.finrank ℝ (m1J L 0) = 0 := by
      rw [m1J]
      exact finrank_bot ℝ (Sk 0)
    rw [hm]
    simp only [D2T, T_of_neg L (show ((0 : ℕ) : ℤ) - 1 < 0 by norm_num),
      T_of_neg L (show ((0 : ℕ) : ℤ) - 2 < 0 by norm_num), hT0]
    push_cast at hN0 ⊢
    linarith
  · -- `i = 1`: `dim m₁ J_0 = 2 dim J_0`
    have h := finrank_m1J_one L
    have hT1 := T_natCast L 1
    have hT0 := T_natCast L 0
    have hN1 := two_mul_finrank_Sk 1
    have hN0 := two_mul_finrank_Sk 0
    simp only [zero_add, D2T, show ((1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) by norm_num,
      T_of_neg L (show ((1 : ℕ) : ℤ) - 2 < 0 by norm_num), hT1, hT0, h]
    push_cast at hN1 hN0 ⊢
    linarith
  · -- `i = m + 2`: `dim m₁ J_{m+1} = 2 dim J_{m+1} - dim J_m`
    have hc' : ∃ u : J L (2 * d - m), eval pt001 ((u : Sk (2 * d - m)) : S) ≠ 0 := by
      rwa [show 2 * d + 2 - (m + 1 + 1) = 2 * d - m by omega] at hc
    have h := finrank_m1J_add_finrank_J L (m := m) (e := 2 * d - m) (by omega) hc'
    have hT2 := T_natCast L (m + 1 + 1)
    have hT1 := T_natCast L (m + 1)
    have hT0 := T_natCast L m
    have hN2 := two_mul_finrank_Sk (m + 1 + 1)
    have hN1 := two_mul_finrank_Sk (m + 1)
    have hN0 := two_mul_finrank_Sk m
    have e1 : ((m + 1 + 1 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((m + 1 + 1 : ℕ) : ℤ) - 2 = ((m : ℕ) : ℤ) := by push_cast; ring
    simp only [D2T]
    rw [e1, e2, hT2, hT1, hT0]
    push_cast at h hN2 hN1 hN0 ⊢
    linarith

/-- If `u₀ ∈ J_d` does not vanish at `c = (0,0,1)`, neither does `y² u₀ ∈ J_{d+2}`. -/
lemma exists_nonvanishing_J_add_two {L : Functional d}
    (hc : ∃ u : J L d, eval pt001 ((u : Sk d) : S) ≠ 0) :
    ∃ u : J L (2 * d + 2 - d), eval pt001 ((u : Sk (2 * d + 2 - d)) : S) ≠ 0 := by
  obtain ⟨u₀, hu₀⟩ := hc
  have hmem : X 2 ^ 2 * ((u₀ : Sk d) : S) ∈ Sk (2 * d + 2 - d) := by
    have := mul_mem_Sk ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X_pow (R := ℝ) 2 2))
      (u₀ : Sk d).2
    rwa [show 2 + d = 2 * d + 2 - d by omega] at this
  refine ⟨⟨⟨_, hmem⟩, ?_⟩, ?_⟩
  · intro he g hg
    have hXg : X 2 ^ 2 * g ∈ Sk (2 * d - d) := by
      have := mul_mem_Sk ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X_pow (R := ℝ) 2 2)) hg
      rwa [show 2 + (2 * d - (2 * d + 2 - d)) = 2 * d - d by omega] at this
    change L.ev (X 2 ^ 2 * ((u₀ : Sk d) : S) * g) = 0
    rw [show X 2 ^ 2 * ((u₀ : Sk d) : S) * g = ((u₀ : Sk d) : S) * (X 2 ^ 2 * g) by ring]
    exact u₀.2 (by omega) _ hXg
  · change eval pt001 (X 2 ^ 2 * ((u₀ : Sk d) : S)) ≠ 0
    simpa [pt001] using hu₀

/-- **Corollary 2.8**(2), dimension part. If some element of `J_d` does not vanish at
`c = (0, 0, 1)`, then `dim m₁ J_{d-1} = dim J_d - 1 + D²T(d)`. -/
theorem finrank_m1J_self (L : Functional d) (hL : L ≠ 0)
    (hc : ∃ u : J L d, eval pt001 ((u : Sk d) : S) ≠ 0) :
    (Module.finrank ℝ (m1J L d) : ℤ) = Module.finrank ℝ (J L d) - 1 + D2T L d := by
  have key := finrank_J_sub_finrank_m1J L hL (i := d) (by omega)
    (exists_nonvanishing_J_add_two hc)
  linarith

/-! ### Binary combinations of a family of forms -/

/-- Technical helper: `x = ∑ mᵢ aᵢ` with each `mᵢ` binary and homogeneous of degree `e - deg i`,
and `mᵢ = 0` whenever `deg i > e`. -/
private def IsBinComb {ι : Type*} [Fintype ι] (deg : ι → ℕ) (a : ι → S) (e : ℕ) (x : S) : Prop :=
  ∃ m : ι → S, (∀ i, (m i).IsHomogeneous (e - deg i) ∧ IsBinary (m i) ∧ (e < deg i → m i = 0)) ∧
    x = ∑ i, m i * a i

section BinComb

variable {ι : Type*} [Fintype ι] {deg : ι → ℕ} {a : ι → S} {e : ℕ}

private lemma isBinComb_zero : IsBinComb deg a e 0 :=
  ⟨0, fun _ => ⟨isHomogeneous_zero _ _ _, isBinary_zero, fun _ => rfl⟩, by simp⟩

private lemma IsBinComb.add {x y : S} (hx : IsBinComb deg a e x) (hy : IsBinComb deg a e y) :
    IsBinComb deg a e (x + y) := by
  obtain ⟨m, hm, rfl⟩ := hx
  obtain ⟨m', hm', rfl⟩ := hy
  refine ⟨m + m', fun i => ⟨(hm i).1.add (hm' i).1, (hm i).2.1.add (hm' i).2.1, fun h => ?_⟩, ?_⟩
  · simp [(hm i).2.2 h, (hm' i).2.2 h]
  · simp [add_mul, Finset.sum_add_distrib]

private lemma IsBinComb.smul {x : S} (hx : IsBinComb deg a e x) (c : ℝ) :
    IsBinComb deg a e (c • x) := by
  obtain ⟨m, hm, rfl⟩ := hx
  refine ⟨c • m, fun i => ⟨?_, (hm i).2.1.smul c, fun h => by simp [(hm i).2.2 h]⟩, ?_⟩
  · simpa [smul_eq_C_mul] using (hm i).1.C_mul c
  · simp [Finset.smul_sum]

private lemma IsBinComb.sum {κ : Type*} (s : Finset κ) {x : κ → S}
    (hx : ∀ j ∈ s, IsBinComb deg a e (x j)) : IsBinComb deg a e (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isBinComb_zero : IsBinComb deg a e 0)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hx j (Finset.mem_insert_self _ _)).add
      (ih fun k hk => hx k (Finset.mem_insert_of_mem hk))

private lemma isBinary_X_mul {p : S} (hp : IsBinary p) {b : Fin 3} (hb : b ≠ 2) :
    IsBinary (X b * p) := by
  rw [isBinary_iff_vars_subset] at *
  refine (vars_mul _ _).trans (Finset.union_subset ?_ hp)
  rw [vars_X]
  fin_cases b <;> simp_all

private lemma IsBinComb.X_mul {x : S} (hx : IsBinComb deg a e x) {b : Fin 3} (hb : b ≠ 2) :
    IsBinComb deg a (e + 1) (X b * x) := by
  obtain ⟨m, hm, rfl⟩ := hx
  refine ⟨fun i => X b * m i, fun i => ⟨?_, isBinary_X_mul (hm i).2.1 hb,
    fun h => by simp [(hm i).2.2 (by omega)]⟩, ?_⟩
  · by_cases h : e < deg i
    · simp [(hm i).2.2 h, isHomogeneous_zero]
    · have := (isHomogeneous_X ℝ b).mul (hm i).1
      rwa [show 1 + (e - deg i) = e + 1 - deg i by omega] at this
  · simp [Finset.mul_sum, mul_assoc]

private lemma isBinComb_self [DecidableEq ι] (i₀ : ι) : IsBinComb deg a (deg i₀) (a i₀) := by
  refine ⟨Pi.single i₀ 1, fun i => ?_, ?_⟩
  · by_cases h : i = i₀
    · subst h
      simp only [Pi.single_eq_same, Nat.sub_self, lt_irrefl, IsEmpty.forall_iff, and_true]
      exact ⟨isHomogeneous_one _ _, isBinary_iff_vars_subset.mpr (by simp)⟩
    · simp [h, isHomogeneous_zero, isBinary_zero]
  · simp [Pi.single_apply]

end BinComb

/-! ### Auxiliary lemmas -/

private lemma exists_J_eq_of_eq (L : Functional d) {e e' : ℕ} (h : e = e') (u : J L e) :
    ∃ v : J L e', ((v : Sk e') : S) = ((u : Sk e) : S) := by
  subst h
  exact ⟨u, rfl⟩

/-- For each degree `e` there are `dim J_e - dim m₁J_{e-1}` elements of `J_e` spanning `J_e`
modulo `m₁J_{e-1}`. -/
private lemma exists_complement_gens (L : Functional d) (e : ℕ) :
    ∃ (n : ℕ) (g : Fin n → J L e),
      (n : ℤ) = Module.finrank ℝ (J L e) - Module.finrank ℝ (m1J L e) ∧
      ∀ x ∈ J L e, ∃ c : Fin n → ℝ, x - ∑ j, c j • ((g j : J L e) : Sk e) ∈ m1J L e := by
  obtain ⟨C, hC⟩ := (m1J L e).exists_isCompl
  -- `J_e ⊓ C` is a complement of `m₁J_{e-1}` inside `J_e`; take a basis of it
  have : Module.Free ℝ ↥(J L e ⊓ C) := Module.Free.of_divisionRing ℝ ↥(J L e ⊓ C)
  let b := Module.finBasis ℝ ↥(J L e ⊓ C)
  have hsum : ∀ z : ↥(J L e ⊓ C), (z : Sk e) = ∑ j, b.repr z j • (b j : Sk e) := by
    intro z
    have := congrArg (Submodule.subtype _) (b.sum_repr z)
    rw [map_sum] at this
    simpa only [map_smul, Submodule.subtype_apply] using this.symm
  have hle := m1J_le_J L e
  have htop : J L e ⊔ C = ⊤ := by
    rw [eq_top_iff, ← hC.sup_eq_top]
    exact sup_le_sup_right hle C
  refine ⟨_, fun j => ⟨(b j : Sk e), (Submodule.mem_inf.mp (b j).2).1⟩, ?_, ?_⟩
  · have h1 := Submodule.finrank_sup_add_finrank_inf_eq (J L e) C
    have h2 := Submodule.finrank_add_eq_of_isCompl hC
    rw [htop, finrank_top] at h1
    omega
  · intro x hx
    have hx' : x ∈ m1J L e ⊔ C := hC.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
    have hzJ : z ∈ J L e := by
      have := (J L e).sub_mem hx (hle hy)
      simpa using this
    refine ⟨b.repr ⟨z, Submodule.mem_inf.mpr ⟨hzJ, hz⟩⟩, ?_⟩
    have hz' := hsum ⟨z, Submodule.mem_inf.mpr ⟨hzJ, hz⟩⟩
    have hz'' : (∑ j, b.repr ⟨z, Submodule.mem_inf.mpr ⟨hzJ, hz⟩⟩ j •
        (((⟨(b j : Sk e), (Submodule.mem_inf.mp (b j).2).1⟩ : J L e)) : Sk e)) = z := hz'.symm
    rw [hz'', add_sub_cancel_right]
    exact hy

/-- `m₁J_{e-1}` consists of binary combinations, provided `J_{e'}` does for `e' < e`. -/
private lemma m1J_isBinComb (L : Functional d) {ι : Type*} [Fintype ι] {deg : ι → ℕ} {a : ι → S}
    {e : ℕ} (h : ∀ e' < e, ∀ u ∈ J L e', IsBinComb deg a e' (u : S)) :
    ∀ f ∈ m1J L e, IsBinComb deg a e (f : S) := by
  intro f hf
  cases e with
  | zero =>
    simp only [m1J, Submodule.mem_bot] at hf
    subst hf
    simpa using (isBinComb_zero : IsBinComb deg a 0 0)
  | succ e =>
    have hJ := h e (Nat.lt_succ_self e)
    simp only [m1J] at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu | hu⟩ := hx
      · rw [hu]; exact (hJ _ u.2).X_mul (by decide)
      · rw [hu]; exact (hJ _ u.2).X_mul (by decide)
    | zero => simpa using (isBinComb_zero : IsBinComb deg a (e + 1) 0)
    | add x y _ _ hx hy => simpa using hx.add hy
    | smul c x _ hx => simpa using hx.smul c

/-- Telescoping: `∑_{e < N} (1 - D²T(e)) = N - DT(N - 1)`. -/
private lemma sum_one_sub_D2T (L : Functional d) (N : ℕ) :
    ∑ e ∈ Finset.range N, (1 - D2T L e) = N - DT L ((N : ℤ) - 1) := by
  induction N with
  | zero => simp [DT, T]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((N + 1 : ℕ) : ℤ) - 1 = N := by push_cast; ring
    have h2 : (N : ℤ) - 1 - 1 = N - 2 := by ring
    rw [h1]
    simp only [D2T, DT, h2]
    push_cast
    ring

/-- **Corollary 2.8**, generators. If some element of `J_d` does not vanish at
`c = (0, 0, 1)`, there are `σ = d - DT(d - 1)` forms `a_i ∈ J_{d-k_i}` with `1 ≤ k_i ≤ d` such that
every element of `m₁ J_{d-1}` is `∑ m_i a_i` with `m_i` a binary form of degree `k_i`. -/
theorem exists_pencil_generators (L : Functional d) (hL : L ≠ 0)
    (hc : ∃ u : J L d, eval pt001 ((u : Sk d) : S) ≠ 0) :
    ∃ (σ : ℕ) (k : Fin σ → ℕ) (a : Fin σ → S),
      (σ : ℤ) = d - DT L ((d : ℤ) - 1) ∧
      (∀ i, 1 ≤ k i ∧ k i ≤ d) ∧
      (∀ i, ∃ u : J L (d - k i), a i = ((u : Sk (d - k i)) : S)) ∧
      ∀ f ∈ m1J L d, ∃ m : Fin σ → S,
        (∀ i, (m i).IsHomogeneous (k i) ∧ IsBinary (m i)) ∧ (f : S) = ∑ i, m i * a i := by
  classical
  choose n g hn hspan using exists_complement_gens L
  -- the generators, indexed by `Σ e < d, Fin (n e)`; the generator `⟨e, j⟩` has degree `e`
  let deg : (Σ e : Fin d, Fin (n e)) → ℕ := fun i => i.1
  let a' : (Σ e : Fin d, Fin (n e)) → S := fun i => ((g i.1 i.2 : Sk i.1) : S)
  -- every element of `J_e`, `e < d`, is a binary combination of the generators
  have claim : ∀ e < d, ∀ x ∈ J L e, IsBinComb deg a' e (x : S) := by
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ih =>
    intro he x hx
    obtain ⟨c, hcx⟩ := hspan e x hx
    have h1 := m1J_isBinComb L (fun e' he' u hu => ih e' he' (he'.trans he) u hu) _ hcx
    have h2 : IsBinComb deg a' e (∑ j, c j • ((g e j : Sk e) : S)) :=
      IsBinComb.sum _ fun j _ =>
        (isBinComb_self (deg := deg) (a := a') ⟨⟨e, he⟩, j⟩).smul (c j)
    have := h1.add h2
    simpa using this
  -- the count of generators in each degree, from Lemma 2.7
  have hcount : ∀ e < d, (n e : ℤ) = 1 - D2T L e := by
    intro e he
    rw [hn e]
    apply finrank_J_sub_finrank_m1J L hL (by omega)
    obtain ⟨u, hu⟩ := hc
    let y : Sk (d + 2 - e) :=
      ⟨X 2 ^ (d + 2 - e), (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X_pow 2 _)⟩
    obtain ⟨v, hv⟩ := exists_J_eq_of_eq L (show d + 2 - e + d = 2 * d + 2 - e by omega)
      ⟨mulSk y d u, mulSk_mem_J L y u.2⟩
    refine ⟨v, ?_⟩
    rw [hv]
    simpa [y, pt001] using hu
  let eqv := (Fintype.equivFin (Σ e : Fin d, Fin (n e))).symm
  refine ⟨Fintype.card (Σ e : Fin d, Fin (n e)), fun i => d - deg (eqv i), fun i => a' (eqv i),
    ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    push_cast
    rw [← sum_one_sub_D2T L d, ← Fin.sum_univ_eq_sum_range (fun e => 1 - D2T L e)]
    exact Finset.sum_congr rfl fun e _ => hcount e e.2
  · intro i
    have := (eqv i).1.2
    simp only [deg]
    omega
  · intro i
    have := (eqv i).1.2
    obtain ⟨v, hv⟩ := exists_J_eq_of_eq L (show ((eqv i).1 : ℕ) = d - (d - deg (eqv i)) by
      simp only [deg]; omega) (g _ (eqv i).2)
    exact ⟨v, hv.symm⟩
  · intro f hf
    obtain ⟨m, hm, hfm⟩ := m1J_isBinComb L claim f hf
    refine ⟨fun i => m (eqv i), fun i => ⟨(hm _).1, (hm _).2.1⟩, ?_⟩
    rw [hfm]
    exact (Equiv.sum_comp eqv (fun j => m j * a' j)).symm

end PNTF
