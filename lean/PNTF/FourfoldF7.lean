import PNTF.FourfoldF45

/-!
# F7: the general position

* `BoundaryDataX.generalPos_of_kernel` (F7): if `r = 4` and `V` is killed by a real
  `β₀ = (β₀', c)` with `c ≠ 0`, then `V` is in general position (the family `V_a`): it is killed by
  `(w, 1)` and some `Θ ≠ 0` makes `Z' Θ` symmetric for every `Z ∈ V` (condition (6.2)).

This file proves the algebraic part of F7. The dimension count for `V_a` is replaced by the covering
of `Z_X` by images of polynomial maps (`PNTF/FourfoldZX.lean`, `PNTF/FourfoldParam.lean`); it
enters through the field `generic` of `BoundaryDataX`, which holds at the boundary point chosen in
`PNTF/FourfoldDimension.lean` (see `PNTF.exists_boundaryDataX`).

Proof (elementary, in the original coordinates: neither the coordinate change
`y₄ ↦ y₄ + w · y'` nor the normalisation by `g = P_{m,3}^{1/2}` of the paper is needed).
Scale `β₀ = (w₀, 1)`, put `ỹ₄ = β₀ · y` and `eᵢ = xᵢ ỹ₄`.

1. `eᵢ ∈ V^⊥ = K`, and `r₀ = 7`, `U = K`; write `eᵢ = ∑ₖ Dᵢₖ hₖ`, so `P = D Dᵀ` is positive definite.
2. Second order (F1): if `∑ cᵢ eᵢ = 0` then `aₖ = ∑ᵢ Dᵢₖ cᵢ` is a syzygy of `h`, so
   `Λ(cᵀ P c) ≤ 0`; this applies to `c = x × w` for every triple `w` of linear forms in `y'`.
3. Weighted Lagrange identity, with `A = adj P`: `det P · (u × v)ᵀ P (u × v) =
   (uᵀ A u)(vᵀ A v) − (uᵀ A v)²`.
4. On `R₁³` let `F(u) = Λ(uᵀ P u)`. Then `F ≤ 0` on `N = {x × w}` (step 2) and on `N' = {A x l}`
   (sum step 2 over `w = l dₖ`, `dₖ` the columns of `D`); `N ⟂ N'` as `(x × w) · x = 0`; `K³` lies in
   the radical of `F`; and `{(v₁ b, v₂ b, v₃ b)}` with `Λ(b²) > 0` is positive definite. Hence
   `dim (N + N' + K³) / K³ ≤ 9`.
5. If `w ↦ x × w` were injective modulo `K³`, then `N' ⊆ N + K³`, so `Λ(xᵀ A x · l²) = 0` for all
   `l`, and step 3 gives `Q_Λ(xᵀ A w) ≥ 0` for all `w`, i.e. `Q_Λ ≥ 0` on `R₁`, contradicting F1.
   So `x × w ∈ K³` for some `w ≠ 0`, which says that `Z' Wᵀ` is symmetric for every `Z ∈ V`.
-/

noncomputable section

open MvPolynomial Matrix

namespace PNTF.Fourfold

/-! ### Generic algebra -/

/-- The dimension argument of F7: let `F` be symmetric, `≤ 0` on `N = n(M)` and on `N'`, with
`F(N, N') = 0`, `Kc` in the radical and `S` positive definite. If `n` is injective modulo `Kc` and
`dim E ≤ dim M + dim S + dim Kc`, then `N'` is `F`-isotropic. -/
lemma f7_isotropic {E M : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (F : LinearMap.BilinForm ℝ E) (hF : ∀ u v, F u v = F v u) (n : M →ₗ[ℝ] E)
    (N' Kc S : Submodule ℝ E)
    (hN : ∀ m, F (n m) (n m) ≤ 0) (hN' : ∀ v ∈ N', F v v ≤ 0)
    (horth : ∀ m, ∀ v ∈ N', F (n m) v = 0) (hK : ∀ k ∈ Kc, ∀ v, F k v = 0)
    (hS : ∀ s ∈ S, s ≠ 0 → 0 < F s s) (hinj : ∀ m, n m ∈ Kc → m = 0)
    (hdim : Module.finrank ℝ E ≤
      Module.finrank ℝ M + Module.finrank ℝ S + Module.finrank ℝ Kc) :
    ∀ v ∈ N', F v v = 0 := by
  classical
  have hK' : ∀ k ∈ Kc, ∀ v, F v k = 0 := fun k hk v => by rw [hF]; exact hK k hk v
  set Wsp : Submodule ℝ E := LinearMap.range n ⊔ N' ⊔ Kc with hWsp
  have hW : ∀ v ∈ Wsp, F v v ≤ 0 := by
    intro v hv
    obtain ⟨x, hx, k, hk, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨a, ⟨m, rfl⟩, v', hv', rfl⟩ := Submodule.mem_sup.1 hx
    have h1 := horth m v' hv'
    have h2 : F v' (n m) = 0 := by rw [hF]; exact h1
    simp only [map_add, LinearMap.add_apply, hK k hk, hK' k hk, h1, h2]
    linarith [hN m, hN' v' hv']
  have hbot : Wsp ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    intro s ⟨h1, h2⟩
    by_contra h
    have hs : s ≠ 0 := by simpa using h
    have := hS s h2 hs
    have := hW s h1
    linarith
  have hle1 : Module.finrank ℝ Wsp + Module.finrank ℝ S ≤ Module.finrank ℝ E := by
    have := Submodule.finrank_sup_add_finrank_inf_eq Wsp S
    rw [hbot, finrank_bot] at this
    have h2 := Submodule.finrank_le (Wsp ⊔ S)
    omega
  have hninj : Function.Injective n := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    exact hinj m (by rw [hm]; exact Kc.zero_mem)
  have hbot2 : LinearMap.range n ⊓ Kc = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨m, rfl⟩, hk⟩
    have := hinj m hk
    subst this
    simp
  have hle2 : Module.finrank ℝ (LinearMap.range n ⊔ Kc : Submodule ℝ E)
      = Module.finrank ℝ M + Module.finrank ℝ Kc := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range n) Kc
    rw [hbot2, finrank_bot, LinearMap.finrank_range_of_inj hninj] at this
    omega
  have hsub : (LinearMap.range n ⊔ Kc : Submodule ℝ E) ≤ Wsp := by
    intro x hx
    obtain ⟨a, ha, k, hk, rfl⟩ := Submodule.mem_sup.1 hx
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left ha))
      (Submodule.mem_sup_right hk)
  have heq : (LinearMap.range n ⊔ Kc : Submodule ℝ E) = Wsp :=
    Submodule.eq_of_le_of_finrank_le hsub (by omega)
  intro v hv
  have hv' : v ∈ (LinearMap.range n ⊔ Kc : Submodule ℝ E) := by
    rw [heq]; exact Submodule.mem_sup_left (Submodule.mem_sup_right hv)
  obtain ⟨a, ⟨m, rfl⟩, k, hk, rfl⟩ := Submodule.mem_sup.1 hv'
  have h1 := horth m (n m + k) hv
  simp only [map_add, LinearMap.add_apply, hK k hk, hK' k hk] at h1 ⊢
  linarith

/-! ### Forms in `R₁` and products in `R₂` -/

/-- `x_i (γ · y)` in `R₁`. -/
def f7_xy (i : Fin 3) : (Fin 4 → ℝ) →ₗ[ℝ] R1 where
  toFun γ := ∑ j, γ j • uxy i j
  map_add' γ γ' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c γ := by simp [Finset.smul_sum, smul_smul]

/-- `x_i (l · y')` in `R₁`, for a linear form `l · y'` in `y' = (y₁, y₂, y₃)`. -/
def f7_xw (i : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] R1 where
  toFun l := ∑ m, l m • uxy i m.castSucc
  map_add' l l' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c l := by simp [Finset.smul_sum, smul_smul]

/-- `x × w` in `R₁³`, for the triple `w_k = ∑_l W_{kl} y_l` (the rows of `W`) of linear forms
in `y'`. -/
def f7_cross : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Fin 3 → R1 where
  toFun W i := f7_xw (i + 1) (W (i + 2)) - f7_xw (i + 2) (W (i + 1))
  map_add' W W' := by
    funext i
    change f7_xw (i + 1) (W (i + 2) + W' (i + 2)) - f7_xw (i + 2) (W (i + 1) + W' (i + 1)) = _
    simp only [map_add, Pi.add_apply]
    abel
  map_smul' c W := by
    funext i
    change f7_xw (i + 1) (c • W (i + 2)) - f7_xw (i + 2) (c • W (i + 1)) = _
    simp [map_smul, smul_sub]

/-- Weighted Lagrange identity: for symmetric `P` with `A = adj P`,
`det P · (u × v)ᵀ P (u × v) = (uᵀ A u)(vᵀ A v) − (uᵀ A v)²`. -/
lemma f7_lagrange {R : Type*} [CommRing R] (P : Matrix (Fin 3) (Fin 3) R) (hP : P.IsSymm)
    (u v : Fin 3 → R) :
    P.det * ((u ⨯₃ v) ⬝ᵥ (P *ᵥ (u ⨯₃ v))) =
      (u ⬝ᵥ (P.adjugate *ᵥ u)) * (v ⬝ᵥ (P.adjugate *ᵥ v)) - (u ⬝ᵥ (P.adjugate *ᵥ v)) ^ 2 := by
  have h10 : P 1 0 = P 0 1 := hP.apply 0 1
  have h20 : P 2 0 = P 0 2 := hP.apply 0 2
  have h21 : P 2 1 = P 1 2 := hP.apply 1 2
  simp [cross_apply, adjugate_fin_three, det_fin_three, dotProduct, mulVec,
    Fin.sum_univ_three, h10, h20, h21]
  ring

/-- The quotient map commutes with finite sums. -/
lemma f7r_mk_sum {M ι : Type*} [AddCommGroup M] [Module ℝ M] (N : Submodule ℝ M) (s : Finset ι)
    (f : ι → M) :
    (Submodule.Quotient.mk (∑ i ∈ s, f i) : M ⧸ N) = ∑ i ∈ s, Submodule.Quotient.mk (f i) :=
  map_sum N.mkQ f s

lemma f7r_xy_mk (i : Fin 3) (γ : Fin 4 → ℝ) :
    f7_xy i γ = Submodule.Quotient.mk
      (∑ j, γ j • (⟨(X (Sum.inl i) * X (Sum.inr j) : T), xy_mem i j⟩ : Bihom 1 1)) := by
  simp only [f7_xy, LinearMap.coe_mk, AddHom.coe_mk, uxy, f7r_mk_sum,
    Submodule.Quotient.mk_smul]

lemma f7r_xw_mk (i : Fin 3) (l : Fin 3 → ℝ) :
    f7_xw i l = Submodule.Quotient.mk
      (∑ m, l m • (⟨(X (Sum.inl i) * X (Sum.inr m.castSucc) : T), xy_mem i m.castSucc⟩ :
        Bihom 1 1)) := by
  simp only [f7_xw, LinearMap.coe_mk, AddHom.coe_mk, uxy, f7r_mk_sum,
    Submodule.Quotient.mk_smul]

lemma f7r_cross_mk (W : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    f7_cross W i = Submodule.Quotient.mk
      ((∑ m, W (i + 2) m • (⟨(X (Sum.inl (i + 1)) * X (Sum.inr m.castSucc) : T),
          xy_mem (i + 1) m.castSucc⟩ : Bihom 1 1)) -
       (∑ m, W (i + 1) m • (⟨(X (Sum.inl (i + 2)) * X (Sum.inr m.castSucc) : T),
          xy_mem (i + 2) m.castSucc⟩ : Bihom 1 1))) := by
  change f7_xw (i + 1) (W (i + 2)) - f7_xw (i + 2) (W (i + 1)) = _
  rw [f7r_xw_mk, f7r_xw_mk, Submodule.Quotient.mk_sub]

lemma f7r_sum_mk {ι : Type*} (s : Finset ι) (p q : ι → Bihom 1 1) :
    ∑ i ∈ s, mul (Submodule.Quotient.mk (p i)) (Submodule.Quotient.mk (q i)) =
      Submodule.Quotient.mk (∑ i ∈ s, mulBihom (p i) (q i)) := by
  rw [f7r_mk_sum]
  simp only [mul_mk]

/-- `(x × w) · (x_i (γ · y)) = ((x × w) · x)(γ · y) = 0` in `R₂`. -/
lemma f7_sum_mul_cross_xy (W : Matrix (Fin 3) (Fin 3) ℝ) (γ : Fin 4 → ℝ) :
    ∑ i, mul (f7_cross W i) (f7_xy i γ) = 0 := by
  simp only [f7r_cross_mk, f7r_xy_mk, f7r_sum_mk]
  convert (Submodule.Quotient.mk_zero ideal2) using 2
  apply Subtype.ext
  simp [mulBihom_apply_coe, Fin.sum_univ_three, Fin.sum_univ_four, MvPolynomial.smul_eq_C_mul]
  ring

/-- `(x × w) · (x_i (l · y')) = 0` in `R₂`. -/
lemma f7_sum_mul_cross_xw (W : Matrix (Fin 3) (Fin 3) ℝ) (l : Fin 3 → ℝ) :
    ∑ i, mul (f7_cross W i) (f7_xw i l) = 0 := by
  simp only [f7r_cross_mk, f7r_xw_mk, f7r_sum_mk]
  convert (Submodule.Quotient.mk_zero ideal2) using 2
  apply Subtype.ext
  simp [mulBihom_apply_coe, Fin.sum_univ_three, MvPolynomial.smul_eq_C_mul]
  ring

/-- The polynomial form of `f7_lagrange` in `T`, with `P` read through `C`. -/
lemma f7l_poly (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.IsSymm) (x w : Fin 3 → T) :
    C P.det * ∑ i, ∑ j, C (P i j) *
        ((x (i + 1) * w (i + 2) - x (i + 2) * w (i + 1)) *
          (x (j + 1) * w (j + 2) - x (j + 2) * w (j + 1))) =
      ∑ i, ∑ j, ∑ k, ∑ l, C (P.adjugate i j * P.adjugate k l) * ((x i * w k) * (x j * w l)) -
        ∑ i, ∑ j, C (P.adjugate i j) *
          ∑ k, ∑ l, C (P.adjugate k l) * ((x k * w l) * (x i * w j)) := by
  have h := f7_lagrange ((C : ℝ →+* T).mapMatrix P) (hP.map _) x w
  rw [← RingHom.map_adjugate, ← RingHom.map_det] at h
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, cross_apply, dotProduct, mulVec,
    Fin.sum_univ_three, Matrix.cons_val, Fin.isValue] at h
  simp only [Fin.sum_univ_three, map_mul, Fin.isValue, Fin.reduceAdd]
  linear_combination h

/-- `x_i (l · y')` as a form of bidegree `(1, 1)`. -/
lemma f7l_xw_mem (i : Fin 3) (l : Fin 3 → ℝ) :
    X (Sum.inl i) * ∑ m, C (l m) * X (Sum.inr m.castSucc) ∈ Bihom 1 1 := by
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  have := Submodule.smul_mem (Bihom 1 1) (l m) (xy_mem i m.castSucc)
  convert this using 1
  rw [smul_eq_C_mul]
  ring

/-- `f7_xw i l` is the class of `x_i (l · y')`. -/
lemma f7l_xw_eq (i : Fin 3) (l : Fin 3 → ℝ) :
    f7_xw i l = Submodule.Quotient.mk (⟨_, f7l_xw_mem i l⟩ : Bihom 1 1) := by
  have : (⟨_, f7l_xw_mem i l⟩ : Bihom 1 1) =
      ∑ m, l m • (⟨X (Sum.inl i) * X (Sum.inr m.castSucc), xy_mem i m.castSucc⟩ : Bihom 1 1) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [this, f7r_mk_sum]
  simp only [Submodule.Quotient.mk_smul]
  rfl

/-- `f7_cross W i` is the class of `x_{i+1} w_{i+2} - x_{i+2} w_{i+1}`. -/
lemma f7l_cross_eq (W : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    f7_cross W i = Submodule.Quotient.mk ((⟨_, f7l_xw_mem (i + 1) (W (i + 2))⟩ : Bihom 1 1) -
      ⟨_, f7l_xw_mem (i + 2) (W (i + 1))⟩) := by
  rw [Submodule.Quotient.mk_sub, ← f7l_xw_eq, ← f7l_xw_eq]
  rfl

/-- The weighted Lagrange identity in `R₂` (`f7_lagrange` with `u = x`, `v = w`), `A = adj P`. -/
lemma f7_lagrange_R2 (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.IsSymm) (W : Matrix (Fin 3) (Fin 3) ℝ) :
    P.det • ∑ i, ∑ j, P i j • mul (f7_cross W i) (f7_cross W j) =
      ∑ i, ∑ j, ∑ k, ∑ l, (P.adjugate i j * P.adjugate k l) •
          mul (f7_xw i (W k)) (f7_xw j (W l)) -
        mul (∑ i, ∑ j, P.adjugate i j • f7_xw i (W j))
          (∑ i, ∑ j, P.adjugate i j • f7_xw i (W j)) := by
  simp only [f7l_cross_eq, f7l_xw_eq, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, mul_mk]
  simp only [← Submodule.Quotient.mk_smul, ← f7r_mk_sum, ← Submodule.Quotient.mk_sub]
  congr 1
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_sub, mulBihom_apply_coe,
    smul_eq_C_mul]
  have h := f7l_poly P hP (fun i => X (Sum.inl i))
    (fun k => ∑ m, C (W k m) * X (Sum.inr m.castSucc))
  convert h using 2

/-! ### Pairing with `V`; the decomposition of `R₁` -/

/-- If every `Z ∈ V` kills `γ`, then `x_i (γ · y) ∈ K`. -/
lemma f7_xy_mem_Kker (Λ : Module.Dual ℝ R2) (γ : Fin 4 → ℝ) (hγ : ∀ Z ∈ Vsub Λ, Z *ᵥ γ = 0)
    (i : Fin 3) : f7_xy i γ ∈ Kker Λ := by
  rw [Kker, LinearMap.mem_ker]
  apply LinearMap.ext
  intro b'
  have h := congrFun (hγ _ (f2_Mmap_mem_Vsub Λ b')) i
  simp only [Matrix.mulVec, dotProduct, f2_Mmap_apply, Pi.zero_apply] at h
  change Λ (mul (f7_xy i γ) b') = 0
  rw [mul_symm]
  change Λ (mul b' (∑ j, γ j • uxy i j)) = 0
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma f7p_pairing_uxy (Z : Hmat) (i : Fin 3) (j : Fin 4) :
    pairingR1 Z (uxy i j) = (Z : Matrix (Fin 3) (Fin 4) ℝ) i j :=
  pairing_pairT_xy _ i j

lemma f7p_pairing_eq_zero (Λ : Module.Dual ℝ R2) (Z : Matrix (Fin 3) (Fin 4) ℝ) (hZ : Z ∈ Vsub Λ)
    (b : R1) (hb : b ∈ Kker Λ) : pairingR1 ⟨Z, (Submodule.mem_inf.1 hZ).1⟩ b = 0 := by
  induction b using Submodule.Quotient.induction_on with
  | H f =>
    have h2 := (Submodule.mem_inf.1 hZ).2
    rw [Submodule.mem_iInf] at h2
    have h3 := h2 f
    rw [Submodule.mem_iInf] at h3
    exact h3 hb

lemma f7p_pairing_cross (Λ : Module.Dual ℝ R2) (W : Matrix (Fin 3) (Fin 3) ℝ)
    (hW : ∀ i, f7_cross W i ∈ Kker Λ) (Z : Matrix (Fin 3) (Fin 4) ℝ) (hZ : Z ∈ Vsub Λ) (i : Fin 3) :
    ∑ m, (Z (i + 1) m.castSucc * W (i + 2) m - Z (i + 2) m.castSucc * W (i + 1) m) = 0 := by
  have h := f7p_pairing_eq_zero Λ Z hZ _ (hW i)
  have e : ∀ (k : Fin 3) (l : Fin 3 → ℝ), pairingR1 ⟨Z, (Submodule.mem_inf.1 hZ).1⟩ (f7_xw k l)
      = ∑ m, l m * Z k m.castSucc := by
    intro k l
    change pairingR1 _ (∑ m, l m • uxy k m.castSucc) = _
    simp only [map_sum, map_smul, f7p_pairing_uxy, smul_eq_mul]
  have h' : pairingR1 ⟨Z, (Submodule.mem_inf.1 hZ).1⟩ (f7_cross W i) =
      ∑ m, W (i + 2) m * Z (i + 1) m.castSucc - ∑ m, W (i + 1) m * Z (i + 2) m.castSucc := by
    change pairingR1 _ (f7_xw (i + 1) (W (i + 2)) - f7_xw (i + 2) (W (i + 1))) = _
    rw [map_sub, e, e]
  rw [h'] at h
  rw [Finset.sum_sub_distrib]
  simpa [mul_comm] using h

/-- If `x × w ∈ K³`, then `Z' Wᵀ` is symmetric for every `Z ∈ V` (`Z'` the left `3 × 3` block). -/
lemma f7_isSymm_of_cross_mem (Λ : Module.Dual ℝ R2) (W : Matrix (Fin 3) (Fin 3) ℝ)
    (hW : ∀ i, f7_cross W i ∈ Kker Λ) (Z : Matrix (Fin 3) (Fin 4) ℝ) (hZ : Z ∈ Vsub Λ) :
    (Z.submatrix id Fin.castSucc * Wᵀ).IsSymm := by
  have h0 := f7p_pairing_cross Λ W hW Z hZ 0
  have h1 := f7p_pairing_cross Λ W hW Z hZ 1
  have h2 := f7p_pairing_cross Λ W hW Z hZ 2
  simp [Fin.sum_univ_three] at h0 h1 h2
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> linarith

lemma f7s_split (γ : Fin 4 → ℝ) (hγ : γ 3 ≠ 0) (c : Fin 4 → ℝ) (u : Fin 4 → R1) :
    ∑ l, c l • u l = ∑ m : Fin 3, (c m.castSucc - c 3 / γ 3 * γ m.castSucc) • u m.castSucc
      + (c 3 / γ 3) • ∑ j, γ j • u j := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun j => γ j • u j)]
  simp only [sub_smul, Finset.sum_sub_distrib, smul_add, Finset.smul_sum, smul_smul]
  have : c 3 / γ 3 * γ (Fin.last 3) = c (Fin.last 3) := by
    show c 3 / γ 3 * γ 3 = c 3
    field_simp
  rw [this]
  have : ∀ m : Fin 3, c 3 / γ 3 * γ m.castSucc = c 3 / γ 3 * γ m.castSucc := fun _ => rfl
  abel

/-- If `γ 3 ≠ 0`, every `b ∈ R₁` is a form in `x, y'` plus a combination of the `x_i (γ · y)`. -/
lemma f7_exists_eq_add (γ : Fin 4 → ℝ) (hγ : γ 3 ≠ 0) (b : R1) :
    ∃ (M : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ),
      b = ∑ i, f7_xw i (M i) + ∑ i, c i • f7_xy i γ := by
  obtain ⟨C, rfl⟩ := f2_exists_eq_sum_uxy b
  refine ⟨Matrix.of fun i m => C i m.castSucc - C i 3 / γ 3 * γ m.castSucc,
    fun i => C i 3 / γ 3, ?_⟩
  have key : ∀ i, ∑ l, C i l • uxy i l = f7_xw i (fun m => C i m.castSucc - C i 3 / γ 3 * γ m.castSucc)
      + (C i 3 / γ 3) • f7_xy i γ := fun i => f7s_split γ hγ (C i) (uxy i)
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib]
  rfl

/-- Helper: the pairing of `Eᵢ₃` (in `H`) with `x_{i'} y_j`. -/
lemma f7s_pair (i i' : Fin 3) (j : Fin 4) (hZ : Matrix.single i (3 : Fin 4) (1 : ℝ) ∈ Hmat) :
    pairingR1 ⟨Matrix.single i 3 1, hZ⟩ (uxy i' j) = if i' = i ∧ j = 3 then 1 else 0 := by
  have := pairingR1_mk ⟨Matrix.single i 3 1, hZ⟩ ⟨(X (Sum.inl i') * X (Sum.inr j) : T), xy_mem i' j⟩
  simp only [uxy]
  rw [this]
  simp only
  rw [pairing_pairT_xy]
  by_cases h : i' = i ∧ j = 3
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp only [h, ↓reduceIte]
    rw [Matrix.single_apply_of_ne]
    exact fun h' => h ⟨h'.1.symm, h'.2.symm⟩

/-- If `γ 3 ≠ 0`, the `x_i (γ · y)` are linearly independent in `R₁`. -/
lemma f7_linearIndependent_xy (γ : Fin 4 → ℝ) (hγ : γ 3 ≠ 0) :
    LinearIndependent ℝ fun i => f7_xy i γ := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hZ : Matrix.single i (3 : Fin 4) (1 : ℝ) ∈ Hmat := by
    simp [Hmat, trq]
  have := congrArg (pairingR1 ⟨Matrix.single i 3 1, hZ⟩) ha
  simp only [map_sum, map_smul, f7_xy, LinearMap.coe_mk, AddHom.coe_mk, map_zero, smul_eq_mul,
    f7s_pair] at this
  have h2 : (∑ x : Fin 3, a x * ∑ x_1 : Fin 4, γ x_1 * if x = i ∧ x_1 = 3 then (1:ℝ) else 0) =
      a i * γ 3 := by
    simp [ite_and]
  rw [h2] at this
  exact (mul_eq_zero.1 this).resolve_right hγ

namespace BoundaryDataX

variable (B : BoundaryDataX)

/-- The second-order inequality in the form used by F7: if `e₁, e₂, e₃ ∈ U` are independent, write
`eᵢ = ∑ₖ Dᵢₖ hₖ`; then `P = D Dᵀ` is positive definite and `Λ(cᵀ P c) ≤ 0` whenever
`∑ cᵢ eᵢ = 0` (`aₖ = ∑ᵢ Dᵢₖ cᵢ` is a syzygy of `h`). -/
lemma f7_second_order (e : Fin 3 → R1) (he : ∀ i, e i ∈ Submodule.span ℝ (Set.range B.h))
    (hli : LinearIndependent ℝ e) :
    ∃ D : Matrix (Fin 3) (Fin B.r₀) ℝ, (D * Dᵀ).PosDef ∧
      ∀ c : Fin 3 → R1, ∑ i, mul (c i) (e i) = 0 →
        B.Λ (∑ i, ∑ j, (D * Dᵀ) i j • mul (c i) (c j)) ≤ 0 := by
  have hD : ∀ i, ∃ d : Fin B.r₀ → ℝ, ∑ k, d k • B.h k = e i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (he i)
  choose d hd using hD
  let D : Matrix (Fin 3) (Fin B.r₀) ℝ := Matrix.of d
  refine ⟨D, ?_, ?_⟩
  · have hinj : Function.Injective D.vecMul := by
      rw [show D.vecMul = (Matrix.vecMulLinear D : (Fin 3 → ℝ) →ₗ[ℝ] _) from rfl,
        ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot', ]
      intro v hv
      have hv' : D.vecMul v = 0 := hv
      have : ∑ i, v i • e i = 0 := by
        have : ∑ i, v i • e i = ∑ k, D.vecMul v k • B.h k := by
          simp only [Matrix.vecMul, dotProduct, Finset.sum_smul, ← hd, Finset.smul_sum,
            smul_smul, D, Matrix.of_apply]
          exact Finset.sum_comm
        rw [this, hv']; simp
      exact funext (Fintype.linearIndependent_iff.1 hli v this)
    have := Matrix.PosDef.mul_conjTranspose_self D hinj
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  · intro c hc
    have h1 : ∑ k, mul (∑ i, D i k • c i) (B.h k) = ∑ i, mul (c i) (e i) := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ← hd,
        D, Matrix.of_apply]
      exact Finset.sum_comm
    have h2 := B.syz_nonpos (fun k => ∑ i, D i k • c i) (by rw [h1, hc])
    convert h2 using 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_comm]

end BoundaryDataX

/-! ### Consequences of the second-order inequality -/

/-- `adj P` is symmetric if `P` is. -/
lemma f7_adj_symm (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.IsSymm) (i j : Fin 3) :
    P.adjugate i j = P.adjugate j i := by
  have hAT : P.adjugateᵀ = P.adjugate := by rw [Matrix.adjugate_transpose, hP.eq]
  exact congrFun (congrFun hAT j) i

/-- `∑_c d_c d_cᵀ = D Dᵀ`, tested against a matrix `X`. -/
lemma f7g_sum_DD {r : ℕ} (D : Matrix (Fin 3) (Fin r) ℝ) (X : Fin 3 → Fin 3 → ℝ) :
    ∑ c, ∑ k, ∑ l, D k c * D l c * X k l = ∑ k, ∑ l, (D * Dᵀ) k l * X k l := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]

/-- `A_ij tr(A P) − (A P A)_ij = 2 det P · A_ij` for symmetric `P`, `A = adj P`. -/
lemma f7g_adj_identity (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.IsSymm) (i j : Fin 3) :
    ∑ k, ∑ l, P k l * (P.adjugate i j * P.adjugate k l - P.adjugate i k * P.adjugate j l) =
      2 * P.det * P.adjugate i j := by
  have hAP : ∀ a b, ∑ k, P.adjugate a k * P k b = P.det * (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
    intro a b
    have := congrFun (congrFun (Matrix.adjugate_mul P) a) b
    simpa [Matrix.mul_apply] using this
  have hAs : P.adjugate j i = P.adjugate i j := f7_adj_symm P hP j i
  have h1 : ∑ k, ∑ l, P k l * P.adjugate k l = 3 * P.det := by
    have : ∀ k, ∑ l, P k l * P.adjugate k l = P.det := by
      intro k
      have := hAP k k
      simp only [Matrix.one_apply_eq, mul_one] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hP.apply k l]
      ring
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h2 : ∑ k, ∑ l, P k l * (P.adjugate i k * P.adjugate j l) = P.det * P.adjugate i j := by
    rw [Finset.sum_comm]
    have : ∀ l, ∑ k, P k l * (P.adjugate i k * P.adjugate j l) =
        P.det * (1 : Matrix (Fin 3) (Fin 3) ℝ) i l * P.adjugate j l := by
      intro l
      rw [← hAP, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp only [this, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hAs]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h2]
  have h3 : ∑ k, ∑ l, P k l * (P.adjugate i j * P.adjugate k l) =
      P.adjugate i j * (3 * P.det) := by
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [h3]
  ring

/-- `F ≤ 0` on `N'`: if `Λ((x × w)ᵀ P (x × w)) ≤ 0` for all `w`, with `P = D Dᵀ` positive definite,
then `Λ(xᵀ A x · l²) ≤ 0` for every linear form `l` in `y'`, `A = adj P` (sum over `w = l dₖ`,
`dₖ` the columns of `D`). -/
lemma f7_G_nonpos {r : ℕ} (Λ : Module.Dual ℝ R2) (D : Matrix (Fin 3) (Fin r) ℝ)
    (hpos : (D * Dᵀ).PosDef)
    (h21 : ∀ W, Λ (∑ i, ∑ j, (D * Dᵀ) i j • mul (f7_cross W i) (f7_cross W j)) ≤ 0)
    (l : Fin 3 → ℝ) :
    Λ (∑ i, ∑ j, (D * Dᵀ).adjugate i j • mul (f7_xw i l) (f7_xw j l)) ≤ 0 := by
  set P := D * Dᵀ with hPdef
  have hPs : P.IsSymm := by
    rw [hPdef, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hdet : 0 < P.det := hpos.det_pos
  set A := P.adjugate with hA
  set G : Fin 3 → Fin 3 → ℝ := fun i j => Λ (mul (f7_xw i l) (f7_xw j l)) with hG
  have hgoal : Λ (∑ i, ∑ j, A i j • mul (f7_xw i l) (f7_xw j l)) = ∑ i, ∑ j, A i j * G i j := by
    simp [map_sum, map_smul, hG]
  have hc : ∀ c, ∑ i, ∑ j,
      (∑ k, ∑ m, D k c * D m c * (A i j * A k m - A i k * A j m)) * G i j ≤ 0 := by
    intro c
    have hW : ∀ k, (Matrix.of fun k => D k c • l : Matrix (Fin 3) (Fin 3) ℝ) k = D k c • l :=
      fun k => rfl
    have key := congrArg Λ (f7_lagrange_R2 P hPs (Matrix.of fun k => D k c • l))
    have h := h21 (Matrix.of fun k => D k c • l)
    rw [map_smul, smul_eq_mul] at key
    have hle := mul_nonpos_of_nonneg_of_nonpos hdet.le h
    rw [key] at hle
    simp only [hW, map_smul, map_sum, map_sub, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul] at hle
    convert hle using 1
    simp only [hG, hA, Fin.sum_univ_three]
    ring
  have hsum : ∑ c, ∑ i, ∑ j,
      (∑ k, ∑ m, D k c * D m c * (A i j * A k m - A i k * A j m)) * G i j ≤ 0 :=
    Finset.sum_nonpos fun c _ => hc c
  have heq : ∑ c, ∑ i, ∑ j,
      (∑ k, ∑ m, D k c * D m c * (A i j * A k m - A i k * A j m)) * G i j =
        2 * P.det * ∑ i, ∑ j, A i j * G i j := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, f7g_sum_DD D (fun k m => A i j * A k m - A i k * A j m),
      f7g_adj_identity P hPs i j]
    ring
  rw [hgoal]
  rw [heq] at hsum
  by_contra hS
  push Not at hS
  have := mul_pos (mul_pos two_pos hdet) hS
  linarith

lemma f7n_polar (Λ : Module.Dual ℝ R2) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ i j, A i j = A j i)
    (hG : ∀ l, Λ (∑ i, ∑ j, A i j • mul (f7_xw i l) (f7_xw j l)) = 0) (l l' : Fin 3 → ℝ) :
    Λ (∑ i, ∑ j, A i j • mul (f7_xw i l) (f7_xw j l')) = 0 := by
  have hsym : ∑ i, ∑ j, A i j • mul (f7_xw i l') (f7_xw j l) =
      ∑ i, ∑ j, A i j • mul (f7_xw i l) (f7_xw j l') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hA, mul_symm]
  have h := hG (l + l')
  simp only [map_add, LinearMap.add_apply, smul_add, Finset.sum_add_distrib] at h
  rw [hG l, hG l', hsym] at h
  linarith

lemma f7n_sum_xw_mul (A W : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ i, ∑ j, A i j • f7_xw i (W j) = ∑ i, f7_xw i ((A * W) i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrow : (A * W) i = ∑ j, A i j • W j := by
    ext k
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [hrow, map_sum]
  simp only [map_smul]

lemma f7n_reorder (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → R2) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l :=
  calc ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ k, ∑ l, ∑ j, f i j k l :=
        Finset.sum_congr rfl fun _ _ =>
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
    _ = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

lemma f7n_first_term (Λ : Module.Dual ℝ R2) (A W : Matrix (Fin 3) (Fin 3) ℝ)
    (hG : ∀ l l', Λ (∑ i, ∑ j, A i j • mul (f7_xw i l) (f7_xw j l')) = 0) :
    Λ (∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l) • mul (f7_xw i (W k)) (f7_xw j (W l))) = 0 := by
  rw [f7n_reorder]
  have : ∀ k l, ∑ i, ∑ j, (A i j * A k l) • mul (f7_xw i (W k)) (f7_xw j (W l)) =
      A k l • ∑ i, ∑ j, A i j • mul (f7_xw i (W k)) (f7_xw j (W l)) := by
    intro k l
    simp only [Finset.smul_sum, smul_smul, mul_comm]
  simp only [this, map_sum, map_smul, hG, smul_zero, Finset.sum_const_zero]

/-- If moreover `Λ(xᵀ A x · l²) = 0` for every `l`, then `Q_Λ ≥ 0` on the forms in `x, y'`. -/
lemma f7_nonneg_of_isotropic (Λ : Module.Dual ℝ R2) (P : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : P.PosDef)
    (h21 : ∀ W, Λ (∑ i, ∑ j, P i j • mul (f7_cross W i) (f7_cross W j)) ≤ 0)
    (hG : ∀ l, Λ (∑ i, ∑ j, P.adjugate i j • mul (f7_xw i l) (f7_xw j l)) = 0)
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ Λ (mul (∑ i, f7_xw i (M i)) (∑ i, f7_xw i (M i))) := by
  have hPs : P.IsSymm := hP.isHermitian.isSymm
  have hdet : 0 < P.det := hP.det_pos
  -- `W = A⁻¹ M`, `A = adj P`
  have hAW : P.adjugate * (P.det⁻¹ • (P * M)) = M := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
      Matrix.one_mul, smul_smul, inv_mul_cancel₀ hdet.ne', one_smul]
  have hL := congrArg Λ (f7_lagrange_R2 P hPs (P.det⁻¹ • (P * M)))
  rw [map_smul, map_sub, f7n_first_term Λ _ _ (f7n_polar Λ _ (f7_adj_symm P hPs) hG),
    f7n_sum_xw_mul, hAW, smul_eq_mul] at hL
  have h2 := h21 (P.det⁻¹ • (P * M))
  nlinarith

/-! ### The boundary data when `r = 4` -/

namespace BoundaryDataX

variable (B : BoundaryDataX)

/-- If `r = 4`, then `r₀ = 7`. -/
lemma f7_r₀_eq (hr : Module.finrank ℝ (Vsub B.Λ) = 4) : B.r₀ = 7 := by
  have := B.finrank_V_add_le
  have := B.seven_le
  omega

/-- If `r = 4`, then `U = K`. -/
lemma f7_span_h (hr : Module.finrank ℝ (Vsub B.Λ) = 4) :
    Submodule.span ℝ (Set.range B.h) = Kker B.Λ := by
  have hle : Submodule.span ℝ (Set.range B.h) ≤ Kker B.Λ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    show QL B.Λ (B.h k) = 0
    refine LinearMap.ext fun b' => ?_
    simpa [QL] using B.Λ_mul_h k b'
  have hK := finrank_Vsub_add_finrank_Kker B.Λ
  have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range B.h)) = B.r₀ := by
    rw [finrank_span_eq_card B.linearIndependent_h, Fintype.card_fin]
  have hfin : Module.finrank ℝ (Kker B.Λ) = 7 := by
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hspan, hfin, f7_r₀_eq B hr])

end BoundaryDataX

/-! ### F7 -/

/-! ### The form `F(u, v) = Λ(uᵀ P v)` on `R₁³` and the subspaces of step 4 -/

/-- `F(u, v) = Λ(∑ P_{ij} u_i v_j)` on `R₁³`. -/
def f7m_form (Λ : Module.Dual ℝ R2) (P : Matrix (Fin 3) (Fin 3) ℝ) :
    LinearMap.BilinForm ℝ (Fin 3 → R1) :=
  LinearMap.mk₂ ℝ (fun u v => Λ (∑ i, ∑ j, P i j • mul (u i) (v j)))
    (fun u₁ u₂ v => by simp [smul_add, Finset.sum_add_distrib])
    (fun c u v => by simp [Finset.mul_sum, mul_left_comm c])
    (fun u v₁ v₂ => by simp [smul_add, Finset.sum_add_distrib])
    (fun c u v => by simp [Finset.mul_sum, mul_left_comm c])

lemma f7m_form_apply (Λ : Module.Dual ℝ R2) (P : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → R1) :
    f7m_form Λ P u v = Λ (∑ i, ∑ j, P i j • mul (u i) (v j)) := rfl

lemma f7m_form_symm (Λ : Module.Dual ℝ R2) {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.IsSymm)
    (u v : Fin 3 → R1) : f7m_form Λ P u v = f7m_form Λ P v u := by
  rw [f7m_form_apply, f7m_form_apply, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hP.apply a b, mul_symm]

/-- `l ↦ x A l = (∑ⱼ A_{ij} x_j (l · y'))ᵢ`, with image `N'`. -/
def f7m_L (A : Matrix (Fin 3) (Fin 3) ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → R1 :=
  LinearMap.pi fun i => ∑ j, A i j • f7_xw j

lemma f7m_L_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (l : Fin 3 → ℝ) (i : Fin 3) :
    f7m_L A l i = ∑ j, A i j • f7_xw j l := by
  simp [f7m_L]

/-- `F(u, x A l) = det P · Λ(∑ᵢ uᵢ xᵢ (l · y'))` for `A = adj P`. -/
lemma f7m_form_L (Λ : Module.Dual ℝ R2) (P : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → R1)
    (l : Fin 3 → ℝ) :
    f7m_form Λ P u (f7m_L P.adjugate l) = P.det * Λ (∑ i, mul (u i) (f7_xw i l)) := by
  have key : ∀ i c, ∑ j, P i j * P.adjugate j c = if i = c then P.det else 0 := by
    intro i c
    have := congrFun (congrFun (mul_adjugate P) i) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have h : ∀ i, ∑ j, P i j • mul (u i) (∑ c, P.adjugate j c • f7_xw c l) =
      P.det • mul (u i) (f7_xw i l) := by
    intro i
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, key, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  rw [f7m_form_apply]
  simp only [f7m_L_apply, h, ← Finset.smul_sum, map_smul, smul_eq_mul]

/-- `F(x A l, x A l) = det P · Λ(xᵀ A x · l²)` for `A = adj P`. -/
lemma f7m_form_L_L (Λ : Module.Dual ℝ R2) (P : Matrix (Fin 3) (Fin 3) ℝ) (l : Fin 3 → ℝ) :
    f7m_form Λ P (f7m_L P.adjugate l) (f7m_L P.adjugate l) =
      P.det * Λ (∑ i, ∑ j, P.adjugate i j • mul (f7_xw i l) (f7_xw j l)) := by
  rw [f7m_form_L]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [f7m_L_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, mul_symm]

/-- `v ↦ (vᵢ b)ᵢ`, with image `S`. -/
def f7m_S (b : R1) : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → R1 :=
  (LinearMap.toSpanSingleton ℝ R1 b).compLeft (Fin 3)

lemma f7m_S_apply (b : R1) (v : Fin 3 → ℝ) (i : Fin 3) : f7m_S b v i = v i • b := by
  simp [f7m_S]

lemma f7m_S_injective {b : R1} (hb : b ≠ 0) : Function.Injective (f7m_S b) := by
  intro v v' h
  funext i
  have := congrFun h i
  rw [f7m_S_apply, f7m_S_apply] at this
  exact smul_left_injective ℝ hb this

/-- `F((vᵢ b)ᵢ, (vᵢ b)ᵢ) = Λ(b²) · vᵀ P v`. -/
lemma f7m_form_S (Λ : Module.Dual ℝ R2) (P : Matrix (Fin 3) (Fin 3) ℝ) (b : R1)
    (v : Fin 3 → ℝ) : f7m_form Λ P (f7m_S b v) (f7m_S b v) = Λ (mul b b) * (v ⬝ᵥ (P *ᵥ v)) := by
  simp only [f7m_form_apply, f7m_S_apply, map_smul, LinearMap.smul_apply, Fin.sum_univ_three,
    map_add, smul_eq_mul, dotProduct, mulVec]
  ring

/-- `K³ ⊆ R₁³`. -/
def f7m_Kc (Λ : Module.Dual ℝ R2) : Submodule ℝ (Fin 3 → R1) :=
  LinearMap.range ((Kker Λ).subtype.compLeft (Fin 3))

lemma f7m_mem_Kc {Λ : Module.Dual ℝ R2} {k : Fin 3 → R1} (hk : k ∈ f7m_Kc Λ) (i : Fin 3) :
    k i ∈ Kker Λ := by
  obtain ⟨y, rfl⟩ := hk
  exact (y i).2

lemma f7m_finrank_Kc (Λ : Module.Dual ℝ R2) :
    Module.finrank ℝ (f7m_Kc Λ) = 3 * Module.finrank ℝ (Kker Λ) := by
  rw [f7m_Kc, LinearMap.finrank_range_of_inj]
  · simp [Module.finrank_pi_fintype]
  · intro y y' h
    funext i
    exact Subtype.ext (congrFun h i)

namespace BoundaryDataX

variable (B : BoundaryDataX)

lemma f7m_form_Kc (P : Matrix (Fin 3) (Fin 3) ℝ) {k : Fin 3 → R1} (hk : k ∈ f7m_Kc B.Λ)
    (v : Fin 3 → R1) : f7m_form B.Λ P k v = 0 := by
  rw [f7m_form_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, B.Λ_mul_Kker (f7m_mem_Kc hk i), smul_zero]

/-! ### The two cases of step 5 -/

/-- Step 4 (via `f7_isotropic`): if `w ↦ x × w` is injective modulo `K³`, then
`Λ(xᵀ A x · l²) = 0` for every `l`, `A = adj P`. -/
lemma f7m_isotropic (hr : Module.finrank ℝ (Vsub B.Λ) = 4) {r : ℕ} (D : Matrix (Fin 3) (Fin r) ℝ)
    (hpos : (D * Dᵀ).PosDef)
    (h21 : ∀ W, B.Λ (∑ i, ∑ j, (D * Dᵀ) i j • mul (f7_cross W i) (f7_cross W j)) ≤ 0)
    (hinj : ∀ W, (∀ i, f7_cross W i ∈ Kker B.Λ) → W = 0) (l : Fin 3 → ℝ) :
    B.Λ (∑ i, ∑ j, (D * Dᵀ).adjugate i j • mul (f7_xw i l) (f7_xw j l)) = 0 := by
  have hdet : 0 < (D * Dᵀ).det := hpos.det_pos
  obtain ⟨b, hb⟩ := B.exists_neg_and_pos.2
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
  have hK7 : Module.finrank ℝ (Kker B.Λ) = 7 := by
    have := finrank_Vsub_add_finrank_Kker B.Λ
    omega
  have hN' : ∀ v ∈ LinearMap.range (f7m_L (D * Dᵀ).adjugate), f7m_form B.Λ (D * Dᵀ) v v ≤ 0 := by
    rintro _ ⟨l', rfl⟩
    rw [f7m_form_L_L]
    exact mul_nonpos_of_nonneg_of_nonpos hdet.le (f7_G_nonpos B.Λ D hpos h21 l')
  have horth : ∀ W, ∀ v ∈ LinearMap.range (f7m_L (D * Dᵀ).adjugate),
      f7m_form B.Λ (D * Dᵀ) (f7_cross W) v = 0 := by
    rintro W _ ⟨l', rfl⟩
    rw [f7m_form_L, f7_sum_mul_cross_xw, map_zero, mul_zero]
  have hS : ∀ s ∈ LinearMap.range (f7m_S b), s ≠ 0 → 0 < f7m_form B.Λ (D * Dᵀ) s s := by
    rintro _ ⟨v, rfl⟩ hv
    have hv' : v ≠ 0 := by
      rintro rfl
      simp at hv
    rw [f7m_form_S]
    have := hpos.dotProduct_mulVec_pos hv'
    rw [star_trivial] at this
    exact mul_pos hb this
  have hdim : Module.finrank ℝ (Fin 3 → R1) ≤ Module.finrank ℝ (Matrix (Fin 3) (Fin 3) ℝ) +
      Module.finrank ℝ (LinearMap.range (f7m_S b)) + Module.finrank ℝ (f7m_Kc B.Λ) := by
    have : Module.Free ℝ R1 := Module.Free.of_divisionRing ℝ R1
    rw [f7m_finrank_Kc, hK7, LinearMap.finrank_range_of_inj (f7m_S_injective hb0),
      Module.finrank_pi_fintype]
    simp [finrank_R1, Module.finrank_matrix]
  have key := f7_isotropic (f7m_form B.Λ (D * Dᵀ)) (f7m_form_symm B.Λ (isSymm_mul_transpose_self D))
    f7_cross (LinearMap.range (f7m_L (D * Dᵀ).adjugate)) (f7m_Kc B.Λ) (LinearMap.range (f7m_S b))
    h21 hN' horth (fun k hk v => B.f7m_form_Kc _ hk v) hS
    (fun W hW => hinj W (f7m_mem_Kc hW)) hdim (f7m_L (D * Dᵀ).adjugate l) ⟨l, rfl⟩
  rw [f7m_form_L_L] at key
  exact (mul_eq_zero.1 key).resolve_left hdet.ne'

/-- Step 5, second case: if `Λ(xᵀ A x · l²) = 0` for every `l`, then `Q_Λ ≥ 0`, contradicting F1. -/
lemma f7m_false (β₀ : Fin 4 → ℝ) (hβ₀ : β₀ 3 ≠ 0) (hker : ∀ Z ∈ Vsub B.Λ, Z *ᵥ β₀ = 0)
    (P : Matrix (Fin 3) (Fin 3) ℝ) (hpos : P.PosDef)
    (h21 : ∀ W, B.Λ (∑ i, ∑ j, P i j • mul (f7_cross W i) (f7_cross W j)) ≤ 0)
    (hG : ∀ l, B.Λ (∑ i, ∑ j, P.adjugate i j • mul (f7_xw i l) (f7_xw j l)) = 0) : False := by
  obtain ⟨b, hb⟩ := B.exists_neg_and_pos.1
  obtain ⟨M, c, rfl⟩ := f7_exists_eq_add β₀ hβ₀ b
  have hk : ∑ i, c i • f7_xy i β₀ ∈ Kker B.Λ :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (f7_xy_mem_Kker B.Λ β₀ hker i)
  have h0 := f7_nonneg_of_isotropic B.Λ P hpos h21 hG M
  simp only [map_add, LinearMap.add_apply, B.Λ_mul_Kker hk, B.Λ_mul_Kker' hk, add_zero] at hb
  linarith

end BoundaryDataX

/-- Step 5, first case: if `x × w ∈ K³` for some `w ≠ 0`, then `V` is in general position. -/
lemma f7m_generalPos (Λ : Module.Dual ℝ R2) (β₀ : Fin 4 → ℝ) (hβ₀ : β₀ 3 ≠ 0)
    (hker : ∀ Z ∈ Vsub Λ, Z *ᵥ β₀ = 0) (W : Matrix (Fin 3) (Fin 3) ℝ) (hW0 : W ≠ 0)
    (hW : ∀ i, f7_cross W i ∈ Kker Λ) : GeneralPos (Vsub Λ) := by
  have hsnoc : (Fin.snoc (α := fun _ => ℝ) (fun i : Fin 3 => β₀ i.castSucc / β₀ 3) 1 : Fin 4 → ℝ) =
      (β₀ 3)⁻¹ • β₀ := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have h3 : (Fin.last 3 : Fin 4) = 3 := rfl
      simp only [Pi.smul_apply, smul_eq_mul, h3]
      exact (inv_mul_cancel₀ hβ₀).symm
    · simp [div_eq_inv_mul]
  refine ⟨fun i => β₀ i.castSucc / β₀ 3, Wᵀ, fun h => hW0 ?_, fun Z hZ =>
    ⟨?_, f7_isSymm_of_cross_mem Λ W hW Z hZ⟩⟩
  · simpa using congrArg Matrix.transpose h
  · rw [hsnoc, Matrix.mulVec_smul, hker Z hZ, smul_zero]

namespace BoundaryDataX

variable (B : BoundaryDataX)

/-- F7 (the general position): if `r = 4` and `V` is killed by a real `β₀ = (β₀', c)` with
`c ≠ 0`, then `V` lies in the family `V_a`. -/
theorem generalPos_of_kernel (hr : Module.finrank ℝ (Vsub B.Λ) = 4) (β₀ : Fin 4 → ℝ)
    (hβ₀ : β₀ 3 ≠ 0) (hker : ∀ Z ∈ Vsub B.Λ, Z *ᵥ β₀ = 0) : GeneralPos (Vsub B.Λ) := by
  have he : ∀ i, f7_xy i β₀ ∈ Submodule.span ℝ (Set.range B.h) := fun i => by
    rw [B.f7_span_h hr]
    exact f7_xy_mem_Kker B.Λ β₀ hker i
  obtain ⟨D, hpos, hso⟩ :=
    B.f7_second_order (fun i => f7_xy i β₀) he (f7_linearIndependent_xy β₀ hβ₀)
  have h21 : ∀ W, B.Λ (∑ i, ∑ j, (D * Dᵀ) i j • mul (f7_cross W i) (f7_cross W j)) ≤ 0 :=
    fun W => hso _ (f7_sum_mul_cross_xy W β₀)
  by_cases hW : ∃ W : Matrix (Fin 3) (Fin 3) ℝ, W ≠ 0 ∧ ∀ i, f7_cross W i ∈ Kker B.Λ
  · obtain ⟨W, hW0, hW⟩ := hW
    exact f7m_generalPos B.Λ β₀ hβ₀ hker W hW0 hW
  · refine (B.f7m_false β₀ hβ₀ hker _ hpos h21 (B.f7m_isotropic hr D hpos h21 ?_)).elim
    intro W hWK
    by_contra h0
    exact hW ⟨W, h0, hWK⟩

end BoundaryDataX

end PNTF.Fourfold
