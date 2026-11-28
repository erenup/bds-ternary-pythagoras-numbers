import PNTF.FourfoldF7

/-!
# Toward `dim Z_X ≤ 46` (F6–F8): the linear algebra

Plan: cover `Z_X` by finitely many images of polynomial maps from `ℝ^{≤ 46}`, using only that
`V^⊥` is seven-dimensional and contains explicit subspaces. This file collects the linear algebra:

* `zx_finrank_perpV`: `dim V^⊥ = 7` for a four-dimensional `V ≤ H`;
* `zx_xy_mem_perpV`: if `β` kills `V`, then `x_i (β · y) ∈ V^⊥` (the space `E(β)`);
* `zx_linearIndependent_xy`: `E(β)` is three-dimensional for `β ≠ 0`;
* `zx_cross_mem_perpV`: if `Z' Θ` is symmetric for all `Z ∈ V`, then `(x × w_Θ)_i ∈ V^⊥`,
  `w_Θ = Θᵀ y'` (`f7_cross Θᵀ`);
* rank dichotomy (in place of the paper's "five, five, six" in F7):
  `zx_linearIndependent_xy_cross` (`rank Θ ≥ 2`: `E(w, 1) + X(Θ)` is six-dimensional) and
  `zx_finrank_span_xy_cross_of_rank_one` (`rank Θ = 1`: five-dimensional);
* `zx_exists_echelon`: reduced row echelon form of a subspace (the charts of the Grassmannians);
* covering (`zx_subset`): `Z_X ⊆ zxSetS ∪ zxSetG2 ∪ zxSetG1`, three sets described by explicit
  parameters (charts relative to the fixed basis `zxBasis` of `R₁`), with at most `46`, `43`, `43`
  free parameters. The dimension bound itself is proved in `PNTF/FourfoldDimension.lean`.

FORMALIZATION NOTE: none of these is a statement of the paper; they make the dimension counts of
F6–F8 explicit (see the plan above).
-/

noncomputable section

open MvPolynomial Matrix

namespace PNTF.Fourfold

/-! ### Reduced row echelon form -/

lemma zxe_span_top {M : Type*} [AddCommGroup M] [Module ℝ M] {m : ℕ}
    (b : Module.Basis (Fin m) ℝ M) (K : Submodule ℝ M) :
    Submodule.span ℝ (Set.range fun l : Fin m => (b.coord l).comp K.subtype) = ⊤ := by
  have : FiniteDimensional ℝ K := by
    have := Module.Finite.of_basis b
    infer_instance
  set W := Submodule.span ℝ (Set.range fun l : Fin m => (b.coord l).comp K.subtype) with hW
  have h : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_dualCoannihilator] at hx
    have h1 : ∀ l, b.repr (x : M) l = 0 := fun l => by
      have := hx ((b.coord l).comp K.subtype) (Submodule.subset_span ⟨l, rfl⟩)
      simpa using this
    have h2 : (x : M) = 0 := b.repr.map_eq_zero_iff.1 (by ext l; simp [h1 l])
    simp [Subtype.ext_iff, h2]
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), h]
  simp

/-- Reduced row echelon form: a `k`-dimensional subspace is spanned by the rows of a `k × m`
matrix `A` (in a basis `b`) that is the identity on `k` pivot columns `σ`. -/
lemma zx_exists_echelon {M : Type*} [AddCommGroup M] [Module ℝ M] {m k : ℕ}
    (b : Module.Basis (Fin m) ℝ M) (K : Submodule ℝ M) (hK : Module.finrank ℝ K = k) :
    ∃ (σ : Fin k → Fin m) (A : Matrix (Fin k) (Fin m) ℝ), Function.Injective σ ∧
      (∀ j j', A j (σ j') = if j = j' then 1 else 0) ∧
      K = Submodule.span ℝ (Set.range fun j => ∑ l, A j l • b l) := by
  have : FiniteDimensional ℝ K := by
    have := Module.Finite.of_basis b
    infer_instance
  set f : Fin m → Module.Dual ℝ K := fun l => (b.coord l).comp K.subtype with hf
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ f
  rw [zxe_span_top b K] at hspan
  let B : Module.Basis κ ℝ (Module.Dual ℝ K) := Module.Basis.mk hli (by rw [hspan])
  have : Finite κ := Module.Finite.finite_basis B
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = k := by
    rw [← hK, ← Subspace.dual_finrank_eq, Module.finrank_eq_card_basis B]
  let e : Fin k ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let σ : Fin k → Fin m := a ∘ e
  have hσ : Function.Injective σ := ha.comp e.injective
  let φ : K →ₗ[ℝ] (Fin k → ℝ) := LinearMap.pi fun j => f (σ j)
  have hφ : ∀ v j, φ v j = b.repr (v : M) (σ j) := fun v j => by simp [φ, hf]
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : ∀ j, f (σ j) v = 0 := fun j => by
      have := congrFun hv j
      simpa [φ] using this
    have hle : Submodule.span ℝ (Set.range (f ∘ a)) ≤ LinearMap.ker (Module.Dual.eval ℝ K v) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := e.surjective i
      exact hv' j
    rw [hspan] at hle
    rw [Module.forall_dual_apply_eq_zero_iff ℝ v |>.symm]
    intro g
    have := hle (Submodule.mem_top (x := g))
    simpa using this
  have hbij : Function.Bijective φ := by
    refine ⟨hinj, ?_⟩
    have : Module.finrank ℝ K = Module.finrank ℝ (Fin k → ℝ) := by simp [hK]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank this).1 hinj
  let ψ : (Fin k → ℝ) ≃ₗ[ℝ] K := (LinearEquiv.ofBijective φ hbij).symm
  refine ⟨σ, fun j l => b.repr (ψ (Pi.single j 1) : M) l, hσ, ?_, ?_⟩
  · intro j j'
    have := hφ (ψ (Pi.single j 1)) j'
    show b.repr (ψ (Pi.single j 1) : M) (σ j') = _
    rw [← this]
    have h2 : φ (ψ (Pi.single j 1)) = Pi.single j 1 :=
      (LinearEquiv.ofBijective φ hbij).apply_symm_apply _
    rw [h2, Pi.single_apply]
    simp [eq_comm]
  · have hrow : ∀ j, ∑ l, b.repr (ψ (Pi.single j 1) : M) l • b l = (ψ (Pi.single j 1) : M) :=
      fun j => b.sum_repr _
    simp_rw [hrow]
    have hs := ((Pi.basisFun ℝ (Fin k)).map ψ).span_eq
    have hr : Set.range (fun j => (ψ (Pi.single j 1) : M)) =
        K.subtype '' Set.range (((Pi.basisFun ℝ (Fin k)).map ψ)) := by
      ext x; simp [Set.mem_range, Set.mem_image]
    rw [hr, ← Submodule.map_span, hs]
    simp

/-! ### `V^⊥` and the spaces `E(β)`, `X(Θ)` -/

lemma zxp_mk_mem_perpV (V : Submodule ℝ (Matrix (Fin 3) (Fin 4) ℝ)) (f : Bihom 1 1)
    (h : ∀ Z ∈ V, pairT Z (f : T) = 0) : (Submodule.Quotient.mk f : R1) ∈ perpV V := by
  refine Submodule.mem_map.2 ⟨f, ?_, rfl⟩
  refine Submodule.mem_comap.2 (Submodule.mem_iInf _ |>.2 fun Z =>
    Submodule.mem_iInf _ |>.2 fun hZ => ?_)
  exact h Z hZ

lemma zxp_mem_perpV_mk (V : Submodule ℝ (Matrix (Fin 3) (Fin 4) ℝ)) (hV : V ≤ Hmat)
    (f : Bihom 1 1) :
    (Submodule.Quotient.mk f : R1) ∈ perpV V ↔ ∀ Z ∈ V, pairT Z (f : T) = 0 := by
  constructor
  · intro h Z hZ
    obtain ⟨g, hg, hgf⟩ := Submodule.mem_map.1 h
    have hg' : pairT Z ((g : Bihom 1 1) : T) = 0 := by
      have h1 := (Submodule.mem_iInf _ |>.1 (Submodule.mem_comap.1 hg)) Z
      exact (Submodule.mem_iInf _ |>.1 h1) hZ
    have hfg : f - g ∈ ideal1 := by
      rw [← Submodule.Quotient.eq]; exact hgf.symm
    have h1 := pairing_pairT_ideal1 (hV hZ) hfg
    have e : ((f - g : Bihom 1 1) : T) = (f : T) - g := rfl
    rw [e, map_sub] at h1
    simpa [hg'] using h1
  · exact zxp_mk_mem_perpV V f

/-- `dim V^⊥ = 7` for a four-dimensional `V ≤ H`. -/
lemma zx_finrank_perpV (V : Submodule ℝ (Matrix (Fin 3) (Fin 4) ℝ)) (hV : V ≤ Hmat)
    (h4 : Module.finrank ℝ V = 4) : Module.finrank ℝ (perpV V) = 7 := by
  set W : Submodule ℝ (Module.Dual ℝ R1) := (V.comap Hmat.subtype).map pairingR1 with hW
  have hWd : Module.finrank ℝ W = 4 := by
    rw [hW, (Submodule.equivMapOfInjective _ pairingR1_injective _).symm.finrank_eq]
    have : (V.comap Hmat.subtype).map Hmat.subtype = V := by
      rw [Submodule.map_comap_subtype]; exact inf_eq_right.2 hV
    have e := (Submodule.equivMapOfInjective Hmat.subtype Hmat.injective_subtype (V.comap Hmat.subtype)).finrank_eq
    rw [this] at e
    exact e.trans h4
  have hperp : perpV V = W.dualCoannihilator := by
    ext b
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [zxp_mem_perpV_mk V hV, Submodule.mem_dualCoannihilator]
    constructor
    · rintro h φ hφ
      obtain ⟨Z, hZ, rfl⟩ := Submodule.mem_map.1 hφ
      rw [pairingR1_mk]; exact h _ hZ
    · intro h Z hZ
      have := h (pairingR1 ⟨Z, hV hZ⟩) (Submodule.mem_map.2 ⟨⟨Z, hV hZ⟩, hZ, rfl⟩)
      rwa [pairingR1_mk] at this
  have := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [finrank_R1, hWd] at this
  rw [hperp]; omega

/-- If `β` kills `V`, then `x_i (β · y) ∈ V^⊥`. -/
lemma zx_xy_mem_perpV (V : Submodule ℝ (Matrix (Fin 3) (Fin 4) ℝ)) (β : Fin 4 → ℝ)
    (hβ : ∀ Z ∈ V, Z *ᵥ β = 0) (i : Fin 3) : f7_xy i β ∈ perpV V := by
  rw [f7r_xy_mk]
  refine zxp_mk_mem_perpV V _ fun Z hZ => ?_
  have h := congrFun (hβ Z hZ) i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
  simp [map_sum, pairing_pairT_xy, mul_comm] at h ⊢
  exact h

/-- If `Z' Θ` is symmetric for every `Z ∈ V` (`Z'` the left `3 × 3` block), then the cross forms
`(x × w_Θ)_i`, `w_Θ = Θᵀ y'`, lie in `V^⊥`. -/
lemma zx_cross_mem_perpV (V : Submodule ℝ (Matrix (Fin 3) (Fin 4) ℝ))
    (Θ : Matrix (Fin 3) (Fin 3) ℝ) (hΘ : ∀ Z ∈ V, (Z.submatrix id Fin.castSucc * Θ).IsSymm)
    (i : Fin 3) : f7_cross Θᵀ i ∈ perpV V := by
  rw [f7r_cross_mk]
  refine zxp_mk_mem_perpV V _ fun Z hZ => ?_
  have hs := hΘ Z hZ
  have h01 := hs.apply 1 2
  have h12 := hs.apply 2 0
  have h20 := hs.apply 0 1
  fin_cases i <;>
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, pairing_pairT_xy] at h01 h12 h20 ⊢ <;>
  linarith

lemma zxi_pair_xy (Z : Matrix (Fin 3) (Fin 4) ℝ) (hZ : Z ∈ Hmat) (β : Fin 4 → ℝ) (k : Fin 3) :
    pairingR1 ⟨Z, hZ⟩ (f7_xy k β) = ∑ j, β j * Z k j := by
  simp only [map_sum, map_smul, f7_xy, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, f7p_pairing_uxy]

lemma zxi_mem (i : Fin 3) (j : Fin 4) (h : i.castSucc ≠ j) :
    Matrix.single i j (1 : ℝ) ∈ Hmat := by
  revert h
  fin_cases i <;> fin_cases j <;> simp [Hmat, trq]

lemma zxi_mem2 (i k : Fin 3) (j : Fin 4) (hk : i ≠ k) (h : i.castSucc = j) :
    Matrix.single i j (1 : ℝ) - Matrix.single k k.castSucc 1 ∈ Hmat := by
  subst h
  revert hk
  fin_cases i <;> fin_cases k <;> simp [Hmat, trq]

/-- `E(β) = span{x_i (β · y)}` is three-dimensional for `β ≠ 0`. -/
lemma zx_linearIndependent_xy (β : Fin 4 → ℝ) (hβ : β ≠ 0) :
    LinearIndependent ℝ fun i => f7_xy i β := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have key : ∀ (Z : Matrix (Fin 3) (Fin 4) ℝ), Z ∈ Hmat → ∑ k, a k * ∑ j, β j * Z k j = 0 := by
    intro Z hZ
    have := congrArg (pairingR1 ⟨Z, hZ⟩) ha
    simpa [map_sum, map_smul, zxi_pair_xy] using this
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hβ
  simp only [Pi.zero_apply] at hj₀
  have h1 : ∀ i : Fin 3, i.castSucc ≠ j₀ → a i = 0 := by
    intro i hi
    have := key _ (zxi_mem i j₀ hi)
    have h2 : ∑ k, a k * ∑ j, β j * (Matrix.single i j₀ (1:ℝ)) k j = a i * β j₀ := by
      fin_cases i <;> fin_cases j₀ <;> simp [Fin.sum_univ_four,
        Matrix.single_apply]
    rw [h2] at this
    exact (mul_eq_zero.1 this).resolve_right hj₀
  intro i
  by_cases hi : i.castSucc = j₀
  · have hk : i ≠ i + 1 := by fin_cases i <;> decide
    have hk0 : a (i+1) = 0 := h1 _ (by
      intro h; apply hk; rw [← hi] at h
      exact (Fin.castSucc_injective _ h).symm)
    have := key _ (zxi_mem2 i (i+1) j₀ hk hi)
    have h2 : ∑ k, a k * ∑ j, β j * ((Matrix.single i j₀ (1:ℝ) - Matrix.single (i+1) (i+1).castSucc 1 : Matrix (Fin 3) (Fin 4) ℝ) k j)
        = a i * β j₀ - a (i+1) * β (i+1).castSucc := by
      subst hi
      fin_cases i <;> simp [Fin.sum_univ_three, Fin.sum_univ_four, Matrix.single_apply] <;> ring
    rw [h2, hk0] at this
    simp at this
    exact this.resolve_right hj₀
  · exact h1 i hi

/-! ### The rank dichotomy -/

/-- Pairing `Z ∈ H` with `x_i ℓ`, `ℓ = w · y' + y₄`. -/
lemma zxd_pair_xy (Z : Hmat) (w : Fin 3 → ℝ) (i : Fin 3) :
    pairingR1 Z (f7_xy i (Fin.snoc (α := fun _ => ℝ) w 1)) =
      ∑ m : Fin 3, w m * (Z : Matrix (Fin 3) (Fin 4) ℝ) i m.castSucc +
        (Z : Matrix (Fin 3) (Fin 4) ℝ) i 3 := by
  change pairingR1 Z (∑ j, _ • uxy i j) = _
  simp only [map_sum, map_smul, f7p_pairing_uxy, smul_eq_mul]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul]
  rfl

/-- Pairing `Z ∈ H` with `(x × w)_i`. -/
lemma zxd_pair_cross (Z : Hmat) (W : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    pairingR1 Z (f7_cross W i) =
      ∑ m, W (i + 2) m * (Z : Matrix (Fin 3) (Fin 4) ℝ) (i + 1) m.castSucc -
        ∑ m, W (i + 1) m * (Z : Matrix (Fin 3) (Fin 4) ℝ) (i + 2) m.castSucc := by
  have e : ∀ (k : Fin 3) (l : Fin 3 → ℝ), pairingR1 Z (f7_xw k l)
      = ∑ m, l m * (Z : Matrix (Fin 3) (Fin 4) ℝ) k m.castSucc := by
    intro k l
    change pairingR1 _ (∑ m, l m • uxy k m.castSucc) = _
    simp only [map_sum, map_smul, f7p_pairing_uxy, smul_eq_mul]
  change pairingR1 _ (f7_xw (i + 1) (W (i + 2)) - f7_xw (i + 2) (W (i + 1))) = _
  rw [map_sub, e, e]

/-- The relations among the six forms, in coordinates. -/
lemma zxd_key (w : Fin 3 → ℝ) (Θ : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ)
    (h : ∑ i, a i • f7_xy i (Fin.snoc (α := fun _ => ℝ) w 1) + ∑ i, b i • f7_cross Θᵀ i = 0)
    (Z : Matrix (Fin 3) (Fin 4) ℝ) (hZ : Z ∈ Hmat) :
    ∑ i, a i * (∑ m : Fin 3, w m * Z i m.castSucc + Z i 3) +
      ∑ i, b i * (∑ m, Θ m (i + 2) * Z (i + 1) m.castSucc -
        ∑ m, Θ m (i + 1) * Z (i + 2) m.castSucc) = 0 := by
  have := congrArg (pairingR1 ⟨Z, hZ⟩) h
  simpa only [map_add, map_sum, map_smul, zxd_pair_xy, zxd_pair_cross, transpose_apply,
    smul_eq_mul, map_zero] using this

/-- The relations among the six forms: the coefficients of the `x_i ℓ` vanish, and every row of
`Θ` is parallel to the coefficient vector `b` of the `(x × w_Θ)_i` (all `2 × 2` minors vanish). -/
lemma zxd_rel (w : Fin 3 → ℝ) (Θ : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ)
    (h : ∑ i, a i • f7_xy i (Fin.snoc (α := fun _ => ℝ) w 1) + ∑ i, b i • f7_cross Θᵀ i = 0) :
    a = 0 ∧ ∀ l k p, b k * Θ l p = b p * Θ l k := by
  have key := zxd_key w Θ a b h
  have h0 := key (Matrix.single 0 3 1) (by simp [Hmat, trq])
  have h1 := key (Matrix.single 1 3 1) (by simp [Hmat, trq])
  have h2 := key (Matrix.single 2 3 1) (by simp [Hmat, trq])
  simp [Fin.sum_univ_three, Matrix.single_apply] at h0 h1 h2
  have ha : a = 0 := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  subst ha
  refine ⟨rfl, ?_⟩
  have o01 := key (Matrix.single 0 1 1) (by simp [Hmat, trq])
  have o02 := key (Matrix.single 0 2 1) (by simp [Hmat, trq])
  have o10 := key (Matrix.single 1 0 1) (by simp [Hmat, trq])
  have o12 := key (Matrix.single 1 2 1) (by simp [Hmat, trq])
  have o20 := key (Matrix.single 2 0 1) (by simp [Hmat, trq])
  have o21 := key (Matrix.single 2 1 1) (by simp [Hmat, trq])
  have d1 := key (Matrix.single 0 0 1 - Matrix.single 1 1 1) (by simp [Hmat, trq])
  have d2 := key (Matrix.single 1 1 1 - Matrix.single 2 2 1) (by simp [Hmat, trq])
  simp [Fin.sum_univ_three, Matrix.single_apply] at o01 o02 o10 o12 o20 o21 d1 d2
  have e01 : b 2 * Θ 1 1 - b 1 * Θ 1 2 = 0 := by linarith
  have e02 : b 2 * Θ 2 1 - b 1 * Θ 2 2 = 0 := by linarith
  have e10 : b 0 * Θ 0 2 - b 2 * Θ 0 0 = 0 := by linarith
  have e12 : b 0 * Θ 2 2 - b 2 * Θ 2 0 = 0 := by linarith
  have e20 : b 1 * Θ 0 0 - b 0 * Θ 0 1 = 0 := by linarith
  have e21 : b 1 * Θ 1 0 - b 0 * Θ 1 1 = 0 := by linarith
  have f1 : b 2 * Θ 0 1 - b 1 * Θ 0 2 = b 0 * Θ 1 2 - b 2 * Θ 1 0 := by linarith
  have f2 : b 0 * Θ 1 2 - b 2 * Θ 1 0 = b 1 * Θ 2 0 - b 0 * Θ 2 1 := by linarith
  set c := b 2 * Θ 0 1 - b 1 * Θ 0 2 with hc
  have g1 : c * b 1 = 0 := by linear_combination b 1 * f1 - b 0 * e01 - b 2 * e21
  have g2 : c * b 2 = 0 := by linear_combination b 2 * f1 + b 2 * f2 - b 0 * e02 - b 1 * e12
  have gc : c ^ 2 = 0 := by linear_combination Θ 0 1 * g2 - Θ 0 2 * g1
  have c0 : c = 0 := pow_eq_zero_iff two_ne_zero |>.mp gc
  intro l k p
  fin_cases l <;> fin_cases k <;> fin_cases p <;> simp <;> linarith

/-- If `b ≠ 0` and every row of `Θ` is parallel to `b`, then `Θ = t bᵀ`. -/
lemma zxd_eq_vecMulVec (Θ : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
    (hb : ∀ l k p, b k * Θ l p = b p * Θ l k) (p : Fin 3) (hp : b p ≠ 0) :
    Θ = vecMulVec (fun l => Θ l p / b p) b := by
  ext l k
  rw [vecMulVec_apply, div_mul_eq_mul_div, eq_div_iff hp]
  linarith [hb l k p]

/-- A matrix of rank one is `p rᵀ`. -/
lemma zxd_rank_one (Θ : Matrix (Fin 3) (Fin 3) ℝ) (h : Θ.rank = 1) :
    ∃ p r : Fin 3 → ℝ, Θ = vecMulVec p r := by
  have hS : Module.finrank ℝ (Submodule.span ℝ (Set.range Θ.col)) = 1 := by
    rw [finrank_span_range_col]; exact h
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.mp hS
  choose r hr using fun k => hv ⟨Θ.col k, Submodule.subset_span ⟨k, rfl⟩⟩
  refine ⟨(v : Fin 3 → ℝ), r, ?_⟩
  ext l k
  have := congrArg (fun x : Submodule.span ℝ (Set.range Θ.col) => (x : Fin 3 → ℝ) l) (hr k)
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, col_apply] at this
  rw [vecMulVec_apply, ← this, mul_comm]

/-- `r · (x × (r (p · y'))) = 0`. -/
lemma zxd_cross_vecMulVec (p r : Fin 3 → ℝ) : ∑ i, r i • f7_cross (vecMulVec p r)ᵀ i = 0 := by
  have hW : ∀ k, (vecMulVec p r)ᵀ k = r k • p := fun k => by
    ext m; simp [vecMulVec_apply, mul_comm]
  have hc : ∀ i, f7_cross (vecMulVec p r)ᵀ i =
      r (i + 2) • f7_xw (i + 1) p - r (i + 1) • f7_xw (i + 2) p := by
    intro i
    change f7_xw (i + 1) ((vecMulVec p r)ᵀ (i + 2)) - f7_xw (i + 2) ((vecMulVec p r)ᵀ (i + 1)) = _
    rw [hW, hW, map_smul, map_smul]
  simp only [hc, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd]
  module

/-- Rank dichotomy, `rank Θ ≥ 2`: the six forms `x_i ℓ` (`ℓ = w · y' + y₄`) and `(x × w_Θ)_i` are
linearly independent in `R₁`. -/
lemma zx_linearIndependent_xy_cross (w : Fin 3 → ℝ) (Θ : Matrix (Fin 3) (Fin 3) ℝ)
    (hΘ : 2 ≤ Θ.rank) :
    LinearIndependent ℝ (Sum.elim (fun i => f7_xy i (Fin.snoc (α := fun _ => ℝ) w 1))
      (fun i => f7_cross Θᵀ i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_sum_type] at hg
  simp only [Sum.elim_inl, Sum.elim_inr] at hg
  obtain ⟨ha, hb⟩ := zxd_rel w Θ (fun i => g (Sum.inl i)) (fun i => g (Sum.inr i)) hg
  have hb0 : ∀ i, g (Sum.inr i) = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨p, hp⟩ := hne
    have hle := rank_vecMulVec_le (fun l => Θ l p / g (Sum.inr p)) (fun i => g (Sum.inr i))
    rw [← zxd_eq_vecMulVec Θ (fun i => g (Sum.inr i)) hb p hp] at hle
    omega
  rintro (i | i)
  · exact congrFun ha i
  · exact hb0 i

/-- Rank dichotomy, `rank Θ = 1`: the six forms span a five-dimensional subspace of `R₁`. -/
lemma zx_finrank_span_xy_cross_of_rank_one (w : Fin 3 → ℝ) (Θ : Matrix (Fin 3) (Fin 3) ℝ)
    (hΘ : Θ.rank = 1) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim
      (fun i => f7_xy i (Fin.snoc (α := fun _ => ℝ) w 1)) (fun i => f7_cross Θᵀ i)))) = 5 := by
  obtain ⟨p, r, hpr⟩ := zxd_rank_one Θ hΘ
  have hΘ0 : Θ ≠ 0 := by
    rintro rfl
    rw [rank_zero] at hΘ
    exact zero_ne_one hΘ
  obtain ⟨l, k, hlk⟩ : ∃ l k, Θ l k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hΘ0 (Matrix.ext hc)
  have hpl : p l ≠ 0 := by
    intro h0; apply hlk; rw [hpr, vecMulVec_apply, h0, zero_mul]
  have hrk : r k ≠ 0 := by
    intro h0; apply hlk; rw [hpr, vecMulVec_apply, h0, mul_zero]
  set f : Fin 3 ⊕ Fin 3 → R1 := Sum.elim (fun i => f7_xy i (Fin.snoc (α := fun _ => ℝ) w 1))
    (fun i => f7_cross Θᵀ i) with hf
  set v0 : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim 0 r with hv0
  have hv0ne : v0 ≠ 0 := by
    intro h0
    apply hrk
    simpa [hv0] using congrFun h0 (Sum.inr k)
  have hker : LinearMap.ker (Fintype.linearCombination ℝ f) = Submodule.span ℝ {v0} := by
    ext c
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, Fintype.sum_sum_type,
      Submodule.mem_span_singleton]
    simp only [hf, Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro hc
      obtain ⟨ha, hb⟩ := zxd_rel w Θ (fun i => c (Sum.inl i)) (fun i => c (Sum.inr i)) hc
      refine ⟨c (Sum.inr k) / r k, ?_⟩
      funext s
      rcases s with i | i
      · simp only [hv0, Pi.smul_apply, Sum.elim_inl, Pi.zero_apply, smul_zero]
        exact (congrFun ha i).symm
      · simp only [hv0, Pi.smul_apply, Sum.elim_inr, smul_eq_mul]
        have h3 := hb l i k
        beta_reduce at h3
        rw [hpr, vecMulVec_apply, vecMulVec_apply] at h3
        have e : c (Sum.inr i) * r k = c (Sum.inr k) * r i :=
          mul_left_cancel₀ hpl (by linear_combination h3)
        rw [div_mul_eq_mul_div, div_eq_iff hrk]
        linarith
    · rintro ⟨s, rfl⟩
      simp only [hv0, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, smul_eq_mul]
      rw [hpr]
      simp only [mul_smul, ← Finset.smul_sum, zxd_cross_vecMulVec, smul_zero, zero_smul, add_zero,
        Finset.sum_const_zero]
  have h1 := (Fintype.linearCombination ℝ f).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, hker, finrank_span_singleton hv0ne] at h1
  simp at h1
  omega

/-! ### Covering `Z_X` by three parametrized sets

Charts are taken relative to the fixed basis `zxBasis` of `R₁`, so only finitely many charts occur
(`t`, `s`, `t₁`, `t₂`, `i₀`, `τ`, `σ` range over finite types). Free parameters per chart:
`zxSetS` `2 + 16 + 28 = 46`; `zxSetG2` `3 + 8 + 4 + 28 = 43`; `zxSetG1` `3 + 4 + 8 + 28 = 43`.
(Compared with the plan: a complement spanned by basis vectors of `R₁` replaces the explicit
complements, which lowers the general-position counts.) -/

/-- A fixed basis of `R₁`. -/
def zxBasis : Module.Basis (Fin 11) ℝ R1 :=
  haveI : Module.Finite ℝ R1 := Module.finite_of_finrank_pos (by rw [finrank_R1]; norm_num)
  Module.finBasisOfFinrankEq ℝ R1 finrank_R1

/-- `∑_{a,b} c_{ab} u_a u_b ∈ R₂`. -/
def zxQuad {n : ℕ} (u : Fin n → R1) (c : Matrix (Fin n) (Fin n) ℝ) : R2 :=
  ∑ a, ∑ b, c a b • mul (u a) (u b)

/-- The rows `∑_l A_{jl} e_{τ l}` of a chart matrix `A`, in the basis vectors `e_{τ l}` of `R₁`. -/
def zxRows {k m : ℕ} (τ : Fin m → Fin 11) (A : Matrix (Fin k) (Fin m) ℝ) : Fin k → R1 :=
  fun j => ∑ l, A j l • zxBasis (τ l)

/-- Pivot normalization of a chart matrix: the identity on the columns `σ`. -/
def zxPivot {k m : ℕ} (σ : Fin k → Fin m) (A : Matrix (Fin k) (Fin m) ℝ) : Prop :=
  ∀ j j', A j (σ j') = if j = j' then 1 else 0

/-- Upper-triangular coefficient matrix. -/
def zxUpper {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ a b, b < a → c a b = 0

/-- Special position: `V^⊥ = E(β) ⊕ (4 rows)`. Parameters `β` (`β t = 1`), `A` (`4 × 8`, pivots),
`c` (upper triangular): `2 + 16 + 28 = 46`. -/
def zxSetS : Set R2 :=
  {P | ∃ (t : Fin 3) (β : Fin 3 → ℝ) (τ : Fin 8 → Fin 11) (σ : Fin 4 → Fin 8)
      (A : Matrix (Fin 4) (Fin 8) ℝ) (c : Matrix (Fin 7) (Fin 7) ℝ),
      β t = 1 ∧ zxPivot σ A ∧ zxUpper c ∧
      P = zxQuad (Fin.append (fun i => f7_xy i (Fin.snoc (α := fun _ => ℝ) β 0)) (zxRows τ A)) c}

/-- General position, `rank Θ ≥ 2`: `V^⊥ = E(w, 1) ⊕ X(Θ) ⊕ (1 row)`. Parameters `w`, `Θ`
(`Θ_s = 1`), `A` (`1 × 5`, pivot), `c`: `3 + 8 + 4 + 28 = 43`. -/
def zxSetG2 : Set R2 :=
  {P | ∃ (w : Fin 3 → ℝ) (s : Fin 3 × Fin 3) (Θ : Matrix (Fin 3) (Fin 3) ℝ) (τ : Fin 5 → Fin 11)
      (σ : Fin 1 → Fin 5) (A : Matrix (Fin 1) (Fin 5) ℝ) (c : Matrix (Fin 7) (Fin 7) ℝ),
      Θ s.1 s.2 = 1 ∧ zxPivot σ A ∧ zxUpper c ∧
      P = zxQuad (Fin.append (Fin.append (fun i => f7_xy i (Fin.snoc (α := fun _ => ℝ) w 1))
        (fun i => f7_cross Θᵀ i)) (zxRows τ A)) c}

/-- General position, `rank Θ = 1`, `Θ ∝ p rᵀ`: `V^⊥` is spanned by five of the six forms of the
rank dichotomy (`i₀` dropped) and two rows. Parameters `w`, `p`, `r` (`p_{t₁} = r_{t₂} = 1`), `A`
(`2 × 6`, pivots), `c`: `3 + 4 + 8 + 28 = 43`. -/
def zxSetG1 : Set R2 :=
  {P | ∃ (w p r : Fin 3 → ℝ) (t₁ t₂ : Fin 3) (i₀ : Fin 6) (τ : Fin 6 → Fin 11)
      (σ : Fin 2 → Fin 6) (A : Matrix (Fin 2) (Fin 6) ℝ) (c : Matrix (Fin 7) (Fin 7) ℝ),
      p t₁ = 1 ∧ r t₂ = 1 ∧ zxPivot σ A ∧ zxUpper c ∧
      P = zxQuad (Fin.append ((Fin.append (fun i => f7_xy i (Fin.snoc (α := fun _ => ℝ) w 1))
        (fun i => f7_cross (vecMulVec p r)ᵀ i)) ∘ i₀.succAbove) (zxRows τ A)) c}

lemma zxc_complement {M : Type*} [AddCommGroup M] [Module ℝ M] {n d : ℕ}
    (b : Module.Basis (Fin n) ℝ M) (E : Submodule ℝ M) (hE : Module.finrank ℝ E = d) :
    ∃ τ : Fin (n - d) → Fin n, LinearIndependent ℝ (b ∘ τ) ∧
      Disjoint E (Submodule.span ℝ (Set.range (b ∘ τ))) ∧
      E ⊔ Submodule.span ℝ (Set.range (b ∘ τ)) = ⊤ := by
  have : FiniteDimensional ℝ M := Module.Finite.of_basis b
  obtain ⟨κ, a, -, hspan, hli⟩ := exists_linearIndependent' ℝ (fun l => E.mkQ (b l))
  have htop : Submodule.span ℝ (Set.range (fun l => E.mkQ (b l))) = ⊤ := by
    rw [show (fun l => E.mkQ (b l)) = E.mkQ ∘ b from rfl, Set.range_comp, ← Submodule.map_span,
      b.span_eq, Submodule.map_top, LinearMap.range_eq_top.mpr E.mkQ_surjective]
  rw [htop] at hspan
  let B : Module.Basis κ ℝ (M ⧸ E) := Module.Basis.mk hli (by rw [Function.comp_def] at hspan ⊢; rw [hspan])
  have : Finite κ := Module.Finite.finite_basis B
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n - d := by
    have h1 := Submodule.finrank_quotient_add_finrank E
    rw [Module.finrank_eq_card_basis b, hE] at h1
    simp only [Fintype.card_fin] at h1
    rw [← Module.finrank_eq_card_basis B]; omega
  let e : κ ≃ Fin (n - d) := Fintype.equivFinOfCardEq hcard
  have hli' : LinearIndependent ℝ (fun i => E.mkQ (b (a (e.symm i)))) := by
    have := hli.comp e.symm e.symm.injective
    exact this
  have hli2 : LinearIndependent ℝ (b ∘ (a ∘ e.symm)) :=
    LinearIndependent.of_comp E.mkQ hli'
  refine ⟨a ∘ e.symm, hli2, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxE hxC
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxC
    have h0 : E.mkQ (∑ i, c i • (b ∘ (a ∘ e.symm)) i) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hxE
    rw [map_sum] at h0
    have := Fintype.linearIndependent_iff.mp hli' c (by simpa using h0)
    simp [this]
  · rw [eq_top_iff]
    intro x _
    have hmem : E.mkQ x ∈ Submodule.span ℝ (Set.range (fun i => E.mkQ (b (a (e.symm i))))) := by
      have : Submodule.span ℝ (Set.range (fun i => E.mkQ (b (a (e.symm i))))) = ⊤ := by
        rw [← hspan]
        congr 1
        ext z; simp only [Set.mem_range, Function.comp]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨e.symm i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨e i, by simp⟩
      rw [this]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    set z := ∑ i, c i • (b ∘ (a ∘ e.symm)) i
    have hz : z ∈ Submodule.span ℝ (Set.range (b ∘ (a ∘ e.symm))) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have : x - z ∈ E := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, ← hc]
      simp [z, map_sum]
    have := Submodule.add_mem_sup this hz
    simpa using this

/-- Charts relative to a basis: a subspace `K ⊇ E` with `dim K = dim E + k` is `E` plus the span of
the rows of a `k × (n - d)` matrix in pivot form, written in `n - d` of the basis vectors. -/
lemma zx_exists_chart {M : Type*} [AddCommGroup M] [Module ℝ M] {n d k : ℕ}
    (b : Module.Basis (Fin n) ℝ M) (E K : Submodule ℝ M) (hEK : E ≤ K)
    (hE : Module.finrank ℝ E = d) (hK : Module.finrank ℝ K = d + k) :
    ∃ (τ : Fin (n - d) → Fin n) (σ : Fin k → Fin (n - d)) (A : Matrix (Fin k) (Fin (n - d)) ℝ),
      (∀ j j', A j (σ j') = if j = j' then 1 else 0) ∧
      K = E ⊔ Submodule.span ℝ (Set.range fun j => ∑ l, A j l • b (τ l)) := by
  have : FiniteDimensional ℝ M := Module.Finite.of_basis b
  obtain ⟨τ, hli, hdis, hsup⟩ := zxc_complement b E hE
  set C := Submodule.span ℝ (Set.range (b ∘ τ)) with hC
  have hKeq : E ⊔ (K ⊓ C) = K := by
    rw [inf_comm, ← sup_inf_assoc_of_le C hEK, hsup]; simp
  have hdis2 : Disjoint E (K ⊓ C) := hdis.mono_right inf_le_right
  have hk : Module.finrank ℝ ↥(K ⊓ C) = k := by
    have := Submodule.finrank_sup_add_finrank_inf_eq E (K ⊓ C)
    rw [hKeq, hdis2.eq_bot, hE, hK] at this
    simp at this
    omega
  let Bc := Module.Basis.span hli
  set K' := (K ⊓ C).comap C.subtype with hK'
  have hee : C ⊓ (K ⊓ C) = K ⊓ C := inf_eq_right.mpr inf_le_right
  have hk' : Module.finrank ℝ K' = k := by
    rw [← Submodule.finrank_map_subtype_eq C K', hK', Submodule.map_comap_subtype, hee]
    exact hk
  obtain ⟨σ, A, -, hA, hKA⟩ := zx_exists_echelon Bc K' hk'
  refine ⟨τ, σ, A, hA, ?_⟩
  have hmap : K ⊓ C = Submodule.span ℝ (Set.range fun j => ∑ l, A j l • b (τ l)) := by
    have h := congrArg (Submodule.map C.subtype) hKA
    rw [hK', Submodule.map_comap_subtype, hee, Submodule.map_span, ← Set.range_comp] at h
    rw [h]
    congr 1
    ext z
    simp [Bc, Module.Basis.span_apply]
  rw [← hmap, hKeq]

/-- An element of the image of `Sym²(span u)` is `∑_{a ≤ b} c_{ab} u_a u_b`. -/
lemma zx_mem_sym2Image_span {n : ℕ} (u : Fin n → R1) {P : R2}
    (hP : P ∈ sym2Image (Submodule.span ℝ (Set.range u))) :
    ∃ c : Matrix (Fin n) (Fin n) ℝ, zxUpper c ∧ P = zxQuad u c := by
  have hall : ∀ P ∈ sym2Image (Submodule.span ℝ (Set.range u)),
      ∃ C : Matrix (Fin n) (Fin n) ℝ, P = zxQuad u C := by
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro f ⟨a, ha, b, hb, rfl⟩
      obtain ⟨α, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp ha
      obtain ⟨β, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hb
      refine ⟨Matrix.of fun i j => α i * β j, ?_⟩
      simp only [zxQuad, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        Matrix.of_apply, smul_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring_nf
    · exact ⟨0, by simp [zxQuad]⟩
    · rintro f g - - ⟨C, rfl⟩ ⟨D, rfl⟩
      exact ⟨C + D, by simp [zxQuad, add_smul, Finset.sum_add_distrib]⟩
    · rintro s f - ⟨C, rfl⟩
      exact ⟨s • C, by simp [zxQuad, smul_smul, Finset.smul_sum]⟩
  obtain ⟨C, rfl⟩ := hall P hP
  refine ⟨Matrix.of fun a b => if a < b then C a b + C b a else if a = b then C a b else 0,
    ?_, ?_⟩
  · intro a b hba
    simp [not_lt.mpr hba.le, hba.ne']
  · simp only [zxQuad, Matrix.of_apply]
    have key : ∀ a b : Fin n, C a b • mul (u a) (u b) =
        (if a < b then C a b • mul (u a) (u b) else 0) +
        (if a = b then C a b • mul (u a) (u b) else 0) +
        (if b < a then C a b • mul (u a) (u b) else 0) := by
      intro a b
      rcases lt_trichotomy a b with h | h | h
      · simp [h, h.ne, not_lt.mpr h.le]
      · subst h; simp
      · simp [h, h.ne', not_lt.mpr h.le]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => key a b]
    simp only [Finset.sum_add_distrib]
    have h3 : ∑ a, ∑ b, (if b < a then C a b • mul (u a) (u b) else 0) =
        ∑ a, ∑ b, (if a < b then C b a • mul (u a) (u b) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [mul_symm]
    rw [h3]
    have h4 : ∀ a b : Fin n, (if a < b then C a b + C b a else if a = b then C a b else 0) •
        mul (u a) (u b) = (if a < b then C a b • mul (u a) (u b) else 0) +
        (if a < b then C b a • mul (u a) (u b) else 0) +
        (if a = b then C a b • mul (u a) (u b) else 0) := by
      intro a b
      rcases lt_trichotomy a b with h | h | h
      · simp [h, h.ne, add_smul]
      · subst h; simp
      · simp [h.ne', not_lt.mpr h.le]
    simp_rw [h4, Finset.sum_add_distrib]
    abel

/-- A linearly dependent family keeps its span after dropping a suitable member. -/
lemma zx_exists_span_succAbove {M : Type*} [AddCommGroup M] [Module ℝ M] {n : ℕ}
    (f : Fin (n + 1) → M) (hf : ¬ LinearIndependent ℝ f) :
    ∃ i : Fin (n + 1),
      Submodule.span ℝ (Set.range f) = Submodule.span ℝ (Set.range (f ∘ i.succAbove)) := by
  rw [Fintype.not_linearIndependent_iff] at hf
  obtain ⟨g, hg, i, hi⟩ := hf
  refine ⟨i, le_antisymm ?_ (Submodule.span_mono ?_)⟩
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = i
    · subst hk
      rw [Fin.sum_univ_succAbove _ k] at hg
      have : f k = ∑ j, (-(g k)⁻¹ * g (k.succAbove j)) • (f ∘ k.succAbove) j := by
        have h2 : g k • f k = -∑ j, g (k.succAbove j) • f (k.succAbove j) :=
          eq_neg_of_add_eq_zero_left hg
        calc f k = (g k)⁻¹ • (g k • f k) := by rw [smul_smul, inv_mul_cancel₀ hi, one_smul]
          _ = _ := by
            rw [h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Function.comp, smul_smul, neg_mul, neg_smul]
      rw [this]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      exact Submodule.subset_span ⟨j, rfl⟩
  · exact Set.range_comp_subset_range _ _

/-- A rank-one `3 × 3` matrix is a nonzero multiple of `p rᵀ` with normalized `p`, `r`. -/
lemma zx_exists_rankOne (Θ : Matrix (Fin 3) (Fin 3) ℝ) (hΘ : Θ.rank = 1) :
    ∃ (p r : Fin 3 → ℝ) (t₁ t₂ : Fin 3) (μ : ℝ), p t₁ = 1 ∧ r t₂ = 1 ∧ μ ≠ 0 ∧
      Θ = μ • vecMulVec p r := by
  obtain ⟨p₀, r₀, hΘe⟩ := zxd_rank_one Θ hΘ
  obtain ⟨t₁, ht₁⟩ : ∃ t, p₀ t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [hΘe, show p₀ = 0 from funext hcon] at hΘ
    simp at hΘ
  obtain ⟨t₂, ht₂⟩ : ∃ t, r₀ t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [hΘe, show r₀ = 0 from funext hcon] at hΘ
    simp at hΘ
  refine ⟨fun k => p₀ k / p₀ t₁, fun l => r₀ l / r₀ t₂, t₁, t₂, p₀ t₁ * r₀ t₂,
    by simp [ht₁], by simp [ht₂], mul_ne_zero ht₁ ht₂, ?_⟩
  ext k l
  simp only [hΘe, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp

lemma zxG_append_comp {α : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) :
    Fin.append f g ∘ finSumFinEquiv = Sum.elim f g := by
  ext (i | j) <;> simp

lemma zxG_range_append {α : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) :
    Set.range (Fin.append f g) = Set.range f ∪ Set.range g := by
  rw [← Set.Sum.elim_range, ← zxG_append_comp, EquivLike.range_comp]

/-- Common assembly for `zxSetG2`, `zxSetG1`: if `d` forms of `V^⊥` span a `d`-dimensional
subspace and `d + k = 7`, then `P ∈ Sym²(V^⊥)` is a quadratic expression in these forms and the
`k` rows of a chart. -/
lemma zxG_assemble {P : R2} {V : Submodule ℝ (Matrix (Fin 3) (Fin 4) ℝ)} (hV : V ≤ Hmat)
    (h4 : Module.finrank ℝ V = 4) {d k : ℕ} (hdk : d + k = 7) (u : Fin d → R1)
    (hu : ∀ i, u i ∈ perpV V)
    (hd : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = d)
    (hP : P ∈ sym2Image (perpV V)) :
    ∃ (τ : Fin (11 - d) → Fin 11) (σ : Fin k → Fin (11 - d))
      (A : Matrix (Fin k) (Fin (11 - d)) ℝ) (c : Matrix (Fin (d + k)) (Fin (d + k)) ℝ),
      zxPivot σ A ∧ zxUpper c ∧ P = zxQuad (Fin.append u (zxRows τ A)) c := by
  have hEK : Submodule.span ℝ (Set.range u) ≤ perpV V := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hu i
  have hK : Module.finrank ℝ (perpV V) = d + k := by
    rw [zx_finrank_perpV V hV h4, hdk]
  obtain ⟨τ, σ, A, hA, hKeq⟩ := zx_exists_chart zxBasis _ _ hEK hd hK
  have hspan : perpV V = Submodule.span ℝ (Set.range (Fin.append u (zxRows τ A))) := by
    rw [zxG_range_append, Submodule.span_union, hKeq]
    rfl
  rw [hspan] at hP
  obtain ⟨c, hc, hPc⟩ := zx_mem_sym2Image_span _ hP
  exact ⟨τ, σ, A, c, hA, hc, hPc⟩

/-- Special position lands in `zxSetS`. -/
lemma zx_mem_setS {P : R2} {V : Submodule ℝ (Matrix (Fin 3) (Fin 4) ℝ)} (hV : V ≤ Hmat)
    (h4 : Module.finrank ℝ V = 4) (hS : SpecialPos V) (hP : P ∈ sym2Image (perpV V)) :
    P ∈ zxSetS := by
  obtain ⟨β₀, hβ0, h3, hker⟩ := hS
  have ht : ∃ t : Fin 3, β₀ t.castSucc ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hβ0
    funext j
    fin_cases j
    · exact hcon 0
    · exact hcon 1
    · exact hcon 2
    · exact h3
  obtain ⟨t, ht⟩ := ht
  set β : Fin 3 → ℝ := fun m => β₀ m.castSucc / β₀ t.castSucc with hβdef
  have hβt : β t = 1 := by simp only [hβdef]; exact div_self ht
  have hsnoc : Fin.snoc (α := fun _ => ℝ) β 0 = (β₀ t.castSucc)⁻¹ • β₀ := by
    funext j
    fin_cases j
    · simp [hβdef, div_eq_inv_mul, Fin.snoc]
    · simp [hβdef, div_eq_inv_mul, Fin.snoc]
    · simp [hβdef, div_eq_inv_mul, Fin.snoc]
    · have h3' : β₀ (Fin.last 3) = 0 := h3
      show Fin.snoc (α := fun _ => ℝ) β 0 (Fin.last 3) = (β₀ t.castSucc)⁻¹ * β₀ (Fin.last 3)
      rw [Fin.snoc_last, h3']; simp
  have hk : ∀ Z ∈ V, Z *ᵥ Fin.snoc (α := fun _ => ℝ) β 0 = 0 := by
    intro Z hZ
    rw [hsnoc, Matrix.mulVec_smul, hker Z hZ, smul_zero]
  have hne : Fin.snoc (α := fun _ => ℝ) β 0 ≠ 0 := by
    rw [hsnoc]
    exact smul_ne_zero (inv_ne_zero ht) hβ0
  obtain ⟨τ, σ, A, c, hpiv, hc, hPc⟩ := zxG_assemble hV h4 (d := 3) (k := 4) rfl
    (fun i => f7_xy i (Fin.snoc (α := fun _ => ℝ) β 0)) (fun i => zx_xy_mem_perpV V _ hk i)
    (by rw [finrank_span_eq_card (zx_linearIndependent_xy _ hne)]; simp) hP
  exact ⟨t, β, τ, σ, A, c, hβt, hpiv, hc, hPc⟩

/-- General position with `rank Θ ≥ 2` lands in `zxSetG2`. -/
lemma zx_mem_setG2 {P : R2} {V : Submodule ℝ (Matrix (Fin 3) (Fin 4) ℝ)} (hV : V ≤ Hmat)
    (h4 : Module.finrank ℝ V = 4) (w : Fin 3 → ℝ) (Θ : Matrix (Fin 3) (Fin 3) ℝ)
    (hker : ∀ Z ∈ V, Z *ᵥ Fin.snoc (α := fun _ => ℝ) w 1 = 0 ∧
      (Z.submatrix id Fin.castSucc * Θ).IsSymm)
    (hr : 2 ≤ Θ.rank) (hP : P ∈ sym2Image (perpV V)) : P ∈ zxSetG2 := by
  have hΘ0 : Θ ≠ 0 := by
    rintro rfl
    rw [Matrix.rank_zero] at hr
    omega
  obtain ⟨s, hs⟩ : ∃ s : Fin 3 × Fin 3, Θ s.1 s.2 ≠ 0 := by
    by_contra h
    exact hΘ0 (Matrix.ext fun i j => not_not.1 fun hij => h ⟨(i, j), hij⟩)
  set Θ' : Matrix (Fin 3) (Fin 3) ℝ := (Θ s.1 s.2)⁻¹ • Θ with hΘ'
  have hΘ's : Θ' s.1 s.2 = 1 := by
    simp [Θ', hs]
  have hr' : 2 ≤ Θ'.rank := by
    rw [hΘ', Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hs))]
    exact hr
  have hsym : ∀ Z ∈ V, (Z.submatrix id Fin.castSucc * Θ').IsSymm := fun Z hZ => by
    rw [hΘ', Matrix.mul_smul]
    exact (hker Z hZ).2.smul _
  set u : Fin (3 + 3) → R1 := Fin.append (fun i => f7_xy i (Fin.snoc (α := fun _ => ℝ) w 1))
    (fun i => f7_cross Θ'ᵀ i) with hu
  have hli : LinearIndependent ℝ u := by
    rw [← linearIndependent_equiv finSumFinEquiv, hu, zxG_append_comp]
    exact zx_linearIndependent_xy_cross w Θ' hr'
  have hmem : ∀ i, u i ∈ perpV V := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      rw [hu, Fin.append_left]
      exact zx_xy_mem_perpV V _ (fun Z hZ => (hker Z hZ).1) i
    | right i =>
      rw [hu, Fin.append_right]
      exact zx_cross_mem_perpV V Θ' hsym i
  have hd : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 3 + 3 := by
    rw [finrank_span_eq_card hli]
    simp
  obtain ⟨τ, σ, A, c, hA, hc, hPc⟩ := zxG_assemble hV h4 (k := 1) (by norm_num) u hmem hd hP
  exact ⟨w, s, Θ', τ, σ, A, c, hΘ's, hA, hc, hPc⟩

/-- General position with `rank Θ = 1` lands in `zxSetG1`. -/
lemma zx_mem_setG1 {P : R2} {V : Submodule ℝ (Matrix (Fin 3) (Fin 4) ℝ)} (hV : V ≤ Hmat)
    (h4 : Module.finrank ℝ V = 4) (w : Fin 3 → ℝ) (Θ : Matrix (Fin 3) (Fin 3) ℝ)
    (hker : ∀ Z ∈ V, Z *ᵥ Fin.snoc (α := fun _ => ℝ) w 1 = 0 ∧
      (Z.submatrix id Fin.castSucc * Θ).IsSymm)
    (hr : Θ.rank = 1) (hP : P ∈ sym2Image (perpV V)) : P ∈ zxSetG1 := by
  obtain ⟨p, r, t₁, t₂, μ, hp, hr2, hμ, hΘ⟩ := zx_exists_rankOne Θ hr
  set Θ' : Matrix (Fin 3) (Fin 3) ℝ := vecMulVec p r with hΘ'
  have hΘ'eq : Θ' = μ⁻¹ • Θ := by
    rw [hΘ, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hr' : Θ'.rank = 1 := by
    rw [hΘ'eq, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hμ))]
    exact hr
  have hsym : ∀ Z ∈ V, (Z.submatrix id Fin.castSucc * Θ').IsSymm := fun Z hZ => by
    rw [hΘ'eq, Matrix.mul_smul]
    exact (hker Z hZ).2.smul _
  set u : Fin (3 + 3) → R1 := Fin.append (fun i => f7_xy i (Fin.snoc (α := fun _ => ℝ) w 1))
    (fun i => f7_cross Θ'ᵀ i) with hu
  have hmem : ∀ i, u i ∈ perpV V := by
    intro i
    induction i using Fin.addCases with
    | left i =>
      rw [hu, Fin.append_left]
      exact zx_xy_mem_perpV V _ (fun Z hZ => (hker Z hZ).1) i
    | right i =>
      rw [hu, Fin.append_right]
      exact zx_cross_mem_perpV V Θ' hsym i
  have h5 : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = 5 := by
    have h := zx_finrank_span_xy_cross_of_rank_one w Θ' hr'
    rw [Set.Sum.elim_range] at h
    rw [hu, zxG_range_append]
    exact h
  have hnli : ¬ LinearIndependent ℝ u := by
    intro hli
    rw [finrank_span_eq_card hli] at h5
    simp at h5
  obtain ⟨i₀, hi₀⟩ := zx_exists_span_succAbove (n := 5) u hnli
  have hd : Module.finrank ℝ (Submodule.span ℝ (Set.range (u ∘ i₀.succAbove))) = 5 := by
    rw [← hi₀]
    exact h5
  obtain ⟨τ, σ, A, c, hA, hc, hPc⟩ :=
    zxG_assemble hV h4 (k := 2) (by norm_num) (u ∘ i₀.succAbove) (fun i => hmem _) hd hP
  exact ⟨w, p, r, t₁, t₂, i₀, τ, σ, A, c, hp, hr2, hA, hc, hPc⟩

lemma zxG_eq_zero_of_rank_eq_zero (Θ : Matrix (Fin 3) (Fin 3) ℝ) (h : Θ.rank = 0) : Θ = 0 := by
  rw [← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  ext i j
  have := congrFun (congrArg (fun f => f (Pi.single j 1)) h) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using this

/-- `Z_X` is covered by the three parametrized sets. -/
lemma zx_subset : ZX ⊆ zxSetS ∪ zxSetG2 ∪ zxSetG1 := by
  rintro P ⟨V, hV, h4, hpos, hP⟩
  rcases hpos with hS | ⟨w, Θ, hΘ, hker⟩
  · exact Or.inl (Or.inl (zx_mem_setS hV h4 hS hP))
  · have hrank : Θ.rank ≠ 0 := by
      intro h
      apply hΘ
      exact zxG_eq_zero_of_rank_eq_zero Θ h
    rcases Nat.lt_or_ge Θ.rank 2 with h | h
    · exact Or.inr (zx_mem_setG1 hV h4 w Θ hker (by omega) hP)
    · exact Or.inl (Or.inr (zx_mem_setG2 hV h4 w Θ hker h hP))

end PNTF.Fourfold
