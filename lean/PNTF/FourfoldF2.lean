import PNTF.FourfoldRankOne

/-!
# F2: commuting operators

Proofs of `BoundaryDataX.false_of_W_injective` and `BoundaryDataX.false_of_Y_injective`.

* `f2_Mmap Λ : R₁ → H`, `M(b)_{ij} = Λ(b x_i y_j)`: `f2_pairT_Mmap` (`⟨M(b), f⟩ = Λ(b [f])`),
  `f2_ker_Mmap` (`ker M = K`), `f2_range_Mmap` (`M(R₁) = V`; uses `finrank_Vsub_add_finrank_Kker`).
* Bisymmetry: `f2_lam Λ i j k l = Λ(x_i y_j x_k y_l)` is symmetric in `(i, k)` (`f2_lam_swap_x`),
  in `(j, l)` (`f2_lam_swap`), and under `(i, j) ↔ (k, l)` (`f2_lam_symm`).
* The complex picture: `f2_Gc Λ` (`(G C)_{ij} = ∑ Λ(x_i y_j x_k y_l) C_{kl}`), `f2_VC_eq_range`
  (`V(ℂ) = G(ℂ^{3×4})`), `f2_finrank_VC` (`dim_ℂ V(ℂ) = dim_ℝ V`), the pairing
  `f2_pairC` (`⟪C, D⟫ = ∑ C_{ij} D_{ij}`), `f2_exists_form` (the form `s⁻¹` on `V(ℂ)`, given by
  `B(Z, G D) = ⟪Z, D⟫`), `f2_pairC_Gc_vecMulVec_swap` (bisymmetry: `B(G(a βᵀ), G(a' β'ᵀ))` is
  symmetric in `(β, β')`).
* Abstract F2: `f2_exists_common_eigenvector`, `f2_exists_eigen`.
* F2: `f2_exists_rankOne_of_W_injective`, `f2_exists_rankOne_of_Y_injective`;
  `BoundaryDataX.f2_false_of_W_injective`, `BoundaryDataX.f2_false_of_Y_injective`.

Injectivity of the slice alone suffices: the hypotheses `I`, `hI`, `hdim` of `false_of_W_injective`
and `r = 3` of `false_of_Y_injective` are not needed (only `V(ℂ) ≠ 0`). If `W(a₀)` is injective on
`V(ℂ)`, its adjoint `g(a₀, ·) : ℂ⁴ → V(ℂ)` (`B(g(a, β), Z) = βᵀ Zᵀ a`) is onto, and bisymmetry gives
`W(a)(g(a₀, β)) = W(a₀)(g(a, β))`; so every `W(a)` maps into `W(a₀)(V(ℂ))` (the paper makes this
observation in F3).
-/

noncomputable section

open MvPolynomial Matrix

namespace PNTF.Fourfold

/-! ### Linear algebra -/

/-- A commuting family of endomorphisms of a finite-dimensional complex space has, for every finite
set of indices and every nonzero invariant subspace `E`, a common eigenvector in `E`. -/
lemma f2_exists_common_eigenvector {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (N : ι → Module.End ℂ V) (hN : ∀ i j, Commute (N i) (N j))
    (s : Finset ι) (E : Submodule ℂ V) (hE : E ≠ ⊥) (hEN : ∀ i, ∀ x ∈ E, N i x ∈ E) :
    ∃ v ∈ E, v ≠ 0 ∧ ∀ i ∈ s, ∃ c : ℂ, N i v = c • v := by
  classical
  have hmem : ∀ (f : Module.End ℂ V) (μ : ℂ) (y : V),
      y ∈ LinearMap.ker (f - μ • 1) ↔ f y = μ • y := by
    intro f μ y
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      sub_eq_zero]
  induction s using Finset.induction_on generalizing E with
  | empty =>
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
    exact ⟨v, hv, hv0, by simp⟩
  | insert j s _ ih =>
    have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((N j).restrict (hEN j))
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hxE' : (x : V) ∈ E ⊓ LinearMap.ker (N j - μ • 1) :=
      ⟨x.2, (hmem _ _ _).mpr (congrArg Subtype.val hx.apply_eq_smul)⟩
    have hE' : E ⊓ LinearMap.ker (N j - μ • 1) ≠ ⊥ := by
      intro h
      rw [h, Submodule.mem_bot] at hxE'
      exact hx.2 (Subtype.ext hxE')
    have hE'N : ∀ i, ∀ y ∈ E ⊓ LinearMap.ker (N j - μ • 1),
        N i y ∈ E ⊓ LinearMap.ker (N j - μ • 1) := by
      intro i y hy
      refine ⟨hEN i y hy.1, (hmem _ _ _).mpr ?_⟩
      rw [← mul_apply_eq_comp, (hN j i).eq, mul_apply_eq_comp, (hmem _ _ _).mp hy.2,
        map_smul]
    obtain ⟨v, hv, hv0, hvs⟩ := ih _ hE' hE'N
    refine ⟨v, hv.1, hv0, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨μ, (hmem _ _ _).mp hv.2⟩
    · exact hvs i hi

/-- F2, abstract form. Let `B` be a nondegenerate symmetric bilinear form on a finite-dimensional
complex space `V`, `W a : V → ℂⁿ` linear maps and `g a : ℂⁿ → V` their adjoints
(`B (g a β) Z = β · W a Z`), with the bisymmetry `B (g a β) (g a' β') = B (g a β') (g a' β)`.
If `W a₀` is injective, then `N_a = W(a₀)⁻¹ W(a)` is defined (`N_a (g a₀ β) = g a β`), the `N_a` are
self-adjoint and commute, and a common eigenvector `u` satisfies `W a u ∈ ℂ · W a₀ u` for all `a`
in any finite family. -/
lemma f2_exists_eigen {A V n m : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] [Fintype n] [DecidableEq n] [Fintype m]
    (B : LinearMap.BilinForm ℂ V) (hBs : ∀ Z Z', B Z Z' = B Z' Z)
    (hBnd : ∀ Z, (∀ Z', B Z Z' = 0) → Z = 0)
    (W : A → V →ₗ[ℂ] n → ℂ) (g : A → (n → ℂ) →ₗ[ℂ] V)
    (hg : ∀ a β Z, B (g a β) Z = β ⬝ᵥ W a Z)
    (hsym : ∀ a a' β β', B (g a β) (g a' β') = B (g a β') (g a' β))
    (a₀ : A) (hinj : ∀ Z, W a₀ Z = 0 → Z = 0) (e : m → A) :
    ∃ u : V, u ≠ 0 ∧ ∀ i, ∃ c : ℂ, W (e i) u = c • W a₀ u := by
  -- `g a₀` is onto: its image has zero orthogonal
  have hsurj : Function.Surjective (g a₀) := by
    rw [← LinearMap.range_eq_top]
    have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B)
      (LinearMap.range (g a₀))
    have hker : LinearMap.ker B = ⊥ := by
      rw [eq_bot_iff]
      intro Z hZ
      exact (Submodule.mem_bot ℂ).mpr (hBnd Z fun Z' => by rw [LinearMap.mem_ker.mp hZ]; rfl)
    have horth : B.orthogonal (LinearMap.range (g a₀)) = ⊥ := by
      rw [eq_bot_iff]
      intro Z hZ
      rw [LinearMap.BilinForm.mem_orthogonal_iff] at hZ
      refine (Submodule.mem_bot ℂ).mpr (hinj Z (funext fun j => ?_))
      have := hZ (g a₀ (Pi.single j 1)) (LinearMap.mem_range_self _ _)
      rwa [hg, single_one_dotProduct] at this
    rw [horth, hker, inf_bot_eq, finrank_bot, add_zero, add_zero] at h
    exact Submodule.eq_top_of_finrank_eq h
  -- vectors are determined by their pairings with the `g a₀ β`
  have hext : ∀ X Y : V, (∀ β, B X (g a₀ β) = B Y (g a₀ β)) → X = Y := by
    intro X Y h
    rw [← sub_eq_zero]
    refine hBnd _ fun Z => ?_
    obtain ⟨β, rfl⟩ := hsurj Z
    rw [map_sub, LinearMap.sub_apply, h, sub_self]
  -- `N a = W(a₀)⁻¹ W(a)`, characterized by `N a (g a₀ β) = g a β`
  have hkerle : ∀ a, LinearMap.ker (g a₀) ≤ LinearMap.ker (g a) := by
    intro a β hβ
    rw [LinearMap.mem_ker] at hβ ⊢
    refine hBnd _ fun Z => ?_
    obtain ⟨β', rfl⟩ := hsurj Z
    rw [hsym, hβ, map_zero]
  obtain ⟨N, hN⟩ : ∃ N : A → Module.End ℂ V, ∀ a β, N a (g a₀ β) = g a β := by
    refine ⟨fun a => (LinearMap.ker (g a₀)).liftQ (g a) (hkerle a) ∘ₗ
      (LinearMap.quotKerEquivOfSurjective (g a₀) hsurj).symm.toLinearMap, fun a β => ?_⟩
    have h0 : (LinearMap.quotKerEquivOfSurjective (g a₀) hsurj).symm (g a₀ β) =
        Submodule.Quotient.mk β := by
      rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h0, Submodule.liftQ_apply]
  have hWN : ∀ a Z, W a₀ (N a Z) = W a Z := by
    intro a Z
    obtain ⟨β, rfl⟩ := hsurj Z
    rw [hN]
    funext j
    have h1 := hg a₀ (Pi.single j 1) (g a β)
    have h2 := hg a (Pi.single j 1) (g a₀ β)
    rw [single_one_dotProduct] at h1 h2
    rw [← h1, ← h2, hBs, hsym]
  -- the `N a` are self-adjoint
  have hadj : ∀ a X Y, B (N a X) Y = B X (N a Y) := by
    intro a X Y
    obtain ⟨β, rfl⟩ := hsurj X
    obtain ⟨β', rfl⟩ := hsurj Y
    rw [hN, hN, hsym, hBs]
  -- the `N a` commute
  have hcomm : ∀ a a', Commute (N a) (N a') := by
    intro a a'
    refine LinearMap.ext fun X => ?_
    obtain ⟨β, rfl⟩ := hsurj X
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hN, hN]
    refine hext _ _ fun β' => ?_
    rw [hadj, hadj, hN, hN, hsym, hBs]
  obtain ⟨u, -, hu0, hu⟩ := f2_exists_common_eigenvector (fun i => N (e i))
    (fun i j => hcomm _ _) Finset.univ ⊤ top_ne_bot (fun _ _ _ => Submodule.mem_top)
  refine ⟨u, hu0, fun i => ?_⟩
  obtain ⟨c, hc⟩ := hu i (Finset.mem_univ _)
  exact ⟨c, by rw [← hWN, hc, map_smul]⟩

/-! ### `T_{(1,1)}` and `R₁` are spanned by the `x_i y_j` -/

lemma f2_coeff_xy (i k : Fin 3) (j l : Fin 4) :
    (X (.inl i) * X (.inr j) : T).coeff (expXY k l) = if i = k ∧ j = l then 1 else 0 := by
  rw [X, X, monomial_mul_monomial, one_mul, coeff_monomial, ← expXY]
  simp only [pairing_expXY_eq_iff]

/-- The form `x_i y_j`, as an element of `T_{(1,1)}`. -/
def f2_xy (i : Fin 3) (j : Fin 4) : Bihom 1 1 := ⟨(X (Sum.inl i) * X (Sum.inr j) : T), xy_mem i j⟩

lemma f2_coeff_sum_xy (c : Fin 3 → Fin 4 → ℝ) (k : Fin 3) (l : Fin 4) :
    ((∑ i, ∑ j, c i j • f2_xy i j : Bihom 1 1) : T).coeff (expXY k l) = c k l := by
  simp [f2_xy, f2_coeff_xy, ite_and]

/-- Every form of bidegree `(1,1)` is `∑ f_{ij} x_i y_j`. -/
lemma f2_eq_sum_xy (f : Bihom 1 1) : f = ∑ i, ∑ j, (f : T).coeff (expXY i j) • f2_xy i j := by
  have hli : LinearIndependent ℝ (fun p : Fin 3 × Fin 4 => f2_xy p.1 p.2) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have := congrArg (fun f : Bihom 1 1 => (f : T).coeff (expXY p.1 p.2)) hc
    simp only [Fintype.sum_prod_type] at this
    rw [f2_coeff_sum_xy (fun i j => c (i, j))] at this
    simpa using this
  have hspan := hli.span_eq_top_of_card_eq_finrank (by rw [dims_finrank_Bihom]; simp)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (hspan ▸ Submodule.mem_top : f ∈ Submodule.span ℝ _)
  rw [Fintype.sum_prod_type] at hc
  have hcoeff : ∀ i j, (f : T).coeff (expXY i j) = c (i, j) := by
    intro i j
    rw [← hc, f2_coeff_sum_xy (fun i j => c (i, j))]
  simp only [hcoeff]
  exact hc.symm

/-- In `R₁`, `[f] = ∑ f_{ij} x_i y_j`. -/
lemma f2_mk_eq_sum (f : Bihom 1 1) :
    (Submodule.Quotient.mk f : R1) = ∑ i, ∑ j, (f : T).coeff (expXY i j) • uxy i j := by
  change ideal1.mkQ f = _
  conv_lhs => rw [f2_eq_sum_xy f]
  simp only [map_sum, map_smul]
  rfl

/-- Every element of `R₁` is a combination of the `x_i y_j`. -/
lemma f2_exists_eq_sum_uxy (b : R1) : ∃ c : Matrix (Fin 3) (Fin 4) ℝ,
    b = ∑ i, ∑ j, c i j • uxy i j := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  exact ⟨Matrix.of fun i j => (f : T).coeff (expXY i j), f2_mk_eq_sum f⟩

/-- `x₁y₁ + x₂y₂ + x₃y₃ = 0` in `R₁`. -/
lemma f2_uxy_trace : uxy 0 0 + uxy 1 1 + uxy 2 2 = 0 := by
  have hq : (⟨q, q_mem⟩ : Bihom 1 1) ∈ ideal1 :=
    ⟨1, (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (isWeightedHomogeneous_one ℝ bideg),
      by simp⟩
  have h := (Submodule.Quotient.mk_eq_zero ideal1).mpr hq
  rw [← h]
  simp only [uxy, ← Submodule.Quotient.mk_add]
  congr 1
  apply Subtype.ext
  simp [q, Fin.sum_univ_three]

/-! ### The map `M : R₁ → V`, `M(b)_{ij} = Λ(b · x_i y_j)` -/

/-- `M(b)_{ij} = Λ(b · x_i y_j)`: the functional `Q_Λ(b, ·)` on `R₁` as a `3 × 4` matrix. Its range
is `V` (`f2_range_Mmap`) and its kernel is `K` (`f2_ker_Mmap`). -/
def f2_Mmap (Λ : Module.Dual ℝ R2) : R1 →ₗ[ℝ] Matrix (Fin 3) (Fin 4) ℝ where
  toFun b := Matrix.of fun i j => Λ (mul b (uxy i j))
  map_add' b b' := by ext i j; simp
  map_smul' c b := by ext i j; simp

@[simp] lemma f2_Mmap_apply (Λ : Module.Dual ℝ R2) (b : R1) (i : Fin 3) (j : Fin 4) :
    f2_Mmap Λ b i j = Λ (mul b (uxy i j)) := rfl

/-- `⟨M(b), f⟩ = Λ(b · [f])`. -/
lemma f2_pairT_Mmap (Λ : Module.Dual ℝ R2) (b : R1) (f : Bihom 1 1) :
    pairT (f2_Mmap Λ b) f = Λ (mul b (Submodule.Quotient.mk f)) := by
  rw [f2_mk_eq_sum f]
  simp [pairT, map_sum, map_smul, mul_comm]

lemma f2_Mmap_mem_Vsub (Λ : Module.Dual ℝ R2) (b : R1) : f2_Mmap Λ b ∈ Vsub Λ := by
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · change trq (f2_Mmap Λ b) = 0
    simp only [trq, LinearMap.coe_mk, AddHom.coe_mk, f2_Mmap_apply]
    rw [← map_add, ← map_add, ← map_add, ← map_add, f2_uxy_trace, map_zero, map_zero]
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply]
    intro f hf
    rw [f2_pairT_Mmap, mul_symm]
    have := LinearMap.congr_fun (LinearMap.mem_ker.mp hf) b
    simpa [QL] using this

lemma f2_ker_Mmap (Λ : Module.Dual ℝ R2) : LinearMap.ker (f2_Mmap Λ) = Kker Λ := by
  ext b
  simp only [LinearMap.mem_ker, Kker]
  constructor
  · intro h
    refine LinearMap.ext fun b' => ?_
    obtain ⟨c, rfl⟩ := f2_exists_eq_sum_uxy b'
    have h' : ∀ i j, Λ (mul b (uxy i j)) = 0 := fun i j => by
      rw [← f2_Mmap_apply, h]; rfl
    simp [QL, map_sum, map_smul, h']
  · intro h
    ext i j
    have := LinearMap.congr_fun h (uxy i j)
    simpa [QL] using this

/-- `M(R₁) = V` (by `dim V + dim K = 11`). -/
lemma f2_range_Mmap (Λ : Module.Dual ℝ R2) : LinearMap.range (f2_Mmap Λ) = Vsub Λ := by
  have hle : LinearMap.range (f2_Mmap Λ) ≤ Vsub Λ := by
    rintro _ ⟨b, rfl⟩
    exact f2_Mmap_mem_Vsub Λ b
  apply Submodule.eq_of_le_of_finrank_eq hle
  have : Module.Finite ℝ R1 := Module.finite_of_finrank_pos (by rw [finrank_R1]; norm_num)
  have h1 := LinearMap.finrank_range_add_finrank_ker (f2_Mmap Λ)
  have h2 := finrank_Vsub_add_finrank_Kker Λ
  rw [f2_ker_Mmap, finrank_R1] at h1
  omega

/-! ### Bisymmetry -/

/-- `Λ(x_i y_j · x_k y_l)`. -/
def f2_lam (Λ : Module.Dual ℝ R2) (i : Fin 3) (j : Fin 4) (k : Fin 3) (l : Fin 4) : ℝ :=
  Λ (mul (uxy i j) (uxy k l))

/-- `x_i y_j · x_k y_l = x_i y_l · x_k y_j` in `R₂`. -/
lemma f2_mul_uxy_swap (i k : Fin 3) (j l : Fin 4) :
    mul (uxy i j) (uxy k l) = mul (uxy i l) (uxy k j) := by
  simp only [uxy, mul_mk]
  congr 1
  apply Subtype.ext
  simp only [mulBihom_apply_coe]
  ring

/-- Bisymmetry: `Λ(x_i y_j x_k y_l)` is symmetric in `(j, l)`. -/
lemma f2_lam_swap (Λ : Module.Dual ℝ R2) (i k : Fin 3) (j l : Fin 4) :
    f2_lam Λ i j k l = f2_lam Λ i l k j := by
  rw [f2_lam, f2_lam, f2_mul_uxy_swap]

lemma f2_lam_symm (Λ : Module.Dual ℝ R2) (i k : Fin 3) (j l : Fin 4) :
    f2_lam Λ i j k l = f2_lam Λ k l i j := by
  rw [f2_lam, f2_lam, mul_symm]

/-- Bisymmetry: `Λ(x_i y_j x_k y_l)` is symmetric in `(i, k)`. -/
lemma f2_lam_swap_x (Λ : Module.Dual ℝ R2) (i k : Fin 3) (j l : Fin 4) :
    f2_lam Λ i j k l = f2_lam Λ k j i l := by
  rw [f2_lam_symm, f2_lam_swap]

lemma f2_Mmap_sum (Λ : Module.Dual ℝ R2) (c : Matrix (Fin 3) (Fin 4) ℝ) (i : Fin 3) (j : Fin 4) :
    f2_Mmap Λ (∑ k, ∑ l, c k l • uxy k l) i j = ∑ k, ∑ l, f2_lam Λ i j k l * c k l := by
  simp only [f2_Mmap_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [f2_lam, mul_symm (uxy i j), mul_comm]

/-! ### The complex picture: `V(ℂ) = G(ℂ^{3×4})` -/

/-- `(G C)_{ij} = ∑_{kl} Λ(x_i y_j x_k y_l) C_{kl}` on complex `3 × 4` matrices. Its range is
`V(ℂ)` (`f2_VC_eq_range`). -/
def f2_Gc (Λ : Module.Dual ℝ R2) : Matrix (Fin 3) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 4) ℂ where
  toFun C := Matrix.of fun i j => ∑ q : Fin 3 × Fin 4, (f2_lam Λ i j q.1 q.2 : ℂ) * C q.1 q.2
  map_add' C D := by ext i j; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c C := by ext i j; simp [Finset.mul_sum, mul_left_comm]

lemma f2_Gc_apply (Λ : Module.Dual ℝ R2) (C : Matrix (Fin 3) (Fin 4) ℂ) (i : Fin 3) (j : Fin 4) :
    f2_Gc Λ C i j = ∑ q : Fin 3 × Fin 4, (f2_lam Λ i j q.1 q.2 : ℂ) * C q.1 q.2 := rfl

/-- On real matrices, `G` is `M` (composed with `c ↦ ∑ c_{kl} x_k y_l`). -/
lemma f2_Gc_map (Λ : Module.Dual ℝ R2) (c : Matrix (Fin 3) (Fin 4) ℝ) :
    f2_Gc Λ (c.map (algebraMap ℝ ℂ)) =
      (f2_Mmap Λ (∑ k, ∑ l, c k l • uxy k l)).map (algebraMap ℝ ℂ) := by
  ext i j
  rw [Matrix.map_apply, f2_Mmap_sum, f2_Gc_apply, Fintype.sum_prod_type]
  simp

/-- `V(ℂ) = G(ℂ^{3×4})` (uses `M(R₁) = V`). -/
lemma f2_VC_eq_range (Λ : Module.Dual ℝ R2) : VC Λ = LinearMap.range (f2_Gc Λ) := by
  apply le_antisymm
  · rw [VC, Submodule.span_le]
    rintro _ ⟨Z, hZ, rfl⟩
    rw [SetLike.mem_coe, ← f2_range_Mmap] at hZ
    obtain ⟨b, rfl⟩ := hZ
    obtain ⟨c, rfl⟩ := f2_exists_eq_sum_uxy b
    exact ⟨c.map (algebraMap ℝ ℂ), f2_Gc_map Λ c⟩
  · rintro _ ⟨C, rfl⟩
    have hC : C = (C.map Complex.re).map (algebraMap ℝ ℂ) +
        Complex.I • (C.map Complex.im).map (algebraMap ℝ ℂ) := by
      ext i j
      simp [Complex.ext_iff]
    rw [hC, map_add, map_smul, f2_Gc_map, f2_Gc_map]
    exact add_mem (Submodule.subset_span ⟨_, f2_Mmap_mem_Vsub _ _, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, f2_Mmap_mem_Vsub _ _, rfl⟩))

/-- `dim_ℂ V(ℂ) = dim_ℝ V`. -/
lemma f2_finrank_VC (Λ : Module.Dual ℝ R2) :
    Module.finrank ℂ (VC Λ) = Module.finrank ℝ (Vsub Λ) := by
  set b := Module.finBasis ℝ (Vsub Λ)
  set v : Fin (Module.finrank ℝ (Vsub Λ)) → Matrix (Fin 3) (Fin 4) ℂ :=
    fun k => (b k : Matrix (Fin 3) (Fin 4) ℝ).map (algebraMap ℝ ℂ) with hv
  have hspan : VC Λ = Submodule.span ℂ (Set.range v) := by
    apply le_antisymm
    · rw [VC, Submodule.span_le]
      rintro _ ⟨Z, hZ, rfl⟩
      have hZ' : Z = ∑ k, b.repr ⟨Z, hZ⟩ k • (b k : Matrix (Fin 3) (Fin 4) ℝ) := by
        have := congrArg Subtype.val (b.sum_repr ⟨Z, hZ⟩)
        rw [Submodule.coe_sum] at this
        simpa using this.symm
      have hmap : Z.map (algebraMap ℝ ℂ) = ∑ k, (b.repr ⟨Z, hZ⟩ k : ℂ) • v k := by
        conv_lhs => rw [hZ']
        ext i j
        simp [hv, Matrix.sum_apply]
      rw [SetLike.mem_coe]
      change Z.map (algebraMap ℝ ℂ) ∈ _
      rw [hmap]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨b k, (b k).2, rfl⟩
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hpart : ∀ φ : ℂ →ₗ[ℝ] ℝ, (∀ (z : ℂ) (x : ℝ), φ (z * x) = φ z * x) →
        ∑ k, φ (g k) • b k = 0 := by
      intro φ hφ
      apply Subtype.ext
      ext i j
      have := congrArg φ (congrFun (congrFun hg i) j)
      simp only [Matrix.sum_apply, Matrix.smul_apply, hv, Matrix.map_apply, smul_eq_mul,
        map_sum, Complex.coe_algebraMap, hφ, Matrix.zero_apply, map_zero] at this
      simpa [Matrix.sum_apply] using this
    have h1 := Fintype.linearIndependent_iff.mp b.linearIndependent _
      (hpart Complex.reLm fun z x => by simp) k
    have h2 := Fintype.linearIndependent_iff.mp b.linearIndependent _
      (hpart Complex.imLm fun z x => by simp) k
    exact Complex.ext h1 h2
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-! ### The form `s⁻¹` on `V(ℂ)` -/

/-- The bilinear pairing `⟪C, D⟫ = ∑ C_{ij} D_{ij}` of complex `3 × 4` matrices. -/
def f2_pairC : Matrix (Fin 3) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 4) ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun C D => ∑ p : Fin 3 × Fin 4, C p.1 p.2 * D p.1 p.2)
    (fun C₁ C₂ D => by simp [add_mul, Finset.sum_add_distrib])
    (fun c C D => by simp [Finset.mul_sum, mul_assoc])
    (fun C D₁ D₂ => by simp [mul_add, Finset.sum_add_distrib])
    (fun c C D => by simp [Finset.mul_sum, mul_left_comm])

lemma f2_pairC_apply (C D : Matrix (Fin 3) (Fin 4) ℂ) :
    f2_pairC C D = ∑ p : Fin 3 × Fin 4, C p.1 p.2 * D p.1 p.2 := rfl

lemma f2_pairC_comm (C D : Matrix (Fin 3) (Fin 4) ℂ) : f2_pairC C D = f2_pairC D C := by
  simp only [f2_pairC_apply, mul_comm]

lemma f2_pairC_single (C : Matrix (Fin 3) (Fin 4) ℂ) (i : Fin 3) (j : Fin 4) :
    f2_pairC C (Matrix.single i j 1) = C i j := by
  rw [f2_pairC_apply, Finset.sum_eq_single (i, j)]
  · simp
  · rintro ⟨k, l⟩ _ hkl
    rw [Matrix.single_apply_of_ne, mul_zero]
    rintro ⟨rfl, rfl⟩
    exact hkl rfl
  · simp

/-- `⟪C, a βᵀ⟫ = aᵀ C β = βᵀ (Cᵀ a)`. -/
lemma f2_pairC_vecMulVec (C : Matrix (Fin 3) (Fin 4) ℂ) (a : Fin 3 → ℂ) (β : Fin 4 → ℂ) :
    f2_pairC C (vecMulVec a β) = β ⬝ᵥ (a ᵥ* C) := by
  rw [dotProduct_comm, ← dotProduct_mulVec, f2_pairC_apply, Fintype.sum_prod_type]
  simp only [vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `G` is symmetric for `⟪·, ·⟫`. -/
lemma f2_pairC_Gc (Λ : Module.Dual ℝ R2) (C D : Matrix (Fin 3) (Fin 4) ℂ) :
    f2_pairC (f2_Gc Λ C) D = f2_pairC C (f2_Gc Λ D) := by
  simp only [f2_pairC_apply, f2_Gc_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [f2_lam_symm]
  ring

/-- Bisymmetry in the complex picture: `⟪G(a βᵀ), a' β'ᵀ⟫` is symmetric in `(β, β')`. -/
lemma f2_pairC_Gc_vecMulVec_swap (Λ : Module.Dual ℝ R2) (a a' : Fin 3 → ℂ) (β β' : Fin 4 → ℂ) :
    f2_pairC (f2_Gc Λ (vecMulVec a β)) (vecMulVec a' β') =
      f2_pairC (f2_Gc Λ (vecMulVec a β')) (vecMulVec a' β) := by
  simp only [f2_pairC_apply, f2_Gc_apply, vecMulVec_apply, Finset.sum_mul]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let σ : (Fin 3 × Fin 4) × (Fin 3 × Fin 4) ≃ (Fin 3 × Fin 4) × (Fin 3 × Fin 4) :=
    ⟨fun x => ((x.1.1, x.2.2), (x.2.1, x.1.2)), fun x => ((x.1.1, x.2.2), (x.2.1, x.1.2)),
      fun _ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv σ _ _ fun x => ?_
  simp only [σ, Equiv.coe_fn_mk]
  rw [f2_lam_swap Λ x.1.1 x.2.1 x.1.2 x.2.2]
  ring

/-- The form `s⁻¹` on `V(ℂ) = G(ℂ^{3×4})`: the symmetric nondegenerate bilinear form with
`B(Z, G D) = ⟪Z, D⟫`. On `Z = G C` it is `B(G C, G D) = ⟪C, G D⟫`, the complexification of
`Q_Λ` read through `M`. -/
lemma f2_exists_form (Λ : Module.Dual ℝ R2) :
    ∃ B : LinearMap.BilinForm ℂ (LinearMap.range (f2_Gc Λ)),
      (∀ Z Z', B Z Z' = B Z' Z) ∧ (∀ Z, (∀ Z', B Z Z' = 0) → Z = 0) ∧
      ∀ Z D, B Z ⟨f2_Gc Λ D, LinearMap.mem_range_self _ D⟩ = f2_pairC Z D := by
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective (f2_Gc Λ).rangeRestrict
    (LinearMap.range_rangeRestrict _)
  have hGσ : ∀ Z : LinearMap.range (f2_Gc Λ), f2_Gc Λ (σ Z) = Z := fun Z =>
    congrArg Subtype.val (LinearMap.congr_fun hσ Z)
  have hB : ∀ (Z : LinearMap.range (f2_Gc Λ)) D, f2_pairC (σ Z) (f2_Gc Λ D) = f2_pairC Z D := by
    intro Z D
    rw [← f2_pairC_Gc, hGσ]
  refine ⟨(f2_pairC ∘ₗ σ).compl₂ (LinearMap.range (f2_Gc Λ)).subtype, ?_, ?_, ?_⟩
  · intro Z Z'
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, Submodule.subtype_apply]
    conv_lhs => rw [← hGσ Z']
    rw [hB, f2_pairC_comm]
  · intro Z hZ
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    have := hZ ⟨f2_Gc Λ (Matrix.single i j 1), LinearMap.mem_range_self _ _⟩
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [hB, f2_pairC_single] at this
    simpa using this
  · intro Z D
    exact hB Z D

/-! ### F2 -/

/-- F2 for the slices `W(a) : Z ↦ Zᵀ a`: if `W(a₀)` is injective on `V(ℂ) ≠ 0`, then `V(ℂ)`
contains a rank-one matrix. No hypothesis on the images of the slices is needed: that every `W(a)`
maps into `W(a₀)(V(ℂ))` follows from bisymmetry (see `f2_exists_eigen`). -/
lemma f2_exists_rankOne_of_W_injective (Λ : Module.Dual ℝ R2) (hV : VC Λ ≠ ⊥)
    (a₀ : Fin 3 → ℂ) (hinj : ∀ Z ∈ VC Λ, a₀ ᵥ* Z = 0 → Z = 0) :
    ∃ (x : Fin 3 → ℂ) (y : Fin 4 → ℂ), x ≠ 0 ∧ y ≠ 0 ∧ vecMulVec x y ∈ VC Λ := by
  rw [f2_VC_eq_range] at hV hinj ⊢
  set V := LinearMap.range (f2_Gc Λ)
  obtain ⟨B, hBs, hBnd, hBG⟩ := f2_exists_form Λ
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV
  let W : (Fin 3 → ℂ) → V →ₗ[ℂ] Fin 4 → ℂ := fun a =>
    { toFun := fun Z => a ᵥ* (Z : Matrix (Fin 3) (Fin 4) ℂ)
      map_add' := fun Z Z' => vecMul_add _ _ _
      map_smul' := fun c Z => vecMul_smul _ _ _ }
  let g : (Fin 3 → ℂ) → (Fin 4 → ℂ) →ₗ[ℂ] V := fun a =>
    (f2_Gc Λ).rangeRestrict ∘ₗ vecMulVecBilin ℂ ℂ a
  have hgdef : ∀ a β, g a β = ⟨f2_Gc Λ (vecMulVec a β), LinearMap.mem_range_self _ _⟩ :=
    fun a β => rfl
  have hg : ∀ a β Z, B (g a β) Z = β ⬝ᵥ W a Z := by
    intro a β Z
    rw [hBs, hgdef, hBG, f2_pairC_vecMulVec]
    rfl
  have hsym : ∀ a a' β β', B (g a β) (g a' β') = B (g a β') (g a' β) := by
    intro a a' β β'
    rw [hgdef a' β', hgdef a' β, hBG, hBG]
    exact f2_pairC_Gc_vecMulVec_swap Λ a a' β β'
  obtain ⟨u, hu0, hu⟩ := f2_exists_eigen B hBs hBnd W g hg hsym a₀
    (fun Z hZ => Subtype.ext (hinj Z Z.2 hZ)) (fun i : Fin 3 => Pi.single i 1)
  choose μ hμ using hu
  have hu_eq : (u : Matrix (Fin 3) (Fin 4) ℂ) = vecMulVec μ (a₀ ᵥ* (u : Matrix _ _ ℂ)) := by
    ext i j
    have := congrFun (hμ i) j
    simp only [W, LinearMap.coe_mk, AddHom.coe_mk, single_one_vecMul, Pi.smul_apply,
      smul_eq_mul] at this
    rw [vecMulVec_apply, ← this]
    rfl
  refine ⟨μ, a₀ ᵥ* (u : Matrix (Fin 3) (Fin 4) ℂ), ?_, ?_, by rw [← hu_eq]; exact u.2⟩
  · rintro rfl
    apply hu0
    apply Subtype.ext
    rw [hu_eq]
    ext i j
    simp
  · intro h
    exact hu0 (Subtype.ext (hinj u u.2 h))

/-- F2 for the slices `Y(β) : Z ↦ Z β`: if `Y(β₀)` is injective on `V(ℂ) ≠ 0`, then `V(ℂ)`
contains a rank-one matrix. -/
lemma f2_exists_rankOne_of_Y_injective (Λ : Module.Dual ℝ R2) (hV : VC Λ ≠ ⊥)
    (β₀ : Fin 4 → ℂ) (hinj : ∀ Z ∈ VC Λ, Z *ᵥ β₀ = 0 → Z = 0) :
    ∃ (x : Fin 3 → ℂ) (y : Fin 4 → ℂ), x ≠ 0 ∧ y ≠ 0 ∧ vecMulVec x y ∈ VC Λ := by
  rw [f2_VC_eq_range] at hV hinj ⊢
  set V := LinearMap.range (f2_Gc Λ)
  obtain ⟨B, hBs, hBnd, hBG⟩ := f2_exists_form Λ
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV
  let Y : (Fin 4 → ℂ) → V →ₗ[ℂ] Fin 3 → ℂ := fun β =>
    { toFun := fun Z => (Z : Matrix (Fin 3) (Fin 4) ℂ) *ᵥ β
      map_add' := fun Z Z' => add_mulVec _ _ _
      map_smul' := fun c Z => smul_mulVec _ _ _ }
  let g : (Fin 4 → ℂ) → (Fin 3 → ℂ) →ₗ[ℂ] V := fun β =>
    (f2_Gc Λ).rangeRestrict ∘ₗ (vecMulVecBilin ℂ ℂ).flip β
  have hgdef : ∀ β a, g β a = ⟨f2_Gc Λ (vecMulVec a β), LinearMap.mem_range_self _ _⟩ :=
    fun β a => rfl
  have hg : ∀ β a Z, B (g β a) Z = a ⬝ᵥ Y β Z := by
    intro β a Z
    rw [hBs, hgdef, hBG, f2_pairC_vecMulVec, dotProduct_comm, ← dotProduct_mulVec]
    rfl
  have hsym : ∀ β β' a a', B (g β a) (g β' a') = B (g β a') (g β' a) := by
    intro β β' a a'
    rw [hgdef β' a', hgdef β' a, hBG, hBG]
    change f2_pairC (f2_Gc Λ (vecMulVec a β)) (vecMulVec a' β') =
      f2_pairC (f2_Gc Λ (vecMulVec a' β)) (vecMulVec a β')
    rw [f2_pairC_Gc_vecMulVec_swap, f2_pairC_Gc, f2_pairC_comm]
  obtain ⟨u, hu0, hu⟩ := f2_exists_eigen B hBs hBnd Y g hg hsym β₀
    (fun Z hZ => Subtype.ext (hinj Z Z.2 hZ)) (fun j : Fin 4 => Pi.single j 1)
  choose μ hμ using hu
  have hu_eq : (u : Matrix (Fin 3) (Fin 4) ℂ) = vecMulVec ((u : Matrix _ _ ℂ) *ᵥ β₀) μ := by
    ext i j
    have := congrFun (hμ j) i
    simp only [Y, LinearMap.coe_mk, AddHom.coe_mk, mulVec_single_one, Pi.smul_apply,
      smul_eq_mul] at this
    rw [vecMulVec_apply, mul_comm, ← this]
    rfl
  refine ⟨(u : Matrix (Fin 3) (Fin 4) ℂ) *ᵥ β₀, μ, ?_, ?_, by rw [← hu_eq]; exact u.2⟩
  · intro h
    exact hu0 (Subtype.ext (hinj u u.2 h))
  · rintro rfl
    apply hu0
    apply Subtype.ext
    rw [hu_eq]
    ext i j
    simp

namespace BoundaryDataX

variable (B : BoundaryDataX)

/-- `V(ℂ) ≠ 0`, as `r ≥ 2`. -/
lemma f2_VC_ne_bot : VC B.Λ ≠ ⊥ := by
  intro h
  have h2 := B.two_le_finrank_V
  rw [← f2_finrank_VC, h, finrank_bot] at h2
  omega

/-- F2: no slice `W(a₀) : Z ↦ Zᵀ a₀` is injective on `V(ℂ)`.

FORMALIZATION NOTE: not a statement of the paper. It is `false_of_W_injective` without the
space `I` (the images of the `W(a)` automatically lie in `W(a₀)(V(ℂ))`, by bisymmetry), stated
separately so that F3–F5 can apply F2 directly to an injective slice. -/
lemma f2_false_of_W_injective (a₀ : Fin 3 → ℂ) (hinj : ∀ Z ∈ VC B.Λ, a₀ ᵥ* Z = 0 → Z = 0) :
    False := by
  obtain ⟨x, y, hx, hy, hxy⟩ := f2_exists_rankOne_of_W_injective B.Λ B.f2_VC_ne_bot a₀ hinj
  exact B.no_rank_one x y hx hy hxy

/-- F2: no slice `Y(β) : Z ↦ Z β` is injective on `V(ℂ)`.

FORMALIZATION NOTE: not a statement of the paper. It is `false_of_Y_injective` without the
assumption `r = 3` (only `V(ℂ) ≠ 0` is used), stated separately for F4. -/
lemma f2_false_of_Y_injective (β : Fin 4 → ℂ) (hinj : ∀ Z ∈ VC B.Λ, Z *ᵥ β = 0 → Z = 0) :
    False := by
  obtain ⟨x, y, hx, hy, hxy⟩ := f2_exists_rankOne_of_Y_injective B.Λ B.f2_VC_ne_bot β hinj
  exact B.no_rank_one x y hx hy hxy

-- The hypotheses `I`, `hI`, `hdim` follow the paper's formulation ("`W(a₀) : V → I` is bijective")
-- and are kept; the proof does not need them (see `f2_false_of_W_injective`).
set_option linter.unusedVariables false in
/-- F2 (slices `W(a) : V → B`, `Z ↦ Zᵀ a`): if `I ⊆ B ⊗ ℂ` has dimension `dim V` and contains
`Zᵀ a` for all `Z ∈ V(ℂ)` and `a`, then no `W(a₀)` is injective on `V(ℂ)`. -/
theorem false_of_W_injective (I : Submodule ℂ (Fin 4 → ℂ))
    (hI : ∀ Z ∈ VC B.Λ, ∀ a : Fin 3 → ℂ, a ᵥ* Z ∈ I)
    (hdim : Module.finrank ℂ I = Module.finrank ℝ (Vsub B.Λ)) (a₀ : Fin 3 → ℂ)
    (hinj : ∀ Z ∈ VC B.Λ, a₀ ᵥ* Z = 0 → Z = 0) : False :=
  B.f2_false_of_W_injective a₀ hinj

/-- F2 (slices `Y(β) : V → A`, `Z ↦ Z β`): if `r = 3`, no `Y(β)` is injective on `V(ℂ)`. -/
theorem false_of_Y_injective (hr : Module.finrank ℝ (Vsub B.Λ) = 3) (β : Fin 4 → ℂ)
    (hinj : ∀ Z ∈ VC B.Λ, Z *ᵥ β = 0 → Z = 0) : False := by
  have hV : VC B.Λ ≠ ⊥ := by
    intro h
    have := f2_finrank_VC B.Λ
    rw [h, finrank_bot, hr] at this
    omega
  obtain ⟨x, y, hx, hy, hxy⟩ := f2_exists_rankOne_of_Y_injective B.Λ hV β hinj
  exact B.no_rank_one x y hx hy hxy

end BoundaryDataX

end PNTF.Fourfold
