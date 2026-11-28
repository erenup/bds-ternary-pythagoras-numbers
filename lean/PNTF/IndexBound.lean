import PNTF.Apolar
import PNTF.BinaryIndex
import PNTF.Pencil

/-!
# The index bound (Theorem 2.2)

* `PNTF.W L`: the space `W = A_d^{d+1}`.
* `PNTF.FW L`: the quadratic form `F_W(φ) = ∑_k L(φ_k²)` on `W`.
* `PNTF.index_bound_pt001`: Theorem 2.2 at the point `c = (0, 0, 1)` (a lemma of the
  formalization, proved from Corollary 2.8 and Theorem 2.1 as in §2.4).
* `PNTF.GradedAut`: linear changes of coordinates of `S`, and the transport of `L`, `J`, `A`,
  `F_W`, `T` and degree-zero maps along them.
* `PNTF.index_bound` (Theorem 2.2), for an arbitrary real point `c`, deduced from
  `PNTF.index_bound_pt001` by a change of coordinates moving `c` to `(0, 0, 1)`.

In the paper `F(β) = ∑_k L(β(h_k)²)` is a quadratic form on the space of degree-zero `S`-linear
maps `β : J → A`, and `F = F_W ∘ ev` with `ev(β) = (β(h_k))_k`. Since a pull-back cannot increase
the index, the paper's bound on `pos(F)` is equivalent to the same bound on `pos(F_W|V)` for every
subspace `V ⊆ W` contained in the image of `ev`; this is the form stated below, and the form in
which it is applied in §2.6.
-/

noncomputable section

open MvPolynomial

namespace PNTF

variable {d : ℕ}

/-- `W = A_d^{d+1}`. -/
abbrev W (L : Functional d) : Type := Fin (d + 1) → A L d

/-- The bilinear form `(φ, ψ) ↦ ∑_k L(φ_k ψ_k)` on `W`. -/
def BW (L : Functional d) : LinearMap.BilinForm ℝ (W L) :=
  ∑ k : Fin (d + 1), (pairA L).compl₁₂ (LinearMap.proj k) (LinearMap.proj k)

/-- `F_W(φ) = ∑_k L(φ_k²)` on `W = A_d^{d+1}`. -/
def FW (L : Functional d) : QuadraticForm ℝ (W L) :=
  LinearMap.BilinMap.toQuadraticMap (BW L)

lemma BW_apply (L : Functional d) (φ ψ : W L) : BW L φ ψ = ∑ k, pairA L (φ k) (ψ k) := by
  simp [BW, LinearMap.sum_apply]

lemma BW_comm (L : Functional d) (φ ψ : W L) : BW L φ ψ = BW L ψ φ := by
  simp only [BW_apply, pairA_comm]

lemma FW_apply (L : Functional d) (φ : W L) : FW L φ = ∑ k, pairA L (φ k) (φ k) := by
  rw [FW, LinearMap.BilinMap.toQuadraticMap_apply, BW_apply]

/-- `F_W` is the orthogonal sum of `d + 1` copies of the form induced by `Q_L` on `A_d`. -/
lemma FW_eq_pi (L : Functional d) : FW L = QuadraticMap.pi fun _ => QA L := by
  ext φ
  rw [FW_apply, QuadraticMap.pi_apply]
  rfl

/-- `pos(F_W) = (d + 1) n₊`. -/
lemma sigPos_FW (L : Functional d) : sigPos (FW L) = (d + 1) * sigPos (QA L) := by
  rw [FW_eq_pi, sigPos_pi (Mᵢ := fun _ => A L d)]
  simp

/-- `neg(F_W) = (d + 1) n₋`. -/
lemma sigNeg_FW (L : Functional d) : sigNeg (FW L) = (d + 1) * sigNeg (QA L) := by
  rw [FW_eq_pi, sigNeg_pi (Mᵢ := fun _ => A L d)]
  simp

section IndexBoundPt001

open scoped Matrix


/-! ### An orthonormal basis adapted to a subspace of `ℝⁿ` -/

/-- Given a subspace `C ⊆ ℝⁿ` of dimension `r`, there are vectors `v₁ l ∈ C` (`l < r`) and
`v₂ j` (`j < n - r`) forming the columns of an orthogonal matrix, in the form
`∑ₗ v₁ l k v₁ l k' + ∑ⱼ v₂ j k v₂ j k' = δ_{k k'}`. -/
lemma exists_parseval (n : ℕ) (C : Submodule ℝ (Fin n → ℝ)) :
    ∃ (r m : ℕ) (v₁ : Fin r → Fin n → ℝ) (v₂ : Fin m → Fin n → ℝ),
      r = Module.finrank ℝ C ∧ r + m = n ∧ (∀ l, v₁ l ∈ C) ∧
      ∀ k k', ∑ l, v₁ l k * v₁ l k' + ∑ j, v₂ j k * v₂ j k' = if k = k' then 1 else 0 := by
  classical
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let C' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := C.map (e : (Fin n → ℝ) →ₗ[ℝ] _)
  have hr : Module.finrank ℝ C' = Module.finrank ℝ C := LinearEquiv.finrank_map_eq e C
  have hrn : Module.finrank ℝ C' ≤ n :=
    (Submodule.finrank_le C').trans (by rw [finrank_euclideanSpace_fin])
  set r := Module.finrank ℝ C' with hrdef
  let b₀ := stdOrthonormalBasis ℝ C'
  let v : Fin r ⊕ Fin (n - r) → EuclideanSpace ℝ (Fin n) :=
    Sum.elim (fun l => (b₀ l : EuclideanSpace ℝ (Fin n))) 0
  have hv : Orthonormal ℝ ((Set.range Sum.inl).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨l, rfl⟩ := Set.mem_range.mp hi
    obtain ⟨l', rfl⟩ := Set.mem_range.mp hj
    have := (orthonormal_iff_ite.mp b₀.orthonormal) l l'
    simpa [Set.domRestrict, v, Submodule.coe_inner] using this
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin r ⊕ Fin (n - r)) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv
  refine ⟨r, n - r, fun l k => b (Sum.inl l) k, fun j k => b (Sum.inr j) k, hr, by omega, ?_, ?_⟩
  · intro l
    have h1 : b (Sum.inl l) = (b₀ l : EuclideanSpace ℝ (Fin n)) := hb (Sum.inl l) ⟨l, rfl⟩
    have h2 : b (Sum.inl l) ∈ C' := h1 ▸ (b₀ l).2
    obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.mp h2
    have : (fun k => b (Sum.inl l) k) = x := by
      rw [← hxe]
      rfl
    show (fun k => b (Sum.inl l) k) ∈ C
    rw [this]
    exact hx
  · intro k k'
    have := b.sum_inner_mul_inner (EuclideanSpace.single k 1) (EuclideanSpace.single k' 1)
    rw [Fintype.sum_sum_type] at this
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      map_one, one_mul, conj_trivial] at this
    rw [this, PiLp.single_apply]
    by_cases h : k = k' <;> simp [h, eq_comm]

/-! ### Parseval identity for `F_W` -/

lemma sum_QA_sum_smul (L : Functional d) {ι : Type*} [Fintype ι] {n : ℕ} (v : ι → Fin n → ℝ)
    (φ : Fin n → A L d) :
    ∑ l, QA L (∑ k, v l k • φ k) =
      ∑ k, ∑ k', (∑ l, v l k * v l k') * pairA L (φ k) (φ k') := by
  simp only [QA, LinearMap.BilinMap.toQuadraticMap_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pairA_comm L (φ k')]
  ring

lemma parseval_FW (L : Functional d) {r m : ℕ} (v₁ : Fin r → Fin (d + 1) → ℝ)
    (v₂ : Fin m → Fin (d + 1) → ℝ)
    (hv : ∀ k k', ∑ l, v₁ l k * v₁ l k' + ∑ j, v₂ j k * v₂ j k' = if k = k' then 1 else 0)
    (φ : W L) :
    ∑ l, QA L (∑ k, v₁ l k • φ k) + ∑ j, QA L (∑ k, v₂ j k • φ k) = FW L φ := by
  rw [sum_QA_sum_smul, sum_QA_sum_smul, ← Finset.sum_add_distrib, FW_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_mul, hv, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-! ### Multiplication by a row of forms -/

/-- `e ↦ ∑ᵢ cᵢ eᵢ : ⊕ᵢ S_{d - kᵢ} → S_d`, for forms `cᵢ` of degree `kᵢ ≤ d`. -/
private def mulSum {σ : ℕ} (k : Fin σ → ℕ) (hk : ∀ i, k i ≤ d) (c : Fin σ → S)
    (hc : ∀ i, (c i).IsHomogeneous (k i)) : (∀ i, Sk (d - k i)) →ₗ[ℝ] Sk d :=
  (∑ i, LinearMap.mulLeft ℝ (c i) ∘ₗ (Sk (d - k i)).subtype ∘ₗ LinearMap.proj i).codRestrict
    (Sk d) fun e => by
      rw [LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun i _ => ?_
      have := mul_mem_Sk ((mem_homogeneousSubmodule _ _).mpr (hc i)) (e i).2
      rwa [show k i + (d - k i) = d by have := hk i; omega] at this

private lemma mulSum_apply_coe {σ : ℕ} (k : Fin σ → ℕ) (hk : ∀ i, k i ≤ d) (c : Fin σ → S)
    (hc : ∀ i, (c i).IsHomogeneous (k i)) (e : ∀ i, Sk (d - k i)) :
    (mulSum k hk c hc e : S) = ∑ i, c i * (e i : S) := by
  simp [mulSum, LinearMap.sum_apply]

/-! ### Degree-zero maps on products -/

lemma mem_J_of_eq_mul {L : Functional d} {k e n : ℕ} (hn : k + e = n) {g : S}
    (hg : g.IsHomogeneous k) (u : J L e) (x : Sk n) (hx : (x : S) = g * ((u : Sk e) : S)) :
    x ∈ J L n := by
  subst hn
  have : x = mulSk ⟨g, (mem_homogeneousSubmodule _ _).mpr hg⟩ e u := Subtype.ext hx
  rw [this]
  exact mulSk_mem_J L _ u.2

lemma DegZeroHom.app_eq_mk_of_eq_mul {L : Functional d} (β : DegZeroHom L) {k e n : ℕ}
    (hn : k + e = n) {g : S} (hg : g.IsHomogeneous k) (u : J L e) (x : J L n)
    (hx : ((x : Sk n) : S) = g * ((u : Sk e) : S)) (y : Sk e)
    (hy : Submodule.Quotient.mk y = β.app e u) (z : Sk n) (hz : (z : S) = g * (y : S)) :
    β.app n x = Submodule.Quotient.mk z := by
  subst hn
  have hx' : x = mulJ L ⟨g, (mem_homogeneousSubmodule _ _).mpr hg⟩ e u :=
    Subtype.ext (Subtype.ext hx)
  rw [hx', β.app_mul, ← hy]
  change Submodule.Quotient.mk (mulSk _ e y) = _
  congr 1
  exact Subtype.ext (by rw [mulSk_apply_coe, hz])

private lemma DegZeroHom.app_eq_mk_mulSum {L : Functional d} (β : DegZeroHom L) {σ : ℕ}
    (k : Fin σ → ℕ) (hk : ∀ i, k i ≤ d) (c : Fin σ → S) (hc : ∀ i, (c i).IsHomogeneous (k i))
    (u : ∀ i, J L (d - k i)) (y : ∀ i, Sk (d - k i))
    (hy : ∀ i, Submodule.Quotient.mk (y i) = β.app _ (u i)) (x : J L d)
    (hx : ((x : Sk d) : S) = ∑ i, c i * ((u i : Sk (d - k i)) : S)) :
    β.app d x = Submodule.Quotient.mk (mulSum k hk c hc y) := by
  have hkd : ∀ i, k i + (d - k i) = d := fun i => by have := hk i; omega
  have hmem : ∀ i, c i * ((u i : Sk (d - k i)) : S) ∈ Sk d := fun i => by
    have := mul_mem_Sk ((mem_homogeneousSubmodule _ _).mpr (hc i)) (u i : Sk (d - k i)).2
    rwa [hkd i] at this
  have hmem' : ∀ i, c i * ((y i : Sk (d - k i)) : S) ∈ Sk d := fun i => by
    have := mul_mem_Sk ((mem_homogeneousSubmodule _ _).mpr (hc i)) (y i).2
    rwa [hkd i] at this
  let xs : Fin σ → J L d := fun i =>
    ⟨⟨_, hmem i⟩, mem_J_of_eq_mul (hkd i) (hc i) (u i) ⟨_, hmem i⟩ rfl⟩
  have hxs : x = ∑ i, xs i := by
    apply Subtype.ext
    apply Subtype.ext
    simp [hx, xs]
  have hzs : mulSum k hk c hc y = ∑ i, (⟨_, hmem' i⟩ : Sk d) := by
    apply Subtype.ext
    simp [mulSum_apply_coe]
  rw [hxs, map_sum, hzs, ← Submodule.mkQ_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact β.app_eq_mk_of_eq_mul (hkd i) (hc i) (u i) (xs i) rfl (y i) (hy i) _ rfl

/-! ### The Gram matrix `Π = Mᵀ M` of a matrix of binary forms -/

lemma IsBinary.mul {p q : S} (hp : IsBinary p) (hq : IsBinary q) : IsBinary (p * q) := by
  rw [isBinary_iff_vars_subset] at *
  exact (vars_mul p q).trans (Finset.union_subset hp hq)

lemma isBinary_sum {ι : Type*} (s : Finset ι) (f : ι → S) (h : ∀ i ∈ s, IsBinary (f i)) :
    IsBinary (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBinary_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

lemma gram_hyps {r σ : ℕ} (k : Fin σ → ℕ) (M : Fin r → Fin σ → S)
    (hM : ∀ l i, (M l i).IsHomogeneous (k i) ∧ IsBinary (M l i)) :
    ((Matrix.of M)ᵀ * Matrix.of M).IsSymm ∧
      (∀ i j, (((Matrix.of M)ᵀ * Matrix.of M) i j).IsHomogeneous (k i + k j)) ∧
      (∀ i j, IsBinary (((Matrix.of M)ᵀ * Matrix.of M) i j)) ∧
      ∀ a : Fin 3 → ℝ, (((Matrix.of M)ᵀ * Matrix.of M).map (eval a)).PosSemidef := by
  refine ⟨Matrix.isSymm_transpose_mul_self _, fun i j => ?_, fun i j => ?_, fun a => ?_⟩
  · rw [Matrix.mul_apply]
    exact IsHomogeneous.sum _ _ _ fun l _ => (hM l i).1.mul (hM l j).1
  · rw [Matrix.mul_apply]
    exact isBinary_sum _ _ fun l _ => (hM l i).2.mul (hM l j).2
  · rw [Matrix.map_mul, Matrix.transpose_map]
    have := Matrix.posSemidef_conjTranspose_mul_self ((Matrix.of M).map (eval a))
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

private lemma binaryForm_gram (L : Functional d) {r σ : ℕ} (k : Fin σ → ℕ) (hk : ∀ i, k i ≤ d)
    (M : Fin r → Fin σ → S) (hM : ∀ l i, (M l i).IsHomogeneous (k i))
    (e : ∀ i, Sk (d - k i)) :
    binaryForm L k ((Matrix.of M)ᵀ * Matrix.of M) e = ∑ l, QL L (mulSum k hk (M l) (hM l) e) := by
  simp only [binaryForm_apply, QL_apply, mulSum_apply_coe, ← map_sum]
  congr 1
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    dotProduct]
  rfl

lemma QA_mk (L : Functional d) (x : Sk d) : QA L (Submodule.Quotient.mk x) = QL L x := rfl

/-! ### Lifting through a linear map -/

lemma exists_lift_of_mem_range {E X Y : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup X]
    [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] (Ψ : E →ₗ[ℝ] X) (f : Y →ₗ[ℝ] X)
    (h : ∀ y, f y ∈ LinearMap.range Ψ) : ∃ g : Y →ₗ[ℝ] E, Ψ ∘ₗ g = f := by
  obtain ⟨s, hs⟩ := Ψ.rangeRestrict.exists_rightInverse_of_surjective Ψ.range_rangeRestrict
  refine ⟨s ∘ₗ f.codRestrict _ h, ?_⟩
  ext y
  have := congrArg Subtype.val (LinearMap.congr_fun hs (f.codRestrict _ h y))
  simpa using this

/-! ### The dimension count -/

lemma le_finrank_comap_m1J (L : Functional d) (hL : L ≠ 0) (h : Fin (d + 1) → J L d)
    (hlin : LinearIndependent ℝ fun k => ((h k : Sk d) : S))
    (hc : ∃ u : J L d, eval pt001 ((u : Sk d) : S) ≠ 0)
    (T : (Fin (d + 1) → ℝ) →ₗ[ℝ] Sk d) (hT : ∀ c, T c = ∑ k, c k • (h k : Sk d)) :
    (d : ℤ) + D2T L d ≤ Module.finrank ℝ ((m1J L d).comap T) := by
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc0
    have h0 : ∑ k, c k • ((h k : Sk d) : S) = 0 := by
      have := congrArg (fun x : Sk d => (x : S)) hc0
      simpa [hT] using this
    funext k
    exact Fintype.linearIndependent_iff.mp hlin c h0 k
  have hdim := finrank_m1J_self L hL hc
  have h1 : Module.finrank ℝ ((m1J L d).comap T) =
      Module.finrank ℝ (LinearMap.range T ⊓ m1J L d : Submodule ℝ (Sk d)) := by
    rw [← Submodule.map_comap_eq]
    exact (Submodule.equivMapOfInjective T hinj _).finrank_eq
  have h2 : Module.finrank ℝ (LinearMap.range T) = d + 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have h3 : LinearMap.range T ⊔ m1J L d ≤ J L d := by
    refine sup_le ?_ (m1J_le_J L d)
    rintro _ ⟨c, rfl⟩
    rw [hT]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h k).2
  have h4 := Submodule.finrank_mono h3
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range T) (m1J L d)
  rw [h1]
  omega

/-! ### The structural reduction -/

/-- The paper's reduction in the proof of Theorem 2.2 (case `c = (0, 0, 1)`): `F_W|V` is a
pull-back of `q ⊕ Q_L^{m}` where `q` is the form of Theorem 2.1 for a Gram matrix `Π = Mᵀ M` of
binary forms, with `σ + m ≤ d + 1 - DT(d)`. -/
lemma exists_restrict_FW_eq_comp (L : Functional d) (hL : L ≠ 0) (h : Fin (d + 1) → J L d)
    (hlin : LinearIndependent ℝ fun k => ((h k : Sk d) : S))
    (hc : ∃ u : J L d, eval pt001 ((u : Sk d) : S) ≠ 0)
    (V : Submodule ℝ (W L)) (hV : ∀ φ ∈ V, ∃ β : DegZeroHom L, ∀ k, β.app d (h k) = φ k) :
    ∃ (σ m : ℕ) (k : Fin σ → ℕ) (P : Matrix (Fin σ) (Fin σ) S)
      (g : V →ₗ[ℝ] (∀ i, Sk (d - k i)) × (Fin m → Sk d)),
      (∀ i, k i ≤ d) ∧ P.IsSymm ∧ (∀ i j, (P i j).IsHomogeneous (k i + k j)) ∧
      (∀ i j, IsBinary (P i j)) ∧ (∀ a : Fin 3 → ℝ, (P.map (eval a)).PosSemidef) ∧
      (σ : ℤ) + m ≤ d + 1 - DT L d ∧
      (FW L).restrict V =
        ((binaryForm L k P).prod (QuadraticMap.pi fun _ : Fin m => QL L)).comp g := by
  obtain ⟨σ, k, a, hσ, hk, ha, hgen⟩ := exists_pencil_generators L hL hc
  choose u hu using ha
  have hkd : ∀ i, k i ≤ d := fun i => (hk i).2
  let Tc : (Fin (d + 1) → ℝ) →ₗ[ℝ] Sk d := Fintype.linearCombination ℝ fun k => (h k : Sk d)
  have hT : ∀ c, Tc c = ∑ k, c k • (h k : Sk d) := fun c => Fintype.linearCombination_apply ℝ _ c
  have hCdim := le_finrank_comap_m1J L hL h hlin hc Tc hT
  obtain ⟨r, m, v₁, v₂, hr, hrm, hv₁, hpar⟩ := exists_parseval (d + 1) ((m1J L d).comap Tc)
  have hgen' : ∀ l, ∃ c : Fin σ → S, (∀ i, (c i).IsHomogeneous (k i) ∧ IsBinary (c i)) ∧
      ((Tc (v₁ l) : Sk d) : S) = ∑ i, c i * a i := fun l => hgen _ (hv₁ l)
  choose M hM hMeq using hgen'
  have hMh : ∀ l i, (M l i).IsHomogeneous (k i) := fun l i => (hM l i).1
  obtain ⟨hsymm, hhom, hbin, hpsd⟩ := gram_hyps (r := r) k M hM
  -- the maps `Ψ : E → X` and `ρ : W → X`
  let Ψ : ((∀ i, Sk (d - k i)) × (Fin m → Sk d)) →ₗ[ℝ] (Fin r → A L d) × (Fin m → A L d) :=
    LinearMap.prodMap (LinearMap.pi fun l => (J L d).mkQ ∘ₗ mulSum k hkd (M l) (hMh l))
      (LinearMap.pi fun j => (J L d).mkQ ∘ₗ LinearMap.proj j)
  let ρ : W L →ₗ[ℝ] (Fin r → A L d) × (Fin m → A L d) :=
    LinearMap.prod (LinearMap.pi fun l => ∑ k, v₁ l k • LinearMap.proj k)
      (LinearMap.pi fun j => ∑ k, v₂ j k • LinearMap.proj k)
  let QX : QuadraticForm ℝ ((Fin r → A L d) × (Fin m → A L d)) :=
    (QuadraticMap.pi fun _ : Fin r => QA L).prod (QuadraticMap.pi fun _ : Fin m => QA L)
  have hΨ : QX.comp Ψ =
      (binaryForm L k ((Matrix.of M)ᵀ * Matrix.of M)).prod
        (QuadraticMap.pi fun _ : Fin m => QL L) := by
    ext ⟨e, t⟩
    simp only [QX, Ψ, QuadraticMap.comp_apply, QuadraticMap.prod_apply, LinearMap.prodMap_apply,
      QuadraticMap.pi_apply, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      QA_mk, LinearMap.proj_apply, binaryForm_gram L k hkd M hMh]
  have hρ : QX.comp ρ = FW L := by
    ext φ
    simp only [QX, ρ, QuadraticMap.comp_apply, QuadraticMap.prod_apply, LinearMap.prod_apply,
      Function.prod_apply, QuadraticMap.pi_apply, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply]
    exact parseval_FW L v₁ v₂ hpar φ
  have hrange : ∀ φ : V, (ρ ∘ₗ V.subtype) φ ∈ LinearMap.range Ψ := by
    intro φ
    obtain ⟨β, hβ⟩ := hV φ φ.2
    choose y hy using fun i => Submodule.Quotient.mk_surjective _ (β.app (d - k i) (u i))
    choose t ht using fun j => Submodule.Quotient.mk_surjective _ ((ρ φ).2 j)
    refine ⟨(y, t), Prod.ext (funext fun l => ?_) (funext fun j => ?_)⟩
    · simp only [Ψ, ρ, LinearMap.prodMap_apply, LinearMap.pi_apply, LinearMap.comp_apply,
        Submodule.mkQ_apply, LinearMap.prod_apply, Function.prod_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.proj_apply, Submodule.subtype_apply]
      simp_rw [← hβ, ← map_smul, ← map_sum]
      symm
      refine β.app_eq_mk_mulSum k hkd (M l) (hMh l) u y hy _ ?_
      have hMl := hMeq l
      simp only [hu] at hMl
      rw [← hMl, hT]
      simp
    · simp only [Ψ, LinearMap.prodMap_apply, LinearMap.pi_apply, LinearMap.comp_apply,
        Submodule.mkQ_apply, LinearMap.proj_apply, ht]
      rfl
  obtain ⟨g, hg⟩ := exists_lift_of_mem_range Ψ (ρ ∘ₗ V.subtype) hrange
  refine ⟨σ, m, k, (Matrix.of M)ᵀ * Matrix.of M, g, hkd, hsymm, hhom, hbin, hpsd, ?_, ?_⟩
  · have hT2 : T L ((d : ℤ) - 1 - 1) = T L ((d : ℤ) - 2) := by
      rw [show (d : ℤ) - 1 - 1 = d - 2 by ring]
    rw [hσ]
    simp only [DT, D2T] at hCdim ⊢
    rw [hT2]
    rw [← hr] at hCdim
    have : (r : ℤ) + m = d + 1 := by exact_mod_cast hrm
    linarith
  · ext φ
    rw [QuadraticMap.restrict_apply, QuadraticMap.comp_apply, ← hΨ, QuadraticMap.comp_apply,
      ← LinearMap.comp_apply Ψ g, hg, ← hρ]
    rfl

end IndexBoundPt001

/-
FORMALIZATION NOTE — this lemma is NOT a statement of the paper.

`index_bound_pt001` is the special case of Theorem 2.2 (`PNTF.index_bound`) in which the real point
is fixed to `c = (0, 0, 1)`. The paper proves Theorem 2.2 for an arbitrary real point `c` by first
"choosing coordinates with `c = (0 : 0 : 1)`" (§2.3). Here the order is reversed: this special case
is proved first, directly from §2.3 (`PNTF/Pencil.lean`: Corollary 2.8) and Theorem 2.1
(`PNTF.binary_index_lemma`), following §2.4 of the paper with `c = (0, 0, 1)`; the general
`PNTF.index_bound` is then deduced from it by a linear change of coordinates (section
`CoordinateChange` below).

The main proof (§2.6, `PNTF.BoundaryData.DT_nonpos`) applies this special case directly: its
hypothesis is supplied by (B1), which gives a nonvanishing element of `J_d` at *every* real point,
in particular at `(0, 0, 1)` (`PNTF.BoundaryCore.exists_nonvanishing_pt001`).
-/
/-- Special case `c = (0, 0, 1)` of Theorem 2.2. See the formalization note above: this is a lemma
of the formalization, not a statement of the paper. -/
lemma index_bound_pt001 (L : Functional d) (hL : L ≠ 0) (h : Fin (d + 1) → J L d)
    (hlin : LinearIndependent ℝ fun k => ((h k : Sk d) : S))
    (hc : ∃ u : J L d, eval ![0, 0, 1] ((u : Sk d) : S) ≠ 0)
    (V : Submodule ℝ (W L)) (hV : ∀ φ ∈ V, ∃ β : DegZeroHom L, ∀ k, β.app d (h k) = φ k) :
    (sigPos ((FW L).restrict V) : ℤ) ≤ (d + 1 - DT L d) * sigPos (QA L) ∧
      (sigNeg ((FW L).restrict V) : ℤ) ≤ (d + 1 - DT L d) * sigNeg (QA L) := by
  obtain ⟨σ, m, k, P, g, hk, hsymm, hhom, hbin, hpsd, hdim, heq⟩ :=
    exists_restrict_FW_eq_comp L hL h hlin hc V hV
  obtain ⟨hb₁, hb₂⟩ := binary_index_lemma L k hk P hsymm hhom hbin hpsd
  have h₁ := sigPos_comp_le ((binaryForm L k P).prod (QuadraticMap.pi fun _ : Fin m => QL L)) g
  have h₂ := sigNeg_comp_le ((binaryForm L k P).prod (QuadraticMap.pi fun _ : Fin m => QL L)) g
  rw [← heq, sigPos_prod, sigPos_pi (Mᵢ := fun _ => Sk d)] at h₁
  rw [← heq, sigNeg_prod, sigNeg_pi (Mᵢ := fun _ => Sk d)] at h₂
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h₁ h₂
  rw [sigPos_QA_eq, sigNeg_QA_eq]
  constructor
  · have h₃ : sigPos ((FW L).restrict V) ≤ (σ + m) * sigPos (QL L) := by
      rw [add_mul]
      omega
    calc (sigPos ((FW L).restrict V) : ℤ) ≤ ((σ : ℤ) + m) * sigPos (QL L) := by exact_mod_cast h₃
      _ ≤ (d + 1 - DT L d) * sigPos (QL L) :=
        mul_le_mul_of_nonneg_right hdim (Nat.cast_nonneg _)
  · have h₃ : sigNeg ((FW L).restrict V) ≤ (σ + m) * sigNeg (QL L) := by
      rw [add_mul]
      omega
    calc (sigNeg ((FW L).restrict V) : ℤ) ≤ ((σ : ℤ) + m) * sigNeg (QL L) := by exact_mod_cast h₃
      _ ≤ (d + 1 - DT L d) * sigNeg (QL L) :=
        mul_le_mul_of_nonneg_right hdim (Nat.cast_nonneg _)

/-! ### Change of coordinates

The paper proves Theorem 2.2 after "choosing coordinates with `c = (0 : 0 : 1)`" (§2.3). Below, a
linear change of coordinates `ψ` of `S` (a graded algebra automorphism) transports `L`, `J`, `A`,
the pairing on `A_d`, `F_W`, the Hilbert function and degree-zero maps `J → A`; Theorem 2.2 then
follows from its special case `PNTF.index_bound_pt001`. -/

section CoordinateChange

/-- A graded `ℝ`-algebra automorphism of `S`: an algebra automorphism mapping every `S_n` into
itself, as does its inverse. (Helper for the change of coordinates in Theorem 2.2.) -/
structure GradedAut where
  /-- The underlying algebra automorphism. -/
  e : S ≃ₐ[ℝ] S
  map_mem : ∀ {n : ℕ} {f : S}, f ∈ Sk n → e f ∈ Sk n
  symm_map_mem : ∀ {n : ℕ} {f : S}, f ∈ Sk n → e.symm f ∈ Sk n

namespace GradedAut

variable (ψ : GradedAut) {d : ℕ}

/-- The restriction `S_n ≃ S_n`. -/
def sk (n : ℕ) : Sk n ≃ₗ[ℝ] Sk n where
  toFun f := ⟨ψ.e f, ψ.map_mem f.2⟩
  invFun f := ⟨ψ.e.symm f, ψ.symm_map_mem f.2⟩
  map_add' f g := Subtype.ext (map_add ψ.e (f : S) g)
  map_smul' c f := Subtype.ext (map_smul ψ.e c (f : S))
  left_inv f := Subtype.ext (ψ.e.symm_apply_apply (f : S))
  right_inv f := Subtype.ext (ψ.e.apply_symm_apply (f : S))

@[simp] lemma sk_apply_coe {n : ℕ} (f : Sk n) : (ψ.sk n f : S) = ψ.e f := rfl

@[simp] lemma sk_symm_apply_coe {n : ℕ} (f : Sk n) : ((ψ.sk n).symm f : S) = ψ.e.symm f := rfl

lemma homogeneousComponent_apply (n : ℕ) (f : S) :
    homogeneousComponent n (ψ.e f) = ψ.e (homogeneousComponent n f) := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, map_sum]
  have key : ∀ i, homogeneousComponent n (ψ.e (homogeneousComponent i f)) =
      if n = i then ψ.e (homogeneousComponent i f) else 0 := fun i =>
    homogeneousComponent_of_mem (ψ.map_mem (homogeneousComponent_mem i f))
  simp_rw [key]
  rw [Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [homogeneousComponent_eq_zero, map_zero]
    simp only [Finset.mem_range, not_lt] at hn
    omega

/-- The transported functional `L ∘ ψ⁻¹` on `S_{2d}`. -/
def functional (L : Functional d) : Functional d :=
  L ∘ₗ (ψ.sk (2 * d)).symm.toLinearMap

lemma ev_functional (L : Functional d) (f : S) : (ψ.functional L).ev (ψ.e f) = L.ev f := by
  simp only [Functional.ev, functional, LinearMap.comp_apply]
  congr 1
  apply Subtype.ext
  simp [homogeneousComponent_apply]

lemma functional_ne_zero {L : Functional d} (hL : L ≠ 0) : ψ.functional L ≠ 0 := by
  intro h0
  apply hL
  ext f
  have := LinearMap.congr_fun h0 (ψ.sk (2 * d) f)
  simpa [functional] using this

lemma mem_J_functional (L : Functional d) {e : ℕ} (f : Sk e) :
    ψ.sk e f ∈ J (ψ.functional L) e ↔ f ∈ J L e := by
  simp only [mem_J]
  refine imp_congr_right fun _ => ⟨fun h g hg => ?_, fun h g hg => ?_⟩
  · have := h (ψ.e g) (ψ.map_mem hg)
    rwa [sk_apply_coe, ← map_mul, ev_functional] at this
  · obtain ⟨g', rfl⟩ : ∃ g', g = ψ.e g' := ⟨ψ.e.symm g, (ψ.e.apply_symm_apply g).symm⟩
    have hg' : g' ∈ Sk (2 * d - e) := by
      simpa using ψ.symm_map_mem hg
    rw [sk_apply_coe, ← map_mul, ev_functional]
    exact h g' hg'

lemma map_J (L : Functional d) (e : ℕ) :
    (J L e).map (ψ.sk e : Sk e →ₗ[ℝ] Sk e) = J (ψ.functional L) e := by
  ext x
  rw [Submodule.mem_map_equiv, ← ψ.mem_J_functional L, LinearEquiv.apply_symm_apply]

/-- `J_e ≃ J'_e`. -/
def jEquiv (L : Functional d) (e : ℕ) : J L e ≃ₗ[ℝ] J (ψ.functional L) e :=
  (ψ.sk e).ofSubmodules _ _ (ψ.map_J L e)

@[simp] lemma jEquiv_apply_coe (L : Functional d) {e : ℕ} (u : J L e) :
    ((ψ.jEquiv L e u : Sk e) : S) = ψ.e u := rfl

@[simp] lemma jEquiv_symm_apply_coe (L : Functional d) {e : ℕ} (u : J (ψ.functional L) e) :
    (((ψ.jEquiv L e).symm u : Sk e) : S) = ψ.e.symm u := by
  have := (ψ.jEquiv L e).apply_symm_apply u
  rw [← this]
  simp only [LinearEquiv.symm_apply_apply, jEquiv_apply_coe, AlgEquiv.symm_apply_apply]

/-- `A_e ≃ A'_e`. -/
def aEquiv (L : Functional d) (e : ℕ) : A L e ≃ₗ[ℝ] A (ψ.functional L) e :=
  Submodule.Quotient.equiv _ _ (ψ.sk e) (ψ.map_J L e)

@[simp] lemma aEquiv_mk (L : Functional d) {e : ℕ} (f : Sk e) :
    ψ.aEquiv L e (Submodule.Quotient.mk f) = Submodule.Quotient.mk (ψ.sk e f) := rfl

lemma pairA_aEquiv (L : Functional d) (x y : A L d) :
    pairA (ψ.functional L) (ψ.aEquiv L d x) (ψ.aEquiv L d y) = pairA L x y := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    induction y using Submodule.Quotient.induction_on with
    | H g => simp only [aEquiv_mk, pairA_mk, pair_apply, sk_apply_coe, ← map_mul, ev_functional]

lemma T_functional (L : Functional d) (i : ℤ) : T (ψ.functional L) i = T L i := by
  unfold T
  split_ifs
  · rfl
  · rw [(ψ.aEquiv L _).finrank_eq]

lemma DT_functional (L : Functional d) (i : ℤ) : DT (ψ.functional L) i = DT L i := by
  simp only [DT, T_functional]

lemma QA_comp_aEquiv (L : Functional d) :
    (QA (ψ.functional L)).comp (ψ.aEquiv L d).toLinearMap = QA L := by
  ext x
  simp only [QA, QuadraticMap.comp_apply, LinearMap.BilinMap.toQuadraticMap_apply,
    LinearEquiv.coe_toLinearMap, pairA_aEquiv]

lemma QA_comp_aEquiv_symm (L : Functional d) :
    (QA L).comp (ψ.aEquiv L d).symm.toLinearMap = QA (ψ.functional L) := by
  rw [← QA_comp_aEquiv ψ L]
  ext x
  simp

lemma sigPos_QA_functional (L : Functional d) : sigPos (QA (ψ.functional L)) = sigPos (QA L) := by
  apply le_antisymm
  · rw [← QA_comp_aEquiv_symm ψ L]
    exact sigPos_comp_le _ _
  · rw [← QA_comp_aEquiv ψ L]
    exact sigPos_comp_le _ _

lemma sigNeg_QA_functional (L : Functional d) : sigNeg (QA (ψ.functional L)) = sigNeg (QA L) := by
  apply le_antisymm
  · rw [← QA_comp_aEquiv_symm ψ L]
    exact sigNeg_comp_le _ _
  · rw [← QA_comp_aEquiv ψ L]
    exact sigNeg_comp_le _ _

lemma jEquiv_symm_mulJ (L : Functional d) {k e : ℕ} (g : Sk k) (u : J (ψ.functional L) e) :
    (ψ.jEquiv L (k + e)).symm (mulJ (ψ.functional L) g e u) =
      mulJ L ((ψ.sk k).symm g) e ((ψ.jEquiv L e).symm u) := by
  apply Subtype.ext
  apply Subtype.ext
  simp [mulJ, map_mul]

lemma aEquiv_mulA (L : Functional d) {k e : ℕ} (g : Sk k) (a : A L e) :
    ψ.aEquiv L (k + e) (mulA L g e a) = mulA (ψ.functional L) (ψ.sk k g) e (ψ.aEquiv L e a) := by
  induction a using Submodule.Quotient.induction_on with
  | H f =>
    simp only [mulA, Submodule.mapQ_apply, aEquiv_mk]
    congr 1
    apply Subtype.ext
    simp [map_mul]

/-- The transport `ψ ∘ β ∘ ψ⁻¹` of a degree-zero `S`-linear map `β : J → A`. -/
def degZeroHom (L : Functional d) (β : DegZeroHom L) : DegZeroHom (ψ.functional L) where
  app e := (ψ.aEquiv L e).toLinearMap ∘ₗ β.app e ∘ₗ (ψ.jEquiv L e).symm.toLinearMap
  app_mul g u := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, jEquiv_symm_mulJ, β.app_mul,
      aEquiv_mulA, LinearEquiv.apply_symm_apply]

@[simp] lemma degZeroHom_app (L : Functional d) (β : DegZeroHom L) (e : ℕ) (u : J L e) :
    (ψ.degZeroHom L β).app e (ψ.jEquiv L e u) = ψ.aEquiv L e (β.app e u) := by
  simp [degZeroHom]

/-- `W ≃ W'`. -/
def wEquiv (L : Functional d) : W L ≃ₗ[ℝ] W (ψ.functional L) :=
  LinearEquiv.piCongrRight fun _ => ψ.aEquiv L d

@[simp] lemma wEquiv_apply (L : Functional d) (φ : W L) (k : Fin (d + 1)) :
    ψ.wEquiv L φ k = ψ.aEquiv L d (φ k) := rfl

lemma FW_wEquiv (L : Functional d) (φ : W L) : FW (ψ.functional L) (ψ.wEquiv L φ) = FW L φ := by
  simp only [FW_apply, wEquiv_apply, pairA_aEquiv]

end GradedAut

/-! ### Linear changes of coordinates -/

/-- The substitution `xᵢ ↦ ∑ⱼ Pᵢⱼ xⱼ`. -/
def substAlgHom (P : Matrix (Fin 3) (Fin 3) ℝ) : S →ₐ[ℝ] S :=
  aeval fun i => ∑ j, C (P i j) * X j

lemma substAlgHom_X (P : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    substAlgHom P (X i) = ∑ j, C (P i j) * X j := by
  simp [substAlgHom]

lemma substAlgHom_comp (P Q : Matrix (Fin 3) (Fin 3) ℝ) :
    (substAlgHom P).comp (substAlgHom Q) = substAlgHom (Q * P) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, substAlgHom_X, map_sum, map_mul, Matrix.mul_apply, map_sum]
  simp only [substAlgHom, algHom_C, algebraMap_eq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma substAlgHom_one : substAlgHom 1 = AlgHom.id ℝ S := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [substAlgHom_X, Matrix.one_apply]

lemma substAlgHom_mem (P : Matrix (Fin 3) (Fin 3) ℝ) {n : ℕ} {f : S} (hf : f ∈ Sk n) :
    substAlgHom P f ∈ Sk n := by
  have h1 : ∀ i, (∑ j, C (P i j) * X j : S).IsHomogeneous 1 := fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
  have := ((mem_homogeneousSubmodule _ _).mp hf).aeval _ h1
  rw [one_mul] at this
  exact (mem_homogeneousSubmodule _ _).mpr this

lemma eval_substAlgHom (P : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ) (f : S) :
    eval c (substAlgHom P f) = eval (P.mulVec c) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [substAlgHom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, substAlgHom_X]
    simp [Matrix.mulVec, dotProduct]

/-- The graded automorphism given by a pair of inverse matrices. -/
def GradedAut.ofMatrix (P Q : Matrix (Fin 3) (Fin 3) ℝ) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    GradedAut where
  e := AlgEquiv.ofAlgHom (substAlgHom P) (substAlgHom Q)
    (by rw [substAlgHom_comp, hQP, substAlgHom_one])
    (by rw [substAlgHom_comp, hPQ, substAlgHom_one])
  map_mem hf := substAlgHom_mem P hf
  symm_map_mem hf := substAlgHom_mem Q hf

end CoordinateChange

/-- **Theorem 2.2** (index bound). Let `0 ≠ L ∈ S_{2d}^*` and suppose `J_d` contains a form which
does not vanish at a real point `c`. Let `h₀, …, h_d ∈ J_d` be linearly independent. If every
`φ ∈ V ⊆ W` is of the form `(β(h_k))_k` for a degree-zero `S`-linear `β : J → A`, then
`pos(F_W|V) ≤ (d + 1 - DT(d)) n₊` and `neg(F_W|V) ≤ (d + 1 - DT(d)) n₋`, where `(n₊, n₋)` is the
inertia of the form induced by `Q_L` on `A_d`. -/
theorem index_bound (L : Functional d) (hL : L ≠ 0) (h : Fin (d + 1) → J L d)
    (hlin : LinearIndependent ℝ fun k => ((h k : Sk d) : S))
    (hc : ∃ (c : Fin 3 → ℝ) (u : J L d), eval c ((u : Sk d) : S) ≠ 0)
    (V : Submodule ℝ (W L)) (hV : ∀ φ ∈ V, ∃ β : DegZeroHom L, ∀ k, β.app d (h k) = φ k) :
    (sigPos ((FW L).restrict V) : ℤ) ≤ (d + 1 - DT L d) * sigPos (QA L) ∧
      (sigNeg ((FW L).restrict V) : ℤ) ≤ (d + 1 - DT L d) * sigNeg (QA L) := by
  obtain ⟨c, u, hu⟩ := hc
  have hhom : ((u : Sk d) : S).IsHomogeneous d := (u : Sk d).2
  by_cases hc0 : c = 0
  · -- `c = 0`: then `u` is a nonzero constant, so it does not vanish at `(0, 0, 1)` either.
    subst hc0
    refine index_bound_pt001 L hL h hlin ⟨u, fun h0 => hu ?_⟩ V hV
    have := hhom.eval₂_smul (RingHom.id ℝ) 0 ![0, 0, 1]
    simp only [RingHom.id_apply, zero_smul] at this
    change eval₂ (RingHom.id ℝ) 0 ((u : Sk d) : S) = 0
    rw [this, show eval₂ (RingHom.id ℝ) ![0, 0, 1] ((u : Sk d) : S) = 0 from h0, mul_zero]
  · have h001 : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 2
      simp at this
    obtain ⟨E, hE⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) h001 hc0
    let P := LinearMap.toMatrix' (E.toLinearEquiv.toLinearMap)
    let Q := LinearMap.toMatrix' (E.symm.toLinearEquiv.toLinearMap)
    have hPQ : P * Q = 1 := by
      rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
      congr 1
      ext x : 1
      simp
    have hQP : Q * P = 1 := by
      rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
      congr 1
      ext x : 1
      simp
    let ψ := GradedAut.ofMatrix P Q hPQ hQP
    let L' := ψ.functional L
    let h' : Fin (d + 1) → J L' d := fun k => ψ.jEquiv L d (h k)
    have hlin' : LinearIndependent ℝ fun k => ((h' k : Sk d) : S) := by
      have := hlin.map' ψ.e.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
      exact this
    have hc' : ∃ u' : J L' d, eval ![0, 0, 1] ((u' : Sk d) : S) ≠ 0 := by
      refine ⟨ψ.jEquiv L d u, ?_⟩
      change eval ![0, 0, 1] (substAlgHom P ((u : Sk d) : S)) ≠ 0
      rw [eval_substAlgHom, LinearMap.toMatrix'_mulVec]
      simpa [hE] using hu
    let Φ := ψ.wEquiv L
    let V' : Submodule ℝ (W L') := V.map (Φ : W L →ₗ[ℝ] W L')
    have hV' : ∀ φ ∈ V', ∃ β : DegZeroHom L', ∀ k, β.app d (h' k) = φ k := by
      rintro _ ⟨φ, hφ, rfl⟩
      obtain ⟨β, hβ⟩ := hV φ hφ
      exact ⟨ψ.degZeroHom L β, fun k => (GradedAut.degZeroHom_app ψ L β d (h k)).trans (by
        rw [hβ]; rfl)⟩
    have key := index_bound_pt001 L' (ψ.functional_ne_zero hL) h' hlin' hc' V' hV'
    rw [GradedAut.DT_functional, GradedAut.sigPos_QA_functional,
      GradedAut.sigNeg_QA_functional] at key
    have hcomp : (FW L).restrict V = ((FW L').restrict V').comp (Φ.submoduleMap V).toLinearMap := by
      ext φ
      simp [Φ, L', GradedAut.FW_wEquiv]
    have h1 := sigPos_comp_le ((FW L').restrict V') (Φ.submoduleMap V).toLinearMap
    have h2 := sigNeg_comp_le ((FW L').restrict V') (Φ.submoduleMap V).toLinearMap
    rw [← hcomp] at h1 h2
    exact ⟨le_trans (by exact_mod_cast h1) key.1, le_trans (by exact_mod_cast h2) key.2⟩

end PNTF
