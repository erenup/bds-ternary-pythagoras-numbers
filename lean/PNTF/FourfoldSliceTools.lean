import Mathlib

/-!
# Linear algebra for F4 and F5

Standard linear algebra used in the elementary proofs of F4 (`r ≠ 3`) and F5 (`r = 4` forces a
common kernel), see `PNTF/FourfoldSlices.lean`. None of these is a statement of the paper; they
replace its algebraic-geometry steps (generic rank, incidence dimension counts, constancy of
morphisms `P³ → P²`).

* Small facts on dot products, spans and independence (`slice_exists_dotProduct_eq_zero`,
  `slice_exists_perp`, `slice_exists_linearIndependent_pair`, …) and on maps with a
  one-dimensional kernel (`slice_exists_ker_le_span`).
* `slice_eq_vecMulVec_of_mulVec_mem_span`, `slice_eq_vecMulVec_of_mulVec_eq_zero`,
  `slice_eq_vecMulVec_of_vecMul_eq_zero`: criteria for a matrix to be of the form `x yᵀ`.
* `slice_line_or_common_kernel` (lemma C): in a linear space of maps of rank `≤ 1`, either all
  images lie on one line, or all kernels contain one hyperplane.
* `slice_finite_finrank_range_lt` (rank along a line): `rank (f + t g) ≥ rank f` for all but
  finitely many `t`. Consequence `slice_finrank_range_le_of_infinite` (in place of lemma D): if
  `rank (f + t g) ≤ k` for infinitely many `t`, then `rank (s f + t g) ≤ k` for all `s, t`.
  In a family of maps of rank `≤ r`, those of rank `r` are cofinite on lines through one of them
  (`slice_finite_not_mem_setOf_finrank_eq`).
* `slice_exists_eq_top_of_subset_biUnion` (lemma F): if a nonempty set `G`, which meets every line
  through a point of `G` in a cofinite set, is covered by finitely many subspaces, then one of them
  is the whole space.
* `slice_exists_smul_add_smul_eq_zero` (lemma E): over an algebraically closed field, two maps
  `R₁, R₂ : V → E` with `dim E ≤ dim V` have a nontrivial combination `s R₁ + t R₂` with a nonzero
  kernel vector; `slice_exists_mem_smul_add_smul_eq_zero` is the version for maps between
  subspaces.
-/

noncomputable section

open Matrix Polynomial

namespace PNTF.Fourfold

variable {K : Type*} [Field K]

/-! ### Dot products, spans and linear independence -/

/-- A proper subspace of `Kⁿ` is killed by `a ⬝ᵥ ·` for some `a ≠ 0`. -/
lemma slice_exists_dotProduct_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (p : Submodule K (n → K)) (hp : p ≠ ⊤) :
    ∃ a : n → K, a ≠ 0 ∧ ∀ v ∈ p, a ⬝ᵥ v = 0 := by
  obtain ⟨f, hf0, hpf⟩ := p.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hp)
  obtain ⟨a, hfa⟩ : ∃ a : n → K, ∀ v, f v = a ⬝ᵥ v := by
    refine ⟨fun i => f fun j => if i = j then 1 else 0, fun v => ?_⟩
    rw [LinearMap.pi_apply_eq_sum_univ f v, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  refine ⟨a, fun ha0 => hf0 (LinearMap.ext fun v => ?_), fun v hv => ?_⟩
  · rw [hfa, ha0, zero_dotProduct, LinearMap.zero_apply]
  · rw [← hfa]
    exact LinearMap.mem_ker.1 (hpf hv)

/-- A vector killed by every `a ⬝ᵥ ·` is zero. -/
lemma slice_eq_zero_of_forall_dotProduct {n : Type*} [Fintype n] [DecidableEq n] (v : n → K)
    (h : ∀ a, a ⬝ᵥ v = 0) : v = 0 := by
  funext i
  simpa using h (Pi.single i 1)

/-- The orthogonal of a set for `⬝ᵥ` is a subspace. -/
lemma slice_exists_perp {n : Type*} [Fintype n] (S : Set (n → K)) :
    ∃ L : Submodule K (n → K), ∀ a, a ∈ L ↔ ∀ v ∈ S, a ⬝ᵥ v = 0 :=
  ⟨{ carrier := {a | ∀ v ∈ S, a ⬝ᵥ v = 0}
     add_mem' := fun {a b} ha hb v hv => by simp [add_dotProduct, ha v hv, hb v hv]
     zero_mem' := fun v _ => zero_dotProduct v
     smul_mem' := fun c a ha v hv => by simp [smul_dotProduct, ha v hv] }, fun _ => Iff.rfl⟩

/-- Fewer than `dim M` vectors do not span `M`. -/
lemma slice_exists_not_mem_span {M ι : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [Fintype ι] (v : ι → M) (h : Fintype.card ι < Module.finrank K M) :
    ∃ x : M, x ∉ Submodule.span K (Set.range v) := by
  by_contra hc
  push Not at hc
  have htop : Submodule.span K (Set.range v) = ⊤ := eq_top_iff.2 fun x _ => hc x
  have := finrank_range_le_card (R := K) v
  rw [Set.finrank, htop, finrank_top] at this
  omega

/-- `![x, y]` is independent if `x ≠ 0` and `y ∉ K ∙ x`. -/
lemma slice_linearIndependent_pair {M : Type*} [AddCommGroup M] [Module K M] {x y : M}
    (hx : x ≠ 0) (hy : y ∉ K ∙ x) : LinearIndependent K ![x, y] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    simp only [zero_smul, add_zero, smul_eq_zero] at hst
    exact ⟨hst.resolve_right hx, rfl⟩
  · exfalso
    apply hy
    have e : t • y = -(s • x) := eq_neg_of_add_eq_zero_right hst
    have : y = (-(t⁻¹ * s)) • x := by
      calc y = t⁻¹ • (t • y) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        _ = _ := by rw [e, smul_neg, smul_smul, neg_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)

/-- In dimension at least two, every `x ≠ 0` is part of an independent pair. -/
lemma slice_exists_linearIndependent_pair {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (h : 1 < Module.finrank K M) {x : M} (hx : x ≠ 0) :
    ∃ y : M, LinearIndependent K ![x, y] := by
  obtain ⟨y, hy⟩ := slice_exists_not_mem_span ![x] (by simpa using h)
  rw [Matrix.range_cons, Matrix.range_empty, Set.union_empty] at hy
  exact ⟨y, slice_linearIndependent_pair hx hy⟩

/-- `![x, y, z]` is independent if `![x, y]` is and `z ∉ span {x, y}`. -/
lemma slice_linearIndependent_three {M : Type*} [AddCommGroup M] [Module K M] {x y z : M}
    (h : LinearIndependent K ![x, y]) (hz : z ∉ Submodule.span K {x, y}) :
    LinearIndependent K ![x, y, z] := by
  have e : ![x, y, z] = Fin.snoc ![x, y] z := by
    funext i; fin_cases i <;> rfl
  rw [e]
  refine h.finSnoc ?_
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union]

/-- If `P ≤ Q`, `γ₁ ∈ Q \ P` and `γ₂ ∉ Q`, then no nontrivial combination of `γ₁, γ₂` lies
in `P`. -/
lemma slice_smul_add_smul_not_mem {M : Type*} [AddCommGroup M] [Module K M]
    {P Q : Submodule K M} {γ₁ γ₂ : M} (hPQ : P ≤ Q) (hγ₁Q : γ₁ ∈ Q) (hγ₁ : γ₁ ∉ P)
    (hγ₂ : γ₂ ∉ Q) {s t : K} (hst : s ≠ 0 ∨ t ≠ 0) : s • γ₁ + t • γ₂ ∉ P := by
  intro h
  by_cases ht : t = 0
  · subst ht
    have hs : s ≠ 0 := hst.resolve_right (fun h => h rfl)
    simp only [zero_smul, add_zero] at h
    exact hγ₁ ((Submodule.smul_mem_iff _ hs).1 h)
  · apply hγ₂
    have : γ₂ = t⁻¹ • (s • γ₁ + t • γ₂) - (t⁻¹ * s) • γ₁ := by
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul]
      abel
    rw [this]
    exact Q.sub_mem (Q.smul_mem _ (hPQ h)) (Q.smul_mem _ hγ₁Q)

/-- A map with a one-dimensional kernel: the kernel is `K ∙ u` with `u ≠ 0`. -/
lemma slice_exists_ker_le_span {V E : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup E] [Module K E] (g : V →ₗ[K] E) (h : Module.finrank K (LinearMap.ker g) = 1) :
    ∃ u : V, u ≠ 0 ∧ ∀ v, g v = 0 → ∃ c : K, v = c • u := by
  obtain ⟨u, hu, hu0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.1 h.ge)
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one h hu hu0
  refine ⟨u, hu0, fun v hv => ?_⟩
  have hvk : v ∈ LinearMap.ker g := LinearMap.mem_ker.2 hv
  rw [hspan] at hvk
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hvk
  exact ⟨c, hc.symm⟩

/-! ### Matrices of the form `x yᵀ` -/

/-- If every `Z β` lies on the line `K w`, then `Z = w cᵀ`. -/
lemma slice_eq_vecMulVec_of_mulVec_mem_span {m n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix m n K) (w : m → K) (h : ∀ β : n → K, Z *ᵥ β ∈ K ∙ w) :
    ∃ c : n → K, Z = vecMulVec w c := by
  have key : ∀ j, ∃ c : K, c • w = fun i => Z i j := by
    intro j
    have := h (Pi.single j 1)
    rw [Matrix.mulVec_single_one] at this
    exact Submodule.mem_span_singleton.mp this
  choose c hc using key
  refine ⟨c, ?_⟩
  ext i j
  have := congrFun (hc j) i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [vecMulVec_apply, ← this, mul_comm]

/-- If `Z β_k = 0` for at least `card n - 1` independent vectors `β_k`, then `Z = x yᵀ`. -/
lemma slice_eq_vecMulVec_of_mulVec_eq_zero {m n ι : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype ι] (Z : Matrix m n K) (β : ι → n → K) (hβ : LinearIndependent K β)
    (hcard : Fintype.card n ≤ Fintype.card ι + 1) (h : ∀ k, Z *ᵥ β k = 0) :
    ∃ (x : m → K) (y : n → K), Z = vecMulVec x y := by
  classical
  let B : Matrix ι n K := Matrix.of β
  have hrank : B.rank = Fintype.card ι := by
    rw [← Matrix.finrank_span_range_row]
    have : Set.range B.row = Set.range β := by
      ext v; exact Iff.rfl
    rw [this]
    exact finrank_span_eq_card hβ
  have hnull := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hr : Module.finrank K (LinearMap.range B.mulVecLin) = Fintype.card ι := by
    rw [Matrix.finrank_range_mulVecLin]; exact hrank
  simp only [Module.finrank_fintype_fun_eq_card] at hnull
  have hker : Module.finrank K (LinearMap.ker B.mulVecLin) ≤ 1 := by omega
  obtain ⟨y, hy⟩ := finrank_le_one_iff.mp hker
  have hrow : ∀ i, ∃ c : K, c • (y : n → K) = Z i := by
    intro i
    have : Z i ∈ LinearMap.ker B.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext k
      have := congrFun (h k) i
      simp only [mulVec, dotProduct] at this ⊢
      simpa [B, mul_comm] using this
    obtain ⟨c, hc⟩ := hy ⟨Z i, this⟩
    exact ⟨c, by simpa using congrArg Subtype.val hc⟩
  choose c hc using hrow
  refine ⟨c, y, ?_⟩
  ext i j
  have := congrFun (hc i) j
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [vecMulVec_apply, this]

/-- If `aₖᵀ Z = 0` for at least `card m - 1` independent vectors `aₖ`, then `Z = x yᵀ`. -/
lemma slice_eq_vecMulVec_of_vecMul_eq_zero {m n ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype ι] (Z : Matrix m n K) (a : ι → m → K) (ha : LinearIndependent K a)
    (hcard : Fintype.card m ≤ Fintype.card ι + 1) (h : ∀ k, a k ᵥ* Z = 0) :
    ∃ (x : m → K) (y : n → K), Z = vecMulVec x y := by
  classical
  obtain ⟨x, y, hxy⟩ := slice_eq_vecMulVec_of_mulVec_eq_zero Zᵀ a ha hcard
    (fun k => by rw [Matrix.mulVec_transpose]; exact h k)
  refine ⟨y, x, ?_⟩
  have := congrArg Matrix.transpose hxy
  rw [Matrix.transpose_transpose, Matrix.transpose_vecMulVec] at this
  exact this

/-! ### Linear spaces of maps of rank at most one (lemma C) -/

/-- Helper: a map of rank at most one is `v ↦ φ v • w`. -/
lemma slice_aux_rank_one {V E : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup E] [Module K E] (F : V →ₗ[K] E)
    (h : Module.finrank K (LinearMap.range F) ≤ 1) :
    ∃ (φ : Module.Dual K V) (w : E), ∀ v, F v = φ v • w := by
  classical
  obtain ⟨⟨w, hw⟩, hall⟩ := finrank_le_one_iff.mp h
  by_cases hw0 : w = 0
  · refine ⟨0, 0, fun v => ?_⟩
    obtain ⟨c, hc⟩ := hall ⟨F v, LinearMap.mem_range_self _ _⟩
    have := congrArg Subtype.val hc
    simp [hw0] at this
    simp [this]
  · obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one K hw0
    refine ⟨ψ ∘ₗ F, w, fun v => ?_⟩
    obtain ⟨c, hc⟩ := hall ⟨F v, LinearMap.mem_range_self _ _⟩
    have h1 : c • w = F v := congrArg Subtype.val hc
    simp only [LinearMap.comp_apply]
    rw [← h1, map_smul, hψ]; simp

/-- Lemma C: if every `f p` has rank at most one, then either all images lie on one line `K w`,
or all kernels contain the kernel of one linear form `φ`. -/
lemma slice_line_or_common_kernel {P V E : Type*} [AddCommGroup P] [Module K P] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup E] [Module K E]
    (f : P →ₗ[K] V →ₗ[K] E) (h : ∀ p, Module.finrank K (LinearMap.range (f p)) ≤ 1) :
    (∃ w : E, ∀ p v, f p v ∈ K ∙ w) ∨ (∃ φ : Module.Dual K V, ∀ p v, φ v = 0 → f p v = 0) := by
  classical
  by_cases hall : ∀ p, f p = 0
  · left
    exact ⟨0, fun p v => by simp [hall p]⟩
  push Not at hall
  obtain ⟨p₀, hp₀⟩ := hall
  obtain ⟨φ₀, w₀, h₀⟩ := slice_aux_rank_one (f p₀) (h p₀)
  have hφ₀ : φ₀ ≠ 0 := by
    intro h0; apply hp₀; ext v; simp [h₀, h0]
  have hw₀ : w₀ ≠ 0 := by
    intro h0; apply hp₀; ext v; simp [h₀, h0]
  obtain ⟨u, hu⟩ : ∃ u, φ₀ u = 1 := by
    by_contra hne
    push Not at hne
    apply hφ₀
    ext v
    by_contra hv
    exact hne ((φ₀ v)⁻¹ • v) (by rw [map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hv)
  let S₁ : Submodule K P :=
    { carrier := {p | ∀ v, f p v ∈ K ∙ w₀}
      add_mem' := fun {a b} ha hb v => by
        rw [map_add, LinearMap.add_apply]; exact add_mem (ha v) (hb v)
      zero_mem' := fun v => by simp
      smul_mem' := fun c p hp v => by
        rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ (hp v) }
  let S₂ : Submodule K P :=
    { carrier := {p | ∀ v, φ₀ v = 0 → f p v = 0}
      add_mem' := fun {a b} ha hb v hv => by
        rw [map_add, LinearMap.add_apply, ha v hv, hb v hv, add_zero]
      zero_mem' := fun v _ => by simp
      smul_mem' := fun c p hp v hv => by
        rw [map_smul, LinearMap.smul_apply, hp v hv, smul_zero] }
  have key : ∀ p, p ∈ S₁ ∨ p ∈ S₂ := by
    intro p
    by_cases h1 : ∀ v, f p v ∈ K ∙ w₀
    · left; exact h1
    right
    push Not at h1
    obtain ⟨v₀, hv₀⟩ := h1
    obtain ⟨φ, w, hw⟩ := slice_aux_rank_one (f p) (h p)
    have hwn : w ∉ K ∙ w₀ := by
      intro hm
      apply hv₀
      rw [hw]
      exact Submodule.smul_mem _ _ hm
    intro v hv
    by_contra hne
    have hφv : φ v ≠ 0 := by
      intro h0; apply hne; rw [hw, h0, zero_smul]
    let v₂ : V := (φ v)⁻¹ • v
    let v₁ : V := u - (φ u) • v₂
    have e1 : φ v₂ = 1 := by simp [v₂, hφv]
    have e2 : φ₀ v₂ = 0 := by simp [v₂, hv]
    have e3 : φ v₁ = 0 := by simp [v₁, e1]
    have e4 : φ₀ v₁ = 1 := by simp [v₁, e2, hu]
    obtain ⟨φ', w', hw'⟩ := slice_aux_rank_one (f (p₀ + p)) (h _)
    have a1 : φ' v₁ • w' = w₀ := by
      rw [← hw', map_add, LinearMap.add_apply, h₀, hw, e3, e4]; simp
    have a2 : φ' v₂ • w' = w := by
      rw [← hw', map_add, LinearMap.add_apply, h₀, hw, e1, e2]; simp
    have hne1 : φ' v₁ ≠ 0 := by
      intro h0; rw [h0, zero_smul] at a1; exact hw₀ a1.symm
    apply hwn
    rw [← a2]
    have : w' = (φ' v₁)⁻¹ • w₀ := by
      rw [← a1, smul_smul, inv_mul_cancel₀ hne1, one_smul]
    rw [this, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  by_cases hS₁ : S₁ = ⊤
  · left
    refine ⟨w₀, fun p v => ?_⟩
    have : p ∈ S₁ := by rw [hS₁]; trivial
    exact this v
  by_cases hS₂ : S₂ = ⊤
  · right
    refine ⟨φ₀, fun p v hv => ?_⟩
    have : p ∈ S₂ := by rw [hS₂]; trivial
    exact this v hv
  exfalso
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S₁ := by
    by_contra hc; push Not at hc; exact hS₁ (eq_top_iff.mpr fun x _ => hc x)
  obtain ⟨y, hy⟩ : ∃ y, y ∉ S₂ := by
    by_contra hc; push Not at hc; exact hS₂ (eq_top_iff.mpr fun x _ => hc x)
  have hx2 : x ∈ S₂ := (key x).resolve_left hx
  have hy1 : y ∈ S₁ := (key y).resolve_right hy
  rcases key (x + y) with hxy | hxy
  · apply hx
    have := S₁.sub_mem hxy hy1
    simpa using this
  · apply hy
    have := S₂.sub_mem hxy hx2
    simpa using this

/-! ### Rank along a line -/

/-- Helper: functionals dual to a lift of a basis of the range. -/
lemma slice_aux_dual_family {V E : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] (f : V →ₗ[K] E) :
    ∃ k : ℕ, k = Module.finrank K (LinearMap.range f) ∧ ∃ (v : Fin k → V)
      (φ : Fin k → Module.Dual K E),
      ∀ i j, φ i (f (v j)) = if i = j then 1 else 0 := by
  classical
  refine ⟨_, rfl, ?_⟩
  let b := Module.finBasis K (LinearMap.range f)
  choose v hv using fun i => LinearMap.mem_range.mp (b i).2
  let F : (Fin (Module.finrank K (LinearMap.range f)) → K) →ₗ[K] E :=
    (LinearMap.range f).subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hF : LinearMap.ker F = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    exact b.equivFun.symm.injective (Subtype.ext hxy)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective F hF
  refine ⟨v, fun i => (LinearMap.proj i) ∘ₗ g, fun i j => ?_⟩
  have h1 : F (Pi.single j 1) = f (v j) := by
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply]
    rw [hv j]
    simp [Pi.single_apply]
  have h2 := congrArg (fun h => h (Pi.single j 1)) hg
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
  rw [h1] at h2
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, h2, Pi.single_apply]

/-- The rank of `f + t g` is at least the rank of `f` for all but finitely many `t`. -/
lemma slice_finite_finrank_range_lt {V E : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (f g : V →ₗ[K] E) :
    {t : K | Module.finrank K (LinearMap.range (f + t • g)) <
      Module.finrank K (LinearMap.range f)}.Finite := by
  classical
  obtain ⟨k, hk, v, φ, hφ⟩ := slice_aux_dual_family f
  rw [← hk]
  let A : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => φ i (f (v j))
  let B : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => φ i (g (v j))
  have hA : A = 1 := by
    ext i j
    simp [A, hφ, Matrix.one_apply]
  let p : K[X] := Matrix.det ((X : K[X]) • B.map C + A.map C)
  have hp0 : p.coeff 0 = 1 := by
    simp only [p]
    rw [Polynomial.coeff_det_X_add_C_zero, hA, Matrix.det_one]
  have hp : p ≠ 0 := by
    intro h; rw [h] at hp0; simp at hp0
  have hev : ∀ t : K, p.eval t = Matrix.det (A + t • B) := by
    intro t
    have := RingHom.map_det (Polynomial.evalRingHom t)
      ((X : K[X]) • B.map C + A.map C)
    have h2 : (Polynomial.evalRingHom t).mapMatrix ((X : K[X]) • B.map C + A.map C) = A + t • B := by
      ext i j
      simp [add_comm]
      ring
    rw [h2] at this
    simpa [p] using this
  refine (Polynomial.finite_setOfPred_isRoot hp).subset ?_
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht ⊢
  by_contra hroot
  have hdet : Matrix.det (A + t • B) ≠ 0 := by
    rw [← hev]; exact hroot
  have hli : LinearIndependent K (fun j => (f + t • g) (v j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : (A + t • B) *ᵥ c = 0 := by
      ext i
      have := congrArg (φ i) hc
      simp only [map_sum, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_add,
        smul_eq_mul, map_zero] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, A, B,
        Matrix.of_apply, smul_eq_mul, Pi.zero_apply]
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    exact fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul) i
  have hli' : LinearIndependent K (fun j => (⟨(f + t • g) (v j), LinearMap.mem_range_self _ _⟩ :
      LinearMap.range (f + t • g))) :=
    LinearIndependent.of_comp (LinearMap.range (f + t • g)).subtype hli
  have := hli'.fintype_card_le_finrank
  simp only [Fintype.card_fin] at this
  omega

/-- Helper: if `rank (f + t g) ≤ k` for infinitely many `t`, then `rank f ≤ k`. -/
lemma slice_aux_rank_le {V E : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (f g : V →ₗ[K] E) (k : ℕ)
    (h : {t : K | Module.finrank K (LinearMap.range (f + t • g)) ≤ k}.Infinite) :
    Module.finrank K (LinearMap.range f) ≤ k := by
  by_contra hlt
  push Not at hlt
  refine h ((slice_finite_finrank_range_lt f g).subset ?_)
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht ⊢
  omega

/-- If `rank (f + t g) ≤ k` for infinitely many `t`, then `rank (s f + t g) ≤ k` for all `s, t`.
(This replaces lemma D, the three-point lemma.) -/
lemma slice_finrank_range_le_of_infinite {V E : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (f g : V →ₗ[K] E) (k : ℕ)
    (h : {t : K | Module.finrank K (LinearMap.range (f + t • g)) ≤ k}.Infinite) (s t : K) :
    Module.finrank K (LinearMap.range (s • f + t • g)) ≤ k := by
  by_cases hs : s = 0
  · subst hs
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, zero_smul, add_zero, LinearMap.range_zero, finrank_bot]
      exact Nat.zero_le _
    · rw [zero_smul, zero_add, LinearMap.range_smul _ _ ht]
      apply slice_aux_rank_le g f k
      intro hfin
      apply h
      have : {t : K | Module.finrank K (LinearMap.range (f + t • g)) ≤ k} ⊆
          {0} ∪ (fun r => r⁻¹) '' {r : K | Module.finrank K (LinearMap.range (g + r • f)) ≤ k} := by
        intro τ hτ
        simp only [Set.mem_ofPred_eq] at hτ
        by_cases h0 : τ = 0
        · left; simpa using h0
        · right
          refine ⟨τ⁻¹, ?_, inv_inv τ⟩
          simp only [Set.mem_ofPred_eq]
          have : g + τ⁻¹ • f = τ⁻¹ • (f + τ • g) := by
            rw [smul_add, smul_smul, inv_mul_cancel₀ h0, one_smul, add_comm]
          rw [this, LinearMap.range_smul _ _ (inv_ne_zero h0)]
          exact hτ
      exact ((Set.finite_singleton _).union (hfin.image _)).subset this
  · have e : s • f + t • g = s • (f + (t / s) • g) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hs]
    rw [e, LinearMap.range_smul _ _ hs]
    apply slice_aux_rank_le (f + (t / s) • g) g k
    intro hfin
    apply h
    have : {τ : K | Module.finrank K (LinearMap.range (f + τ • g)) ≤ k} ⊆
        (fun r => r + t / s) ''
          {r : K | Module.finrank K (LinearMap.range (f + (t / s) • g + r • g)) ≤ k} := by
      intro τ hτ
      simp only [Set.mem_ofPred_eq] at hτ
      refine ⟨τ - t / s, ?_, by simp⟩
      simp only [Set.mem_ofPred_eq]
      have : f + (t / s) • g + (τ - t / s) • g = f + τ • g := by
        rw [add_assoc, ← add_smul]; congr 2; ring
      rw [this]; exact hτ
    exact (hfin.image _).subset this

/-- In a linear family of maps of rank `≤ r`, the maps of rank `r` on a line through one of them
form a cofinite set. -/
lemma slice_finite_not_mem_setOf_finrank_eq {P V E : Type*} [AddCommGroup P] [Module K P]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (f : P →ₗ[K] V →ₗ[K] E) (r : ℕ)
    (hle : ∀ p, Module.finrank K (LinearMap.range (f p)) ≤ r) (p : P)
    (hp : Module.finrank K (LinearMap.range (f p)) = r) (b : P) :
    {t : K | p + t • b ∉ {q | Module.finrank K (LinearMap.range (f q)) = r}}.Finite := by
  refine (slice_finite_finrank_range_lt (f p) (f b)).subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq] at ht ⊢
  have := hle (p + t • b)
  rw [map_add, map_smul] at this ht
  omega

/-! ### Density (lemma F) -/

/-- Lemma F: let `G` be nonempty and meet every line through one of its points in a cofinite set.
If `G` is covered by finitely many subspaces, one of them is the whole space. -/
lemma slice_exists_eq_top_of_subset_biUnion [Infinite K] {E ι : Type*} [AddCommGroup E]
    [Module K E] (G : Set E) (hne : G.Nonempty)
    (hG : ∀ a ∈ G, ∀ b : E, {t : K | a + t • b ∉ G}.Finite)
    (s : Finset ι) (L : ι → Submodule K E) (hcov : G ⊆ ⋃ i ∈ s, (L i : Set E)) :
    ∃ i ∈ s, L i = ⊤ := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨a, haG⟩ := hne
  have hs : s.Nonempty := by
    have := hcov haG
    simp only [Set.mem_iUnion] at this
    obtain ⟨i, hi, _⟩ := this
    exact ⟨i, hi⟩
  obtain ⟨i0, hi0⟩ := hs
  have : Nontrivial E := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hcon i0 hi0 (eq_top_iff.mpr fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _)
  let p : ι → Submodule K E := fun i => if i ∈ s then L i else ⊥
  have hp : ∀ i, p i ≠ ⊤ := by
    intro i
    by_cases hi : i ∈ s
    · simp only [p, hi, ite_true]; exact hcon i hi
    · simp only [p, hi, ite_false]; exact bot_ne_top
  have hlt : s.card < ENat.card K := by
    rw [ENat.card_eq_top_of_infinite]; exact ENat.natCast_lt_top _
  have := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt s p hp hlt
  obtain ⟨b, -, hb⟩ := Set.exists_of_ssubset this
  have hb' : ∀ i ∈ s, b ∉ L i := by
    intro i hi hbi
    apply hb
    simp only [Set.mem_iUnion]
    exact ⟨i, hi, by simpa [p, hi] using hbi⟩
  have hfin : {t : K | a + t • b ∈ G}.Finite := by
    have hsub : {t : K | a + t • b ∈ G} ⊆ ⋃ i ∈ s, {t : K | a + t • b ∈ L i} := by
      intro t ht
      have := hcov ht
      simpa using this
    refine Set.Finite.subset (Set.Finite.biUnion s.finite_toSet fun i hi => ?_) hsub
    apply Set.Subsingleton.finite
    intro t₁ h₁ t₂ h₂
    by_contra hne
    have hd : (t₁ - t₂) • b ∈ L i := by
      have := (L i).sub_mem h₁ h₂
      have e : (a + t₁ • b) - (a + t₂ • b) = (t₁ - t₂) • b := by
        rw [sub_smul]; abel
      rwa [e] at this
    have : b ∈ L i := by
      have h0 : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
      have := (L i).smul_mem (t₁ - t₂)⁻¹ hd
      rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at this
    exact hb' i hi this
  have hall : (Set.univ : Set K).Finite := by
    have : (Set.univ : Set K) = {t : K | a + t • b ∈ G} ∪ {t : K | a + t • b ∉ G} := by
      ext t; simp [em]
    rw [this]; exact hfin.union (hG a haG b)
  exact Set.infinite_univ hall

/-! ### Pencils (lemma E) -/

/-- Lemma E: if `dim E ≤ dim V`, some nontrivial combination `s R₁ + t R₂` has a nonzero kernel
vector (over an algebraically closed field). -/
lemma slice_exists_smul_add_smul_eq_zero [IsAlgClosed K] {V E : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Nontrivial V] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (hdim : Module.finrank K E ≤ Module.finrank K V) (R₁ R₂ : V →ₗ[K] E) :
    ∃ v : V, v ≠ 0 ∧ ∃ s t : K, (s ≠ 0 ∨ t ≠ 0) ∧ s • R₁ v + t • R₂ v = 0 := by
  by_cases hk : LinearMap.ker R₁ = ⊥
  · have hinj : Function.Injective R₁ := LinearMap.ker_eq_bot.mp hk
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hsurj : Function.Surjective R₁ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm hle hdim)).mp hinj
    let e : V ≃ₗ[K] E := LinearEquiv.ofBijective R₁ ⟨hinj, hsurj⟩
    have he : ∀ x, e x = R₁ x := fun x => rfl
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (e.symm.toLinearMap ∘ₗ R₂)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have h1 := hv.apply_eq_smul
    change e.symm (R₂ v) = μ • v at h1
    have h2 : R₂ v = μ • R₁ v := by
      calc R₂ v = e (e.symm (R₂ v)) := (e.apply_symm_apply _).symm
        _ = e (μ • v) := by rw [h1]
        _ = μ • R₁ v := by rw [map_smul, he]
    refine ⟨v, hv.2, μ, -1, Or.inr (by simp), ?_⟩
    rw [h2]; simp
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hk
    refine ⟨v, hv0, 1, 0, Or.inl one_ne_zero, ?_⟩
    simp [LinearMap.mem_ker.mp hv]

/-- Lemma E for maps `f, g` sending a subspace `S` into a subspace `I` with `dim I ≤ dim S`. -/
lemma slice_exists_mem_smul_add_smul_eq_zero [IsAlgClosed K] {V E : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (S : Submodule K V) (I : Submodule K E) (f g : V →ₗ[K] E)
    (hf : ∀ v ∈ S, f v ∈ I) (hg : ∀ v ∈ S, g v ∈ I)
    (hdim : Module.finrank K I ≤ Module.finrank K S) (hpos : 0 < Module.finrank K S) :
    ∃ v ∈ S, v ≠ 0 ∧ ∃ s t : K, (s ≠ 0 ∨ t ≠ 0) ∧ s • f v + t • g v = 0 := by
  have : Nontrivial S := Module.nontrivial_of_finrank_pos (R := K) hpos
  let R₁ : S →ₗ[K] I := (f ∘ₗ S.subtype).codRestrict I (fun v => hf v v.2)
  let R₂ : S →ₗ[K] I := (g ∘ₗ S.subtype).codRestrict I (fun v => hg v v.2)
  obtain ⟨v, hv0, s, t, hst, hrel⟩ := slice_exists_smul_add_smul_eq_zero hdim R₁ R₂
  refine ⟨v, v.2, fun h => hv0 (Subtype.ext h), s, t, hst, ?_⟩
  have h := congrArg Subtype.val hrel
  rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul] at h
  exact h

end PNTF.Fourfold
