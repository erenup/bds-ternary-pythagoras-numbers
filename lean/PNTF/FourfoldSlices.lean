import PNTF.FourfoldSliceTools

/-!
# F4 and F5 in an abstract setting

The elementary proofs of F4 (`r ≠ 3`) and F5 (`r = 4` forces a common kernel) use only the
following structure of `V = V(ℂ) ⊆ ℂ^{3×4}`, packaged as `SliceData`:

* a symmetric nondegenerate bilinear form `σ` on `V` (`σ(M b, M b') = Λ(b b')`);
* the bilinear map `m(a, β) = M(e_{a,β}) ∈ V`, `e_{a,β} = (a · x)(β · y)`, with
  (P1) `σ(m(a, β), Z) = aᵀ Z β` and (P2) bisymmetry;
* (P4, F1) `V` contains no rank-one matrix;
* (P5, F2) no slice `W(a) : Z ↦ Zᵀ a`, `Y(β) : Z ↦ Z β` is injective on `V`.

`PNTF/FourfoldF45.lean` builds a `SliceData` with `V = V(ℂ)` from a `BoundaryDataX` and deduces
the paper's F4 and F5.

* Lemma A (`SliceData.no_common_left_kernel`): no `a₀ ≠ 0` kills `V` from the left.
* Lemma B (`SliceData.exists_W_eq_smul`) and B′ (`SliceData.exists_Y_eq_smul`): a slice with a
  one-dimensional kernel `ℂ u` forces a slice in the other direction to be `θ ⊗ σ(u, ·)`.
* F4 (`SliceData.finrank_ne_three`): `dim V ≠ 3`.
* F5 (`SliceData.exists_common_kernel`): if `dim V = 4`, some `β ≠ 0` has `Z β = 0` on `V`; split
  into `SliceData.exists_finrank_range_W_eq_three` (the maximal rank of the `W(a)` is three) and
  `SliceData.exists_common_kernel_of_finrank_range_W_eq_three`.

FORMALIZATION NOTE: `SliceData` and the statements of this file are not in the paper. They isolate
the linear algebra of the elementary proofs of F4 and F5, which replace the paper's
algebraic-geometry arguments; `PNTF/FourfoldF45.lean` states F4 and F5 as in the paper.
-/

noncomputable section

open Matrix

namespace PNTF.Fourfold

/-- The structure of `V(ℂ) ⊆ ℂ^{3×4}` used in the proofs of F4 and F5. See the module docstring. -/
structure SliceData where
  /-- The space `V(ℂ)`. -/
  V : Submodule ℂ (Matrix (Fin 3) (Fin 4) ℂ)
  /-- The symmetric nondegenerate form `σ(M b, M b') = Λ(b b')` on `V`. -/
  σ : LinearMap.BilinForm ℂ V
  σ_symm : ∀ Z Z', σ Z Z' = σ Z' Z
  σ_nondeg : ∀ Z, (∀ Z', σ Z Z' = 0) → Z = 0
  /-- `m(a, β) = M(e_{a,β})`, `e_{a,β} = (a · x)(β · y)`. -/
  m : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] V
  /-- (P1) `σ(m(a, β), Z) = aᵀ Z β`. -/
  σ_m : ∀ a β Z, σ (m a β) Z = a ⬝ᵥ ((Z : Matrix (Fin 3) (Fin 4) ℂ) *ᵥ β)
  /-- (P2) Bisymmetry. -/
  bisymm : ∀ a a' β β', σ (m a β) (m a' β') = σ (m a β') (m a' β)
  /-- (P4, F1) `V` contains no rank-one matrix. -/
  no_rank_one : ∀ (x : Fin 3 → ℂ) (y : Fin 4 → ℂ), x ≠ 0 → y ≠ 0 → vecMulVec x y ∉ V
  /-- (P5, F2) No slice `W(a) : Z ↦ Zᵀ a` is injective on `V`. -/
  W_not_inj : ∀ a : Fin 3 → ℂ, ∃ Z ∈ V, Z ≠ 0 ∧ a ᵥ* Z = 0
  /-- (P5, F2) No slice `Y(β) : Z ↦ Z β` is injective on `V`. -/
  Y_not_inj : ∀ β : Fin 4 → ℂ, ∃ Z ∈ V, Z ≠ 0 ∧ Z *ᵥ β = 0

namespace SliceData

variable (D : SliceData)

/-- The slices `W(a) : V → ℂ⁴`, `Z ↦ Zᵀ a`. -/
def W : (Fin 3 → ℂ) →ₗ[ℂ] D.V →ₗ[ℂ] Fin 4 → ℂ :=
  LinearMap.mk₂ ℂ (fun a Z => a ᵥ* (Z : Matrix (Fin 3) (Fin 4) ℂ))
    (fun a a' Z => add_vecMul _ a a') (fun c a Z => smul_vecMul c a _)
    (fun a Z Z' => by simp [vecMul_add]) (fun c a Z => by simp [vecMul_smul])

/-- The slices `Y(β) : V → ℂ³`, `Z ↦ Z β`. -/
def Y : (Fin 4 → ℂ) →ₗ[ℂ] D.V →ₗ[ℂ] Fin 3 → ℂ :=
  LinearMap.mk₂ ℂ (fun β Z => (Z : Matrix (Fin 3) (Fin 4) ℂ) *ᵥ β)
    (fun β β' Z => mulVec_add _ β β') (fun c β Z => mulVec_smul _ c β)
    (fun β Z Z' => by simp [add_mulVec]) (fun c β Z => by simp [smul_mulVec])

@[simp]
lemma W_apply (a : Fin 3 → ℂ) (Z : D.V) : D.W a Z = a ᵥ* (Z : Matrix (Fin 3) (Fin 4) ℂ) := rfl

@[simp]
lemma Y_apply (β : Fin 4 → ℂ) (Z : D.V) : D.Y β Z = (Z : Matrix (Fin 3) (Fin 4) ℂ) *ᵥ β := rfl

/-! ### Matrices of rank one; ranks of slices -/

/-- A matrix of `V` of the form `x yᵀ` is zero. -/
lemma eq_zero_of_eq_vecMulVec (Z : D.V) (x : Fin 3 → ℂ) (y : Fin 4 → ℂ)
    (h : (Z : Matrix (Fin 3) (Fin 4) ℂ) = vecMulVec x y) : Z = 0 := by
  by_contra hZ
  have hx : x ≠ 0 := by
    rintro rfl
    exact hZ (Subtype.ext (by rw [h]; simp))
  have hy : y ≠ 0 := by
    rintro rfl
    exact hZ (Subtype.ext (by rw [h]; simp))
  exact D.no_rank_one x y hx hy (h ▸ Z.2)

/-- A matrix of `V` killed from the left by two independent vectors is zero. -/
lemma eq_zero_of_W_eq_zero (Z : D.V) (a₁ a₂ : Fin 3 → ℂ) (hli : LinearIndependent ℂ ![a₁, a₂])
    (h₁ : D.W a₁ Z = 0) (h₂ : D.W a₂ Z = 0) : Z = 0 := by
  obtain ⟨x, y, hxy⟩ := slice_eq_vecMulVec_of_vecMul_eq_zero (Z : Matrix (Fin 3) (Fin 4) ℂ)
    ![a₁, a₂] hli (by simp) fun k => by
      fin_cases k
      · simpa using h₁
      · simpa using h₂
  exact D.eq_zero_of_eq_vecMulVec Z x y hxy

/-- A matrix of `V` killing three independent vectors is zero. -/
lemma eq_zero_of_Y_eq_zero (Z : D.V) (β : Fin 3 → Fin 4 → ℂ) (hβ : LinearIndependent ℂ β)
    (h : ∀ k, D.Y (β k) Z = 0) : Z = 0 := by
  obtain ⟨x, y, hxy⟩ := slice_eq_vecMulVec_of_mulVec_eq_zero (Z : Matrix (Fin 3) (Fin 4) ℂ) β hβ
    (by simp) fun k => by simpa using h k
  exact D.eq_zero_of_eq_vecMulVec Z x y hxy

/-- Every slice `W(a)` has a nonzero kernel (F2): `rank W(a) < dim V`. -/
lemma finrank_range_W_add_one_le (a : Fin 3 → ℂ) :
    Module.finrank ℂ (LinearMap.range (D.W a)) + 1 ≤ Module.finrank ℂ D.V := by
  obtain ⟨Z, hZ, hZ0, haZ⟩ := D.W_not_inj a
  have hker : LinearMap.ker (D.W a) ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    refine ⟨⟨Z, hZ⟩, by simpa using haZ, fun h => hZ0 ?_⟩
    simpa using congrArg Subtype.val h
  have h1 := (Submodule.one_le_finrank_iff).2 hker
  have := (D.W a).finrank_range_add_finrank_ker
  omega

/-- Every slice `Y(β)` has a nonzero kernel (F2): `rank Y(β) < dim V`. -/
lemma finrank_range_Y_add_one_le (β : Fin 4 → ℂ) :
    Module.finrank ℂ (LinearMap.range (D.Y β)) + 1 ≤ Module.finrank ℂ D.V := by
  obtain ⟨Z, hZ, hZ0, hZβ⟩ := D.Y_not_inj β
  have hker : LinearMap.ker (D.Y β) ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    refine ⟨⟨Z, hZ⟩, by simpa using hZβ, fun h => hZ0 ?_⟩
    simpa using congrArg Subtype.val h
  have h1 := (Submodule.one_le_finrank_iff).2 hker
  have := (D.Y β).finrank_range_add_finrank_ker
  omega

/-- Fewer than `dim V` forms `σ(uₖ, ·)` have a common nonzero zero. -/
lemma exists_ne_zero_forall_σ_eq_zero {n : ℕ} (u : Fin n → D.V)
    (hn : n < Module.finrank ℂ D.V) : ∃ Z : D.V, Z ≠ 0 ∧ ∀ k, D.σ (u k) Z = 0 := by
  have hker : LinearMap.ker (LinearMap.pi fun k => D.σ (u k)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_fin_fun]; exact hn)
  obtain ⟨Z, hZ, hZ0⟩ := (Submodule.ne_bot_iff _).1 hker
  exact ⟨Z, hZ0, fun k => congrFun (LinearMap.mem_ker.1 hZ) k⟩

/-! ### Lemmas A, B, B′ -/

/-- Lemma A: no `a₀ ≠ 0` kills `V` from the left. -/
lemma no_common_left_kernel (a₀ : Fin 3 → ℂ) (ha₀ : a₀ ≠ 0) (h : ∀ Z ∈ D.V, a₀ ᵥ* Z = 0) :
    False := by
  obtain ⟨a, hli⟩ := slice_exists_linearIndependent_pair (K := ℂ) (by simp) ha₀
  obtain ⟨Z, hZV, hZ0, hZa⟩ := D.W_not_inj a
  exact hZ0 (congrArg Subtype.val
    (D.eq_zero_of_W_eq_zero ⟨Z, hZV⟩ a₀ a hli (by simpa using h Z hZV) (by simpa using hZa)))

/-- Lemma B: if `ker Y(β') ⊆ ℂ u` and `aᵀ Z β' = 0` for all `Z ∈ V`, then `W(a) = θ ⊗ σ(u, ·)`. -/
lemma exists_W_eq_smul (β' : Fin 4 → ℂ) (u : D.V) (hker : ∀ Z, D.Y β' Z = 0 → ∃ c : ℂ, Z = c • u)
    (a : Fin 3 → ℂ) (ha : ∀ Z, a ⬝ᵥ D.Y β' Z = 0) :
    ∃ θ : Fin 4 → ℂ, ∀ Z, D.W a Z = D.σ u Z • θ := by
  have hY : ∀ β, D.Y β' (D.m a β) = 0 := by
    intro β
    ext i
    have h1 := ha (D.m (Pi.single i 1) β)
    rw [Y_apply, ← D.σ_m, D.bisymm, D.σ_symm, D.σ_m, single_one_dotProduct] at h1
    simpa using h1
  have hc : ∀ j, ∃ c : ℂ, D.m a (Pi.single j 1) = c • u := fun j => hker _ (hY _)
  choose c hc using hc
  refine ⟨c, fun Z => ?_⟩
  ext j
  have h2 := D.σ_m a (Pi.single j 1) Z
  rw [hc j, dotProduct_mulVec, dotProduct_single_one] at h2
  rw [W_apply, ← h2]
  simp [mul_comm]

/-- Lemma B′: if `ker W(a') ⊆ ℂ u` with `u ≠ 0`, and `a'ᵀ Z β = 0` for all `Z ∈ V`, then
`Y(β) = η ⊗ σ(u, ·)` with `η · a' = 0`. -/
lemma exists_Y_eq_smul (a' : Fin 3 → ℂ) (u : D.V) (hu : u ≠ 0)
    (hker : ∀ Z, D.W a' Z = 0 → ∃ c : ℂ, Z = c • u) (β : Fin 4 → ℂ)
    (hβ : ∀ Z, β ⬝ᵥ D.W a' Z = 0) :
    ∃ η : Fin 3 → ℂ, (∀ Z, D.Y β Z = D.σ u Z • η) ∧ η ⬝ᵥ a' = 0 := by
  have hW : ∀ a'', D.W a' (D.m a'' β) = 0 := by
    intro a''
    ext j
    have h1 := hβ (D.m a'' (Pi.single j 1))
    rw [W_apply, dotProduct_comm, ← dotProduct_mulVec, ← D.σ_m, D.bisymm, D.σ_m,
      dotProduct_mulVec, dotProduct_single_one] at h1
    simpa using h1
  have hc : ∀ i, ∃ c : ℂ, D.m (Pi.single i 1) β = c • u := fun i => hker _ (hW _)
  choose c hc using hc
  have hYc : ∀ Z, D.Y β Z = D.σ u Z • c := by
    intro Z
    ext i
    have h2 := D.σ_m (Pi.single i 1) β Z
    rw [hc i, single_one_dotProduct] at h2
    rw [Y_apply, ← h2]
    simp [mul_comm]
  refine ⟨c, hYc, ?_⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, D.σ u Z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hu (D.σ_nondeg u hcon)
  have h3 : D.σ u Z * (c ⬝ᵥ a') = 0 := by
    have h4 := hβ Z
    have h5 := hYc Z
    rw [Y_apply] at h5
    rw [W_apply, dotProduct_comm, ← dotProduct_mulVec, h5, dotProduct_smul, smul_eq_mul,
      dotProduct_comm] at h4
    exact h4
  exact (mul_eq_zero.1 h3).resolve_left hZ


/-! ### F4 -/

/-- Helper: if `dim V = 3` and `Y(β')` has rank two, then some `a ≠ 0` has `aᵀ Z β' = 0` on `V`,
and `W(a) = θ ⊗ σ(u, ·)` for some `u`, `θ` (lemma B). -/
lemma f4_exists_of_finrank_eq_two (h3 : Module.finrank ℂ D.V = 3) (β' : Fin 4 → ℂ)
    (hβ' : Module.finrank ℂ (LinearMap.range (D.Y β')) = 2) :
    ∃ (u : D.V) (a : Fin 3 → ℂ) (θ : Fin 4 → ℂ), a ≠ 0 ∧ (∀ Z, a ⬝ᵥ D.Y β' Z = 0) ∧
      ∀ Z, D.W a Z = D.σ u Z • θ := by
  have hk : Module.finrank ℂ (LinearMap.ker (D.Y β')) = 1 := by
    have := LinearMap.finrank_range_add_finrank_ker (D.Y β')
    omega
  obtain ⟨v, -, hker⟩ := slice_exists_ker_le_span (D.Y β') hk
  have hne : LinearMap.range (D.Y β') ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, Module.finrank_fin_fun] at hβ'
    omega
  obtain ⟨a, ha0, ha⟩ := slice_exists_dotProduct_eq_zero _ hne
  have ha' : ∀ Z, a ⬝ᵥ D.Y β' Z = 0 := fun Z => ha _ (LinearMap.mem_range_self _ Z)
  obtain ⟨θ, hθ⟩ := D.exists_W_eq_smul β' v hker a ha'
  exact ⟨v, a, θ, ha0, ha', hθ⟩

/-- F4 in the abstract setting: `dim V ≠ 3`. -/
lemma finrank_ne_three : Module.finrank ℂ D.V ≠ 3 := by
  intro h3
  have hle : ∀ β, Module.finrank ℂ (LinearMap.range (D.Y β)) ≤ 2 := fun β => by
    have := D.finrank_range_Y_add_one_le β
    omega
  by_cases hall : ∀ β, Module.finrank ℂ (LinearMap.range (D.Y β)) ≤ 1
  · rcases slice_line_or_common_kernel D.Y hall with ⟨w, hw⟩ | ⟨φ, hφ⟩
    · have hbot : D.V = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 fun Z hZ => ?_
        obtain ⟨c, hc⟩ := slice_eq_vecMulVec_of_mulVec_mem_span Z w fun β => hw β ⟨Z, hZ⟩
        exact congrArg Subtype.val (D.eq_zero_of_eq_vecMulVec ⟨Z, hZ⟩ w c hc)
      have := Submodule.finrank_eq_zero.2 hbot
      omega
    · have hk : LinearMap.ker φ ≠ ⊥ :=
        LinearMap.ker_ne_bot_of_finrank_lt (by rw [h3, Module.finrank_self]; norm_num)
      obtain ⟨Z, hZk, hZ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
      refine hZ0 (Subtype.ext (Matrix.ext fun i j => ?_))
      have := congrFun (hφ (Pi.single j 1) Z (LinearMap.mem_ker.1 hZk)) i
      simpa [mulVec_single_one] using this
  · push Not at hall
    obtain ⟨β₀, hβ₀⟩ := hall
    have hβ₀2 : Module.finrank ℂ (LinearMap.range (D.Y β₀)) = 2 := by
      have := hle β₀
      omega
    set G : Set (Fin 4 → ℂ) := {β | Module.finrank ℂ (LinearMap.range (D.Y β)) = 2} with hG_def
    have hG : ∀ β' ∈ G, ∀ β : Fin 4 → ℂ, {t : ℂ | β' + t • β ∉ G}.Finite :=
      fun β' hβ' β => slice_finite_not_mem_setOf_finrank_eq D.Y 2 hle β' hβ' β
    by_cases hsub : ∃ a₀ : Fin 3 → ℂ, a₀ ≠ 0 ∧ ∀ β' ∈ G, ∀ Z : D.V, a₀ ⬝ᵥ D.Y β' Z = 0
    · obtain ⟨a₀, ha₀, hG0⟩ := hsub
      obtain ⟨L, hL⟩ := slice_exists_perp {v | ∃ Z : D.V, v = D.W a₀ Z}
      have hcov : G ⊆ ⋃ i ∈ ({()} : Finset Unit), ((fun _ => L) i : Set (Fin 4 → ℂ)) := by
        intro β hβ
        refine Set.mem_iUnion₂.2 ⟨(), Finset.mem_singleton_self _, (hL β).2 ?_⟩
        rintro v ⟨Z, rfl⟩
        have := hG0 β hβ Z
        rw [Y_apply, dotProduct_mulVec, dotProduct_comm] at this
        simpa using this
      obtain ⟨-, -, htop⟩ :=
        slice_exists_eq_top_of_subset_biUnion G ⟨β₀, hβ₀2⟩ hG {()} (fun _ => L) hcov
      refine D.no_common_left_kernel a₀ ha₀ fun Z hZ => ?_
      refine slice_eq_zero_of_forall_dotProduct _ fun β => ?_
      exact (hL β).1 (Submodule.eq_top_iff'.1 htop β) _ ⟨⟨Z, hZ⟩, rfl⟩
    · push Not at hsub
      obtain ⟨u₁, a₁, θ₁, ha₁0, -, hW₁⟩ := D.f4_exists_of_finrank_eq_two h3 β₀ hβ₀2
      obtain ⟨β₂, hβ₂G, Z₂, hZ₂⟩ := hsub a₁ ha₁0
      obtain ⟨u₂, a₂, θ₂, ha₂0, ha₂, hW₂⟩ := D.f4_exists_of_finrank_eq_two h3 β₂ hβ₂G
      have hli : LinearIndependent ℂ ![a₁, a₂] := by
        rw [linearIndependent_fin2]
        refine ⟨by simpa using ha₂0, fun c hc => hZ₂ ?_⟩
        simp at hc
        rw [← hc, smul_dotProduct, ha₂, smul_zero]
      obtain ⟨u, hu0, hu⟩ := D.exists_ne_zero_forall_σ_eq_zero ![u₁, u₂] (by rw [h3]; norm_num)
      refine hu0 (D.eq_zero_of_W_eq_zero u a₁ a₂ hli ?_ ?_)
      · rw [hW₁, show D.σ u₁ u = 0 from hu 0, zero_smul]
      · rw [hW₂, show D.σ u₂ u = 0 from hu 1, zero_smul]

/-! ### F5, first step: maximal slice rank three -/

/-- Helper: if no slice `W(a)` has rank three, every kernel has dimension at least two. -/
lemma f5a_ker_ge (h4 : Module.finrank ℂ D.V = 4)
    (hneg : ∀ a : Fin 3 → ℂ, Module.finrank ℂ (LinearMap.range (D.W a)) ≠ 3) (a : Fin 3 → ℂ) :
    2 ≤ Module.finrank ℂ (LinearMap.ker (D.W a)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (D.W a)
  have h1 := D.finrank_range_W_add_one_le a
  have h2 := hneg a
  omega

/-- Helper: if no slice `W(a)` has rank three, every `W(a)`, `a ≠ 0`, has a two-dimensional
kernel. -/
lemma f5a_ker_eq (h4 : Module.finrank ℂ D.V = 4)
    (hneg : ∀ a : Fin 3 → ℂ, Module.finrank ℂ (LinearMap.range (D.W a)) ≠ 3) (a : Fin 3 → ℂ)
    (ha : a ≠ 0) : Module.finrank ℂ (LinearMap.ker (D.W a)) = 2 := by
  obtain ⟨a', hli⟩ := slice_exists_linearIndependent_pair (K := ℂ) (by simp) ha
  have hinf : LinearMap.ker (D.W a) ⊓ LinearMap.ker (D.W a') = ⊥ := by
    rw [eq_bot_iff]
    intro Z hZ
    simp only [Submodule.mem_inf, LinearMap.mem_ker] at hZ
    simpa using D.eq_zero_of_W_eq_zero Z a a' hli hZ.1 hZ.2
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (D.W a))
    (LinearMap.ker (D.W a'))
  rw [hinf] at h
  have h3 : Module.finrank ℂ ↥(LinearMap.ker (D.W a) ⊔ LinearMap.ker (D.W a')) ≤ 4 := by
    have := Submodule.finrank_le (R := ℂ) (LinearMap.ker (D.W a) ⊔ LinearMap.ker (D.W a'))
    omega
  have h5 := f5a_ker_ge D h4 hneg a
  have h6 := f5a_ker_ge D h4 hneg a'
  simp at h
  omega

/-- Helper: if no slice `W(a)` has rank three, independent slices have the same image. -/
lemma f5a_range_eq (h4 : Module.finrank ℂ D.V = 4)
    (hneg : ∀ a : Fin 3 → ℂ, Module.finrank ℂ (LinearMap.range (D.W a)) ≠ 3)
    (a a' : Fin 3 → ℂ) (hli : LinearIndependent ℂ ![a, a']) :
    LinearMap.range (D.W a) = LinearMap.range (D.W a') := by
  have hsum : a + a' ≠ 0 := by
    intro h
    rw [LinearIndependent.pair_iff] at hli
    have := hli 1 1 (by simpa using h)
    simp at this
  have hk := f5a_ker_eq D h4 hneg (a + a') hsum
  have hrk : ∀ b : Fin 3 → ℂ, b ≠ 0 → Module.finrank ℂ (LinearMap.range (D.W b)) = 2 := by
    intro b hb
    have h := LinearMap.finrank_range_add_finrank_ker (D.W b)
    have := f5a_ker_eq D h4 hneg b hb
    omega
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := hli.ne_zero 0
    simp at this
  have ha0' : a' ≠ 0 := by
    rintro rfl
    have := hli.ne_zero 1
    simp at this
  have hinf : LinearMap.ker (D.W (a + a')) ⊓ LinearMap.ker (D.W a') = ⊥ := by
    rw [eq_bot_iff]
    intro Z hZ
    simp only [Submodule.mem_inf, LinearMap.mem_ker] at hZ
    have hz1 : D.W a Z = 0 := by
      have h2 := hZ.1
      rw [map_add, LinearMap.add_apply, hZ.2] at h2
      simpa using h2
    simpa using D.eq_zero_of_W_eq_zero Z a a' hli hz1 hZ.2
  have hk' := f5a_ker_eq D h4 hneg a' ha0'
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (D.W (a + a')))
    (LinearMap.ker (D.W a'))
  rw [hinf] at h
  simp only [finrank_bot] at h
  have hsup : LinearMap.ker (D.W (a + a')) ⊔ LinearMap.ker (D.W a') = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    omega
  have hle : LinearMap.range (D.W a') ≤ LinearMap.range (D.W a) := by
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ LinearMap.ker (D.W (a + a')) ⊔ LinearMap.ker (D.W a') := by
      rw [hsup]; trivial
    obtain ⟨k, hk1, k', hk2, rfl⟩ := Submodule.mem_sup.mp hz
    have hk2' : D.W a' k' = 0 := hk2
    have hk1' : D.W (a + a') k = 0 := hk1
    rw [map_add, LinearMap.add_apply] at hk1'
    refine ⟨-k, ?_⟩
    rw [map_neg, map_add, hk2', add_zero]
    exact neg_eq_of_add_eq_zero_right hk1'
  exact (Submodule.eq_of_le_of_finrank_le hle (by rw [hrk a ha0, hrk a' ha0'])).symm

/-- F5, first step: if `dim V = 4`, some slice `W(a)` has rank three (maximal rank `≤ 2` is
impossible). -/
lemma exists_finrank_range_W_eq_three (h4 : Module.finrank ℂ D.V = 4) :
    ∃ a : Fin 3 → ℂ, Module.finrank ℂ (LinearMap.range (D.W a)) = 3 := by
  by_contra hneg
  push Not at hneg
  set e0 : Fin 3 → ℂ := Pi.single 0 1 with he0
  set e1 : Fin 3 → ℂ := Pi.single 1 1 with he1
  set e2 : Fin 3 → ℂ := Pi.single 2 1 with he2
  have hli01 : LinearIndependent ℂ ![e0, e1] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrFun hst 0
    have h1 := congrFun hst 1
    simp [he0, he1] at h0 h1
    exact ⟨h0, h1⟩
  have hI := f5a_range_eq D h4 hneg e0 e1 hli01
  have he2' : e2 ≠ 0 := by
    intro h
    have := congrFun h 2
    simp [he2] at this
  have hK := f5a_ker_eq D h4 hneg e2 he2'
  have hI2 : Module.finrank ℂ (LinearMap.range (D.W e0)) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker (D.W e0)
    have := f5a_ker_eq D h4 hneg e0 (by
      intro h; have := congrFun h 0; simp [he0] at this)
    omega
  have hdim : Module.finrank ℂ (LinearMap.range (D.W e0)) ≤
      Module.finrank ℂ (LinearMap.ker (D.W e2)) := by omega
  obtain ⟨v, hv2, hv0, s, t, hst, hrel'⟩ := slice_exists_mem_smul_add_smul_eq_zero
    (LinearMap.ker (D.W e2)) (LinearMap.range (D.W e0)) (D.W e0) (D.W e1) (fun v _ => ⟨v, rfl⟩)
    (fun v _ => by rw [hI]; exact ⟨v, rfl⟩) hdim (by omega)
  have hcomb : D.W (s • e0 + t • e1) v = 0 := by
    simpa [map_add, map_smul] using hrel'
  have hli : LinearIndependent ℂ ![s • e0 + t • e1, e2] := by
    rw [LinearIndependent.pair_iff]
    intro u w huw
    have h0 := congrFun huw 0
    have h1 := congrFun huw 1
    have h2 := congrFun huw 2
    simp [he0, he1, he2] at h0 h1 h2
    refine ⟨?_, h2⟩
    rcases hst with h | h
    · simpa [h] using h0
    · simpa [h] using h1
  have hv2' : D.W e2 v = 0 := hv2
  exact hv0 (D.eq_zero_of_W_eq_zero v _ _ hli hcomb hv2')

/-! ### F5, second step: a common kernel -/

/-- A slice `Y(β) = η ⊗ σ(u, ·)` has rank at most one. -/
lemma f5b_finrank_range_le_one {β : Fin 4 → ℂ} {u : D.V} {η : Fin 3 → ℂ}
    (hY : ∀ Z, D.Y β Z = D.σ u Z • η) : Module.finrank ℂ (LinearMap.range (D.Y β)) ≤ 1 := by
  have hle : LinearMap.range (D.Y β) ≤ ℂ ∙ η := by
    rintro _ ⟨Z, rfl⟩
    rw [hY]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self η)
  exact (Submodule.finrank_mono hle).trans
    ((finrank_span_le_card ({η} : Set (Fin 3 → ℂ))).trans (by simp))

/-- For a slice `W(a')` of rank three: its kernel `ℂ u`, a vector `β ≠ 0` with `βᵀ W(a') = 0`, and
`Y(β) = η ⊗ σ(u, ·)` with `η · a' = 0` (Lemma B′). -/
lemma f5b_data (h4 : Module.finrank ℂ D.V = 4) (a' : Fin 3 → ℂ)
    (ha' : Module.finrank ℂ (LinearMap.range (D.W a')) = 3) :
    ∃ u : D.V, u ≠ 0 ∧ ∃ β : Fin 4 → ℂ, β ≠ 0 ∧ (∀ Z, a' ⬝ᵥ D.Y β Z = 0) ∧
      ∃ η : Fin 3 → ℂ, (∀ Z, D.Y β Z = D.σ u Z • η) ∧ η ⬝ᵥ a' = 0 := by
  have hk := (D.W a').finrank_range_add_finrank_ker
  rw [ha', h4] at hk
  obtain ⟨v, hu0, hker⟩ := slice_exists_ker_le_span (D.W a') (by omega)
  have hrange : LinearMap.range (D.W a') ≠ ⊤ := by
    intro h
    rw [h, finrank_top, Module.finrank_fin_fun] at ha'
    omega
  obtain ⟨β, hβ0, hβ⟩ := slice_exists_dotProduct_eq_zero _ hrange
  have hβW : ∀ Z, β ⬝ᵥ D.W a' Z = 0 := fun Z => hβ _ (LinearMap.mem_range_self _ Z)
  obtain ⟨η, hY, hη⟩ := D.exists_Y_eq_smul a' v hu0 hker β hβW
  refine ⟨v, hu0, β, hβ0, fun Z => ?_, η, hY, hη⟩
  have := hβW Z
  simp only [W_apply, Y_apply] at this ⊢
  rw [dotProduct_mulVec, dotProduct_comm]
  exact this

/-- Three slices `Y(βₖ) = ηₖ ⊗ σ(uₖ, ·)` with independent `βₖ` are impossible. -/
lemma f5b_three_directions (h4 : Module.finrank ℂ D.V = 4) (u : Fin 3 → D.V)
    (β : Fin 3 → Fin 4 → ℂ) (η : Fin 3 → Fin 3 → ℂ)
    (hY : ∀ k Z, D.Y (β k) Z = D.σ (u k) Z • η k) (hβ : LinearIndependent ℂ β) : False := by
  obtain ⟨Z, hZ0, hZ⟩ := D.exists_ne_zero_forall_σ_eq_zero u (by rw [h4]; norm_num)
  exact hZ0 (D.eq_zero_of_Y_eq_zero Z β hβ fun k => by rw [hY, hZ, zero_smul])

/-- Line case of lemma C: if all `Y(β)`, `β ∈ T`, take values on `ℂ w`, then `w = 0`. -/
lemma f5b_line_case (G : Set (Fin 3 → ℂ)) (hne : G.Nonempty)
    (hG : ∀ a ∈ G, ∀ b : Fin 3 → ℂ, {t : ℂ | a + t • b ∉ G}.Finite)
    (T : Submodule ℂ (Fin 4 → ℂ))
    (hdata : ∀ a ∈ G, ∃ β ∈ T, ∃ u : D.V, u ≠ 0 ∧ ∃ η : Fin 3 → ℂ, η ≠ 0 ∧
      (∀ Z, D.Y β Z = D.σ u Z • η) ∧ η ⬝ᵥ a = 0)
    (w : Fin 3 → ℂ) (hw : ∀ β ∈ T, ∀ Z, D.Y β Z ∈ ℂ ∙ w) : w = 0 := by
  obtain ⟨L, hL⟩ := slice_exists_perp {w}
  have hcov : G ⊆ ⋃ i ∈ ({()} : Finset Unit), ((fun _ => L) i : Set (Fin 3 → ℂ)) := by
    intro a ha
    refine Set.mem_iUnion₂.2 ⟨(), Finset.mem_singleton_self _, ?_⟩
    show a ∈ L
    rw [hL]
    rintro v rfl
    obtain ⟨β, hβT, u, hu, η, hη, hY, hηa⟩ := hdata a ha
    obtain ⟨Z, hZ⟩ : ∃ Z, D.σ u Z ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (D.σ_nondeg u h)
    have hmem : η ∈ ℂ ∙ v := by
      have := hw β hβT Z
      rwa [hY, Submodule.smul_mem_iff _ hZ] at this
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hmem
    have hc : c ≠ 0 := by
      rintro rfl
      exact hη (zero_smul _ _)
    rw [smul_dotProduct, smul_eq_mul, mul_eq_zero] at hηa
    rw [dotProduct_comm]
    exact hηa.resolve_left hc
  obtain ⟨-, -, htop⟩ :=
    slice_exists_eq_top_of_subset_biUnion G hne hG ({()} : Finset Unit) (fun _ => L) hcov
  exact slice_eq_zero_of_forall_dotProduct w fun a =>
    (hL a).1 (Submodule.eq_top_iff'.1 htop a) w rfl

/-- Form case of lemma C: if all `Y(β)`, `β ∈ span {β₁, β₂}`, vanish on the kernel of one linear
form, then a nonzero matrix of `V` kills three independent vectors (lemma E): impossible. -/
lemma f5b_form_case (h4 : Module.finrank ℂ D.V = 4) (β₁ β₂ : Fin 4 → ℂ)
    (hli : LinearIndependent ℂ ![β₁, β₂]) (φ : Module.Dual ℂ D.V)
    (hφ : ∀ Z, φ Z = 0 → D.Y β₁ Z = 0 ∧ D.Y β₂ Z = 0) : False := by
  obtain ⟨γ₁, hγ₁⟩ := slice_exists_not_mem_span (K := ℂ) ![β₁, β₂] (by simp)
  obtain ⟨γ₂, hγ₂⟩ := slice_exists_not_mem_span (K := ℂ) ![β₁, β₂, γ₁] (by simp)
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at hγ₁
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
    Set.union_empty, Set.singleton_union, Set.singleton_union] at hγ₂
  have hk := φ.finrank_range_add_finrank_ker
  have hr := (LinearMap.range φ).finrank_le
  rw [Module.finrank_self] at hr
  rw [h4] at hk
  set V' : Submodule ℂ (Matrix (Fin 3) (Fin 4) ℂ) := (LinearMap.ker φ).map D.V.subtype with hV'
  have hV'fin : Module.finrank ℂ V' = Module.finrank ℂ (LinearMap.ker φ) :=
    Submodule.finrank_map_subtype_eq _ _
  have hV'le : V' ≤ D.V := by
    rintro _ ⟨Z, -, rfl⟩
    exact Z.2
  have hV'φ : ∀ Z (hZ : Z ∈ V'), φ ⟨Z, hV'le hZ⟩ = 0 := by
    rintro _ ⟨Z, hZ, rfl⟩
    exact hZ
  have hdim : Module.finrank ℂ (Fin 3 → ℂ) ≤ Module.finrank ℂ V' := by
    rw [hV'fin, Module.finrank_fin_fun]
    omega
  have : Nontrivial V' := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨v, hv0, s, t, hst, hv⟩ := slice_exists_smul_add_smul_eq_zero hdim
    (D.Y γ₁ ∘ₗ Submodule.inclusion hV'le) (D.Y γ₂ ∘ₗ Submodule.inclusion hV'le)
  have hvφ := hφ ⟨v, hV'le v.2⟩ (hV'φ v v.2)
  have hind : LinearIndependent ℂ ![β₁, β₂, s • γ₁ + t • γ₂] := by
    refine slice_linearIndependent_three hli (slice_smul_add_smul_not_mem
      (Submodule.span_mono ?_) (Submodule.subset_span (by simp)) hγ₁ hγ₂ hst)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  have hker : ∀ k, D.Y (![β₁, β₂, s • γ₁ + t • γ₂] k) ⟨v, hV'le v.2⟩ = 0 := by
    intro k
    fin_cases k
    · simpa using hvφ.1
    · simpa using hvφ.2
    · simp only [Fin.reduceFinMk, cons_val_two, tail_cons, head_cons, Y_apply]
      rw [mulVec_add, mulVec_smul, mulVec_smul]
      simpa using hv
  have hZ := D.eq_zero_of_Y_eq_zero ⟨v, hV'le v.2⟩ _ hind hker
  exact hv0 (Subtype.ext (by simpa using congrArg Subtype.val hZ))

/-- Finite case: finitely many directions of rank `≤ 1` in the pencil; then the covering lemma F
gives a common kernel vector. -/
lemma f5b_finite_case (G : Set (Fin 3 → ℂ)) (hne : G.Nonempty)
    (hG : ∀ a ∈ G, ∀ b : Fin 3 → ℂ, {t : ℂ | a + t • b ∉ G}.Finite)
    (β₁ β₂ : Fin 4 → ℂ) (hli : LinearIndependent ℂ ![β₁, β₂])
    (hdata : ∀ a ∈ G, ∃ β ∈ Submodule.span ℂ {β₁, β₂}, β ≠ 0 ∧ (∀ Z, a ⬝ᵥ D.Y β Z = 0) ∧
      Module.finrank ℂ (LinearMap.range (D.Y β)) ≤ 1)
    (hF : {t : ℂ | Module.finrank ℂ (LinearMap.range (D.Y β₁ + t • D.Y β₂)) ≤ 1}.Finite) :
    ∃ β : Fin 4 → ℂ, β ≠ 0 ∧ ∀ Z ∈ D.V, Z *ᵥ β = 0 := by
  classical
  set γ : Option ℂ → Fin 4 → ℂ := fun o => o.elim β₂ fun t => β₁ + t • β₂ with hγdef
  have hγ : ∀ o, γ o ≠ 0 := by
    rw [LinearIndependent.pair_iff] at hli
    intro o h
    cases o with
    | none => exact one_ne_zero (hli 0 1 (by simpa [γ] using h)).2
    | some t => exact one_ne_zero (hli 1 t (by simpa [γ] using h)).1
  choose L hL using fun o => slice_exists_perp {v | ∃ Z : D.V, v = D.Y (γ o) Z}
  have hcov : G ⊆ ⋃ o ∈ insert none (hF.toFinset.image some), (L o : Set (Fin 3 → ℂ)) := by
    intro a ha
    obtain ⟨β, hβT, hβ0, hdot, hrk⟩ := hdata a ha
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hβT
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
    by_cases hs : s = 0
    · subst hs
      have ht : t ≠ 0 := by
        rintro rfl
        exact hβ0 (by simp)
      refine ⟨none, Finset.mem_insert_self _ _, (hL none a).2 ?_⟩
      rintro v ⟨Z, rfl⟩
      have := hdot Z
      simp only [zero_smul, zero_add, map_smul, LinearMap.smul_apply, dotProduct_smul,
        smul_eq_mul, mul_eq_zero] at this
      exact this.resolve_left ht
    · refine ⟨some (t / s), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_),
        (hL _ a).2 ?_⟩
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        have e : D.Y β₁ + (t / s) • D.Y β₂ = s⁻¹ • D.Y (s • β₁ + t • β₂) := by
          rw [map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs,
            one_smul, div_eq_inv_mul]
        rw [e, LinearMap.range_smul _ _ (inv_ne_zero hs)]
        exact hrk
      · rintro v ⟨Z, rfl⟩
        have e : γ (some (t / s)) = s⁻¹ • (s • β₁ + t • β₂) := by
          simp only [γ, Option.elim_some]
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul, div_eq_inv_mul]
        rw [e, map_smul, LinearMap.smul_apply, dotProduct_smul, hdot Z, smul_zero]
  obtain ⟨o, -, ho⟩ := slice_exists_eq_top_of_subset_biUnion G hne hG _ L hcov
  refine ⟨γ o, hγ o, fun Z hZ => ?_⟩
  apply slice_eq_zero_of_forall_dotProduct
  intro a
  exact (hL o a).1 (Submodule.eq_top_iff'.1 ho a) _ ⟨⟨Z, hZ⟩, rfl⟩

/-- The pencil argument: all kernel directions `β(a)`, `a ∈ G`, lie in the plane
`span {β₁, β₂}`. -/
lemma f5b_pencil (h4 : Module.finrank ℂ D.V = 4) (G : Set (Fin 3 → ℂ)) (hne : G.Nonempty)
    (hG : ∀ a ∈ G, ∀ b : Fin 3 → ℂ, {t : ℂ | a + t • b ∉ G}.Finite)
    (β₁ β₂ : Fin 4 → ℂ) (hli : LinearIndependent ℂ ![β₁, β₂])
    (hdata : ∀ a ∈ G, ∃ β ∈ Submodule.span ℂ {β₁, β₂}, β ≠ 0 ∧ (∀ Z, a ⬝ᵥ D.Y β Z = 0) ∧
      ∃ u : D.V, u ≠ 0 ∧ ∃ η : Fin 3 → ℂ, η ≠ 0 ∧ (∀ Z, D.Y β Z = D.σ u Z • η) ∧ η ⬝ᵥ a = 0) :
    ∃ β : Fin 4 → ℂ, β ≠ 0 ∧ ∀ Z ∈ D.V, Z *ᵥ β = 0 := by
  rcases Set.finite_or_infinite
      {t : ℂ | Module.finrank ℂ (LinearMap.range (D.Y β₁ + t • D.Y β₂)) ≤ 1} with hF | hF
  · refine D.f5b_finite_case G hne hG β₁ β₂ hli (fun a ha => ?_) hF
    obtain ⟨β, hβT, hβ0, hdot, u, -, η, -, hY, -⟩ := hdata a ha
    exact ⟨β, hβT, hβ0, hdot, D.f5b_finrank_range_le_one hY⟩
  · set T := Submodule.span ℂ {β₁, β₂} with hTdef
    have hrk : ∀ p : T, Module.finrank ℂ (LinearMap.range ((D.Y ∘ₗ T.subtype) p)) ≤ 1 := by
      intro p
      obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 p.2
      have e : (D.Y ∘ₗ T.subtype) p = s • D.Y β₁ + t • D.Y β₂ := by
        rw [LinearMap.comp_apply, Submodule.subtype_apply, ← hst, map_add, map_smul, map_smul]
      rw [e]
      exact slice_finrank_range_le_of_infinite _ _ 1 hF s t
    have hβ₁0 : β₁ ≠ 0 := hli.ne_zero 0
    have hβ₁T : β₁ ∈ T := Submodule.subset_span (by simp)
    have hβ₂T : β₂ ∈ T := Submodule.subset_span (by simp)
    rcases slice_line_or_common_kernel (D.Y ∘ₗ T.subtype) hrk with ⟨w, hw⟩ | ⟨φ, hφ⟩
    · have hdata' : ∀ a ∈ G, ∃ β ∈ T, ∃ u : D.V, u ≠ 0 ∧ ∃ η : Fin 3 → ℂ, η ≠ 0 ∧
          (∀ Z, D.Y β Z = D.σ u Z • η) ∧ η ⬝ᵥ a = 0 := by
        intro a ha
        obtain ⟨β, hβT, -, -, u, hu, η, hη, hY, hηa⟩ := hdata a ha
        exact ⟨β, hβT, u, hu, η, hη, hY, hηa⟩
      have hw0 : w = 0 :=
        D.f5b_line_case G hne hG T hdata' w fun β hβ Z => hw ⟨β, hβ⟩ Z
      refine ⟨β₁, hβ₁0, fun Z hZ => ?_⟩
      have := hw ⟨β₁, hβ₁T⟩ ⟨Z, hZ⟩
      rw [hw0, Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at this
      exact this
    · exact (D.f5b_form_case h4 β₁ β₂ hli φ fun Z hZ =>
        ⟨hφ ⟨β₁, hβ₁T⟩ Z hZ, hφ ⟨β₂, hβ₂T⟩ Z hZ⟩).elim

/-- F5, second step: if `dim V = 4` and some slice `W(a₀)` has rank three, then `V` has a common
nonzero kernel vector. -/
lemma exists_common_kernel_of_finrank_range_W_eq_three (h4 : Module.finrank ℂ D.V = 4)
    (a₀ : Fin 3 → ℂ) (ha₀ : Module.finrank ℂ (LinearMap.range (D.W a₀)) = 3) :
    ∃ β : Fin 4 → ℂ, β ≠ 0 ∧ ∀ Z ∈ D.V, Z *ᵥ β = 0 := by
  classical
  set G : Set (Fin 3 → ℂ) := {a | Module.finrank ℂ (LinearMap.range (D.W a)) = 3} with hGdef
  have ha₀G : a₀ ∈ G := ha₀
  have hle : ∀ a, Module.finrank ℂ (LinearMap.range (D.W a)) ≤ 3 := fun a => by
    have := D.finrank_range_W_add_one_le a
    omega
  have hG : ∀ a ∈ G, ∀ b : Fin 3 → ℂ, {t : ℂ | a + t • b ∉ G}.Finite :=
    fun a ha b => slice_finite_not_mem_setOf_finrank_eq D.W 3 hle a ha b
  have hdata : ∀ a ∈ G, ∃ u : D.V, u ≠ 0 ∧ ∃ β : Fin 4 → ℂ, β ≠ 0 ∧
      (∀ Z, a ⬝ᵥ D.Y β Z = 0) ∧ ∃ η : Fin 3 → ℂ, (∀ Z, D.Y β Z = D.σ u Z • η) ∧ η ⬝ᵥ a = 0 :=
    fun a ha => D.f5b_data h4 a ha
  choose! u hu0 β hβ0 hdot η hY hη using hdata
  by_cases hη0 : ∃ a ∈ G, η a = 0
  · obtain ⟨a, ha, h0⟩ := hη0
    refine ⟨β a, hβ0 a ha, fun Z hZ => ?_⟩
    have := hY a ha ⟨Z, hZ⟩
    rwa [h0, smul_zero, Y_apply] at this
  push Not at hη0
  obtain ⟨β₂, hβ₂, hT⟩ : ∃ β₂ : Fin 4 → ℂ, β₂ ∉ ℂ ∙ β a₀ ∧
      ∀ a ∈ G, β a ∈ Submodule.span ℂ {β a₀, β₂} := by
    by_cases hA : ∃ a ∈ G, β a ∉ ℂ ∙ β a₀
    · obtain ⟨a₁, ha₁, h⟩ := hA
      refine ⟨β a₁, h, fun a ha => ?_⟩
      by_contra hc
      exact D.f5b_three_directions h4 ![u a₀, u a₁, u a] ![β a₀, β a₁, β a]
        ![η a₀, η a₁, η a]
        (fun k Z => by fin_cases k; exacts [hY a₀ ha₀G Z, hY a₁ ha₁ Z, hY a ha Z])
        (slice_linearIndependent_three (slice_linearIndependent_pair (hβ0 a₀ ha₀G) h) hc)
    · push Not at hA
      obtain ⟨β₂, h⟩ := slice_exists_not_mem_span (K := ℂ) ![β a₀] (by simp)
      rw [Matrix.range_cons, Matrix.range_empty, Set.union_empty] at h
      exact ⟨β₂, h, fun a ha =>
        Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) (hA a ha)⟩
  exact D.f5b_pencil h4 G ⟨a₀, ha₀G⟩ hG (β a₀) β₂ (slice_linearIndependent_pair (hβ0 a₀ ha₀G) hβ₂)
    fun a ha => ⟨β a, hT a ha, hβ0 a ha, hdot a ha, u a, hu0 a ha, η a, hη0 a ha, hY a ha,
      hη a ha⟩

/-! ### F5 -/

/-- F5 in the abstract setting: if `dim V = 4`, some `β ≠ 0` has `Z β = 0` for all `Z ∈ V`. -/
lemma exists_common_kernel (h4 : Module.finrank ℂ D.V = 4) :
    ∃ β : Fin 4 → ℂ, β ≠ 0 ∧ ∀ Z ∈ D.V, Z *ᵥ β = 0 := by
  obtain ⟨a₀, ha₀⟩ := D.exists_finrank_range_W_eq_three h4
  exact D.exists_common_kernel_of_finrank_range_W_eq_three h4 a₀ ha₀

end SliceData

end PNTF.Fourfold
