import PNTF.IndexBound

/-!
# The boundary framework (§2.1)

Suppose `py(3, 2d) > d + 1` for some `d ≥ 3`. The boundary framework of [1] produces a generic point
`p = ∑ h_k²` of `M = ∂(int(im Φ_d)) ∩ int(Σ_{2d})` together with a functional `L` such that
`ker L = T_p M = ⟨h⟩_{2d}`. The information the algebraic argument needs is split in two layers,
following the order of the paper:

* `PNTF.BoundaryCore d`: the boundary properties (B1)–(B4) of [1]:
  * (B1) `h_k ∈ J_d`, `ker L = ⟨h⟩_{2d}`, and the `h_k` have no common zero in `ℙ²(ℂ)`;
  * (B2) `L(∑ a_k²) ≤ 0` whenever `∑ a_k h_k = 0`, with equality only if every `a_k ∈ J_d`;
  * (B3) `n₊, n₋ ≥ 1`;
  * (B4) the `h_k` are linearly independent.

  Lemma 2.4 (boundary functional) and Proposition 2.5 (boundary index) only need these, and are
  stated on `BoundaryCore`; they are used in the proof of Proposition 2.6.
* `PNTF.BoundaryData d` extends `BoundaryCore d` by the lifting property obtained from
  Proposition 2.6 and the "lifting tangent vectors" step of §2.6: every `φ ∈ N^⊥` is `(β(h_k))_k`
  for some degree-zero `S`-linear `β : J → A`. Lifting needs a *generic* boundary point, which is
  why it is not a theorem about an arbitrary `BoundaryCore`.

The existence of `BoundaryData` (`PNTF.exists_boundaryData`, in `PNTF.MainTheorem`) is where all the
semialgebraic geometry of the paper and of [1] is used.
-/

noncomputable section

open MvPolynomial

namespace PNTF

universe u

variable {d : ℕ}

/-- `Syz = {a ∈ S_d^{d+1} : ∑ a_k h_k = 0}`. -/
def Syz (h : Fin (d + 1) → Sk d) : Submodule ℝ (Fin (d + 1) → Sk d) where
  carrier := {a | ∑ k, (a k : S) * h k = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simp [add_mul, Finset.sum_add_distrib, ha, hb]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq] at *
    simp [← Finset.smul_sum, ha]

/-- The reduction map `S_d^{d+1} → W = A_d^{d+1}`. -/
def toW (L : Functional d) : (Fin (d + 1) → Sk d) →ₗ[ℝ] W L :=
  LinearMap.pi fun k => (J L d).mkQ ∘ₗ LinearMap.proj k

/-- `N`: the image of `Syz` in `W`. -/
def N (L : Functional d) (h : Fin (d + 1) → Sk d) : Submodule ℝ (W L) :=
  (Syz h).map (toW L)

/-- `N^⊥ = {φ ∈ W : ∑_k L(φ_k a_k) = 0 for all a ∈ Syz}`, the `F_W`-orthogonal of `N`. -/
def Nperp (L : Functional d) (h : Fin (d + 1) → Sk d) : Submodule ℝ (W L) :=
  Submodule.orthogonalBilin (BW L) (N L h)

@[simp] lemma toW_apply (L : Functional d) (a : Fin (d + 1) → Sk d) (k : Fin (d + 1)) :
    toW L a k = Submodule.Quotient.mk (a k) := rfl

/-- `F_W((a_k mod J_d)_k) = L(∑_k a_k²)`. -/
lemma FW_toW (L : Functional d) (a : Fin (d + 1) → Sk d) :
    FW L (toW L a) = L.ev (∑ k, (a k : S) ^ 2) := by
  rw [FW_apply, map_sum]
  simp [sq]

lemma mem_Nperp {L : Functional d} {h : Fin (d + 1) → Sk d} {φ : W L} :
    φ ∈ Nperp L h ↔ ∀ n ∈ N L h, BW L n φ = 0 :=
  Submodule.mem_orthogonalBilin

/-- `U J_d = span {h_k u : u ∈ J_d}` inside `S_{2d}`. -/
def UJ (L : Functional d) (h : Fin (d + 1) → Sk d) : Submodule ℝ S :=
  Submodule.span ℝ {f | ∃ (k : Fin (d + 1)) (u : J L d), f = (h k : S) * ((u : Sk d) : S)}

/-! ### General linear algebra -/

/-- Rank–nullity for the restriction of a linear map to a subspace:
`dim f(p) + dim (p ∩ ker f) = dim p`. -/
lemma finrank_map_add_finrank_inf_ker {K : Type*} {V V₂ : Type u} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V] (f : V →ₗ[K] V₂)
    (p : Submodule K V) :
    Module.finrank K (p.map f) + Module.finrank K (p ⊓ LinearMap.ker f : Submodule K V) =
      Module.finrank K p := by
  have h := f.rank_map_add_rank_inf_ker p
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h
  exact_mod_cast h

/-! ### Auxiliary objects -/

/-- On `S_{2d}`, `L.ev` agrees with `L`. -/
lemma Functional.ev_coe (L : Functional d) (f : Sk (2 * d)) : L.ev (f : S) = L f := by
  have : proj (2 * d) (f : S) = f := Subtype.ext (by simp [homogeneousComponent_of_mem f.2])
  simp only [Functional.ev, LinearMap.comp_apply, this]

/-- The map `Ψ : S_d^{d+1} → S`, `a ↦ ∑_k a_k h_k`. -/
def sumMulH (h : Fin (d + 1) → Sk d) : (Fin (d + 1) → Sk d) →ₗ[ℝ] S where
  toFun a := ∑ k, (a k : S) * h k
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum]

lemma sumMulH_apply (h : Fin (d + 1) → Sk d) (a : Fin (d + 1) → Sk d) :
    sumMulH h a = ∑ k, (a k : S) * h k := rfl

lemma sumMulH_mem (h : Fin (d + 1) → Sk d) (a : Fin (d + 1) → Sk d) :
    sumMulH h a ∈ Sk (2 * d) := by
  rw [sumMulH_apply, two_mul]
  exact Submodule.sum_mem _ fun k _ => mul_mem_Sk (a k).2 (h k).2

lemma ker_sumMulH (h : Fin (d + 1) → Sk d) : LinearMap.ker (sumMulH h) = Syz h := by
  ext a
  exact Iff.rfl

lemma mem_ker_toW {L : Functional d} {a : Fin (d + 1) → Sk d} :
    a ∈ LinearMap.ker (toW L) ↔ ∀ k, a k ∈ J L d := by
  simp [LinearMap.mem_ker, funext_iff, Submodule.Quotient.mk_eq_zero]

lemma toW_surjective (L : Functional d) : Function.Surjective (toW L) := by
  intro φ
  choose a ha using fun k => Submodule.Quotient.mk_surjective _ (φ k)
  exact ⟨a, funext ha⟩

/-- `Ψ` maps `J_d^{d+1} = ker (toW L)` onto `U J_d`. -/
lemma map_sumMulH_ker_toW (L : Functional d) (h : Fin (d + 1) → Sk d) :
    (LinearMap.ker (toW L)).map (sumMulH h) = UJ L h := by
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, mem_ker_toW] at ha
    rw [sumMulH_apply]
    refine Submodule.sum_mem _ fun k _ => Submodule.subset_span ?_
    exact ⟨k, ⟨a k, ha k⟩, mul_comm _ _⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, u, rfl⟩
    refine ⟨Pi.single k (u : Sk d), ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_ker_toW]
      intro i
      rcases eq_or_ne i k with rfl | hi
      · simp
      · simp [hi]
    · rw [sumMulH_apply, Finset.sum_eq_single k]
      · simp [mul_comm]
      · intro i _ hi
        simp [hi]
      · simp

/-- The form `BW` on `W = A_d^{d+1}` is nondegenerate. -/
lemma ker_BW (L : Functional d) : LinearMap.ker (BW L) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro φ hφ
  funext k
  apply pairA_nondegenerate
  intro y
  have := LinearMap.congr_fun hφ (Pi.single k y)
  rw [BW_apply, Finset.sum_eq_single k] at this
  · simpa using this
  · intro i _ hi
    simp [hi]
  · simp

/-- `dim N + dim N^⊥ = dim W`. -/
lemma finrank_N_add_finrank_Nperp (L : Functional d) (h : Fin (d + 1) → Sk d) :
    Module.finrank ℝ (N L h) + Module.finrank ℝ (Nperp L h) = Module.finrank ℝ (W L) := by
  have := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := BW L) (N L h)
  rw [ker_BW, inf_bot_eq, finrank_bot, add_zero] at this
  exact this

/-- `J_{2d} = ker L`. -/
lemma mem_J_two_mul_iff (L : Functional d) (x : Sk (2 * d)) : x ∈ J L (2 * d) ↔ L x = 0 := by
  rw [mem_J]
  constructor
  · intro hx
    have h1 : (1 : S) ∈ Sk (2 * d - 2 * d) := by
      rw [Nat.sub_self]
      exact (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_one _ _)
    have := hx le_rfl 1 h1
    rwa [mul_one, Functional.ev_coe] at this
  · intro hx _ g hg
    rw [Nat.sub_self] at hg
    have hC : g = C (g.coeff 0) := by
      rw [← homogeneousComponent_zero,
        homogeneousComponent_eq_self ((mem_homogeneousSubmodule _ _).mp hg)]
    rw [hC, mul_comm, ← smul_eq_C_mul, map_smul, Functional.ev_coe, hx, smul_zero]

/-- Perfect duality on `A_d`: every linear functional on `A_d` is `L(x ·)` for some `x ∈ A_d`. -/
lemma exists_pairA_eq (L : Functional d) (ν : Module.Dual ℝ (A L d)) : ∃ x, pairA L x = ν := by
  have hinj : Function.Injective (pairA L) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact pairA_nondegenerate L x fun y => by rw [hx, LinearMap.zero_apply]
  have hfin : Module.finrank ℝ (A L d) = Module.finrank ℝ (A L d →ₗ[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj ν

/-- The boundary properties (B1)–(B4) at a boundary point, see the module docstring. -/
structure BoundaryCore (d : ℕ) where
  /-- The functional `L ∈ S_{2d}^*` with `ker L = T_p M`. -/
  L : Functional d
  L_ne_zero : L ≠ 0
  /-- The representation `p = ∑_k h_k²`. -/
  h : Fin (d + 1) → Sk d
  /-- (B1) `h_k ∈ J_d`. -/
  h_mem : ∀ k, h k ∈ J L d
  /-- (B1) `J_{2d} = ker L = ⟨h⟩_{2d}`. -/
  ker_eq : ∀ f ∈ Sk (2 * d),
    L.ev f = 0 ↔ ∃ a : Fin (d + 1) → Sk d, f = ∑ k, (a k : S) * h k
  /-- (B1) `U = ⟨h₀, …, h_d⟩` has no common zero in `ℙ²(ℂ)`. -/
  noCommonZero : ¬ HasCommonComplexZero (Set.range fun k => (h k : S))
  /-- (B2) `L(∑ a_k²) ≤ 0` on syzygies, with equality only if every `a_k ∈ J_d`. -/
  syz_nonpos : ∀ a ∈ Syz h, L.ev (∑ k, (a k : S) ^ 2) ≤ 0 ∧
    (L.ev (∑ k, (a k : S) ^ 2) = 0 → ∀ k, a k ∈ J L d)
  /-- (B3) `n₊ ≥ 1`. -/
  one_le_sigPos : 1 ≤ sigPos (QA L)
  /-- (B3) `n₋ ≥ 1`. -/
  one_le_sigNeg : 1 ≤ sigNeg (QA L)
  /-- (B4) `h₀, …, h_d` are linearly independent. -/
  linIndep : LinearIndependent ℝ fun k => (h k : S)

namespace BoundaryCore

variable (B : BoundaryCore d)

/-- The `h_k` as elements of `J_d`. -/
def hJ : Fin (d + 1) → J B.L d := fun k => ⟨B.h k, B.h_mem k⟩

/-- (B1): the image of `Ψ` is `ker L ⊆ S_{2d}`. -/
lemma range_sumMulH :
    LinearMap.range (sumMulH B.h) = (LinearMap.ker B.L).map (Sk (2 * d)).subtype := by
  ext f
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨⟨_, sumMulH_mem B.h a⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← Functional.ev_coe]
    exact (B.ker_eq _ (sumMulH_mem B.h a)).mpr ⟨a, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨a, ha⟩ := (B.ker_eq g g.2).mp (by rw [Functional.ev_coe]; exact hg)
    exact ⟨a, ha.symm⟩

include B in
/-- (B2): `F_W ≤ 0` on `N`. -/
lemma FW_nonpos_of_mem_N {x : W B.L} (hx : x ∈ N B.L B.h) : FW B.L x ≤ 0 := by
  obtain ⟨a, ha, rfl⟩ := hx
  rw [FW_toW]
  exact (B.syz_nonpos a ha).1

/-- (B2), equality case: `F_W` is negative definite on `N`. -/
lemma eq_zero_of_mem_N_of_FW_eq_zero {x : W B.L} (hx : x ∈ N B.L B.h) (h0 : FW B.L x = 0) :
    x = 0 := by
  obtain ⟨a, ha, rfl⟩ := hx
  rw [FW_toW] at h0
  have hJ := (B.syz_nonpos a ha).2 h0
  funext k
  rw [toW_apply, Pi.zero_apply]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hJ k)

/-- **Lemma 2.4** (boundary functional), dimension part:
`dim N^⊥ = N_{2d} - 1 - dim(U J_d)`. -/
theorem finrank_Nperp :
    Module.finrank ℝ (Nperp B.L B.h) + 1 + Module.finrank ℝ (UJ B.L B.h) =
      Module.finrank ℝ (Sk (2 * d)) := by
-- rank–nullity for `Ψ`: `(N_{2d} - 1) + dim Syz = dim S_d^{d+1}`
  have h1 := (sumMulH B.h).finrank_range_add_finrank_ker
  rw [B.range_sumMulH, Submodule.finrank_map_subtype_eq, ker_sumMulH] at h1
  have h2 := Module.Dual.finrank_ker_add_one_of_ne_zero B.L_ne_zero
  -- rank–nullity for `toW`: `dim W + dim J_d^{d+1} = dim S_d^{d+1}`
  have h3 := (toW B.L).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (toW_surjective B.L), finrank_top] at h3
  -- `Ψ` on `J_d^{d+1}`: `dim U J_d + dim (J_d^{d+1} ∩ Syz) = dim J_d^{d+1}`
  have h4 := finrank_map_add_finrank_inf_ker (sumMulH B.h) (LinearMap.ker (toW B.L))
  rw [map_sumMulH_ker_toW, ker_sumMulH] at h4
  -- `toW` on `Syz`: `dim N + dim (Syz ∩ J_d^{d+1}) = dim Syz`
  have h5 := finrank_map_add_finrank_inf_ker (toW B.L) (Syz B.h)
  rw [inf_comm (Syz B.h)] at h5
  change Module.finrank ℝ (N B.L B.h) + _ = _ at h5
  -- `dim N + dim N^⊥ = dim W`
  have h6 := finrank_N_add_finrank_Nperp B.L B.h
  omega

/-- **Proposition 2.5** (boundary index): `pos(F_W|N^⊥) = (d + 1) n₊`. -/
theorem sigPos_FW_Nperp :
    sigPos ((FW B.L).restrict (Nperp B.L B.h)) = (d + 1) * sigPos (QA B.L) := by
  rw [← sigPos_FW]
  apply le_antisymm (sigPos_restrict_le _ _)
  obtain ⟨U, hU, hUdim⟩ := exists_nonpos_finrank_add_sigPos ((FW B.L).restrict (Nperp B.L B.h))
  have hU'dim := Submodule.finrank_map_subtype_eq (Nperp B.L B.h) U
  have hU'Np : U.map (Nperp B.L B.h).subtype ≤ Nperp B.L B.h := Submodule.map_subtype_le _ _
  have hU'nonpos : ∀ x ∈ U.map (Nperp B.L B.h).subtype, FW B.L x ≤ 0 := by
    rintro _ ⟨u, hu, rfl⟩
    exact hU u hu
  have horth : ∀ u ∈ Nperp B.L B.h, ∀ n ∈ N B.L B.h, BW B.L n u = 0 :=
    fun u hu n hn => mem_Nperp.mp hu n hn
  have hadd : ∀ u ∈ Nperp B.L B.h, ∀ n ∈ N B.L B.h, FW B.L (u + n) = FW B.L u + FW B.L n := by
    intro u hu n hn
    have h1 := horth u hu n hn
    have h2 : BW B.L u n = 0 := by
      rw [BW_comm]
      exact h1
    simp only [FW, LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply, h1, h2]
    ring
  have hsup : ∀ x ∈ U.map (Nperp B.L B.h).subtype ⊔ N B.L B.h, FW B.L x ≤ 0 := by
    intro x hx
    obtain ⟨u, hu, n, hn, rfl⟩ := Submodule.mem_sup.mp hx
    rw [hadd u (hU'Np hu) n hn]
    exact add_nonpos (hU'nonpos u hu) (B.FW_nonpos_of_mem_N hn)
  have hinf : U.map (Nperp B.L B.h).subtype ⊓ N B.L B.h = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxU, hxN⟩
    have hx0 : FW B.L x = 0 := by
      rw [FW, LinearMap.BilinMap.toQuadraticMap_apply]
      exact horth x (hU'Np hxU) x hxN
    exact (Submodule.mem_bot ℝ).mpr (B.eq_zero_of_mem_N_of_FW_eq_zero hxN hx0)
  have h1 := QuadraticForm.sigPos_add_finrank_le_of_nonpos hsup
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (U.map (Nperp B.L B.h).subtype) (N B.L B.h)
  rw [hinf, finrank_bot] at h2
  have h3 := finrank_N_add_finrank_Nperp B.L B.h
  omega

/-! ### Lemma 2.4 and Proposition 2.5: the full statements -/

/-- `Ψ : S_d^{d+1} → J_{2d}`, `a ↦ ∑_k a_k h_k`; it is onto by (B1). -/
def sumMulHJ : (Fin (d + 1) → Sk d) →ₗ[ℝ] J B.L (2 * d) :=
  ((sumMulH B.h).codRestrict (Sk (2 * d)) (sumMulH_mem B.h)).codRestrict (J B.L (2 * d))
    fun a => by
      rw [mem_J_two_mul_iff, ← Functional.ev_coe]
      exact (B.ker_eq _ (sumMulH_mem B.h a)).mpr ⟨a, rfl⟩

lemma sumMulHJ_apply_coe (a : Fin (d + 1) → Sk d) :
    (((B.sumMulHJ a : J B.L (2 * d)) : Sk (2 * d)) : S) = ∑ k, (a k : S) * B.h k := rfl

lemma eq_sumMulHJ {a : Fin (d + 1) → Sk d} {x : J B.L (2 * d)}
    (hx : ((x : Sk (2 * d)) : S) = ∑ k, (a k : S) * B.h k) : x = B.sumMulHJ a :=
  Subtype.ext (Subtype.ext hx)

lemma sumMulHJ_surjective : Function.Surjective B.sumMulHJ := by
  intro x
  obtain ⟨a, ha⟩ := (B.ker_eq _ (x : Sk (2 * d)).2).mp
    (by rw [Functional.ev_coe]; exact (mem_J_two_mul_iff B.L _).mp x.2)
  exact ⟨a, (B.eq_sumMulHJ ha).symm⟩

lemma ker_sumMulHJ : LinearMap.ker B.sumMulHJ = Syz B.h := by
  ext a
  rw [LinearMap.mem_ker]
  constructor
  · intro h0
    have := congrArg (fun x : J B.L (2 * d) => ((x : Sk (2 * d)) : S)) h0
    exact this
  · intro ha
    exact Subtype.ext (Subtype.ext ha)


/-- **Lemma 2.4** (boundary functional). For `φ ∈ N^⊥` there is a unique linear functional
`λ_φ : J_{2d} → ℝ` with `λ_φ(∑_k a_k h_k) = ∑_k L(φ_k a_k)`, which vanishes on `U J_d`, and
`φ ↦ λ_φ` is an isomorphism `N^⊥ → (J_{2d} / U J_d)^*`.

In Lean:
* `∑_k L(φ_k a_k)` is `B_W((a_k mod J_d)_k, φ)`, i.e. `BW L (toW L a) φ`;
* `λ_φ(∑_k a_k h_k)` is written as `λ_φ(x)` for every `x ∈ J_{2d}` equal to `∑_k a_k h_k` in `S`;
* `U J_d` is viewed inside `J_{2d}` by pulling `PNTF.UJ` back along `J_{2d} ⊆ S_{2d} ⊆ S`;
* `(J_{2d} / U J_d)^*` is represented by the annihilator of `U J_d` in `J_{2d}^*`, which is
  canonically isomorphic to it (`Submodule.dualQuotEquivDualAnnihilator`).

The dimension formula `dim N^⊥ = N_{2d} - 1 - dim(U J_d)` is `finrank_Nperp`. -/
theorem boundary_functional :
    (∀ φ ∈ Nperp B.L B.h, ∃! lam : Module.Dual ℝ (J B.L (2 * d)),
        ∀ (a : Fin (d + 1) → Sk d) (x : J B.L (2 * d)),
          ((x : Sk (2 * d)) : S) = ∑ k, (a k : S) * B.h k → lam x = BW B.L (toW B.L a) φ) ∧
    (∀ φ ∈ Nperp B.L B.h, ∀ lam : Module.Dual ℝ (J B.L (2 * d)),
        (∀ (a : Fin (d + 1) → Sk d) (x : J B.L (2 * d)),
          ((x : Sk (2 * d)) : S) = ∑ k, (a k : S) * B.h k → lam x = BW B.L (toW B.L a) φ) →
        ∀ x : J B.L (2 * d), ((x : Sk (2 * d)) : S) ∈ UJ B.L B.h → lam x = 0) ∧
    ∃ e : Nperp B.L B.h ≃ₗ[ℝ]
        ((UJ B.L B.h).comap ((Sk (2 * d)).subtype ∘ₗ (J B.L (2 * d)).subtype)).dualAnnihilator,
      ∀ (φ : Nperp B.L B.h) (a : Fin (d + 1) → Sk d) (x : J B.L (2 * d)),
        ((x : Sk (2 * d)) : S) = ∑ k, (a k : S) * B.h k →
          (e φ : Module.Dual ℝ (J B.L (2 * d))) x = BW B.L (toW B.L a) (φ : W B.L) := by
  -- the functional `a ↦ B_W(toW a, φ)` on `S_d^{d+1}`; it vanishes on `Syz` for `φ ∈ N^⊥`
  let G : W B.L →ₗ[ℝ] Module.Dual ℝ (Fin (d + 1) → Sk d) :=
    ((BW B.L).compl₁₂ (toW B.L) LinearMap.id).flip
  have hGsyz : ∀ φ ∈ Nperp B.L B.h, ∀ a ∈ Syz B.h, G φ a = 0 :=
    fun φ hφ a ha => mem_Nperp.mp hφ _ ⟨a, ha, rfl⟩
  -- `λ_φ = (a ↦ B_W(toW a, φ)) ∘ s` for a linear right inverse `s` of `Ψ : S_d^{d+1} → J_{2d}`
  -- (taken through `S`, to avoid instances on the submodule `J_{2d}` of `S_{2d}`)
  let ι : J B.L (2 * d) →ₗ[ℝ] S := (Sk (2 * d)).subtype ∘ₗ (J B.L (2 * d)).subtype
  have hrange : ∀ x, ι x ∈ LinearMap.range (sumMulH B.h) := fun x => by
    obtain ⟨a, rfl⟩ := B.sumMulHJ_surjective x
    exact ⟨a, rfl⟩
  obtain ⟨s₀, hs₀⟩ := (sumMulH B.h).rangeRestrict.exists_rightInverse_of_surjective
    (sumMulH B.h).range_rangeRestrict
  let s : J B.L (2 * d) →ₗ[ℝ] (Fin (d + 1) → Sk d) := s₀ ∘ₗ ι.codRestrict _ hrange
  have hs : ∀ x, sumMulH B.h (s x) = ι x := fun x => by
    have := congrArg Subtype.val (LinearMap.congr_fun hs₀ (ι.codRestrict _ hrange x))
    simpa [s] using this
  let Φ : Nperp B.L B.h →ₗ[ℝ] Module.Dual ℝ (J B.L (2 * d)) :=
    s.dualMap ∘ₗ G ∘ₗ (Nperp B.L B.h).subtype
  have key : ∀ (φ : Nperp B.L B.h) (a : Fin (d + 1) → Sk d),
      Φ φ (B.sumMulHJ a) = BW B.L (toW B.L a) φ := by
    intro φ a
    have hsa : s (B.sumMulHJ a) - a ∈ Syz B.h := by
      rw [← ker_sumMulH, LinearMap.mem_ker, map_sub]
      rw [hs, sub_eq_zero]
      rfl
    have := hGsyz φ φ.2 _ hsa
    rw [map_sub, sub_eq_zero] at this
    exact this
  have hΦ : ∀ (φ : Nperp B.L B.h) (a : Fin (d + 1) → Sk d) (x : J B.L (2 * d)),
      ((x : Sk (2 * d)) : S) = ∑ k, (a k : S) * B.h k → Φ φ x = BW B.L (toW B.L a) φ := by
    intro φ a x hx
    rw [B.eq_sumMulHJ hx]
    exact key φ a
  -- uniqueness: `Ψ` is onto
  have huniq : ∀ (φ : W B.L) (lam lam' : Module.Dual ℝ (J B.L (2 * d))),
      (∀ (a : Fin (d + 1) → Sk d) (x : J B.L (2 * d)),
        ((x : Sk (2 * d)) : S) = ∑ k, (a k : S) * B.h k → lam x = BW B.L (toW B.L a) φ) →
      (∀ (a : Fin (d + 1) → Sk d) (x : J B.L (2 * d)),
        ((x : Sk (2 * d)) : S) = ∑ k, (a k : S) * B.h k → lam' x = BW B.L (toW B.L a) φ) →
      lam = lam' := by
    intro φ lam lam' h1 h2
    ext x
    obtain ⟨a, rfl⟩ := B.sumMulHJ_surjective x
    rw [h1 a _ rfl, h2 a _ rfl]
  -- vanishing on `U J_d = Ψ(J_d^{d+1})`
  have hvan : ∀ φ ∈ Nperp B.L B.h, ∀ lam : Module.Dual ℝ (J B.L (2 * d)),
      (∀ (a : Fin (d + 1) → Sk d) (x : J B.L (2 * d)),
        ((x : Sk (2 * d)) : S) = ∑ k, (a k : S) * B.h k → lam x = BW B.L (toW B.L a) φ) →
      ∀ x : J B.L (2 * d), ((x : Sk (2 * d)) : S) ∈ UJ B.L B.h → lam x = 0 := by
    intro φ _ lam hlam x hx
    rw [← map_sumMulH_ker_toW] at hx
    obtain ⟨a, ha, hax⟩ := hx
    rw [hlam a x (by rw [← hax, sumMulH_apply]), LinearMap.mem_ker.mp ha, map_zero,
      LinearMap.zero_apply]
  -- the isomorphism onto the annihilator of `U J_d`
  let UJ' : Submodule ℝ (J B.L (2 * d)) := (UJ B.L B.h).comap ι
  let Φ' : Nperp B.L B.h →ₗ[ℝ] UJ'.dualAnnihilator :=
    Φ.codRestrict _ fun φ => by
      rw [Submodule.mem_dualAnnihilator]
      intro x hx
      exact hvan φ φ.2 (Φ φ) (hΦ φ) x hx
  have hΦinj : ∀ φ : Nperp B.L B.h, Φ φ = 0 → φ = 0 := by
    intro φ hφ0
    have h0 : ∀ a, BW B.L (toW B.L a) φ = 0 := fun a => by
      rw [← key φ a, hφ0, LinearMap.zero_apply]
    have hBW : BW B.L (φ : W B.L) = 0 := by
      refine LinearMap.ext fun w => ?_
      obtain ⟨a, rfl⟩ := toW_surjective B.L w
      rw [BW_comm, LinearMap.zero_apply]
      exact h0 a
    have hker : (φ : W B.L) ∈ LinearMap.ker (BW B.L) := hBW
    rw [ker_BW] at hker
    exact Subtype.ext ((Submodule.mem_bot ℝ).mp hker)
  have hinj : Function.Injective Φ' := by
    intro φ ψ h
    have h' : Φ (φ - ψ) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    exact sub_eq_zero.mp (hΦinj _ h')
  -- surjectivity (perfect duality on `A_d`): given `μ` vanishing on `U J_d`, the functionals
  -- `a ↦ μ(a h_k)` vanish on `J_d`, hence are `L(φ_k ·)` for some `φ_k ∈ A_d`
  have hsurj : Function.Surjective Φ' := by
    rintro ⟨μ, hμ⟩
    have hμ' := (Submodule.mem_dualAnnihilator μ).mp hμ
    have hν : ∀ k, ∀ a ∈ J B.L d, μ (B.sumMulHJ (Pi.single k a)) = 0 := by
      intro k a ha
      apply hμ'
      show sumMulH B.h (Pi.single k a) ∈ UJ B.L B.h
      rw [← map_sumMulH_ker_toW]
      refine ⟨Pi.single k a, ?_, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      funext j
      rw [toW_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]
      by_cases hj : j = k
      · subst hj
        simpa using ha
      · simp [hj]
    choose φ hφ using fun k => exists_pairA_eq B.L
      ((J B.L d).liftQ (μ ∘ₗ B.sumMulHJ ∘ₗ LinearMap.single ℝ (fun _ => Sk d) k)
        fun a ha => LinearMap.mem_ker.mpr (hν k a ha))
    have hμφ : ∀ a, μ (B.sumMulHJ a) = BW B.L (toW B.L a) φ := by
      intro a
      rw [BW_apply]
      conv_lhs => rw [← Finset.univ_sum_single a]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [toW_apply, pairA_comm, hφ k]
      rfl
    have hφN : (φ : W B.L) ∈ Nperp B.L B.h := by
      rw [mem_Nperp]
      rintro _ ⟨a, ha, rfl⟩
      rw [← hμφ a]
      have h0 : B.sumMulHJ a = 0 := by
        rw [← LinearMap.mem_ker, B.ker_sumMulHJ]
        exact ha
      rw [h0, map_zero]
    refine ⟨⟨φ, hφN⟩, Subtype.ext ?_⟩
    show Φ ⟨φ, hφN⟩ = μ
    exact huniq φ _ μ (hΦ ⟨φ, hφN⟩) fun a x hx => by
      rw [B.eq_sumMulHJ hx]
      exact hμφ a
  have he : ∀ φ, LinearEquiv.ofBijective Φ' (⟨hinj, hsurj⟩ : Function.Bijective Φ') φ = Φ' φ :=
    fun φ => LinearEquiv.ofBijective_apply _ _
  refine ⟨fun φ hφ => ⟨Φ ⟨φ, hφ⟩, hΦ ⟨φ, hφ⟩, fun lam hlam => huniq φ lam _ hlam (hΦ ⟨φ, hφ⟩)⟩,
    hvan, LinearEquiv.ofBijective Φ' ⟨hinj, hsurj⟩, fun φ a x hx => ?_⟩
  rw [he]
  exact hΦ φ a x hx

/-- **Proposition 2.5** (boundary index). `F_W` is nondegenerate with inertia
`((d + 1) n₊, (d + 1) n₋)`, is negative definite on `N`, and `pos(F_W|N^⊥) = (d + 1) n₊`.

Nondegeneracy is stated for the symmetric bilinear form `B_W` with `F_W(φ) = B_W(φ, φ)`. The
last part is `sigPos_FW_Nperp`. -/
theorem boundary_index :
    LinearMap.BilinForm.Nondegenerate (BW B.L) ∧
      sigPos (FW B.L) = (d + 1) * sigPos (QA B.L) ∧
      sigNeg (FW B.L) = (d + 1) * sigNeg (QA B.L) ∧
      (∀ x ∈ N B.L B.h, x ≠ 0 → FW B.L x < 0) ∧
      sigPos ((FW B.L).restrict (Nperp B.L B.h)) = (d + 1) * sigPos (QA B.L) := by
  refine ⟨?_, sigPos_FW B.L, sigNeg_FW B.L, fun x hx hx0 => ?_, B.sigPos_FW_Nperp⟩
  · rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]
    exact ker_BW B.L
  · exact lt_of_le_of_ne (B.FW_nonpos_of_mem_N hx)
      fun h0 => hx0 (B.eq_zero_of_mem_N_of_FW_eq_zero hx h0)

/-- From (B1): some element of `J_d` does not vanish at a real point (here `c = (1, 0, 0)`). -/
theorem exists_real_nonvanishing :
    ∃ (c : Fin 3 → ℝ) (u : J B.L d), eval c ((u : Sk d) : S) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply B.noCommonZero
  let c : Fin 3 → ℝ := Pi.single 0 1
  refine ⟨algebraMap ℝ ℂ ∘ c, fun h0 => by simpa [c] using congr_fun h0 0, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [aeval_algebraMap_apply]
  exact (congrArg (algebraMap ℝ ℂ) (hcon c (B.hJ k))).trans (map_zero _)

/-- From (B1): some element of `J_d` does not vanish at `c = (0, 0, 1)`. This supplies the
hypothesis of `PNTF.index_bound_pt001` (see the formalization note there). -/
theorem exists_nonvanishing_pt001 : ∃ u : J B.L d, eval ![0, 0, 1] ((u : Sk d) : S) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply B.noCommonZero
  refine ⟨algebraMap ℝ ℂ ∘ ![0, 0, 1], fun h0 => by simpa using congr_fun h0 2, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [aeval_algebraMap_apply]
  exact (congrArg (algebraMap ℝ ℂ) (hcon (B.hJ k))).trans (map_zero _)

end BoundaryCore

/-- The data at a generic boundary point: (B1)–(B4) together with the lifting property. -/
structure BoundaryData (d : ℕ) extends BoundaryCore d where
  /-- Lifting (Proposition 2.6 and §2.6): every `φ ∈ N^⊥` is `(β(h_k))_k` for some degree-zero
  `S`-linear `β : J → A`. -/
  lift : ∀ φ ∈ Nperp L h, ∃ β : DegZeroHom L, ∀ k, β.app d ⟨h k, h_mem k⟩ = φ k

end PNTF
