import PNTF.FourfoldF2

/-!
# F3: rank two is impossible

Case A (some `W(a₀)` injective on `V(ℂ)`) is excluded by the strong form of F2
(`BoundaryDataX.f2_false_of_W_injective`, which needs neither `I` nor `dim I = dim V`; the paper's
"symmetry gives `im W(a) ⊂ I`" is part of its proof). Case B
(every `a` kills a nonzero `Z ∈ V(ℂ)` from the left): instead of the paper's dimension count, an
elementary argument — as `Z₁` is not of rank one, `a ᵥ* Z₂ = μ (a ᵥ* Z₁)` for a single `μ` and all `a`,
so `Z₂ = μ Z₁`.
-/

noncomputable section

open MvPolynomial Matrix

namespace PNTF.Fourfold

/-! ### Linear spaces of `2 × n` matrices of rank at most one -/

/-- If `u, u'` are independent and `v ∥ u`, `v' ∥ u'`, `v + v' ∥ u + u'`, then `v = μ u` and
`v' = μ u'` with the same `μ`. -/
lemma f3_pair {K F : Type*} [Field K] [AddCommGroup F] [Module K F] {u u' v v' : F}
    (hind : LinearIndependent K ![u, u']) (h1 : ¬ LinearIndependent K ![u, v])
    (h2 : ¬ LinearIndependent K ![u', v']) (h3 : ¬ LinearIndependent K ![u + u', v + v']) :
    ∃ μ : K, v = μ • u ∧ v' = μ • u' := by
  have hu : u ≠ 0 := hind.ne_zero 0
  have hu' : u' ≠ 0 := hind.ne_zero 1
  rw [LinearIndependent.pair_iff] at hind
  have huu : u + u' ≠ 0 := fun h => by
    have := hind 1 1 (by rw [one_smul, one_smul, h])
    exact one_ne_zero this.1
  rw [LinearIndependent.pair_iff' hu, not_forall_not] at h1
  rw [LinearIndependent.pair_iff' hu', not_forall_not] at h2
  rw [LinearIndependent.pair_iff' huu, not_forall_not] at h3
  obtain ⟨μ, rfl⟩ := h1
  obtain ⟨μ', rfl⟩ := h2
  obtain ⟨ν, hν⟩ := h3
  rw [smul_add] at hν
  have := hind (μ - ν) (μ' - ν) (by
    rw [sub_smul, sub_smul, show μ • u - ν • u + (μ' • u' - ν • u') =
      (μ • u + μ' • u') - (ν • u + ν • u') by abel, hν, sub_self])
  rw [sub_eq_zero, sub_eq_zero] at this
  exact ⟨μ, rfl, by rw [this.1, this.2]⟩

/-- A linear space of `2 × n` matrices `[p(a); q(a)]` of rank at most one, in which the first rows
are not all proportional, has proportional rows: `q = μ p`. -/
lemma f3_common_ratio {K E F : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F]
    [Module K F] (p q : E →ₗ[K] F) (hdep : ∀ a, ¬ LinearIndependent K ![p a, q a]) (a a' : E)
    (hind : LinearIndependent K ![p a, p a']) : ∃ μ : K, ∀ b, q b = μ • p b := by
  have hpair : ∀ c b, LinearIndependent K ![p c, p b] →
      ∃ μ : K, q c = μ • p c ∧ q b = μ • p b := fun c b h =>
    f3_pair h (hdep c) (hdep b) (by simpa only [map_add] using hdep (c + b))
  obtain ⟨μ, hμa, hμa'⟩ := hpair a a' hind
  have hpa : p a ≠ 0 := hind.ne_zero 0
  have hpa' : p a' ≠ 0 := hind.ne_zero 1
  have key : ∀ c b, p c ≠ 0 → q c = μ • p c → LinearIndependent K ![p c, p b] →
      q b = μ • p b := by
    intro c b hc hqc h
    obtain ⟨ν, hν1, hν2⟩ := hpair c b h
    have : μ = ν := (smul_left_inj hc).mp (hqc.symm.trans hν1)
    rw [hν2, this]
  refine ⟨μ, fun b => ?_⟩
  by_cases h1 : LinearIndependent K ![p a, p b]
  · exact key a b hpa hμa h1
  by_cases h2 : LinearIndependent K ![p a', p b]
  · exact key a' b hpa' hμa' h2
  have hpb : p b = 0 := by
    rw [LinearIndependent.pair_iff' hpa, not_forall_not] at h1
    rw [LinearIndependent.pair_iff' hpa', not_forall_not] at h2
    obtain ⟨s, hs⟩ := h1
    obtain ⟨t, ht⟩ := h2
    rw [LinearIndependent.pair_iff] at hind
    have := hind s (-t) (by rw [hs, neg_smul, ht, add_neg_cancel])
    rw [← hs, this.1, zero_smul]
  have h3 : LinearIndependent K ![p a', p (a + b)] := by
    rw [map_add, hpb, add_zero]
    exact LinearIndependent.pair_symm_iff.mp hind
  have := key a' (a + b) hpa' hμa' h3
  rw [map_add, map_add, hpb, add_zero, hμa] at this
  rw [hpb, smul_zero]
  exact add_left_cancel (this.trans (add_zero _).symm)

/-- A nonzero `3 × 4` matrix that is not of rank one has two independent row combinations. -/
lemma f3_exists_indep_rows (Z : Matrix (Fin 3) (Fin 4) ℂ) (hZ : Z ≠ 0)
    (hnr : ∀ (x : Fin 3 → ℂ) (y : Fin 4 → ℂ), x ≠ 0 → y ≠ 0 → vecMulVec x y ≠ Z) :
    ∃ a a' : Fin 3 → ℂ, LinearIndependent ℂ ![a ᵥ* Z, a' ᵥ* Z] := by
  by_contra h
  push Not at h
  obtain ⟨i₀, hi₀⟩ : ∃ i, Z i ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hZ (funext h')
  have hrow : ∀ i, ∃ μ : ℂ, μ • Z i₀ = Z i := by
    intro i
    have := h (Pi.single i₀ 1) (Pi.single i 1)
    rw [single_one_vecMul, single_one_vecMul] at this
    change ¬ LinearIndependent ℂ ![Z i₀, Z i] at this
    rw [LinearIndependent.pair_iff' hi₀, not_forall_not] at this
    exact this
  choose x hx using hrow
  refine hnr x (Z i₀) ?_ hi₀ ?_
  · intro hx0
    apply hZ
    ext i j
    rw [← hx i, hx0]
    simp
  · ext i j
    rw [vecMulVec_apply, ← hx i]
    rfl

namespace BoundaryDataX

variable (B : BoundaryDataX)

/-- F3: rank two is impossible. -/
theorem finrank_V_ne_two : Module.finrank ℝ (Vsub B.Λ) ≠ 2 := by
  intro h2
  have hVC : Module.finrank ℂ (VC B.Λ) = 2 := (f2_finrank_VC B.Λ).trans h2
  by_cases hA : ∃ a₀ : Fin 3 → ℂ, ∀ Z ∈ VC B.Λ, a₀ ᵥ* Z = 0 → Z = 0
  · -- Case A: some `W(a₀)` is injective on `V(ℂ)`: impossible by (the strong form of) F2.
    obtain ⟨a₀, hinj⟩ := hA
    exact B.f2_false_of_W_injective a₀ hinj
  · -- Case B: every `a` kills a nonzero element of `V(ℂ)` from the left.
    push Not at hA
    let bas := Module.finBasisOfFinrankEq ℂ (VC B.Λ) hVC
    set Z₁ : Matrix (Fin 3) (Fin 4) ℂ := (bas 0 : Matrix (Fin 3) (Fin 4) ℂ) with hZ₁def
    set Z₂ : Matrix (Fin 3) (Fin 4) ℂ := (bas 1 : Matrix (Fin 3) (Fin 4) ℂ) with hZ₂def
    have hli : LinearIndependent ℂ ![Z₁, Z₂] := by
      have := bas.linearIndependent.map' (VC B.Λ).subtype (Submodule.ker_subtype _)
      convert this using 1
      ext t
      fin_cases t <;> rfl
    have hspan : ∀ Z ∈ VC B.Λ, ∃ c₁ c₂ : ℂ, Z = c₁ • Z₁ + c₂ • Z₂ := by
      intro Z hZ
      refine ⟨bas.repr ⟨Z, hZ⟩ 0, bas.repr ⟨Z, hZ⟩ 1, ?_⟩
      conv_lhs => rw [show Z = ((⟨Z, hZ⟩ : VC B.Λ) : Matrix (Fin 3) (Fin 4) ℂ) from rfl,
        ← bas.sum_repr ⟨Z, hZ⟩]
      rw [Submodule.coe_sum, Fin.sum_univ_two]
      rfl
    have hZ₁mem : Z₁ ∈ VC B.Λ := (bas 0).2
    have hZ₁ne : Z₁ ≠ 0 := hli.ne_zero 0
    obtain ⟨a, a', hind⟩ := f3_exists_indep_rows Z₁ hZ₁ne
      (fun x y hx hy h => B.no_rank_one x y hx hy (h ▸ hZ₁mem))
    have hdep : ∀ a : Fin 3 → ℂ,
        ¬ LinearIndependent ℂ ![Z₁.vecMulLinear a, Z₂.vecMulLinear a] := by
      intro a hli'
      obtain ⟨Z, hZ, haZ, hZ0⟩ := hA a
      obtain ⟨c₁, c₂, rfl⟩ := hspan Z hZ
      rw [LinearIndependent.pair_iff] at hli'
      have := hli' c₁ c₂ (by
        simpa only [Matrix.vecMulLinear_apply, Matrix.vecMul_add, Matrix.vecMul_smul] using haZ)
      exact hZ0 (by rw [this.1, this.2, zero_smul, zero_smul, add_zero])
    obtain ⟨μ, hμ⟩ := f3_common_ratio Z₁.vecMulLinear Z₂.vecMulLinear hdep a a' hind
    have hZ₂ : Z₂ = μ • Z₁ := by
      ext i j
      have := congrFun (hμ (Pi.single i 1)) j
      simp only [Matrix.vecMulLinear_apply, single_one_vecMul, Pi.smul_apply] at this
      exact this
    rw [LinearIndependent.pair_iff] at hli
    have := hli (-μ) 1 (by rw [hZ₂, one_smul, neg_smul, neg_add_cancel])
    exact one_ne_zero this.2

end BoundaryDataX

end PNTF.Fourfold
