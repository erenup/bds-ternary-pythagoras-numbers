import Mathlib

/-!
# Auxiliary facts about the inertia indices `sigPos`, `sigNeg`

Mathlib defines `sigPos Q` (resp. `sigNeg Q`) as the maximal dimension of a subspace on which `Q` is
positive (resp. negative) definite; these are the paper's `pos(Q)` and `neg(Q)`. The paper uses
three standard facts that are not yet in Mathlib:

* a pull-back cannot increase either index;
* restriction to a subspace cannot increase either index;
* the indices are additive on orthogonal direct sums.
-/

namespace PNTF

variable {M M' : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup M'] [Module ℝ M'] [FiniteDimensional ℝ M']

/-- A pull-back cannot increase the positive index. -/
theorem sigPos_comp_le (Q : QuadraticForm ℝ M') (f : M →ₗ[ℝ] M') :
    sigPos (Q.comp f) ≤ sigPos Q := by
  obtain ⟨V, hV, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q.comp f)
  have hinj : Function.Injective (f.domRestrict V) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have := hpos v hne
    simp_all
  rw [← hV, ← LinearMap.finrank_range_of_inj hinj]
  apply le_sigPos_of_posDef
  rintro ⟨y, hy⟩ hy0
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hy0 (by simp)
  simpa using hpos v hv0

/-- A pull-back cannot increase the negative index. -/
theorem sigNeg_comp_le (Q : QuadraticForm ℝ M') (f : M →ₗ[ℝ] M') :
    sigNeg (Q.comp f) ≤ sigNeg Q := by
  have h : (-Q).comp f = -(Q.comp f) := by
    ext x
    simp
  have := sigPos_comp_le (-Q) f
  rw [h] at this
  exact this

/-- Restriction to a subspace cannot increase the positive index. -/
theorem sigPos_restrict_le (Q : QuadraticForm ℝ M) (V : Submodule ℝ M) :
    sigPos (Q.restrict V) ≤ sigPos Q :=
  sigPos_comp_le Q V.subtype

/-- Restriction to a subspace cannot increase the negative index. -/
theorem sigNeg_restrict_le (Q : QuadraticForm ℝ M) (V : Submodule ℝ M) :
    sigNeg (Q.restrict V) ≤ sigNeg Q :=
  sigNeg_comp_le Q V.subtype

section Helpers

variable {N : Type*} [AddCommGroup N] [Module ℝ N]

/-- On a subspace where `Q` is positive definite, `Q` is nonnegative. -/
lemma nonneg_of_posDef_restrict {Q : QuadraticForm ℝ N} {V : Submodule ℝ N}
    (hV : (Q.restrict V).PosDef) {x : N} (hx : x ∈ V) : 0 ≤ Q x := by
  by_cases h0 : x = 0
  · simp [h0]
  · have := hV ⟨x, hx⟩ (by simpa using h0)
    simpa using this.le

/-- On a subspace where `Q` is positive definite, `Q` is positive at nonzero vectors. -/
lemma pos_of_posDef_restrict {Q : QuadraticForm ℝ N} {V : Submodule ℝ N}
    (hV : (Q.restrict V).PosDef) {x : N} (hx : x ∈ V) (h0 : x ≠ 0) : 0 < Q x := by
  have := hV ⟨x, hx⟩ (by simpa using h0)
  simpa using this

/-- Complement to a maximal positive-definite subspace: a subspace on which `Q` is
nonpositive, of dimension `finrank M - sigPos Q`. -/
lemma exists_nonpos_finrank_add_sigPos [FiniteDimensional ℝ N] (Q : QuadraticForm ℝ N) :
    ∃ W : Submodule ℝ N, (∀ x ∈ W, Q x ≤ 0) ∧
      Module.finrank ℝ W + sigPos Q = Module.finrank ℝ N := by
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  let m : Set (Fin (Module.finrank ℝ N)) := {i | w i ≤ 0}
  refine ⟨(Pi.spanSubset ℝ m).map (e.symm.toLinearEquiv : _ →ₗ[ℝ] N), ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hQ : Q (e.symm.toLinearEquiv y) = QuadraticMap.weightedSumSquares ℝ w y :=
      e.symm.map_app y
    rw [LinearEquiv.coe_toLinearMap, hQ, QuadraticMap.weightedSumSquares_apply]
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : i ∈ m
    · simp only [smul_eq_mul]
      exact mul_nonpos_of_nonpos_of_nonneg hi (mul_self_nonneg _)
    · rw [Pi.mem_spanSubset_iff.mp hy i hi]
      simp
  · rw [LinearEquiv.finrank_map_eq, Pi.dim_spanSubset,
      QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e⟩]
    have hm : m = {i | 0 < w i}ᶜ := by
      ext i
      simp [m, not_lt]
    rw [hm, add_comm, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]

end Helpers

/-- The positive index is additive on orthogonal direct sums. -/
theorem sigPos_prod (Q₁ : QuadraticForm ℝ M) (Q₂ : QuadraticForm ℝ M') :
    sigPos (Q₁.prod Q₂) = sigPos Q₁ + sigPos Q₂ := by
  apply le_antisymm
  · obtain ⟨N₁, hN₁, h₁⟩ := exists_nonpos_finrank_add_sigPos Q₁
    obtain ⟨N₂, hN₂, h₂⟩ := exists_nonpos_finrank_add_sigPos Q₂
    have hN : ∀ x ∈ N₁.prod N₂, (Q₁.prod Q₂) x ≤ 0 := by
      rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
      simp only [QuadraticMap.prod_apply]
      exact add_nonpos (hN₁ x₁ hx₁) (hN₂ x₂ hx₂)
    have := QuadraticForm.sigPos_add_finrank_le_of_nonpos hN
    rw [(Submodule.prodEquiv N₁ N₂).finrank_eq, Module.finrank_prod, Module.finrank_prod] at this
    omega
  · obtain ⟨V₁, h₁, hV₁⟩ := exists_finrank_eq_sigPos_and_posDef Q₁
    obtain ⟨V₂, h₂, hV₂⟩ := exists_finrank_eq_sigPos_and_posDef Q₂
    have hV : ((Q₁.prod Q₂).restrict (V₁.prod V₂)).PosDef := by
      rintro ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩⟩ hx
      simp only [QuadraticMap.restrict_apply, QuadraticMap.prod_apply]
      by_cases h0 : x₁ = 0
      · subst h0
        have : x₂ ≠ 0 := by
          rintro rfl
          exact hx rfl
        exact add_pos_of_nonneg_of_pos (nonneg_of_posDef_restrict hV₁ hx₁)
          (pos_of_posDef_restrict hV₂ hx₂ this)
      · exact add_pos_of_pos_of_nonneg (pos_of_posDef_restrict hV₁ hx₁ h0)
          (nonneg_of_posDef_restrict hV₂ hx₂)
    have := le_sigPos_of_posDef _ hV
    rw [(Submodule.prodEquiv V₁ V₂).finrank_eq, Module.finrank_prod] at this
    omega

omit [FiniteDimensional ℝ M] [FiniteDimensional ℝ M'] in
lemma neg_prod_quadratic (Q₁ : QuadraticForm ℝ M) (Q₂ : QuadraticForm ℝ M') :
    -(Q₁.prod Q₂) = (-Q₁).prod (-Q₂) := by
  ext ⟨x₁, x₂⟩
  simp only [neg_apply, QuadraticMap.prod_apply, neg_add]

/-- The negative index is additive on orthogonal direct sums. -/
theorem sigNeg_prod (Q₁ : QuadraticForm ℝ M) (Q₂ : QuadraticForm ℝ M') :
    sigNeg (Q₁.prod Q₂) = sigNeg Q₁ + sigNeg Q₂ := by
  rw [← sigPos_neg, neg_prod_quadratic, sigPos_prod, sigPos_neg, sigPos_neg]

variable {ι : Type*} [Fintype ι] {Mᵢ : ι → Type*} [∀ i, AddCommGroup (Mᵢ i)] [∀ i, Module ℝ (Mᵢ i)]
  [∀ i, FiniteDimensional ℝ (Mᵢ i)]

/-- `Submodule.pi univ p` is linearly equivalent to the product of the `p i`. -/
def piUnivEquiv (p : ∀ i, Submodule ℝ (Mᵢ i)) : Submodule.pi Set.univ p ≃ₗ[ℝ] ∀ i, p i where
  toFun x i := ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
  invFun y := ⟨fun i => (y i).1, fun i _ => (y i).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma finrank_pi_univ (p : ∀ i, Submodule ℝ (Mᵢ i)) :
    Module.finrank ℝ (Submodule.pi Set.univ p) = ∑ i, Module.finrank ℝ (p i) := by
  rw [(piUnivEquiv p).finrank_eq, Module.finrank_pi_fintype]

/-- The positive index is additive on finite orthogonal direct sums. -/
theorem sigPos_pi (Q : ∀ i, QuadraticForm ℝ (Mᵢ i)) :
    sigPos (QuadraticMap.pi Q) = ∑ i, sigPos (Q i) := by
  apply le_antisymm
  · choose N hN h using fun i => exists_nonpos_finrank_add_sigPos (Q i)
    have hNpi : ∀ x ∈ Submodule.pi Set.univ N, (QuadraticMap.pi Q) x ≤ 0 := by
      intro x hx
      rw [QuadraticMap.pi_apply]
      exact Finset.sum_nonpos fun i _ => hN i (x i) (hx i (Set.mem_univ i))
    have := QuadraticForm.sigPos_add_finrank_le_of_nonpos hNpi
    rw [finrank_pi_univ, Module.finrank_pi_fintype,
      Finset.sum_congr rfl fun i _ => (h i).symm, Finset.sum_add_distrib] at this
    omega
  · choose V h hV using fun i => exists_finrank_eq_sigPos_and_posDef (Q i)
    have hVpi : ((QuadraticMap.pi Q).restrict (Submodule.pi Set.univ V)).PosDef := by
      rintro ⟨x, hx⟩ hx0
      rw [QuadraticMap.restrict_apply, QuadraticMap.pi_apply]
      have : ∃ j, x j ≠ 0 := by
        by_contra! hall
        apply hx0
        ext i
        simp [hall i]
      obtain ⟨j, hj⟩ := this
      exact Finset.sum_pos'
        (fun i _ => nonneg_of_posDef_restrict (hV i) (hx i (Set.mem_univ i)))
        ⟨j, Finset.mem_univ j, pos_of_posDef_restrict (hV j) (hx j (Set.mem_univ j)) hj⟩
    have := le_sigPos_of_posDef _ hVpi
    rw [finrank_pi_univ, Finset.sum_congr rfl fun i _ => h i] at this
    exact this

omit [∀ i, FiniteDimensional ℝ (Mᵢ i)] in
lemma neg_pi_quadratic (Q : ∀ i, QuadraticForm ℝ (Mᵢ i)) :
    -(QuadraticMap.pi Q) = QuadraticMap.pi (fun i => -Q i) := by
  ext x
  simp [QuadraticMap.pi_apply, Finset.sum_neg_distrib]

/-- The negative index is additive on finite orthogonal direct sums. -/
theorem sigNeg_pi (Q : ∀ i, QuadraticForm ℝ (Mᵢ i)) :
    sigNeg (QuadraticMap.pi Q) = ∑ i, sigNeg (Q i) := by
  rw [← sigPos_neg, neg_pi_quadratic, sigPos_pi]
  simp only [sigPos_neg]

/-! ### Small perturbations -/

section Perturbation
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Any real quadratic form on `ι → ℝ` is dominated by a positive weighted sum of squares. -/
lemma exists_abs_le_mul_weightedSumSquares {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (R : QuadraticForm ℝ (ι → ℝ)) :
    ∃ C : ℝ, ∀ y : ι → ℝ, |R y| ≤ C * QuadraticMap.weightedSumSquares ℝ w y := by
  classical
  set M := LinearMap.toMatrix₂' ℝ (QuadraticMap.associated (R := ℝ) R)
  refine ⟨∑ i, ∑ j, |M i j| * (1 / w i + 1 / w j), fun y => ?_⟩
  have hR : R y = ∑ i, ∑ j, y i • y j • M i j := by
    rw [← QuadraticMap.associated_eq_self_apply ℝ R y,
      ← Matrix.toLinearMap₂'_toMatrix' (R := ℝ) (QuadraticMap.associated R),
      Matrix.toLinearMap₂'_apply]
  set S := QuadraticMap.weightedSumSquares ℝ w y with hSdef
  have hS : ∀ i, y i * y i ≤ S / w i := by
    intro i
    rw [le_div_iff₀ (hw i)]
    have := Finset.single_le_sum (f := fun k => w k • (y k * y k))
      (fun k _ => smul_nonneg (hw k).le (mul_self_nonneg _)) (Finset.mem_univ i)
    simpa [hSdef, QuadraticMap.weightedSumSquares_apply, mul_comm] using this
  rw [hR, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 : |y i * y j| ≤ y i * y i + y j * y j := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y i + y j), sq_nonneg (y i - y j)]
  have h2 : y i * y i + y j * y j ≤ (1 / w i + 1 / w j) * S := by
    have hi := hS i
    have hj := hS j
    rw [div_eq_mul_one_div S (w i)] at hi
    rw [div_eq_mul_one_div S (w j)] at hj
    linarith
  simp only [smul_eq_mul]
  calc |y i * (y j * M i j)| = |M i j| * |y i * y j| := by
        simp only [abs_mul]; ring
    _ ≤ |M i j| * ((1 / w i + 1 / w j) * S) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
    _ = |M i j| * (1 / w i + 1 / w j) * S := by ring

/-- On a finite-dimensional real space, a positive definite quadratic form dominates any
quadratic form up to a constant. -/
lemma exists_abs_le_mul_of_posDef {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {Q : QuadraticForm ℝ W} (hQ : Q.PosDef) (R : QuadraticForm ℝ W) :
    ∃ C : ℝ, ∀ x, |R x| ≤ C * Q x := by
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  have hw : ∀ i, 0 < w i := by
    intro i
    have h := hQ (e.symm (Pi.single i 1)) (by simp)
    rw [← e.map_app, QuadraticMap.IsometryEquiv.apply_symm_apply,
      QuadraticMap.weightedSumSquares_apply] at h
    simpa [Pi.single_apply] using h
  obtain ⟨C, hC⟩ := exists_abs_le_mul_weightedSumSquares w hw
    (R.comp (e.symm.toLinearEquiv : _ →ₗ[ℝ] W))
  refine ⟨C, fun x => ?_⟩
  have := hC (e x)
  simpa [e.map_app] using this

/-- Small perturbations do not decrease the positive index. -/
theorem exists_sigPos_le_add_smul (q r : QuadraticForm ℝ V) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ → sigPos q ≤ sigPos (q + ε • r) := by
  obtain ⟨V₀, hdim, hV₀⟩ := exists_finrank_eq_sigPos_and_posDef q
  obtain ⟨C, hC⟩ := exists_abs_le_mul_of_posDef hV₀ (r.restrict V₀)
  refine ⟨1 / (|C| + 1), by positivity, fun ε hε => ?_⟩
  rw [← hdim]
  apply le_sigPos_of_posDef
  intro x hx
  have hq : 0 < q x := hV₀ x hx
  have hCx := hC x
  simp only [QuadraticMap.restrict_apply] at hCx
  have hr : |r x| ≤ |C| * q x := hCx.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hq.le)
  have h1 : |ε| * (|C| + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hε
  have h2 : -(|ε| * |r x|) ≤ ε * r x := by rw [← abs_mul]; exact neg_abs_le _
  have h3 : |ε| * |r x| ≤ |ε| * (|C| * q x) := mul_le_mul_of_nonneg_left hr (abs_nonneg ε)
  have h4 : 0 < (1 - |ε| * |C|) * q x := mul_pos (by nlinarith [abs_nonneg ε]) hq
  simp only [QuadraticMap.restrict_apply, add_apply, smul_apply, smul_eq_mul]
  nlinarith

/-- Small perturbations do not decrease the negative index. -/
theorem exists_sigNeg_le_add_smul (q r : QuadraticForm ℝ V) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ → sigNeg q ≤ sigNeg (q + ε • r) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_sigPos_le_add_smul (-q) (-r)
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have := h ε hε
  rwa [smul_neg, ← neg_add, sigPos_neg, sigPos_neg] at this

end Perturbation

end PNTF
