import Mathlib

/-!
# A lemma on spaces of binary forms

Univariate (dehomogenised) version: subspaces `V` of the space `K[X]_{< k+1}` of polynomials of
degree `≤ k`, and their "growth" `X • V + V`.

* `PNTF.HilbertMiddle.finrank_lt_finrank_map_mulX_sup`: a nonzero finite-dimensional `V` is not
  stable under multiplication by `X`, i.e. `dim V < dim (X • V + V)`.
* `PNTF.HilbertMiddle.binary_lemma`: over an algebraically closed field, if `V` is a proper nonzero
  subspace of `K[X]_{≤ k}` with `dim (X • V + V) ≤ dim V + 1`, then the elements of `V` have a
  common root, or they all have degree `< k` ("common root at infinity").
-/

noncomputable section

open Polynomial Module

namespace PNTF.HilbertMiddle

variable {K : Type*} [Field K]

/-- Multiplication by `X` on `K[X]`, as a linear map. -/
abbrev mulX (K : Type*) [Field K] : K[X] →ₗ[K] K[X] := LinearMap.mulLeft K (X : K[X])

lemma mulX_injective : Function.Injective (mulX K) := fun p q h =>
  mul_left_cancel₀ (X_ne_zero (R := K)) (by simpa using h)

/-- The image of a subspace under an injective linear map has the same dimension. -/
lemma finrank_map_of_injective {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (f : V →ₗ[K] W) (hf : Function.Injective f) (p : Submodule K V) :
    finrank K (p.map f) = finrank K p :=
  (Submodule.equivMapOfInjective f hf p).finrank_eq.symm

instance (n : ℕ) : Module.Finite K (degreeLT K n) :=
  Module.Finite.equiv (degreeLTEquiv K n).symm

lemma finrank_degreeLT (n : ℕ) : finrank K (degreeLT K n) = n := by
  rw [(degreeLTEquiv K n).finrank_eq, Module.finrank_fin_fun]

lemma mem_degreeLT_iff_coeff {n : ℕ} {f : K[X]} :
    f ∈ degreeLT K n ↔ ∀ m, n ≤ m → f.coeff m = 0 := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]

lemma X_mul_mem_degreeLT {n : ℕ} {f : K[X]} (hf : f ∈ degreeLT K n) :
    X * f ∈ degreeLT K (n + 1) := by
  rw [mem_degreeLT_iff_coeff] at hf ⊢
  intro m hm
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [coeff_X_mul]
  exact hf m (by omega)

lemma mem_degreeLT_of_X_mul_mem {n : ℕ} {f : K[X]} (hf : X * f ∈ degreeLT K (n + 1)) :
    f ∈ degreeLT K n := by
  rw [mem_degreeLT_iff_coeff] at hf ⊢
  intro m hm
  rw [← coeff_X_mul]
  exact hf (m + 1) (by omega)

/-- A nonzero subspace of `K[X]_{< n}` is not stable under multiplication by `X`. -/
lemma not_map_mulX_le {n : ℕ} {V : Submodule K K[X]} (hV : V ≤ degreeLT K n) (hne : V ≠ ⊥) :
    ¬ V.map (mulX K) ≤ V := by
  intro h
  obtain ⟨f, hfV, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have key : ∀ j : ℕ, X ^ j * f ∈ V := by
    intro j
    induction j with
    | zero => simpa using hfV
    | succ j ih =>
      have h1 : mulX K (X ^ j * f) ∈ V := h (Submodule.mem_map_of_mem ih)
      have h2 : mulX K (X ^ j * f) = X ^ (j + 1) * f := by
        simp only [LinearMap.mulLeft_apply]
        ring
      rwa [h2] at h1
  have h1 := hV (key n)
  rw [mem_degreeLT_iff_coeff] at h1
  have h2 := h1 (f.natDegree + n) (Nat.le_add_left _ _)
  rw [coeff_X_pow_mul] at h2
  exact hf0 (leadingCoeff_eq_zero.mp h2)

/-- A nonzero subspace `V` of `K[X]_{< n}` satisfies `dim V < dim (X • V + V)`. -/
lemma finrank_lt_finrank_map_mulX_sup {n : ℕ} {V : Submodule K K[X]} (hV : V ≤ degreeLT K n)
    (hne : V ≠ ⊥) : finrank K V < finrank K ↥(V.map (mulX K) ⊔ V) := by
  have hle : V.map (mulX K) ⊔ V ≤ degreeLT K (n + 1) := by
    refine sup_le ?_ (hV.trans (degreeLT_mono (Nat.le_succ n)))
    rintro _ ⟨f, hf, rfl⟩
    exact X_mul_mem_degreeLT (hV hf)
  have := Submodule.finiteDimensional_of_le hle
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne le_sup_right fun heq => not_map_mulX_le hV hne ?_
  have h1 : V.map (mulX K) ≤ V.map (mulX K) ⊔ V := le_sup_left
  rwa [← heq] at h1

/-- **Binary lemma.** Over an algebraically closed field, let `V` be a proper nonzero subspace of
the space of polynomials of degree `≤ k` such that `dim (X • V + V) ≤ dim V + 1`. Then either the
elements of `V` have a common root, or they all have degree `< k`. -/
theorem binary_lemma [IsAlgClosed K] : ∀ (k : ℕ) (V : Submodule K K[X]),
    V ≤ degreeLT K (k + 1) → V ≠ ⊥ → V ≠ degreeLT K (k + 1) →
    finrank K ↥(V.map (mulX K) ⊔ V) ≤ finrank K V + 1 →
    (∃ t : K, ∀ f ∈ V, f.eval t = 0) ∨ (∀ f ∈ V, f ∈ degreeLT K k) := by
  intro k
  induction k with
  | zero =>
    intro V hV hne hne' _
    exfalso
    apply hne'
    have := Submodule.finiteDimensional_of_le hV
    apply Submodule.eq_of_le_of_finrank_le hV
    rw [finrank_degreeLT]
    have h0 : finrank K V ≠ 0 := by
      rw [Ne, Submodule.finrank_eq_zero]
      exact hne
    omega
  | succ k ih =>
    intro V hV hne hne' hfr
    have := Submodule.finiteDimensional_of_le hV
    obtain ⟨W, hW⟩ : ∃ W : Submodule K K[X], W = V ⊓ V.comap (mulX K) := ⟨_, rfl⟩
    have memW : ∀ w, w ∈ W ↔ w ∈ V ∧ X * w ∈ V := by
      intro w
      rw [hW, Submodule.mem_inf, Submodule.mem_comap, LinearMap.mulLeft_apply]
    have hWV : W ≤ V := fun w hw => ((memW w).mp hw).1
    have hXW : W.map (mulX K) ≤ V := by
      rintro _ ⟨w, hw, rfl⟩
      exact ((memW w).mp hw).2
    have hWdeg : W ≤ degreeLT K (k + 1) := fun w hw =>
      mem_degreeLT_of_X_mul_mem (hV ((memW w).mp hw).2)
    have := Submodule.finiteDimensional_of_le hWV
    have hinf : V.map (mulX K) ⊓ V = W.map (mulX K) := by
      ext g
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hg⟩
        exact ⟨v, (memW v).mpr ⟨hv, hg⟩, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, ((memW w).mp hw).1, rfl⟩, ((memW w).mp hw).2⟩
    have hdim : finrank K ↥(V.map (mulX K) ⊔ V) + finrank K W = finrank K V + finrank K V := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (V.map (mulX K)) V
      rw [hinf, finrank_map_of_injective _ mulX_injective,
        finrank_map_of_injective _ mulX_injective] at h1
      exact h1
    have hWge : finrank K V ≤ finrank K W + 1 := by omega
    by_cases hW0 : W = ⊥
    · have h1 : finrank K V ≤ 1 := by
        rw [hW0, finrank_bot] at hWge
        omega
      obtain ⟨v, hv⟩ := finrank_le_one_iff.mp h1
      have hv' : ∀ f ∈ V, ∃ c : K, f = c • (v : K[X]) := by
        intro f hf
        obtain ⟨c, hc⟩ := hv ⟨f, hf⟩
        exact ⟨c, by rw [← Submodule.coe_smul, hc]⟩
      by_cases hvd : (v : K[X]) ∈ degreeLT K (k + 1)
      · right
        intro f hf
        obtain ⟨c, rfl⟩ := hv' f hf
        exact Submodule.smul_mem _ _ hvd
      · left
        have hdeg : (v : K[X]).degree ≠ 0 := by
          intro h0
          apply hvd
          rw [mem_degreeLT, h0]
          exact_mod_cast Nat.succ_pos k
        obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hdeg
        refine ⟨t, fun f hf => ?_⟩
        obtain ⟨c, rfl⟩ := hv' f hf
        rw [eval_smul, IsRoot.def.mp ht, smul_zero]
    · have hlt := finrank_lt_finrank_map_mulX_sup hWdeg hW0
      have hsup : W.map (mulX K) ⊔ W ≤ V := sup_le hXW hWV
      have hle := Submodule.finrank_mono hsup
      have heq : W.map (mulX K) ⊔ W = V := Submodule.eq_of_le_of_finrank_le hsup (by omega)
      have hWne : W ≠ degreeLT K (k + 1) := by
        intro hWd
        apply hne'
        apply Submodule.eq_of_le_of_finrank_le hV
        rw [finrank_degreeLT]
        have h2 : finrank K W = k + 1 := by rw [hWd, finrank_degreeLT]
        omega
      have hfrW : finrank K ↥(W.map (mulX K) ⊔ W) ≤ finrank K W + 1 := by omega
      have hmem : ∀ f ∈ V, ∃ w ∈ W, ∃ z ∈ W, X * w + z = f := by
        intro f hf
        have hf' : f ∈ W.map (mulX K) ⊔ W := by rw [heq]; exact hf
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hf'
        obtain ⟨w, hw, rfl⟩ := hy
        exact ⟨w, hw, z, hz, rfl⟩
      rcases ih W hWdeg hW0 hWne hfrW with ⟨t, ht⟩ | hd
      · left
        refine ⟨t, fun f hf => ?_⟩
        obtain ⟨w, hw, z, hz, rfl⟩ := hmem f hf
        rw [eval_add, eval_mul, ht w hw, ht z hz, mul_zero, add_zero]
      · right
        intro f hf
        obtain ⟨w, hw, z, hz, rfl⟩ := hmem f hf
        exact Submodule.add_mem _ (X_mul_mem_degreeLT (hd w hw))
          (degreeLT_mono (Nat.le_succ _) (hd z hz))

end PNTF.HilbertMiddle
