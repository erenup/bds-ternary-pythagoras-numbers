import Mathlib

/-!
# Ternary forms, sums of squares and the Pythagoras number `py(3, 2d)`

Basic objects of §1 of the paper.

* `PNTF.S`: the polynomial ring `S = ℝ[x₁, x₂, x₃]` (variables indexed by `Fin 3`).
* `PNTF.Sk k`: the space `S_k` of ternary forms of degree `k`.
* `PNTF.IsSumSqLen d r f`: `f` is a sum of `r` squares of forms of degree `d`.
* `PNTF.sosCone d`: the cone `Σ_{2d}` of sums of squares of forms of degree `d`.
* `PNTF.py d`: the Pythagoras number `py(3, 2d)`, i.e. the least `r` such that every element of
  `Σ_{2d}` is a sum of `r` squares of forms of degree `d`.
-/

noncomputable section

open MvPolynomial

namespace PNTF

/-- The polynomial ring `S = ℝ[x₁, x₂, x₃]`. The variables `X 0, X 1, X 2` are `x₁, x₂, x₃`. -/
abbrev S : Type := MvPolynomial (Fin 3) ℝ

/-- `S_k`: the real vector space of ternary forms of degree `k`, as a subspace of `S`. -/
abbrev Sk (k : ℕ) : Submodule ℝ S := homogeneousSubmodule (Fin 3) ℝ k

instance (k : ℕ) : Module.Finite ℝ (Sk k) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (R := ℝ) (σ := Fin 3) k)

lemma mul_mem_Sk {a b : ℕ} {f g : S} (hf : f ∈ Sk a) (hg : g ∈ Sk b) : f * g ∈ Sk (a + b) :=
  homogeneousSubmodule_mul a b (Submodule.mul_mem_mul hf hg)

/-- The dimension of the space of homogeneous polynomials of degree `k` in finitely many
variables `σ` over a field is the number of monomials of degree `k`, i.e.
`(|σ| + k - 1).choose k`. -/
lemma finrank_homogeneousSubmodule {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K]
    (k : ℕ) :
    Module.finrank K (homogeneousSubmodule σ K k) = (Fintype.card σ + k - 1).choose k := by
  have hset : {d : σ →₀ ℕ | d.degree = k} =
      ((Finset.univ : Finset σ).finsuppAntidiag k : Set (σ →₀ ℕ)) := by
    ext d
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [homogeneousSubmodule_eq_finsupp_supported, hset,
    (AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) _).finrank_eq,
    Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ]

/-- `N_k = dim S_k = (k + 1)(k + 2) / 2`. -/
lemma finrank_Sk (k : ℕ) : Module.finrank ℝ (Sk k) = (k + 1) * (k + 2) / 2 := by
  rw [Sk, finrank_homogeneousSubmodule, Fintype.card_fin,
    show 3 + k - 1 = k + 2 by omega, Nat.choose_symm_add, Nat.choose_two_right,
    show k + 2 - 1 = k + 1 by omega, Nat.mul_comm]

/-- `f` is a sum of `r` squares of forms of degree `d`. -/
def IsSumSqLen (d r : ℕ) (f : S) : Prop :=
  ∃ h : Fin r → S, (∀ i, h i ∈ Sk d) ∧ f = ∑ i, h i ^ 2

lemma IsSumSqLen.succ {d r : ℕ} {f : S} (hf : IsSumSqLen d r f) : IsSumSqLen d (r + 1) f := by
  obtain ⟨h, hmem, rfl⟩ := hf
  refine ⟨Fin.snoc (α := fun _ => S) h 0, fun i => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa using hmem j
  · simp [Fin.sum_univ_castSucc]

lemma IsSumSqLen.mono {d r r' : ℕ} {f : S} (hf : IsSumSqLen d r f) (h : r ≤ r') :
    IsSumSqLen d r' f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.succ

/-- `Σ_{2d}`: the cone of (finite) sums of squares of forms of degree `d`. -/
def sosCone (d : ℕ) : Set S := {f | ∃ r, IsSumSqLen d r f}

/-- The Pythagoras number `py(3, 2d)`: the least `r` such that every element of `Σ_{2d}` is a sum
of `r` squares of forms of degree `d`. -/
def py (d : ℕ) : ℕ := sInf {r | ∀ f ∈ sosCone d, IsSumSqLen d r f}

/-- To show `py(3, 2d) = n + 1` it suffices to give the upper bound `n + 1` and one element of
`Σ_{2d}` that is not a sum of `n` squares. -/
lemma py_eq_succ {d n : ℕ} (hup : ∀ f ∈ sosCone d, IsSumSqLen d (n + 1) f)
    (hlow : ∃ f ∈ sosCone d, ¬ IsSumSqLen d n f) : py d = n + 1 := by
  apply le_antisymm (Nat.sInf_le hup)
  refine le_csInf ⟨_, hup⟩ fun r hr => ?_
  by_contra hlt
  obtain ⟨f, hf, hn⟩ := hlow
  exact hn ((hr f hf).mono (by omega))

/-- A set of real ternary forms has a common zero in `ℙ²(ℂ)`. -/
def HasCommonComplexZero (s : Set S) : Prop :=
  ∃ z : Fin 3 → ℂ, z ≠ 0 ∧ ∀ f ∈ s, aeval z f = 0

end PNTF
