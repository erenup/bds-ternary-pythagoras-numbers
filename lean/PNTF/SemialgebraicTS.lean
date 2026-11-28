import PNTF.RealAlgebraic.TarskiSeidenberg
import PNTF.PolyMap

/-!
# Consequences of Tarski–Seidenberg

From the projection theorem `isSemialgebraic_image_fst` (`PNTF/RealAlgebraic/TarskiSeidenberg.lean`):
images of semialgebraic sets under polynomial maps, interiors and closures of semialgebraic sets are
semialgebraic. Also the bridge from `PNTF.PolyMap.IsPolyIn` maps to `polyMap` and the
semialgebraicity of ranges of polynomial maps. The dimension bounds for ranges and finite unions
(which use the dimension theorems) are in `PNTF/SemialgebraicDim.lean`.

FORMALIZATION NOTE: not statements of the paper.
-/

noncomputable section

open MvPolynomial

namespace PNTF.Semialgebraic

variable {n m : ℕ}

/-- Helper: `Fin.append` maps `{z | Fin.append z.1 z.2 ∈ T}` onto `T`. -/
lemma sat_image_append (T : Set (Fin (n + m) → ℝ)) :
    (fun z : (Fin n → ℝ) × (Fin m → ℝ) => Fin.append z.1 z.2) ''
      {z | Fin.append z.1 z.2 ∈ T} = T := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hw
    refine ⟨(fun i => w (Fin.castAdd m i), fun j => w (Fin.natAdd n j)), ?_, ?_⟩
    · show Fin.append _ _ ∈ T
      rw [Fin.append_castAdd_natAdd]
      exact hw
    · exact Fin.append_castAdd_natAdd

/-- Helper: a semialgebraic subset of `ℝⁿ⁺ᵐ`, read as a relation in `ℝⁿ × ℝᵐ`. -/
lemma sat_rel_of {T : Set (Fin (n + m) → ℝ)} (hT : IsSemialgebraic T) :
    IsSemialgebraicRel {z : (Fin n → ℝ) × (Fin m → ℝ) | Fin.append z.1 z.2 ∈ T} := by
  unfold IsSemialgebraicRel
  rw [sat_image_append]
  exact hT

/-- Helper (Tarski–Seidenberg in coordinates): `{x | ∃ y, (x, y) ∈ T}` is semialgebraic. -/
lemma sat_exists {T : Set (Fin (n + m) → ℝ)} (hT : IsSemialgebraic T) :
    IsSemialgebraic {x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ T} := by
  have h := isSemialgebraic_image_fst (sat_rel_of hT)
  convert h using 1
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(x, y), hy, rfl⟩
  · rintro ⟨⟨x', y⟩, hy, rfl⟩
    exact ⟨y, hy⟩

/-- Images of semialgebraic sets under polynomial maps are semialgebraic (from Tarski–Seidenberg). -/
lemma IsSemialgebraic.image_polyMap {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S)
    (F : Fin m → MvPolynomial (Fin n) ℝ) : IsSemialgebraic (polyMap F '' S) := by
  -- the swapped graph `{(y, x) | x ∈ S, y = F(x)}` in `ℝᵐ⁺ⁿ`, with `y = F(x)` as one equation
  set p : MvPolynomial (Fin (m + n)) ℝ :=
    ∑ j, (X (Fin.castAdd n j) - rename (Fin.natAdd m) (F j)) ^ 2 with hp
  have hT : IsSemialgebraic
      (polyMap (fun i => X (Fin.natAdd m i)) ⁻¹' S ∩ {w | eval w p = 0}) :=
    (hS.preimage_polyMap _).inter (.zeroSet p)
  convert sat_exists hT using 1
  ext y
  have key1 : ∀ x : Fin n → ℝ,
      polyMap (fun i => X (Fin.natAdd m i)) (Fin.append y x) = x := by
    intro x
    funext i
    simp [polyMap]
  have key2 : ∀ x : Fin n → ℝ, eval (Fin.append y x) p = 0 ↔ polyMap F x = y := by
    intro x
    have hc : (Fin.append y x ∘ Fin.natAdd m) = x := by
      funext i
      simp
    simp only [hp, map_sum, map_pow, map_sub, eval_X, eval_rename, Fin.append_left, hc]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)]
    simp only [Finset.mem_univ, true_implies, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
    constructor
    · intro h
      funext j
      exact (h j).symm
    · intro h j
      rw [← h]
      rfl
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, key1, key2]

/-- Helper: interior points in terms of a polynomial inequality (a Euclidean ball). -/
lemma sat_mem_interior_iff {S : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ _root_.interior S ↔ ∃ ε > 0, ∀ y : Fin n → ℝ, ∑ i, (y i - x i) ^ 2 < ε → y ∈ S := by
  rw [mem_interior_iff_mem_nhds]
  constructor
  · intro h
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
    refine ⟨r ^ 2, by positivity, fun y hy => hball ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    rw [Real.dist_eq]
    apply abs_lt_of_sq_lt_sq _ hr.le
    exact lt_of_le_of_lt (Finset.single_le_sum (f := fun i => (y i - x i) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hy
  · rintro ⟨ε, hε, h⟩
    refine Filter.mem_of_superset (x := {y : Fin n → ℝ | ∑ i, (y i - x i) ^ 2 < ε}) ?_
      (fun y hy => h y hy)
    apply IsOpen.mem_nhds
    · exact isOpen_lt (by fun_prop) continuous_const
    · simp [hε]

/-- The interior and the closure of a semialgebraic set are semialgebraic (from Tarski–Seidenberg). -/
lemma IsSemialgebraic.interior {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic (interior S) := by
  -- coordinates of `ℝ^((n + 1) + n)`: `x`, then `ε`, then `y`
  set p : MvPolynomial (Fin ((n + 1) + n)) ℝ :=
    X (Fin.castAdd n (Fin.natAdd n 0)) -
      ∑ i, (X (Fin.natAdd (n + 1) i) - X (Fin.castAdd n (Fin.castAdd 1 i))) ^ 2 with hp
  -- `A = {(x, ε, y) | |y - x|² < ε, y ∉ S}`
  have hA : IsSemialgebraic ({w | 0 < eval w p} ∩
      polyMap (fun i => X (Fin.natAdd (n + 1) i)) ⁻¹' Sᶜ) :=
    (IsSemialgebraic.posSet p).inter (hS.compl.preimage_polyMap _)
  -- `B = {(x, ε) | ε > 0, no such `y`}`
  have hB := (IsSemialgebraic.posSet (X (Fin.natAdd n 0) : MvPolynomial (Fin (n + 1)) ℝ)).inter
    (sat_exists hA).compl
  convert sat_exists hB using 1
  ext x
  rw [sat_mem_interior_iff]
  simp only [hp, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage,
    map_sub, map_sum, map_pow, eval_X, Fin.append_left, Fin.append_right, sub_pos, not_exists,
    not_and, not_not]
  have hy : ∀ (v : Fin (n + 1) → ℝ) (y : Fin n → ℝ),
      polyMap (fun i => X (Fin.natAdd (n + 1) i)) (Fin.append v y) = y := by
    intro v y
    funext i
    simp [polyMap]
  simp only [hy]
  constructor
  · rintro ⟨ε, hε, h⟩
    exact ⟨fun _ => ε, hε, fun y hlt => h y hlt⟩
  · rintro ⟨e, he, h⟩
    exact ⟨e 0, he, fun y hlt => h y hlt⟩

lemma IsSemialgebraic.closure {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic (closure S) := by
  rw [closure_eq_compl_interior_compl]
  exact hS.compl.interior.compl

/-! ### Polynomial maps from a parameter type, and finite unions -/

section PolyBridge

open PNTF.PolyMap

/-- A polynomial map from `σ → ℝ` is, after reindexing `σ ≃ Fin (card σ)`, a `polyMap`. -/
lemma exists_polyMap_of_isPolyIn {σ : Type*} [Fintype σ] {m : ℕ} {f : (σ → ℝ) → (Fin m → ℝ)}
    (hf : IsPolyIn f) :
    ∃ F : Fin m → MvPolynomial (Fin (Fintype.card σ)) ℝ,
      ∀ y, polyMap F y = f (fun s => y (Fintype.equivFin σ s)) := by
  obtain ⟨P, hP⟩ := hf.exists_polys
  refine ⟨fun j => rename (Fintype.equivFin σ) (P j), fun y => ?_⟩
  rw [hP]
  funext j
  simp [polyMap, eval_rename, Function.comp_def]

/-- The range of a polynomial map from `ℝⁿ` is semialgebraic. -/
lemma isSemialgebraic_range_polyMap {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic (Set.range (polyMap F)) := by
  rw [← Set.image_univ]
  exact isSemialgebraic_univ.image_polyMap F

/-- Reindexing the parameters of a polynomial map does not change its range. -/
lemma range_eq_range_polyMap_of_reindex {σ : Type*} [Fintype σ] {m : ℕ}
    {f : (σ → ℝ) → (Fin m → ℝ)} {F : Fin m → MvPolynomial (Fin (Fintype.card σ)) ℝ}
    (hF : ∀ y, polyMap F y = f (fun s => y (Fintype.equivFin σ s))) :
    Set.range f = Set.range (polyMap F) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => x ((Fintype.equivFin σ).symm i), ?_⟩
    rw [hF]
    congr 1
    funext s
    simp
  · rintro ⟨y, rfl⟩
    exact ⟨_, (hF y).symm⟩

/-- The range of a polynomial map from `σ → ℝ` to `ℝᵐ` is semialgebraic. -/
lemma isSemialgebraic_range_isPolyIn {σ : Type*} [Fintype σ] {m : ℕ}
    {f : (σ → ℝ) → (Fin m → ℝ)} (hf : IsPolyIn f) : IsSemialgebraic (Set.range f) := by
  obtain ⟨F, hF⟩ := exists_polyMap_of_isPolyIn hf
  rw [range_eq_range_polyMap_of_reindex hF]
  exact isSemialgebraic_range_polyMap F

end PolyBridge

end PNTF.Semialgebraic
