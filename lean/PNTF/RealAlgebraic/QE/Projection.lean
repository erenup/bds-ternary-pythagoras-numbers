import PNTF.RealAlgebraic.QE.EliminateOne

/-!
# The Tarski–Seidenberg projection theorem

Projections of semialgebraic sets are semialgebraic
(`isSemialgebraic_image_fst_of_sturmTarski`): quantifier elimination over the reals, deduced from
the Sturm–Tarski theorem (`PNTF.SturmTarski.taq_eq_signVariations`).

The variables are eliminated one at a time (`isSemialgebraic_exists_cons` in
`PNTF/RealAlgebraic/QE/EliminateOne.lean`); this file only contains the bookkeeping of coordinates.
-/

noncomputable section

open MvPolynomial

namespace PNTF.Semialgebraic

/-- Elimination of the last variable. -/
theorem isSemialgebraic_exists_snoc {n : ℕ} {T : Set (Fin (n + 1) → ℝ)}
    (hT : IsSemialgebraic T) :
    IsSemialgebraic {x : Fin n → ℝ | ∃ t : ℝ, (Fin.snoc x t : Fin (n + 1) → ℝ) ∈ T} := by
  -- the cyclic permutation of coordinates sending `(t, x)` to `(x, t)`, as a polynomial map
  have hF : ∀ (t : ℝ) (x : Fin n → ℝ),
      polyMap (fun j : Fin (n + 1) =>
        (Fin.lastCases (X 0) (fun i : Fin n => X i.succ) j : MvPolynomial (Fin (n + 1)) ℝ))
        (Fin.cons t x) = Fin.snoc x t := by
    intro t x
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [polyMap]
    · simp [polyMap]
  have h := isSemialgebraic_exists_cons (hT.preimage_polyMap (fun j : Fin (n + 1) =>
    (Fin.lastCases (X 0) (fun i : Fin n => X i.succ) j : MvPolynomial (Fin (n + 1)) ℝ)))
  convert h using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, hF]

/-- Elimination of the last `m` variables. -/
theorem isSemialgebraic_exists_append (m : ℕ) :
    ∀ {n : ℕ} {T : Set (Fin (n + m) → ℝ)}, IsSemialgebraic T →
      IsSemialgebraic {x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ T} := by
  induction m with
  | zero =>
    intro n T hT
    have happ : ∀ (x : Fin n → ℝ) (y : Fin 0 → ℝ), Fin.append x y = x := by
      intro x y
      funext i
      exact Fin.append_left x y i
    have hset : {x : Fin n → ℝ | ∃ y : Fin 0 → ℝ, Fin.append x y ∈ T} = T := by
      ext x
      simp only [Set.mem_ofPred_eq, happ]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩
    rw [hset]
    exact hT
  | succ m ih =>
    intro n T hT
    have h1 : IsSemialgebraic
        {w : Fin (n + m) → ℝ | ∃ t : ℝ, (Fin.snoc w t : Fin (n + m + 1) → ℝ) ∈ T} :=
      isSemialgebraic_exists_snoc hT
    have h2 := ih h1
    convert h2 using 1
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Fin.init y, y (Fin.last m), ?_⟩
      rw [← Fin.append_snoc, Fin.snoc_init_self]
      exact hy
    · rintro ⟨y', t, hy⟩
      refine ⟨Fin.snoc y' t, ?_⟩
      rw [Fin.append_snoc]
      exact hy

/-- **Tarski–Seidenberg**: the projection of a semialgebraic relation `R ⊆ ℝⁿ × ℝᵐ` to `ℝⁿ` is
semialgebraic. The proof rests on the Sturm–Tarski theorem
`PNTF.SturmTarski.taq_eq_signVariations`. -/
theorem isSemialgebraic_image_fst_of_sturmTarski {n m : ℕ}
    {R : Set ((Fin n → ℝ) × (Fin m → ℝ))} (hR : IsSemialgebraicRel R) :
    IsSemialgebraic (Prod.fst '' R) := by
  have h := isSemialgebraic_exists_append m hR
  convert h using 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x', y⟩, hxy, rfl⟩
    exact ⟨y, (x', y), hxy, rfl⟩
  · rintro ⟨y, ⟨x', y'⟩, hxy, heq⟩
    have hx : x' = x := by
      funext i
      have := congrFun heq (Fin.castAdd m i)
      simpa using this
    exact ⟨(x', y'), hxy, hx⟩

end PNTF.Semialgebraic
