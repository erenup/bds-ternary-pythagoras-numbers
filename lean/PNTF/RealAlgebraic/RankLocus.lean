import PNTF.RealAlgebraic.ZeroSets

/-!
# The rank loci of a family of linear maps are semialgebraic

For a family of linear maps `A y` whose values on a spanning family have polynomial coordinates, the
locus `{y | rank (A y) ≤ k}` is semialgebraic: `rank ≤ k` means that the values factor through `ℝᵏ`,
an existential condition eliminated by the projection theorem. In particular the rank loci of the
differential of a polynomial map are semialgebraic (`isSemialgebraic_rankLe_polyMap`).

FORMALIZATION NOTE: not statements of the paper. The general statement is used for the
ternary good set (`PNTF/TernaryGoodSet.lean`) and for semialgebraic Sard.
-/

noncomputable section

open MvPolynomial PNTF.PolyMap

namespace PNTF.Semialgebraic

/-- Helper: composing a polynomial function with a reindexing of the variables. -/
lemma isPolyFun_comp_reindex {σ σ' : Type*} (f : σ → σ') {g : (σ → ℝ) → ℝ} (hg : IsPolyFun g) :
    IsPolyFun (fun x : σ' → ℝ => g (x ∘ f)) := by
  obtain ⟨p, hp⟩ := hg
  exact ⟨rename f p, fun x => by rw [eval_rename]; exact hp _⟩

/-- Helper (Tarski–Seidenberg): the projection of the zero set of a polynomial function along
finitely many extra variables is semialgebraic. -/
lemma isSemialgebraic_exists_zero_of_isPolyFun {N : ℕ} {τ : Type*} [Fintype τ] {P : (Fin N ⊕ τ → ℝ) → ℝ}
    (hP : IsPolyFun P) :
    IsSemialgebraic {y : Fin N → ℝ | ∃ z : τ → ℝ, P (Sum.elim y z) = 0} := by
  obtain ⟨q, hq⟩ := isPolyFun_comp_reindex
    (Sum.elim (Fin.castAdd (Fintype.card τ)) (Fin.natAdd N ∘ Fintype.equivFin τ)) hP
  convert sat_exists (IsSemialgebraic.zeroSet q) using 1
  ext y
  simp only [Set.mem_ofPred_eq, ← hq]
  have key : ∀ z' : Fin (Fintype.card τ) → ℝ,
      Fin.append y z' ∘ Sum.elim (Fin.castAdd (Fintype.card τ))
        (Fin.natAdd N ∘ Fintype.equivFin τ) = Sum.elim y (z' ∘ Fintype.equivFin τ) := by
    intro z'
    funext x
    rcases x with i | t <;> simp
  simp only [key]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z ∘ (Fintype.equivFin τ).symm, ?_⟩
    have hc : (z ∘ (Fintype.equivFin τ).symm) ∘ Fintype.equivFin τ = z := by
      funext t
      simp
    rw [hc]
    exact hz
  · rintro ⟨z', hz'⟩
    exact ⟨z' ∘ Fintype.equivFin τ, hz'⟩

/-- Helper: rank `≤ k` as a factorization through `ℝᵏ`, tested on a spanning family. -/
lemma finrank_range_le_iff_exists_factor {q k : ℕ} {ι V : Type*} [Fintype ι] [AddCommGroup V]
    [Module ℝ V] (v : ι → V) (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (f : V →ₗ[ℝ] (Fin q → ℝ)) :
    Module.finrank ℝ (LinearMap.range f) ≤ k ↔
      ∃ (w : Fin k → Fin q → ℝ) (c : ι → Fin k → ℝ), ∀ s, f (v s) = ∑ l, c s l • w l := by
  constructor
  · intro hk
    let bR := Module.finBasis ℝ (LinearMap.range f)
    let w : Fin k → Fin q → ℝ := fun l =>
      if h : (l : ℕ) < Module.finrank ℝ (LinearMap.range f) then (bR ⟨l, h⟩ : Fin q → ℝ) else 0
    have hRw : LinearMap.range f ≤ Submodule.span ℝ (Set.range w) := by
      intro x hx
      have hx' : x = ∑ i, bR.repr ⟨x, hx⟩ i • (bR i : Fin q → ℝ) := by
        have := congrArg Subtype.val (bR.sum_repr ⟨x, hx⟩)
        rw [Submodule.coe_sum] at this
        simpa using this.symm
      rw [hx']
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨i, lt_of_lt_of_le i.2 hk⟩, ?_⟩)
      simp [w, i.2]
    have hmem : ∀ s, f (v s) ∈ Submodule.span ℝ (Set.range w) :=
      fun s => hRw (LinearMap.mem_range_self f (v s))
    choose c hc using fun s => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hmem s)
    exact ⟨w, c, fun s => (hc s).symm⟩
  · rintro ⟨w, c, hc⟩
    have hle : LinearMap.range f ≤ Submodule.span ℝ (Set.range w) := by
      rw [LinearMap.range_eq_map, ← hv, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, hc s]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨l, rfl⟩)
    calc Module.finrank ℝ (LinearMap.range f)
        ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range w)) := Submodule.finrank_mono hle
      _ ≤ Fintype.card (Fin k) := finrank_range_le_card w
      _ = k := Fintype.card_fin k

/-- Helper: the rank-`≤ k` locus of a family of linear maps whose values on a spanning family
have polynomial coordinates is semialgebraic. -/
lemma isSemialgebraic_finrank_range_le {N q : ℕ} {ι V : Type*} [Fintype ι] [AddCommGroup V]
    [Module ℝ V] (v : ι → V) (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (A : (Fin N → ℝ) → V →ₗ[ℝ] (Fin q → ℝ)) (hA : ∀ s j, IsPolyFun (fun y => A y (v s) j))
    (k : ℕ) : IsSemialgebraic {y | Module.finrank ℝ (LinearMap.range (A y)) ≤ k} := by
  -- extra variables: `w l j` at `inl (l, j)`, `c s l` at `inr (s, l)`
  let P : (Fin N ⊕ ((Fin k × Fin q) ⊕ (ι × Fin k)) → ℝ) → ℝ := fun x =>
    ∑ s, ∑ j, (A (x ∘ Sum.inl) (v s) j -
      ∑ l, x (Sum.inr (Sum.inr (s, l))) * x (Sum.inr (Sum.inl (l, j)))) ^ 2
  have hP : IsPolyFun P := by
    refine isPolyFun_sum _ fun s _ => isPolyFun_sum _ fun j _ => ?_
    have h1 := isPolyFun_comp_reindex (Sum.inl : Fin N → Fin N ⊕ ((Fin k × Fin q) ⊕ (ι × Fin k)))
      (hA s j)
    have h2 : IsPolyFun (fun x : Fin N ⊕ ((Fin k × Fin q) ⊕ (ι × Fin k)) → ℝ =>
        ∑ l, x (Sum.inr (Sum.inr (s, l))) * x (Sum.inr (Sum.inl (l, j)))) :=
      isPolyFun_sum _ fun l _ => (isPolyFun_apply _).mul (isPolyFun_apply _)
    have h3 := h1.sub h2
    simpa only [sq] using h3.mul h3
  convert isSemialgebraic_exists_zero_of_isPolyFun hP using 1
  ext y
  have key : ∀ z : (Fin k × Fin q) ⊕ (ι × Fin k) → ℝ, P (Sum.elim y z) = 0 ↔
      ∀ s, A y (v s) = ∑ l, z (Sum.inr (s, l)) • (fun j => z (Sum.inl (l, j))) := by
    intro z
    simp only [P, Sum.elim_comp_inl, Sum.elim_inr]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun s _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
    simp only [Finset.mem_univ, true_implies]
    refine forall_congr' fun s => ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _), funext_iff]
    simp only [Finset.mem_univ, true_implies, pow_eq_zero_iff two_ne_zero, sub_eq_zero,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Set.mem_ofPred_eq, finrank_range_le_iff_exists_factor v hv, key]
  constructor
  · rintro ⟨w, c, h⟩
    exact ⟨Sum.elim (fun p => w p.1 p.2) (fun p => c p.1 p.2), h⟩
  · rintro ⟨z, h⟩
    exact ⟨fun l j => z (Sum.inl (l, j)), fun s l => z (Sum.inr (s, l)), h⟩

/-! ### The differential of a polynomial map -/

/-- The partial derivatives of a polynomial function are the evaluations of `pderiv`. -/
lemma fderiv_eval_single {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (fun y : Fin n → ℝ => eval y P) x (Pi.single i 1) = eval x (pderiv i P) := by
  have h1 : HasDerivAt (fun t => eval (Function.update x i t) P)
      (fderiv ℝ (fun y : Fin n → ℝ => eval y P) (Function.update x i (x i)) (Pi.single i 1))
      (x i) :=
    ((contDiff_eval P).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (x i)
      (hasDerivAt_update x i (x i))
  have h2 := hasDerivAt_eval_update P x i (x i)
  rw [Function.update_eq_self] at h1 h2
  exact h1.unique h2

/-- The entries of the differential of a polynomial map. -/
lemma fderiv_polyMap_single {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (i : Fin n) (j : Fin m) :
    fderiv ℝ (polyMap F) x (Pi.single i 1) j = eval x (pderiv i (F j)) := by
  have hd : ∀ j, DifferentiableAt ℝ (fun y : Fin n → ℝ => eval y (F j)) x :=
    fun j => (contDiff_eval (F j)).differentiable (by simp) x
  have h : fderiv ℝ (polyMap F) x =
      ContinuousLinearMap.pi fun j => fderiv ℝ (fun y : Fin n → ℝ => eval y (F j)) x :=
    fderiv_pi hd
  rw [h, ContinuousLinearMap.pi_apply, fderiv_eval_single]

/-- The rank-`≤ k` locus of the differential of a polynomial map is semialgebraic. -/
theorem isSemialgebraic_rankLe_polyMap {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) (k : ℕ) :
    IsSemialgebraic {x | Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (polyMap F) x).toLinearMap) ≤ k} := by
  refine isSemialgebraic_finrank_range_le (fun i : Fin n => (Pi.single i (1 : ℝ) : Fin n → ℝ))
    ?_ (fun x => (fderiv ℝ (polyMap F) x).toLinearMap) (fun i j => ?_) k
  · have h := (Pi.basisFun ℝ (Fin n)).span_eq
    have hc : ⇑(Pi.basisFun ℝ (Fin n)) = fun i : Fin n => (Pi.single i (1 : ℝ) : Fin n → ℝ) :=
      funext fun i => Pi.basisFun_apply ℝ (Fin n) i
    rwa [hc] at h
  · exact ⟨pderiv i (F j), fun x => fderiv_polyMap_single F x i j⟩

end PNTF.Semialgebraic
