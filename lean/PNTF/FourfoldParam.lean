import PNTF.FourfoldReduction
import PNTF.PolyMap

/-!
# F6–F8 and §4.1: the parametrizations as polynomial maps

The three sets covering `Z_X` (`zxSetS`, `zxSetG2`, `zxSetG1` in `PNTF/FourfoldZX.lean`) are
described by parameters with normalizations (`β t = 1`, pivot columns, upper-triangular `c`). Here the
normalized entries are filled in, so that each chart becomes a map from the *free* parameters:

* `paramS t τ σ : (freeS t σ → ℝ) → R₂`, `card (freeS t σ) = 2 + 16 + 28 = 46`;
* `paramG2 s τ σ : (freeG2 s σ → ℝ) → R₂`, `card = 3 + 8 + 4 + 28 = 43`;
* `paramG1 t₁ t₂ i₀ τ σ : (freeG1 t₁ t₂ σ → ℝ) → R₂`, `card = 3 + 2 + 2 + 8 + 28 = 43`;

each set is contained in the finite union of the ranges over the charts with injective `σ`
(`zxSetS_subset`, …), and each chart map is polynomial (`isPolyIn_paramS`, …). Together with
`zx_subset`, `Z_X` lies in finitely many images of polynomial maps from at most `46` parameters.
Also: the sum-of-squares map `Φ_r` is polynomial (`isPolyIn_sumSq`).

The bound `dim Z_X ≤ 46` then follows from semialgebraic dimension theory (polynomial images do not
increase dimension, finite unions), in `PNTF/FourfoldDimension.lean`.

FORMALIZATION NOTE: not statements of the paper.
-/

noncomputable section

open MvPolynomial Matrix PNTF.PolyMap

namespace PNTF.Fourfold

/-! ### Normalized vectors and matrices -/

/-- A vector with `v t = 1` and free entries elsewhere. -/
def chartVec {n : ℕ} (t : Fin n) (x : {i : Fin n // i ≠ t} → ℝ) : Fin n → ℝ :=
  fun i => if h : i = t then 1 else x ⟨i, h⟩

/-- A `3 × 3` matrix with `Θ_s = 1` and free entries elsewhere. -/
def chartMat33 (s : Fin 3 × Fin 3) (x : {p : Fin 3 × Fin 3 // p ≠ s} → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b => if h : (a, b) = s then 1 else x ⟨(a, b), h⟩

/-- A matrix in pivot form: the identity on the columns `σ`, free entries in the other columns. -/
def chartMat {k m : ℕ} (σ : Fin k → Fin m) (x : Fin k × {l : Fin m // ∀ j, σ j ≠ l} → ℝ) :
    Matrix (Fin k) (Fin m) ℝ :=
  fun j l => if h : ∀ j', σ j' ≠ l then x (j, ⟨l, h⟩) else if σ j = l then 1 else 0

/-- An upper-triangular matrix with free entries on and above the diagonal. -/
def upperMat {n : ℕ} (x : {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => if h : a ≤ b then x ⟨(a, b), h⟩ else 0

/-! ### The three chart maps -/

/-- Free parameters of `zxSetS` on the chart `(t, σ)`: `β` (2), `A` (16), `c` (28). -/
abbrev freeS (t : Fin 3) (σ : Fin 4 → Fin 8) : Type :=
  {i : Fin 3 // i ≠ t} ⊕ (Fin 4 × {l : Fin 8 // ∀ j, σ j ≠ l}) ⊕
    {p : Fin 7 × Fin 7 // p.1 ≤ p.2}

/-- The chart map of `zxSetS`. -/
def paramS (t : Fin 3) (τ : Fin 8 → Fin 11) (σ : Fin 4 → Fin 8) (x : freeS t σ → ℝ) : R2 :=
  zxQuad (Fin.append
      (fun i => f7_xy i (Fin.snoc (α := fun _ => ℝ) (chartVec t fun i => x (Sum.inl i)) 0))
      (zxRows τ (chartMat σ fun p => x (Sum.inr (Sum.inl p)))))
    (upperMat fun p => x (Sum.inr (Sum.inr p)))

/-- Free parameters of `zxSetG2` on the chart `(s, σ)`: `w` (3), `Θ` (8), `A` (4), `c` (28). -/
abbrev freeG2 (s : Fin 3 × Fin 3) (σ : Fin 1 → Fin 5) : Type :=
  Fin 3 ⊕ {p : Fin 3 × Fin 3 // p ≠ s} ⊕ (Fin 1 × {l : Fin 5 // ∀ j, σ j ≠ l}) ⊕
    {p : Fin 7 × Fin 7 // p.1 ≤ p.2}

/-- The chart map of `zxSetG2`. -/
def paramG2 (s : Fin 3 × Fin 3) (τ : Fin 5 → Fin 11) (σ : Fin 1 → Fin 5) (x : freeG2 s σ → ℝ) :
    R2 :=
  zxQuad (Fin.append (Fin.append
      (fun i => f7_xy i (Fin.snoc (α := fun _ => ℝ) (fun m => x (Sum.inl m)) 1))
      (fun i => f7_cross (chartMat33 s fun p => x (Sum.inr (Sum.inl p)))ᵀ i))
      (zxRows τ (chartMat σ fun p => x (Sum.inr (Sum.inr (Sum.inl p))))))
    (upperMat fun p => x (Sum.inr (Sum.inr (Sum.inr p))))

/-- Free parameters of `zxSetG1` on the chart `(t₁, t₂, σ)`: `w` (3), `p` (2), `r` (2), `A` (8),
`c` (28). -/
abbrev freeG1 (t₁ t₂ : Fin 3) (σ : Fin 2 → Fin 6) : Type :=
  Fin 3 ⊕ {i : Fin 3 // i ≠ t₁} ⊕ {i : Fin 3 // i ≠ t₂} ⊕ (Fin 2 × {l : Fin 6 // ∀ j, σ j ≠ l}) ⊕
    {p : Fin 7 × Fin 7 // p.1 ≤ p.2}

/-- The chart map of `zxSetG1`. -/
def paramG1 (t₁ t₂ : Fin 3) (i₀ : Fin 6) (τ : Fin 6 → Fin 11) (σ : Fin 2 → Fin 6)
    (x : freeG1 t₁ t₂ σ → ℝ) : R2 :=
  zxQuad (Fin.append ((Fin.append
      (fun i => f7_xy i (Fin.snoc (α := fun _ => ℝ) (fun m => x (Sum.inl m)) 1))
      (fun i => f7_cross (vecMulVec (chartVec t₁ fun i => x (Sum.inr (Sum.inl i)))
        (chartVec t₂ fun i => x (Sum.inr (Sum.inr (Sum.inl i)))))ᵀ i)) ∘ i₀.succAbove)
      (zxRows τ (chartMat σ fun p => x (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))))
    (upperMat fun p => x (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))))

/-! ### Parameter counts -/

lemma pmc_card_free_cols {k m : ℕ} (σ : Fin k → Fin m) (hσ : Function.Injective σ) :
    Fintype.card {l : Fin m // ∀ j, σ j ≠ l} = m - k := by
  classical
  rw [Fintype.card_subtype]
  have : Finset.univ.filter (fun l : Fin m => ∀ j, σ j ≠ l) = (Finset.univ.image σ)ᶜ := by
    ext l; simp
  rw [this, Finset.card_compl, Finset.card_image_of_injective _ hσ]; simp

lemma pmc_card_ne {n : ℕ} (t : Fin n) : Fintype.card {i : Fin n // i ≠ t} = n - 1 := by
  classical
  rw [Fintype.card_subtype]
  have : Finset.univ.filter (fun i : Fin n => i ≠ t) = {t}ᶜ := by ext; simp
  rw [this, Finset.card_compl]; simp

lemma pmc_card_upper : Fintype.card {p : Fin 7 × Fin 7 // p.1 ≤ p.2} = 28 := by decide

lemma pmc_card_ne33 (s : Fin 3 × Fin 3) : Fintype.card {p : Fin 3 × Fin 3 // p ≠ s} = 8 := by
  classical
  rw [Fintype.card_subtype]
  have : Finset.univ.filter (fun i : Fin 3 × Fin 3 => i ≠ s) = {s}ᶜ := by ext; simp
  rw [this, Finset.card_compl]; simp

lemma card_freeS (t : Fin 3) {σ : Fin 4 → Fin 8} (hσ : Function.Injective σ) :
    Fintype.card (freeS t σ) = 46 := by
  simp only [freeS, Fintype.card_sum, Fintype.card_prod, pmc_card_ne, pmc_card_free_cols σ hσ,
    pmc_card_upper, Fintype.card_fin]

lemma card_freeG2 (s : Fin 3 × Fin 3) {σ : Fin 1 → Fin 5} (hσ : Function.Injective σ) :
    Fintype.card (freeG2 s σ) = 43 := by
  simp only [freeG2, Fintype.card_sum, Fintype.card_prod, pmc_card_ne33, pmc_card_free_cols σ hσ,
    pmc_card_upper, Fintype.card_fin]

lemma card_freeG1 (t₁ t₂ : Fin 3) {σ : Fin 2 → Fin 6} (hσ : Function.Injective σ) :
    Fintype.card (freeG1 t₁ t₂ σ) = 43 := by
  simp only [freeG1, Fintype.card_sum, Fintype.card_prod, pmc_card_ne, pmc_card_free_cols σ hσ,
    pmc_card_upper, Fintype.card_fin]

/-! ### Covering -/

lemma pmv_injective_of_pivot {k m : ℕ} {σ : Fin k → Fin m} {A : Matrix (Fin k) (Fin m) ℝ}
    (h : zxPivot σ A) : Function.Injective σ := by
  intro j₁ j₂ e
  by_contra hne
  have h1 := h j₁ j₁
  have h2 := h j₁ j₂
  rw [← e] at h2
  have := h1.symm.trans h2
  simp [hne] at this

lemma pmv_chartVec {n : ℕ} (t : Fin n) (v : Fin n → ℝ) (hv : v t = 1) :
    chartVec t (fun i => v i) = v := by
  funext i
  by_cases h : i = t
  · subst h; simp [chartVec, hv]
  · simp [chartVec, h]

lemma pmv_chartMat33 (s : Fin 3 × Fin 3) (Θ : Matrix (Fin 3) (Fin 3) ℝ) (h : Θ s.1 s.2 = 1) :
    chartMat33 s (fun p => Θ p.1.1 p.1.2) = Θ := by
  funext a b
  by_cases hs : (a, b) = s
  · subst hs; simp [chartMat33, h]
  · simp [chartMat33, hs]

lemma pmv_chartMat {k m : ℕ} (σ : Fin k → Fin m) (A : Matrix (Fin k) (Fin m) ℝ)
    (hA : zxPivot σ A) : chartMat σ (fun p => A p.1 p.2) = A := by
  have hinj := pmv_injective_of_pivot hA
  funext j l
  unfold chartMat
  split_ifs with h h2
  · rfl
  · push Not at h
    obtain ⟨j', rfl⟩ := h
    rw [hA j j']
    simp only [hinj h2, ↓reduceIte]
  · push Not at h
    obtain ⟨j', rfl⟩ := h
    rw [hA j j']
    simp only [hinj.eq_iff] at h2 ⊢
    simp [h2]

lemma pmv_upperMat {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (hc : zxUpper c) :
    upperMat (fun p => c p.1.1 p.1.2) = c := by
  funext a b
  unfold upperMat
  split_ifs with h
  · rfl
  · exact (hc a b (not_le.1 h)).symm

lemma zxSetS_subset :
    zxSetS ⊆ ⋃ (t : Fin 3) (τ : Fin 8 → Fin 11) (σ : Fin 4 → Fin 8) (_ : Function.Injective σ),
      Set.range (paramS t τ σ) := by
  rintro P ⟨t, β, τ, σ, A, c, hβ, hA, hc, rfl⟩
  simp only [Set.mem_iUnion, Set.mem_range]
  refine ⟨t, τ, σ, pmv_injective_of_pivot hA,
    Sum.elim (fun i => β i) (Sum.elim (fun p => A p.1 p.2) (fun p => c p.1.1 p.1.2)), ?_⟩
  simp only [paramS, Sum.elim_inl, Sum.elim_inr, pmv_chartVec t β hβ, pmv_chartMat σ A hA,
    pmv_upperMat c hc]

lemma zxSetG2_subset :
    zxSetG2 ⊆ ⋃ (s : Fin 3 × Fin 3) (τ : Fin 5 → Fin 11) (σ : Fin 1 → Fin 5)
      (_ : Function.Injective σ), Set.range (paramG2 s τ σ) := by
  rintro P ⟨w, s, Θ, τ, σ, A, c, hΘ, hA, hc, rfl⟩
  simp only [Set.mem_iUnion, Set.mem_range]
  refine ⟨s, τ, σ, pmv_injective_of_pivot hA,
    Sum.elim (fun i => w i) (Sum.elim (fun p => Θ p.1.1 p.1.2)
      (Sum.elim (fun p => A p.1 p.2) (fun p => c p.1.1 p.1.2))), ?_⟩
  simp only [paramG2, Sum.elim_inl, Sum.elim_inr, pmv_chartMat33 s Θ hΘ, pmv_chartMat σ A hA,
    pmv_upperMat c hc]

lemma zxSetG1_subset :
    zxSetG1 ⊆ ⋃ (t₁ : Fin 3) (t₂ : Fin 3) (i₀ : Fin 6) (τ : Fin 6 → Fin 11) (σ : Fin 2 → Fin 6)
      (_ : Function.Injective σ), Set.range (paramG1 t₁ t₂ i₀ τ σ) := by
  rintro P ⟨w, p, r, t₁, t₂, i₀, τ, σ, A, c, hp, hr, hA, hc, rfl⟩
  simp only [Set.mem_iUnion, Set.mem_range]
  refine ⟨t₁, t₂, i₀, τ, σ, pmv_injective_of_pivot hA,
    Sum.elim (fun i => w i) (Sum.elim (fun i => p i) (Sum.elim (fun i => r i)
      (Sum.elim (fun q => A q.1 q.2) (fun q => c q.1.1 q.1.2)))), ?_⟩
  simp only [paramG1, Sum.elim_inl, Sum.elim_inr, pmv_chartVec t₁ p hp, pmv_chartVec t₂ r hr,
    pmv_chartMat σ A hA, pmv_upperMat c hc]

/-! ### Polynomiality -/

lemma pmp_finR1 : FiniteDimensional ℝ R1 :=
  Module.finite_of_finrank_pos (by rw [finrank_R1]; norm_num)

lemma pmp_vec {ι : Type*} {n : ℕ} {v : (ι → ℝ) → Fin n → ℝ}
    (h : ∀ i, IsPolyFun fun x => v x i) : IsPolyIn v :=
  isPolyIn_pi_iff.mpr fun i => isPolyIn_real_iff.mpr (h i)

lemma pmp_mat {ι : Type*} {k m : ℕ} {M : (ι → ℝ) → Matrix (Fin k) (Fin m) ℝ}
    (h : ∀ a b, IsPolyFun fun x => M x a b) : IsPolyIn M :=
  isPolyIn_pi_iff.mpr fun a => pmp_vec (h a)

lemma pmp_snoc {ι : Type*} {n : ℕ} (v : (ι → ℝ) → Fin n → ℝ) (c : ℝ)
    (h : ∀ i, IsPolyFun fun x => v x i) :
    IsPolyIn fun x => Fin.snoc (α := fun _ => ℝ) (v x) c := by
  refine pmp_vec fun i => ?_
  refine Fin.lastCases (motive := fun i => IsPolyFun fun x => Fin.snoc (α := fun _ => ℝ) (v x) c i)
    ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact isPolyFun_const c
  · simp only [Fin.snoc_castSucc]; exact h j

lemma pmp_append {ι : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E] {m n : ℕ}
    (u : (ι → ℝ) → Fin m → E) (v : (ι → ℝ) → Fin n → E)
    (hu : ∀ a, IsPolyIn fun x => u x a) (hv : ∀ a, IsPolyIn fun x => v x a) (a : Fin (m + n)) :
    IsPolyIn fun x => Fin.append (u x) (v x) a := by
  refine Fin.addCases (motive := fun a => IsPolyIn fun x => Fin.append (u x) (v x) a)
    (fun i => ?_) (fun i => ?_) a
  · simp only [Fin.append_left]; exact hu i
  · simp only [Fin.append_right]; exact hv i

lemma pmp_zxRows {ι : Type*} {k m : ℕ} (τ : Fin m → Fin 11)
    (A : (ι → ℝ) → Matrix (Fin k) (Fin m) ℝ) (hA : ∀ j l, IsPolyFun fun x => A x j l)
    (j : Fin k) : IsPolyIn fun x => zxRows τ (A x) j := by
  unfold zxRows
  exact isPolyIn_sum _ fun l _ => IsPolyIn.smul (hA j l) (isPolyIn_const _)

lemma pmp_zxQuad {ι : Type*} {n : ℕ} (u : (ι → ℝ) → Fin n → R1)
    (c : (ι → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hu : ∀ a, IsPolyIn fun x => u x a) (hc : ∀ a b, IsPolyFun fun x => c x a b) :
    IsPolyIn fun x => zxQuad (u x) (c x) := by
  have := pmp_finR1
  unfold zxQuad
  exact isPolyIn_sum _ fun a _ => isPolyIn_sum _ fun b _ =>
    IsPolyIn.smul (hc a b) ((hu a).bilin (hu b) mul)

lemma pmp_chartVec {ι : Type*} {n : ℕ} (t : Fin n) (g : {i : Fin n // i ≠ t} → ι) (i : Fin n) :
    IsPolyFun fun x : ι → ℝ => chartVec t (fun j => x (g j)) i := by
  by_cases h : i = t
  · simp only [chartVec, dite_eq_left_of_eq_true (eq_true h)]; exact isPolyFun_const 1
  · simp only [chartVec, dite_eq_right_of_eq_false (eq_false h)]; exact isPolyFun_apply _

lemma pmp_chartMat33 {ι : Type*} (s : Fin 3 × Fin 3) (g : {p : Fin 3 × Fin 3 // p ≠ s} → ι)
    (a b : Fin 3) : IsPolyFun fun x : ι → ℝ => chartMat33 s (fun p => x (g p)) a b := by
  by_cases h : (a, b) = s
  · simp only [chartMat33, dite_eq_left_of_eq_true (eq_true h)]; exact isPolyFun_const 1
  · simp only [chartMat33, dite_eq_right_of_eq_false (eq_false h)]; exact isPolyFun_apply _

lemma pmp_chartMat {ι : Type*} {k m : ℕ} (σ : Fin k → Fin m)
    (g : Fin k × {l : Fin m // ∀ j, σ j ≠ l} → ι) (j : Fin k) (l : Fin m) :
    IsPolyFun fun x : ι → ℝ => chartMat σ (fun p => x (g p)) j l := by
  by_cases h : ∀ j', σ j' ≠ l
  · simp only [chartMat, dite_eq_left_of_eq_true (eq_true h)]; exact isPolyFun_apply _
  · simp only [chartMat, dite_eq_right_of_eq_false (eq_false h)]; exact isPolyFun_const _

lemma pmp_upperMat {ι : Type*} {n : ℕ} (g : {p : Fin n × Fin n // p.1 ≤ p.2} → ι) (a b : Fin n) :
    IsPolyFun fun x : ι → ℝ => upperMat (fun p => x (g p)) a b := by
  by_cases h : a ≤ b
  · simp only [upperMat, dite_eq_left_of_eq_true (eq_true h)]; exact isPolyFun_apply _
  · simp only [upperMat, dite_eq_right_of_eq_false (eq_false h)]; exact isPolyFun_const 0

/-- The `f7_xy` block of the charts. -/
lemma pmp_xy {ι : Type*} (v : (ι → ℝ) → Fin 3 → ℝ) (c : ℝ) (h : ∀ i, IsPolyFun fun x => v x i)
    (i : Fin 3) : IsPolyIn fun x => f7_xy i (Fin.snoc (α := fun _ => ℝ) (v x) c) :=
  (pmp_snoc v c h).map (f7_xy i)

/-- The `f7_cross` block of the charts. -/
lemma pmp_cross {ι : Type*} (M : (ι → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ a b, IsPolyFun fun x => M x a b) (i : Fin 3) :
    IsPolyIn fun x => f7_cross (M x)ᵀ i :=
  isPolyIn_pi_iff.mp ((pmp_mat (M := fun x => (M x)ᵀ) fun a b => h b a).map f7_cross) i

lemma isPolyIn_paramS (t : Fin 3) (τ : Fin 8 → Fin 11) (σ : Fin 4 → Fin 8) :
    IsPolyIn (paramS t τ σ) := by
  unfold paramS
  exact pmp_zxQuad _ _
    (pmp_append _ _ (pmp_xy _ 0 (pmp_chartVec t _)) (pmp_zxRows τ _ (pmp_chartMat σ _)))
    (pmp_upperMat _)

lemma isPolyIn_paramG2 (s : Fin 3 × Fin 3) (τ : Fin 5 → Fin 11) (σ : Fin 1 → Fin 5) :
    IsPolyIn (paramG2 s τ σ) := by
  unfold paramG2
  exact pmp_zxQuad _ _
    (pmp_append _ _
      (pmp_append _ _ (pmp_xy _ 1 fun m => isPolyFun_apply _)
        (pmp_cross _ (pmp_chartMat33 s _)))
      (pmp_zxRows τ _ (pmp_chartMat σ _)))
    (pmp_upperMat _)

lemma isPolyIn_paramG1 (t₁ t₂ : Fin 3) (i₀ : Fin 6) (τ : Fin 6 → Fin 11) (σ : Fin 2 → Fin 6) :
    IsPolyIn (paramG1 t₁ t₂ i₀ τ σ) := by
  unfold paramG1
  have hA : ∀ i, IsPolyIn fun x : freeG1 t₁ t₂ σ → ℝ =>
      f7_xy i (Fin.snoc (α := fun _ => ℝ) (fun m => x (Sum.inl m)) 1) :=
    pmp_xy _ 1 fun m => isPolyFun_apply _
  have hB : ∀ i, IsPolyIn fun x : freeG1 t₁ t₂ σ → ℝ =>
      f7_cross (vecMulVec (chartVec t₁ fun i => x (Sum.inr (Sum.inl i)))
        (chartVec t₂ fun i => x (Sum.inr (Sum.inr (Sum.inl i)))))ᵀ i :=
    pmp_cross (fun x => vecMulVec (chartVec t₁ fun i => x (Sum.inr (Sum.inl i)))
        (chartVec t₂ fun i => x (Sum.inr (Sum.inr (Sum.inl i))))) fun a b => by
      simp only [vecMulVec_apply]; exact (pmp_chartVec t₁ _ a).mul (pmp_chartVec t₂ _ b)
  have hAB := pmp_append _ _ hA hB
  exact pmp_zxQuad _ _
    (pmp_append _ _ (fun a => hAB (i₀.succAbove a)) (pmp_zxRows τ _ (pmp_chartMat σ _)))
    (pmp_upperMat _)

/-- The sum-of-squares map `Φ_r`, with the parameters `x (k, i)` the coordinates of `h_k`. -/
lemma isPolyIn_sumSq (r : ℕ) :
    IsPolyIn (fun x : Fin r × Fin 11 → ℝ =>
      ∑ k, mul (coordR1.symm fun i => x (k, i)) (coordR1.symm fun i => x (k, i))) := by
  have := pmp_finR1
  have h : ∀ k : Fin r, IsPolyIn fun x : Fin r × Fin 11 → ℝ => coordR1.symm fun i => x (k, i) :=
    fun k => (pmp_vec (v := fun x i => x (k, i)) fun i => isPolyFun_apply (k, i)).map
      coordR1.symm.toLinearMap
  exact isPolyIn_sum _ fun k _ => (h k).bilin (h k) mul

end PNTF.Fourfold
