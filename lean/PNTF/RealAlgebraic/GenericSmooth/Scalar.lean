import PNTF.RealAlgebraic.ZeroSets
import PNTF.RealAlgebraic.GenericSmooth.Implicit

/-!
# Generic smoothness of scalar semialgebraic functions

A function `f : ℝ^q → ℝ` whose graph over a nonempty open set `U` is semialgebraic is smooth on some
polynomial ball inside `U`. Helper file for `PNTF/RealAlgebraic/GenericSmooth.lean`.

The graph lies in the zero set of a nonzero polynomial `R`; replacing `R` by a derivative in the
value variable and shrinking, `∂R/∂t (x, f x) ≠ 0` on a ball; `f` has a point of continuity there
(Baire), and near it `f` is the implicit function of `R`.

FORMALIZATION NOTE: not statements of the paper.
-/

noncomputable section

open Set MvPolynomial
open scoped ContDiff Topology

namespace PNTF.Semialgebraic

variable {q : ℕ}

/-! ### Coordinates on `ℝ^(q+1) = ℝ^q × ℝ` -/

/-- Helper: the value variable (the last coordinate of `ℝ^(q+1)`). -/
abbrev gsV (q : ℕ) : Fin (q + 1) := Fin.natAdd q (0 : Fin 1)

/-- Helper: the point of `ℝ^(q+1)` with first coordinates `x` and last coordinate `t`. -/
def gsPt (x : Fin q → ℝ) (t : ℝ) : Fin (q + 1) → ℝ := Fin.append x (fun _ : Fin 1 => t)

/-- Helper: the first `q` coordinates of a point of `ℝ^(q+1)`. -/
def gsInit (w : Fin (q + 1) → ℝ) : Fin q → ℝ := fun i => w (Fin.castAdd 1 i)

/-- Helper: the graph over `U` of a scalar function, in `ℝ^(q+1)`. -/
def gsGraph (f : (Fin q → ℝ) → ℝ) (U : Set (Fin q → ℝ)) : Set (Fin (q + 1) → ℝ) :=
  {w | gsInit w ∈ U ∧ w (gsV q) = f (gsInit w)}

@[simp] lemma gsInit_gsPt (x : Fin q → ℝ) (t : ℝ) : gsInit (gsPt x t) = x := by
  funext i
  simp [gsInit, gsPt]

@[simp] lemma gsPt_last (x : Fin q → ℝ) (t : ℝ) : gsPt x t (gsV q) = t :=
  Fin.append_right x (fun _ : Fin 1 => t) 0

lemma gsPt_castAdd (x : Fin q → ℝ) (t : ℝ) (i : Fin q) : gsPt x t (Fin.castAdd 1 i) = x i :=
  Fin.append_left x (fun _ : Fin 1 => t) i

lemma gsPt_gsInit (w : Fin (q + 1) → ℝ) : gsPt (gsInit w) (w (gsV q)) = w := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · exact gsPt_castAdd _ _ i
  · have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    exact gsPt_last _ _

lemma gs_append_eq (x : Fin q → ℝ) (y : Fin 1 → ℝ) : Fin.append x y = gsPt x (y 0) := by
  have hy : (fun _ : Fin 1 => y 0) = y := by
    funext j
    rw [Subsingleton.elim j 0]
  show Fin.append x y = Fin.append x (fun _ : Fin 1 => y 0)
  rw [hy]

lemma gs_update (x : Fin q → ℝ) (t τ : ℝ) :
    Function.update (gsPt x t) (gsV q) τ = gsPt x τ := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · have hne : Fin.castAdd 1 i ≠ gsV q := by
      intro h
      have h1 : (i : ℕ) = q + ((0 : Fin 1) : ℕ) := congrArg Fin.val h
      have h2 := i.isLt
      have h3 : ((0 : Fin 1) : ℕ) = 0 := rfl
      rw [h3] at h1
      omega
    rw [Function.update_of_ne hne, gsPt_castAdd, gsPt_castAdd]
  · have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    show Function.update (gsPt x t) (gsV q) τ (gsV q) = gsPt x τ (gsV q)
    rw [Function.update_self, gsPt_last]

lemma mem_gsGraph_gsPt {f : (Fin q → ℝ) → ℝ} {U : Set (Fin q → ℝ)} {x : Fin q → ℝ} {t : ℝ} :
    gsPt x t ∈ gsGraph f U ↔ x ∈ U ∧ t = f x := by
  show (gsInit (gsPt x t) ∈ U ∧ gsPt x t (gsV q) = f (gsInit (gsPt x t))) ↔ _
  rw [gsInit_gsPt, gsPt_last]

lemma contDiff_gsPt : ContDiff ℝ ∞ (fun p : (Fin q → ℝ) × ℝ => gsPt p.1 p.2) := by
  refine contDiff_pi.2 (fun k => ?_)
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [gsPt, Fin.append_left]
    exact contDiff_pi.1
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : (Fin q → ℝ) × ℝ → (Fin q → ℝ))) i
  · simp only [gsPt, Fin.append_right]
    exact contDiff_snd

lemma continuous_gsInit : Continuous (gsInit : (Fin (q + 1) → ℝ) → (Fin q → ℝ)) :=
  continuous_pi (fun i => continuous_apply (Fin.castAdd 1 i))

/-! ### The polynomial function `(x, t) ↦ R(x, t)` -/

/-- Helper: a polynomial in `q + 1` variables as a function on `ℝ^q × ℝ`. -/
def gsFun (R : MvPolynomial (Fin (q + 1)) ℝ) (p : (Fin q → ℝ) × ℝ) : ℝ := eval (gsPt p.1 p.2) R

lemma contDiff_gsFun (R : MvPolynomial (Fin (q + 1)) ℝ) : ContDiff ℝ ∞ (gsFun R) :=
  (contDiff_eval R).comp contDiff_gsPt

lemma gs_hasDerivAt (R : MvPolynomial (Fin (q + 1)) ℝ) (x : Fin q → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => eval (gsPt x τ) R) (eval (gsPt x t) (pderiv (gsV q) R)) t := by
  have h := hasDerivAt_eval_update R (gsPt x t) (gsV q) t
  simp only [gs_update] at h
  exact h

lemma fderiv_gsFun (R : MvPolynomial (Fin (q + 1)) ℝ) (x : Fin q → ℝ) (t : ℝ) :
    fderiv ℝ (gsFun R) (x, t) (0, 1) = eval (gsPt x t) (pderiv (gsV q) R) := by
  have h1 : HasFDerivAt (gsFun R) (fderiv ℝ (gsFun R) (x, t)) (x, t) :=
    ((contDiff_gsFun R).differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun τ : ℝ => (x, τ)) ((0 : Fin q → ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  have h3 : HasDerivAt (gsFun R ∘ fun τ : ℝ => (x, τ)) (fderiv ℝ (gsFun R) (x, t) (0, 1)) t :=
    h1.comp_hasDerivAt t h2
  have h4 : HasDerivAt (gsFun R ∘ fun τ : ℝ => (x, τ))
      (eval (gsPt x t) (pderiv (gsV q) R)) t := gs_hasDerivAt R x t
  exact h3.unique h4

/-- Helper: a polynomial with zero derivative in the value variable does not depend on it. -/
lemma gs_eval_const {R : MvPolynomial (Fin (q + 1)) ℝ} (hd0 : pderiv (gsV q) R = 0)
    (x : Fin q → ℝ) (t t' : ℝ) : eval (gsPt x t) R = eval (gsPt x t') R := by
  have hder : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => eval (gsPt x τ) R) 0 τ := by
    intro τ
    have h := gs_hasDerivAt R x τ
    simp only [hd0, map_zero] at h
    exact h
  exact is_const_of_deriv_eq_zero (f := fun τ : ℝ => eval (gsPt x τ) R)
    (fun τ => (hder τ).differentiableAt) (fun τ => (hder τ).deriv) t t'

/-! ### Semialgebraic sets attached to a semialgebraic graph -/

/-- Helper: the graph over a smaller semialgebraic set is semialgebraic. -/
lemma gsGraph_inter {f : (Fin q → ℝ) → ℝ} {U V : Set (Fin q → ℝ)}
    (hΓ : IsSemialgebraic (gsGraph f U)) (hV : IsSemialgebraic V) (hVU : V ⊆ U) :
    IsSemialgebraic (gsGraph f V) := by
  have hL := hV.preimage_polyMap (fun i : Fin q =>
    (X (Fin.castAdd 1 i) : MvPolynomial (Fin (q + 1)) ℝ))
  have hLw : ∀ w : Fin (q + 1) → ℝ, polyMap (fun i : Fin q =>
      (X (Fin.castAdd 1 i) : MvPolynomial (Fin (q + 1)) ℝ)) w = gsInit w := fun w => by
    funext i
    simp [polyMap, gsInit]
  convert hΓ.inter hL using 1
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨hVU h1, h2⟩, ?_⟩
    show polyMap _ w ∈ V
    rw [hLw]
    exact h1
  · rintro ⟨⟨_, h2⟩, h1⟩
    have h1' : polyMap (fun i : Fin q =>
      (X (Fin.castAdd 1 i) : MvPolynomial (Fin (q + 1)) ℝ)) w ∈ V := h1
    rw [hLw] at h1'
    exact ⟨h1', h2⟩

/-- Helper: a semialgebraic condition on `(x, f x)` defines a semialgebraic set of `x`. -/
lemma gs_semialgebraic_of_graph {f : (Fin q → ℝ) → ℝ} {B : Set (Fin q → ℝ)}
    (hΓ : IsSemialgebraic (gsGraph f B)) {T : Set (Fin (q + 1) → ℝ)} (hT : IsSemialgebraic T) :
    IsSemialgebraic {x | x ∈ B ∧ gsPt x (f x) ∈ T} := by
  convert sat_exists (hΓ.inter hT) using 1
  ext x
  constructor
  · rintro ⟨hx, hT'⟩
    refine ⟨fun _ => f x, ?_, hT'⟩
    show gsPt x (f x) ∈ gsGraph f B
    exact mem_gsGraph_gsPt.2 ⟨hx, rfl⟩
  · rintro ⟨y, hy1, hy2⟩
    rw [gs_append_eq] at hy1 hy2
    obtain ⟨hx, hy⟩ := mem_gsGraph_gsPt.1 hy1
    rw [hy] at hy2
    exact ⟨hx, hy2⟩

/-- Helper: a graph has empty interior. -/
lemma interior_gsGraph (f : (Fin q → ℝ) → ℝ) (U : Set (Fin q → ℝ)) :
    interior (gsGraph f U) = ∅ := by
  by_contra hne
  obtain ⟨w, hw⟩ := Set.ne_empty_iff_nonempty.1 hne
  have hcont : Continuous (fun τ : ℝ => gsPt (gsInit w) τ) :=
    contDiff_gsPt.continuous.comp (continuous_const.prodMk continuous_id)
  have hw' : gsPt (gsInit w) (w (gsV q)) ∈ interior (gsGraph f U) := by
    rw [gsPt_gsInit]
    exact hw
  have hmem : ∀ᶠ τ in 𝓝 (w (gsV q)), gsPt (gsInit w) τ ∈ interior (gsGraph f U) :=
    (hcont.tendsto (w (gsV q))).eventually (isOpen_interior.eventually_mem hw')
  have hconst : ∀ᶠ τ in 𝓝 (w (gsV q)), τ = f (gsInit w) := by
    filter_upwards [hmem] with τ hτ
    exact (mem_gsGraph_gsPt.1 (interior_subset hτ)).2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hconst
  have h1 : w (gsV q) = f (gsInit w) := hball (by simpa using hε)
  have h2 : w (gsV q) + ε / 2 = f (gsInit w) := by
    apply hball
    rw [Real.dist_eq]
    have h3 : w (gsV q) + ε / 2 - w (gsV q) = ε / 2 := by ring
    have h4 : (0 : ℝ) < ε / 2 := by linarith
    rw [h3, abs_of_pos h4]
    linarith
  linarith

/-! ### A polynomial equation with nonvanishing derivative in the value variable -/

/-- Helper: induction on the order of vanishing of the iterated derivatives. -/
lemma gs_exists_good_poly_aux {f : (Fin q → ℝ) → ℝ} {U : Set (Fin q → ℝ)}
    (hΓ : IsSemialgebraic (gsGraph f U)) (k : ℕ) :
    ∀ R : MvPolynomial (Fin (q + 1)) ℝ, (pderiv (gsV q))^[k] R = 0 → R ≠ 0 →
    ∀ (x₀ : Fin q → ℝ) (r : ℝ), 0 < r → sqBall x₀ r ⊆ U →
      (∀ x ∈ sqBall x₀ r, eval (gsPt x (f x)) R = 0) →
      ∃ (R' : MvPolynomial (Fin (q + 1)) ℝ) (x₁ : Fin q → ℝ) (r₁ : ℝ), 0 < r₁ ∧
        sqBall x₁ r₁ ⊆ U ∧ ∀ x ∈ sqBall x₁ r₁, eval (gsPt x (f x)) R' = 0 ∧
          eval (gsPt x (f x)) (pderiv (gsV q) R') ≠ 0 := by
  induction k with
  | zero =>
    intro R hR hR0
    exact absurd hR hR0
  | succ k ih =>
    intro R hR hR0 x₀ r hr hsub hvan
    have hR' : (pderiv (gsV q))^[k] (pderiv (gsV q) R) = 0 := by
      rw [← Function.iterate_succ_apply]
      exact hR
    by_cases hd0 : pderiv (gsV q) R = 0
    · -- `R` does not depend on the value variable, so it vanishes on an open set
      exfalso
      apply hR0
      refine eq_zero_of_eval_eq_zero_of_isOpen (U := gsInit ⁻¹' sqBall x₀ r)
        ((isOpen_sqBall x₀ r).preimage continuous_gsInit) ⟨gsPt x₀ 0, ?_⟩ ?_
      · show gsInit (gsPt x₀ 0) ∈ sqBall x₀ r
        rw [gsInit_gsPt]
        exact mem_sqBall_self hr
      · intro w hw
        have hw' : gsInit w ∈ sqBall x₀ r := hw
        have hconst := gs_eval_const hd0 (gsInit w) (w (gsV q)) (f (gsInit w))
        rw [gsPt_gsInit] at hconst
        rw [hconst]
        exact hvan _ hw'
    · have hΓB : IsSemialgebraic (gsGraph f (sqBall x₀ r)) :=
        gsGraph_inter hΓ (isSemialgebraic_sqBall x₀ r) hsub
      have hD : IsSemialgebraic {x | x ∈ sqBall x₀ r ∧
          gsPt x (f x) ∈ {w | eval w (pderiv (gsV q) R) = 0}} :=
        gs_semialgebraic_of_graph hΓB (.zeroSet _)
      by_cases hint : interior {x | x ∈ sqBall x₀ r ∧
          gsPt x (f x) ∈ {w | eval w (pderiv (gsV q) R) = 0}} = ∅
      · have hcl := hD.interior_closure_eq_empty hint
        have hne : (sqBall x₀ r \ closure {x | x ∈ sqBall x₀ r ∧
            gsPt x (f x) ∈ {w | eval w (pderiv (gsV q) R) = 0}}).Nonempty := by
          by_contra hem
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hem
          have hx₀ := interior_maximal hem (isOpen_sqBall x₀ r) (mem_sqBall_self hr)
          rw [hcl] at hx₀
          exact (Set.mem_empty_iff_false _).1 hx₀
        obtain ⟨x₁, hx₁⟩ := hne
        obtain ⟨r₁, hr₁, hsub₁⟩ :=
          exists_sqBall_subset ((isOpen_sqBall x₀ r).sdiff isClosed_closure) hx₁
        refine ⟨R, x₁, r₁, hr₁, fun x hx => hsub (hsub₁ hx).1,
          fun x hx => ⟨hvan x (hsub₁ hx).1, fun h0 => ?_⟩⟩
        exact (hsub₁ hx).2 (subset_closure ⟨(hsub₁ hx).1, h0⟩)
      · obtain ⟨x₁, hx₁⟩ := Set.ne_empty_iff_nonempty.1 hint
        obtain ⟨r₁, hr₁, hsub₁⟩ := exists_sqBall_subset isOpen_interior hx₁
        have hsubD : ∀ x ∈ sqBall x₁ r₁, x ∈ sqBall x₀ r ∧
            eval (gsPt x (f x)) (pderiv (gsV q) R) = 0 :=
          fun x hx => interior_subset (hsub₁ hx)
        exact ih (pderiv (gsV q) R) hR' hd0 x₁ r₁ hr₁ (fun x hx => hsub (hsubD x hx).1)
          (fun x hx => (hsubD x hx).2)

/-- Helper: over some ball, the graph satisfies a polynomial equation whose derivative in the
value variable does not vanish on the graph. -/
lemma gs_exists_good_poly {f : (Fin q → ℝ) → ℝ} {U : Set (Fin q → ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) (hΓ : IsSemialgebraic (gsGraph f U)) :
    ∃ (R' : MvPolynomial (Fin (q + 1)) ℝ) (x₁ : Fin q → ℝ) (r₁ : ℝ), 0 < r₁ ∧
      sqBall x₁ r₁ ⊆ U ∧ ∀ x ∈ sqBall x₁ r₁, eval (gsPt x (f x)) R' = 0 ∧
        eval (gsPt x (f x)) (pderiv (gsV q) R') ≠ 0 := by
  obtain ⟨R₀, hR₀, hsub⟩ := hΓ.exists_subset_zeroSet (interior_gsGraph f U)
  obtain ⟨m, -, hm⟩ := exists_iterate_pderiv_ne_zero hR₀ (gsV q)
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hrU⟩ := exists_sqBall_subset hU hx₀
  refine gs_exists_good_poly_aux hΓ (m + 1) R₀ ?_ hR₀ x₀ r hr hrU
    (fun x hx => hsub (mem_gsGraph_gsPt.2 ⟨hrU hx, rfl⟩))
  rw [Function.iterate_succ_apply']
  exact hm

/-! ### A point of continuity (Baire) -/

/-- Helper: the part of `B` where `a < f < b`. -/
def gsBand (f : (Fin q → ℝ) → ℝ) (B : Set (Fin q → ℝ)) (a b : ℝ) : Set (Fin q → ℝ) :=
  {x | x ∈ B ∧ a < f x ∧ f x < b}

lemma gsBand_semialgebraic {f : (Fin q → ℝ) → ℝ} {B : Set (Fin q → ℝ)}
    (hΓ : IsSemialgebraic (gsGraph f B)) (a b : ℝ) : IsSemialgebraic (gsBand f B a b) := by
  have h := gs_semialgebraic_of_graph hΓ
    ((IsSemialgebraic.posSet (X (gsV q) - C a)).inter (.posSet (C b - X (gsV q))))
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx, ha, hb⟩
    refine ⟨hx, ?_, ?_⟩
    · show 0 < eval (gsPt x (f x)) (X (gsV q) - C a)
      simp only [map_sub, eval_X, eval_C, gsPt_last]
      linarith
    · show 0 < eval (gsPt x (f x)) (C b - X (gsV q))
      simp only [map_sub, eval_X, eval_C, gsPt_last]
      linarith
  · rintro ⟨hx, ha, hb⟩
    have ha' : 0 < eval (gsPt x (f x)) (X (gsV q) - C a) := ha
    have hb' : 0 < eval (gsPt x (f x)) (C b - X (gsV q)) := hb
    simp only [map_sub, eval_X, eval_C, gsPt_last] at ha' hb'
    exact ⟨hx, by linarith, by linarith⟩

/-- Helper: a function with semialgebraic graph over a ball has a point of continuity there. -/
lemma gs_exists_continuousAt {f : (Fin q → ℝ) → ℝ} {x₁ : Fin q → ℝ} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hΓ : IsSemialgebraic (gsGraph f (sqBall x₁ r₁))) :
    ∃ x ∈ sqBall x₁ r₁, ContinuousAt f x := by
  have hE : ∀ ab : ℚ × ℚ, IsSemialgebraic (gsBand f (sqBall x₁ r₁) (ab.1 : ℝ) (ab.2 : ℝ)) :=
    fun ab => gsBand_semialgebraic hΓ _ _
  choose P hP0 hPfr using fun ab => (hE ab).exists_frontier_subset_zeroSet
  have hopen : ∀ ab, IsOpen ({x : Fin q → ℝ | eval x (P ab) = 0}ᶜ) := fun ab =>
    (isClosed_eq (contDiff_eval (P ab)).continuous continuous_const).isOpen_compl
  have hdense : ∀ ab, Dense ({x : Fin q → ℝ | eval x (P ab) = 0}ᶜ) := fun ab =>
    interior_eq_empty_iff_dense_compl.1 (interior_zeroSet_eq_empty (hP0 ab))
  have hG := dense_iInter_of_isOpen hopen hdense
  obtain ⟨x, hxG, hxB⟩ := hG.exists_mem_open (isOpen_sqBall x₁ r₁) ⟨x₁, mem_sqBall_self hr₁⟩
  refine ⟨x, hxB, ?_⟩
  have hint : ∀ a b : ℚ, x ∈ gsBand f (sqBall x₁ r₁) (a : ℝ) (b : ℝ) →
      gsBand f (sqBall x₁ r₁) (a : ℝ) (b : ℝ) ∈ 𝓝 x := by
    intro a b hx
    have hxab : x ∈ ({x : Fin q → ℝ | eval x (P (a, b)) = 0}ᶜ) := Set.mem_iInter.1 hxG (a, b)
    have hnf : x ∉ frontier (gsBand f (sqBall x₁ r₁) (a : ℝ) (b : ℝ)) :=
      fun h => hxab (hPfr (a, b) h)
    have hxi : x ∈ interior (gsBand f (sqBall x₁ r₁) (a : ℝ) (b : ℝ)) := by
      by_contra hni
      exact hnf ⟨subset_closure hx, hni⟩
    exact mem_interior_iff_mem_nhds.1 hxi
  show Filter.Tendsto f (𝓝 x) (𝓝 (f x))
  rw [tendsto_order]
  constructor
  · intro a' ha'
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn ha'
    obtain ⟨b, hb⟩ := exists_rat_gt (f x)
    filter_upwards [hint a b ⟨hxB, ha2, hb⟩] with y hy
    exact lt_trans ha1 hy.2.1
  · intro b' hb'
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hb'
    obtain ⟨a, ha⟩ := exists_rat_lt (f x)
    filter_upwards [hint a b ⟨hxB, ha, hb1⟩] with y hy
    exact lt_trans hy.2.2 hb2

/-! ### Generic smoothness of a scalar function -/

/-- Helper: a scalar function with semialgebraic graph over a nonempty open set is smooth on a
ball. -/
theorem gs_exists_sqBall_contDiffOn_scalar {f : (Fin q → ℝ) → ℝ} {U : Set (Fin q → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) (hΓ : IsSemialgebraic (gsGraph f U)) :
    ∃ (x₀ : Fin q → ℝ) (ε : ℝ), 0 < ε ∧ sqBall x₀ ε ⊆ U ∧ ContDiffOn ℝ ∞ f (sqBall x₀ ε) := by
  obtain ⟨R, x₁, r₁, hr₁, hsub₁, hR⟩ := gs_exists_good_poly hU hne hΓ
  have hΓ₁ : IsSemialgebraic (gsGraph f (sqBall x₁ r₁)) :=
    gsGraph_inter hΓ (isSemialgebraic_sqBall x₁ r₁) hsub₁
  obtain ⟨x₂, hx₂, hcont⟩ := gs_exists_continuousAt hr₁ hΓ₁
  have hev := gs_eventually_contDiffAt_of_implicit (Φ := gsFun R) (f := f)
    (isOpen_sqBall x₁ r₁) hx₂ (contDiff_gsFun R)
    (fun x hx => by rw [fderiv_gsFun]; exact (hR x hx).2) (fun x hx => (hR x hx).1) hcont
  obtain ⟨t, htsub, htopen, hx₂t⟩ := eventually_nhds_iff.1 hev
  obtain ⟨ε, hε, hεsub⟩ :=
    exists_sqBall_subset (htopen.inter (isOpen_sqBall x₁ r₁)) ⟨hx₂t, hx₂⟩
  refine ⟨x₂, ε, hε, fun x hx => hsub₁ (hεsub hx).2, fun x hx => ?_⟩
  exact (htsub x (hεsub hx).1).contDiffWithinAt

end PNTF.Semialgebraic
