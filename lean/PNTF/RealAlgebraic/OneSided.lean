import PNTF.RealAlgebraic.ZeroSets

/-!
# A subset of a hypersurface cannot accumulate on an open piece of a disjoint graph

If `E` lies in the zero set of a nonzero polynomial and is disjoint from the graph of a continuous
function `γ` over an open set `U` of a coordinate hyperplane, then some point of the graph is not in
the closure of `E`. (By Rolle's theorem, the partial derivatives of the polynomial in the graph
direction would otherwise all vanish near the graph.)

FORMALIZATION NOTE: not a statement of the paper; it replaces the dimension estimate
`dim (closure S \ S) < dim S` in the selection of a good boundary point.
-/

noncomputable section

open MvPolynomial Set

namespace PNTF.Semialgebraic

/-- Rolle's theorem along the `j`-th coordinate. -/
private lemma exists_between_eval_pderiv_eq_zero {n : ℕ} (R : MvPolynomial (Fin n) ℝ)
    (y : Fin n → ℝ) (j : Fin n) {a b : ℝ} (hab : a ≠ b)
    (h : eval (Function.update y j a) R = eval (Function.update y j b) R) :
    ∃ τ : ℝ, min a b < τ ∧ τ < max a b ∧ eval (Function.update y j τ) (pderiv j R) = 0 := by
  have hcont : Continuous fun τ : ℝ => eval (Function.update y j τ) R :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_eval_update R y j t).continuousAt
  have hEq : (fun τ : ℝ => eval (Function.update y j τ) R) (min a b) =
      (fun τ : ℝ => eval (Function.update y j τ) R) (max a b) := by
    rcases le_total a b with hle | hle
    · simp only [min_eq_left hle, max_eq_right hle]
      exact h
    · simp only [min_eq_right hle, max_eq_left hle]
      exact h.symm
  obtain ⟨τ, hτ, hτ0⟩ := exists_hasDerivAt_eq_zero
    (f := fun τ : ℝ => eval (Function.update y j τ) R)
    (f' := fun τ : ℝ => eval (Function.update y j τ) (pderiv j R))
    (min_lt_max.mpr hab) hcont.continuousOn hEq
    (fun t _ => hasDerivAt_eval_update R y j t)
  exact ⟨τ, hτ.1, hτ.2, hτ0⟩

private lemma continuous_removeNth_aux {k : ℕ} (j : Fin (k + 1)) :
    Continuous fun y : Fin (k + 1) → ℝ => j.removeNth y :=
  continuous_pi fun i => continuous_apply (j.succAbove i)

/-- Zeros of `R` off the graph of `γ` over `U` accumulate at every point of the graph. -/
private def GraphAcc {k : ℕ} (j : Fin (k + 1)) (U : Set (Fin k → ℝ)) (γ : (Fin k → ℝ) → ℝ)
    (R : MvPolynomial (Fin (k + 1)) ℝ) : Prop :=
  ∀ x ∈ U, ∀ V ∈ nhds (j.insertNth (γ x) x : Fin (k + 1) → ℝ),
    ∃ y ∈ V, j.removeNth y ∈ U ∧ y j ≠ γ (j.removeNth y) ∧ eval y R = 0

private lemma graphAcc_of_closure {k : ℕ} {j : Fin (k + 1)} {U : Set (Fin k → ℝ)}
    {γ : (Fin k → ℝ) → ℝ} {E : Set (Fin (k + 1) → ℝ)} {P : MvPolynomial (Fin (k + 1)) ℝ}
    (hU : IsOpen U) (hE : ∀ y ∈ E, eval y P = 0)
    (hdisj : ∀ y ∈ E, j.removeNth y ∈ U → y j ≠ γ (j.removeNth y))
    (hcl : ∀ x ∈ U, (j.insertNth (γ x) x : Fin (k + 1) → ℝ) ∈ closure E) :
    GraphAcc j U γ P := by
  intro x hx V hV
  have h1 : (fun y : Fin (k + 1) → ℝ => j.removeNth y) ⁻¹' U ∈
      nhds (j.insertNth (γ x) x : Fin (k + 1) → ℝ) := by
    refine (continuous_removeNth_aux j).continuousAt.preimage_mem_nhds ?_
    simp only [Fin.removeNth_insertNth]
    exact hU.mem_nhds hx
  obtain ⟨y, ⟨hyV, hyU⟩, hyE⟩ := mem_closure_iff_nhds.mp (hcl x hx) _ (Filter.inter_mem hV h1)
  exact ⟨y, hyV, hyU, hdisj y hyE hyU, hE y hyE⟩

private lemma graphAcc_eval_graph_eq_zero {k : ℕ} {j : Fin (k + 1)} {U : Set (Fin k → ℝ)}
    {γ : (Fin k → ℝ) → ℝ} {R : MvPolynomial (Fin (k + 1)) ℝ} (h : GraphAcc j U γ R)
    {x : Fin k → ℝ} (hx : x ∈ U) : eval (j.insertNth (γ x) x : Fin (k + 1) → ℝ) R = 0 := by
  have hcl : IsClosed {y : Fin (k + 1) → ℝ | eval y R = 0} :=
    isClosed_eq (MvPolynomial.continuous_eval R) continuous_const
  have hmem : (j.insertNth (γ x) x : Fin (k + 1) → ℝ) ∈
      closure {y : Fin (k + 1) → ℝ | eval y R = 0} := by
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨y, hyV, -, -, hy0⟩ := h x hx V hV
    exact ⟨y, hyV, hy0⟩
  rw [hcl.closure_eq] at hmem
  exact hmem

private lemma graphAcc_pderiv {k : ℕ} {j : Fin (k + 1)} {U : Set (Fin k → ℝ)}
    {γ : (Fin k → ℝ) → ℝ} {R : MvPolynomial (Fin (k + 1)) ℝ} (hU : IsOpen U)
    (hγ : ContinuousOn γ U) (h : GraphAcc j U γ R) : GraphAcc j U γ (pderiv j R) := by
  intro x hx V hV
  -- a product neighbourhood inside `V`
  have hins : Continuous fun p : ℝ × (Fin k → ℝ) => (j.insertNth p.1 p.2 : Fin (k + 1) → ℝ) :=
    Continuous.finInsertNth j continuous_fst continuous_snd
  have hpre : (fun p : ℝ × (Fin k → ℝ) => (j.insertNth p.1 p.2 : Fin (k + 1) → ℝ)) ⁻¹' V ∈
      nhds (γ x, x) := hins.continuousAt.preimage_mem_nhds hV
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨T, hT, N, hN, hTN⟩ := hpre
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hT
  have hγx : ContinuousAt γ x := hγ.continuousAt (hU.mem_nhds hx)
  have hγN : γ ⁻¹' Metric.ball (γ x) ε ∈ nhds x :=
    hγx.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  have hNU : N ∩ γ ⁻¹' Metric.ball (γ x) ε ∈ nhds x := Filter.inter_mem hN hγN
  have h1 : (fun y : Fin (k + 1) → ℝ => j.removeNth y) ⁻¹' (N ∩ γ ⁻¹' Metric.ball (γ x) ε) ∈
      nhds (j.insertNth (γ x) x : Fin (k + 1) → ℝ) := by
    refine (continuous_removeNth_aux j).continuousAt.preimage_mem_nhds ?_
    simp only [Fin.removeNth_insertNth]
    exact hNU
  have h2 : (fun y : Fin (k + 1) → ℝ => y j) ⁻¹' Metric.ball (γ x) ε ∈
      nhds (j.insertNth (γ x) x : Fin (k + 1) → ℝ) := by
    refine (continuous_apply j).continuousAt.preimage_mem_nhds ?_
    simp only [Fin.insertNth_apply_same]
    exact Metric.ball_mem_nhds _ hε
  obtain ⟨y, ⟨⟨hyN, hyγ⟩, hyj⟩, hyU, hyne, hy0⟩ := h x hx _ (Filter.inter_mem h1 h2)
  have hyγ' : dist (γ (j.removeNth y)) (γ x) < ε := hyγ
  have hyj' : dist (y j) (γ x) < ε := hyj
  rw [Real.dist_eq, abs_lt] at hyγ' hyj'
  -- Rolle between the graph point and `y`
  have hg0 := graphAcc_eval_graph_eq_zero h hyU
  rw [Fin.insertNth_removeNth] at hg0
  have hEq : eval (Function.update y j (γ (j.removeNth y))) R =
      eval (Function.update y j (y j)) R := by
    rw [hg0, Function.update_eq_self, hy0]
  obtain ⟨τ, hτ1, hτ2, hτ0⟩ :=
    exists_between_eval_pderiv_eq_zero R y j (Ne.symm hyne) hEq
  have hlo : γ x - ε < min (γ (j.removeNth y)) (y j) :=
    lt_min (by linarith [hyγ'.1]) (by linarith [hyj'.1])
  have hhi : max (γ (j.removeNth y)) (y j) < γ x + ε :=
    max_lt (by linarith [hyγ'.2]) (by linarith [hyj'.2])
  refine ⟨Function.update y j τ, ?_, ?_, ?_, hτ0⟩
  · have hτball : τ ∈ Metric.ball (γ x) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hmem : (j.insertNth τ (j.removeNth y) : Fin (k + 1) → ℝ) ∈ V :=
      hTN (show (τ, j.removeNth y) ∈ T ×ˢ N from ⟨hball hτball, hyN⟩)
    rwa [Fin.insertNth_removeNth] at hmem
  · rw [Fin.removeNth_update]
    exact hyU
  · rw [Fin.removeNth_update, Function.update_self]
    intro hτeq
    rw [hτeq] at hτ1 hτ2
    have h3 : y j < γ (j.removeNth y) := by
      rcases min_lt_iff.mp hτ1 with h' | h'
      · exact absurd h' (lt_irrefl _)
      · exact h'
    have h4 : γ (j.removeNth y) < y j := by
      rcases lt_max_iff.mp hτ2 with h' | h'
      · exact absurd h' (lt_irrefl _)
      · exact h'
    exact lt_asymm h3 h4

private lemma graphAcc_iterate_pderiv {k : ℕ} {j : Fin (k + 1)} {U : Set (Fin k → ℝ)}
    {γ : (Fin k → ℝ) → ℝ} {R : MvPolynomial (Fin (k + 1)) ℝ} (hU : IsOpen U)
    (hγ : ContinuousOn γ U) (h : GraphAcc j U γ R) (m : ℕ) :
    GraphAcc j U γ ((pderiv j)^[m] R) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact graphAcc_pderiv hU hγ ih

private lemma eq_zero_of_graphAcc_of_pderiv_eq_zero {k : ℕ} {j : Fin (k + 1)}
    {U : Set (Fin k → ℝ)} {γ : (Fin k → ℝ) → ℝ} {G : MvPolynomial (Fin (k + 1)) ℝ}
    (hU : IsOpen U) (hne : U.Nonempty) (h : GraphAcc j U γ G) (hG : pderiv j G = 0) :
    G = 0 := by
  have hopen : IsOpen ((fun y : Fin (k + 1) → ℝ => j.removeNth y) ⁻¹' U) :=
    hU.preimage (continuous_removeNth_aux j)
  obtain ⟨x0, hx0⟩ := hne
  refine eq_zero_of_eval_eq_zero_of_isOpen hopen
    ⟨(j.insertNth (0 : ℝ) x0 : Fin (k + 1) → ℝ), ?_⟩ ?_
  · show j.removeNth (j.insertNth (0 : ℝ) x0 : Fin (k + 1) → ℝ) ∈ U
    rw [Fin.removeNth_insertNth]
    exact hx0
  · intro y hy
    have hy' : j.removeNth y ∈ U := hy
    have hg0 := graphAcc_eval_graph_eq_zero h hy'
    rw [Fin.insertNth_removeNth] at hg0
    have hd : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => eval (Function.update y j τ) G) 0 t := by
      intro t
      have ht := hasDerivAt_eval_update G y j t
      rwa [hG, map_zero] at ht
    have hconst := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) (y j) (γ (j.removeNth y))
    simp only [Function.update_eq_self] at hconst
    rw [hconst, hg0]

theorem exists_notMem_closure_of_disjoint_graph {k : ℕ} (j : Fin (k + 1))
    {U : Set (Fin k → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    {γ : (Fin k → ℝ) → ℝ} (hγ : ContinuousOn γ U) {E : Set (Fin (k + 1) → ℝ)}
    {P : MvPolynomial (Fin (k + 1)) ℝ} (hP : P ≠ 0) (hE : ∀ y ∈ E, eval y P = 0)
    (hdisj : ∀ y ∈ E, j.removeNth y ∈ U → y j ≠ γ (j.removeNth y)) :
    ∃ x ∈ U, (j.insertNth (γ x) x : Fin (k + 1) → ℝ) ∉ closure E := by
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hG, hG'⟩ := exists_iterate_pderiv_ne_zero hP j
  have hA : GraphAcc j U γ P := graphAcc_of_closure hU hE hdisj hcon
  exact hG (eq_zero_of_graphAcc_of_pderiv_eq_zero hU hne
    (graphAcc_iterate_pderiv hU hγ hA m) hG')

end PNTF.Semialgebraic
