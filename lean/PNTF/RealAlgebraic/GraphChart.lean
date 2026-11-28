import PNTF.RealAlgebraic.ZeroSets

/-!
# Smooth graph charts of the frontier of a regular open semialgebraic set

`GraphChart k M` presents a set `M ⊆ ℝ^(k+1)` inside a box as the graph of a smooth function over
a polynomial ball of a coordinate hyperplane. The main result `exists_graphChart` produces such a
chart for the frontier of a regular open set whose frontier lies (locally) in the zero set of a
nonzero polynomial: take a polynomial of minimal degree vanishing on a relatively open piece of the
frontier, a point where one of its partial derivatives does not vanish, and the implicit function
theorem; the frontier fills the whole graph because the complement of a proper closed subset of
the graph inside the box is connected.

FORMALIZATION NOTE: not statements of the paper; they replace the smooth-chart theorem of Nash
stratification in the selection of a good boundary point.
-/

noncomputable section

open MvPolynomial Set
open scoped ContDiff

namespace PNTF.Semialgebraic

/-! ### Coordinate helpers -/

section Helpers

variable {k : ℕ}

lemma gc_continuous_removeNth (j : Fin (k + 1)) :
    Continuous (fun y : Fin (k + 1) → ℝ => j.removeNth y) :=
  continuous_pi fun i => continuous_apply (j.succAbove i)

lemma gc_continuous_insertNth (j : Fin (k + 1)) :
    Continuous (fun v : (Fin k → ℝ) × ℝ => (j.insertNth v.2 v.1 : Fin (k + 1) → ℝ)) :=
  Continuous.finInsertNth j continuous_snd continuous_fst

lemma gc_isOpen_boxSet (j : Fin (k + 1)) (c : Fin k → ℝ) (r a b : ℝ) :
    IsOpen {y : Fin (k + 1) → ℝ | j.removeNth y ∈ sqBall c r ∧ y j ∈ Ioo a b} :=
  ((isOpen_sqBall c r).preimage (gc_continuous_removeNth j)).inter
    (isOpen_Ioo.preimage (continuous_apply j))

/-- A box neighbourhood of a point inside an open set. -/
lemma gc_exists_box_subset {W : Set (Fin (k + 1) → ℝ)} (hW : IsOpen W) (j : Fin (k + 1))
    {p : Fin (k + 1) → ℝ} (hp : p ∈ W) :
    ∃ r : ℝ, 0 < r ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ y : Fin (k + 1) → ℝ,
      j.removeNth y ∈ sqBall (j.removeNth p) r → y j ∈ Ioo (p j - ε) (p j + ε) → y ∈ W := by
  have hpre : IsOpen ((fun v : (Fin k → ℝ) × ℝ =>
      (j.insertNth v.2 v.1 : Fin (k + 1) → ℝ)) ⁻¹' W) := hW.preimage (gc_continuous_insertNth j)
  have hmem : (j.removeNth p, p j) ∈ (fun v : (Fin k → ℝ) × ℝ =>
      (j.insertNth v.2 v.1 : Fin (k + 1) → ℝ)) ⁻¹' W := by
    show (j.insertNth (p j) (j.removeNth p) : Fin (k + 1) → ℝ) ∈ W
    rw [Fin.insertNth_self_removeNth]
    exact hp
  obtain ⟨u, v, hu, hv, hpu, hpv, huv⟩ := isOpen_prod_iff.mp hpre _ _ hmem
  obtain ⟨r, hr, hru⟩ := exists_sqBall_subset hu hpu
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.mp hv _ hpv
  refine ⟨r, hr, ε, hε, fun y hy1 hy2 => ?_⟩
  have hyv : y j ∈ v := hεv (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy2.1, hy2.2])
  have h2 : (j.insertNth (y j) (j.removeNth y) : Fin (k + 1) → ℝ) ∈ W :=
    huv (Set.mk_mem_prod (hru hy1) hyv)
  rwa [Fin.insertNth_self_removeNth] at h2

lemma gc_contDiff_insertNth_zero (j : Fin (k + 1)) :
    ContDiff ℝ ∞ (fun x : Fin k → ℝ => (j.insertNth (0 : ℝ) x : Fin (k + 1) → ℝ)) := by
  refine contDiff_pi.2 fun i => ?_
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i', rfl⟩
  · simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin k → ℝ => (0 : ℝ)))
  · simpa using contDiff_apply ℝ (fun _ : Fin k => ℝ) i'

end Helpers

/-- A presentation of `M ⊆ ℝ^(k+1)` inside the box
`{y | removeNth j y ∈ sqBall c r, y j ∈ (a, b)}` as the graph of a smooth function `γ` of the other
coordinates. -/
structure GraphChart (k : ℕ) (M : Set (Fin (k + 1) → ℝ)) where
  /-- The coordinate in which `M` is a graph. -/
  j : Fin (k + 1)
  /-- The centre of the base ball. -/
  c : Fin k → ℝ
  /-- The squared radius of the base ball. -/
  r : ℝ
  /-- The lower end of the height interval. -/
  a : ℝ
  /-- The upper end of the height interval. -/
  b : ℝ
  /-- The height function. -/
  γ : (Fin k → ℝ) → ℝ
  r_pos : 0 < r
  smooth : ContDiffOn ℝ ∞ γ (sqBall c r)
  mem_Ioo : ∀ x ∈ sqBall c r, γ x ∈ Ioo a b
  mem_iff : ∀ y : Fin (k + 1) → ℝ, j.removeNth y ∈ sqBall c r → y j ∈ Ioo a b →
    (y ∈ M ↔ y j = γ (j.removeNth y))

namespace GraphChart

variable {k : ℕ} {M : Set (Fin (k + 1) → ℝ)} (ch : GraphChart k M)

/-- The base ball. -/
def U : Set (Fin k → ℝ) := sqBall ch.c ch.r

/-- The box in which `M` is presented as a graph. -/
def box : Set (Fin (k + 1) → ℝ) := {y | ch.j.removeNth y ∈ sqBall ch.c ch.r ∧ y ch.j ∈ Ioo ch.a ch.b}

/-- The parametrization `x ↦ (x, γ x)` of the graph. -/
def φ (x : Fin k → ℝ) : Fin (k + 1) → ℝ := ch.j.insertNth (ch.γ x) x

lemma isOpen_U : IsOpen ch.U := isOpen_sqBall _ _

lemma c_mem_U : ch.c ∈ ch.U := mem_sqBall_self ch.r_pos

lemma isSemialgebraic_U : IsSemialgebraic ch.U := isSemialgebraic_sqBall _ _

lemma isOpen_box : IsOpen ch.box := gc_isOpen_boxSet _ _ _ _ _

lemma isSemialgebraic_box : IsSemialgebraic ch.box := by
  have h1 : IsSemialgebraic (polyMap (fun i : Fin k =>
      (X (ch.j.succAbove i) : MvPolynomial (Fin (k + 1)) ℝ)) ⁻¹' sqBall ch.c ch.r) :=
    (isSemialgebraic_sqBall ch.c ch.r).preimage_polyMap _
  have h2 : IsSemialgebraic {y : Fin (k + 1) → ℝ | 0 < eval y (X ch.j - C ch.a)} :=
    IsSemialgebraic.posSet _
  have h3 : IsSemialgebraic {y : Fin (k + 1) → ℝ | 0 < eval y (C ch.b - X ch.j)} :=
    IsSemialgebraic.posSet _
  convert (h1.inter h2).inter h3 using 1
  ext y
  have hpm : polyMap (fun i : Fin k =>
      (X (ch.j.succAbove i) : MvPolynomial (Fin (k + 1)) ℝ)) y = ch.j.removeNth y := by
    funext i
    simp [polyMap, Fin.removeNth]
  simp only [box, mem_ofPred_eq, mem_inter_iff, mem_preimage, hpm, Set.mem_Ioo, eval_sub, eval_X,
    eval_C, sub_pos]
  tauto

@[simp] lemma removeNth_φ (x : Fin k → ℝ) : ch.j.removeNth (ch.φ x) = x := by
  simp [φ]

@[simp] lemma φ_apply_j (x : Fin k → ℝ) : ch.φ x ch.j = ch.γ x := by
  simp [φ]

lemma φ_mem_box {x : Fin k → ℝ} (hx : x ∈ ch.U) : ch.φ x ∈ ch.box :=
  ⟨by rw [removeNth_φ]; exact hx, by rw [φ_apply_j]; exact ch.mem_Ioo x hx⟩

lemma φ_mem {x : Fin k → ℝ} (hx : x ∈ ch.U) : ch.φ x ∈ M :=
  (ch.mem_iff (ch.φ x) (by rw [removeNth_φ]; exact hx)
    (by rw [φ_apply_j]; exact ch.mem_Ioo x hx)).mpr (by rw [φ_apply_j, removeNth_φ])

/-- A point of the box lies in `M` iff it is on the graph. -/
lemma mem_iff_eq_φ {y : Fin (k + 1) → ℝ} (hy : y ∈ ch.box) :
    y ∈ M ↔ y = ch.φ (ch.j.removeNth y) := by
  rw [ch.mem_iff y hy.1 hy.2]
  unfold φ
  rw [Fin.eq_insertNth_iff]
  exact ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩

lemma image_φ : ch.φ '' ch.U = M ∩ ch.box := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨ch.φ_mem hx, ch.φ_mem_box hx⟩
  · rintro ⟨hyM, hyB⟩
    exact ⟨ch.j.removeNth y, hyB.1, ((ch.mem_iff_eq_φ hyB).mp hyM).symm⟩

lemma contDiffOn_φ : ContDiffOn ℝ ∞ ch.φ ch.U := by
  refine contDiffOn_pi.2 fun i => ?_
  rcases Fin.eq_self_or_eq_succAbove ch.j i with hi | ⟨i', hi⟩
  · have h : (fun x => ch.φ x i) = ch.γ := by
      funext x
      rw [hi, φ_apply_j]
    rw [h]
    exact ch.smooth
  · have h : (fun x => ch.φ x i) = fun x : Fin k → ℝ => x i' := by
      funext x
      rw [hi]
      simp [φ]
    rw [h]
    exact (contDiff_apply ℝ (fun _ : Fin k => ℝ) i').contDiffOn

lemma continuousOn_γ : ContinuousOn ch.γ ch.U := ch.smooth.continuousOn

/-- Removing a coordinate is a smooth (linear) map. -/
lemma contDiff_removeNth (j : Fin (k + 1)) :
    ContDiff ℝ ∞ (fun y : Fin (k + 1) → ℝ => j.removeNth y) :=
  contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ : Fin (k + 1) => ℝ) (j.succAbove i)

/-- Shrinking a graph chart around a point of the graph into a given open set. -/
theorem exists_restrict {x₀ : Fin k → ℝ} (hx₀ : x₀ ∈ ch.U) {O : Set (Fin (k + 1) → ℝ)}
    (hO : IsOpen O) (h : ch.φ x₀ ∈ O) :
    ∃ ch' : GraphChart k M, ch'.j = ch.j ∧ ch'.γ = ch.γ ∧ ch'.c = x₀ ∧ ch'.U ⊆ ch.U ∧
      ch'.box ⊆ O ∧ ch'.box ⊆ ch.box := by
  have hW : IsOpen (O ∩ ch.box) := hO.inter ch.isOpen_box
  have hpW : ch.φ x₀ ∈ O ∩ ch.box := ⟨h, ch.φ_mem_box hx₀⟩
  obtain ⟨r₁, hr₁, ε, hε, hbox⟩ := gc_exists_box_subset hW ch.j hpW
  simp only [removeNth_φ, φ_apply_j] at hbox
  have hV : IsOpen (ch.U ∩ ch.γ ⁻¹' Ioo (ch.γ x₀ - ε) (ch.γ x₀ + ε)) :=
    ch.continuousOn_γ.isOpen_inter_preimage ch.isOpen_U isOpen_Ioo
  have hx₀V : x₀ ∈ ch.U ∩ ch.γ ⁻¹' Ioo (ch.γ x₀ - ε) (ch.γ x₀ + ε) :=
    ⟨hx₀, by rw [mem_preimage, Set.mem_Ioo]; constructor <;> linarith⟩
  obtain ⟨r₂, hr₂, hr₂V⟩ := exists_sqBall_subset hV hx₀V
  have hsub1 : sqBall x₀ (min r₁ r₂) ⊆ sqBall x₀ r₁ := sqBall_subset_sqBall (min_le_left _ _)
  have hsub2 : sqBall x₀ (min r₁ r₂) ⊆ sqBall x₀ r₂ := sqBall_subset_sqBall (min_le_right _ _)
  refine ⟨⟨ch.j, x₀, min r₁ r₂, ch.γ x₀ - ε, ch.γ x₀ + ε, ch.γ, lt_min hr₁ hr₂,
    ch.smooth.mono fun x hx => (hr₂V (hsub2 hx)).1, fun x hx => (hr₂V (hsub2 hx)).2,
    fun y hy1 hy2 => ch.mem_iff y (hbox y (hsub1 hy1) hy2).2.1 (hbox y (hsub1 hy1) hy2).2.2⟩,
    rfl, rfl, rfl, fun x hx => (hr₂V (hsub2 hx)).1, fun y hy => (hbox y (hsub1 hy.1) hy.2).1,
    fun y hy => (hbox y (hsub1 hy.1) hy.2).2⟩

/-- Restricting a graph chart to a smaller ball. -/
theorem exists_restrict_ball {x₀ : Fin k → ℝ} {ε : ℝ} (hε : 0 < ε) (h : sqBall x₀ ε ⊆ ch.U) :
    ∃ ch' : GraphChart k M, ch'.j = ch.j ∧ ch'.γ = ch.γ ∧ ch'.c = x₀ ∧ ch'.r = ε ∧
      ch'.box ⊆ ch.box :=
  ⟨⟨ch.j, x₀, ε, ch.a, ch.b, ch.γ, hε, ch.smooth.mono h, fun x hx => ch.mem_Ioo x (h hx),
    fun y hy1 hy2 => ch.mem_iff y (h hy1) hy2⟩, rfl, rfl, rfl, rfl, fun _ hy => ⟨h hy.1, hy.2⟩⟩

end GraphChart

/-! ### The implicit function theorem in one coordinate -/

section Implicit

variable {k : ℕ}

/-- Replace the `j`-th coordinate of `y` by the value of `R` at `y`. -/
def gcH (R : MvPolynomial (Fin (k + 1)) ℝ) (j : Fin (k + 1)) (y : Fin (k + 1) → ℝ) :
    Fin (k + 1) → ℝ := y + (eval y R - y j) • Pi.single j (1 : ℝ)

lemma gcH_apply_self (R : MvPolynomial (Fin (k + 1)) ℝ) (j : Fin (k + 1))
    (y : Fin (k + 1) → ℝ) : gcH R j y j = eval y R := by
  simp [gcH]

lemma gcH_apply_succAbove (R : MvPolynomial (Fin (k + 1)) ℝ) (j : Fin (k + 1))
    (y : Fin (k + 1) → ℝ) (i : Fin k) : gcH R j y (j.succAbove i) = y (j.succAbove i) := by
  simp [gcH]

lemma gcH_eq_insertNth (R : MvPolynomial (Fin (k + 1)) ℝ) (j : Fin (k + 1))
    (y : Fin (k + 1) → ℝ) : gcH R j y = j.insertNth (eval y R) (j.removeNth y) := by
  rw [Fin.eq_insertNth_iff]
  exact ⟨gcH_apply_self R j y, funext fun i => gcH_apply_succAbove R j y i⟩

lemma contDiff_gcH (R : MvPolynomial (Fin (k + 1)) ℝ) (j : Fin (k + 1)) :
    ContDiff ℝ ∞ (gcH R j) := by
  show ContDiff ℝ ∞ (fun y : Fin (k + 1) → ℝ => y + (eval y R - y j) • Pi.single j (1 : ℝ))
  exact contDiff_id.add (((contDiff_eval R).sub
    (contDiff_apply ℝ (fun _ : Fin (k + 1) => ℝ) j)).smul contDiff_const)

lemma gc_hasFDerivAt_eval (R : MvPolynomial (Fin (k + 1)) ℝ) (y : Fin (k + 1) → ℝ) :
    HasFDerivAt (fun z : Fin (k + 1) → ℝ => eval z R)
      (fderiv ℝ (fun z : Fin (k + 1) → ℝ => eval z R) y) y :=
  ((contDiff_eval R).differentiable (by simp) y).hasFDerivAt

/-- The Fréchet derivative of a polynomial function in the `j`-th direction is `pderiv j`. -/
lemma gc_fderiv_single (R : MvPolynomial (Fin (k + 1)) ℝ) (j : Fin (k + 1))
    (y : Fin (k + 1) → ℝ) :
    fderiv ℝ (fun z : Fin (k + 1) → ℝ => eval z R) y (Pi.single j 1) = eval y (pderiv j R) := by
  have hR : HasFDerivAt (fun z : Fin (k + 1) → ℝ => eval z R)
      (fderiv ℝ (fun z : Fin (k + 1) → ℝ => eval z R) y) (Function.update y j (y j)) := by
    rw [Function.update_eq_self]
    exact gc_hasFDerivAt_eval R y
  have h1 := hR.comp_hasDerivAt (y j) (hasDerivAt_update y j (y j))
  have h2 := hasDerivAt_eval_update R y j (y j)
  rw [Function.update_eq_self] at h2
  exact h1.unique h2

/-- The derivative of `gcH R j` at a point where `pderiv j R` does not vanish is invertible. -/
lemma gc_exists_equiv_hasFDerivAt (R : MvPolynomial (Fin (k + 1)) ℝ) (j : Fin (k + 1))
    (y : Fin (k + 1) → ℝ) (hc : eval y (pderiv j R) ≠ 0) :
    ∃ D : (Fin (k + 1) → ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ),
      HasFDerivAt (gcH R j) (D : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ)) y := by
  obtain ⟨R', hR, hc'⟩ : ∃ R' : (Fin (k + 1) → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun z : Fin (k + 1) → ℝ => eval z R) R' y ∧
      R' (Pi.single j 1) = eval y (pderiv j R) :=
    ⟨_, gc_hasFDerivAt_eval R y, gc_fderiv_single R j y⟩
  obtain ⟨L, hL, hLv⟩ : ∃ L : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ),
      HasFDerivAt (gcH R j) L y ∧
      ∀ v : Fin (k + 1) → ℝ, L v = v + (R' v - v j) • Pi.single j (1 : ℝ) := by
    refine ⟨ContinuousLinearMap.id ℝ _ +
      (R' - ContinuousLinearMap.proj j).smulRight (Pi.single j (1 : ℝ)), ?_, fun v => ?_⟩
    · have h1 : HasFDerivAt (fun z : Fin (k + 1) → ℝ => eval z R - z j)
          (R' - ContinuousLinearMap.proj j) y := hR.sub (hasFDerivAt_apply j y)
      exact (hasFDerivAt_id y).add (h1.smul_const (Pi.single j (1 : ℝ) : Fin (k + 1) → ℝ))
    · simp
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hLv] at hv
    have hne : ∀ i : Fin k, v (j.succAbove i) = 0 := fun i => by
      have := congrFun hv (j.succAbove i)
      simpa [Pi.single_eq_of_ne (Fin.succAbove_ne j i)] using this
    have hvj : v = v j • Pi.single j (1 : ℝ) := by
      funext i
      rcases Fin.eq_self_or_eq_succAbove j i with hi | ⟨i', hi⟩
      · rw [hi]
        simp
      · rw [hi]
        simp [hne i']
    have hRv : R' v = 0 := by
      have := congrFun hv j
      simpa using this
    have h3 : v j * eval y (pderiv j R) = 0 := by
      have h4 : R' (v j • Pi.single j (1 : ℝ)) = v j * eval y (pderiv j R) := by
        rw [map_smul, hc', smul_eq_mul]
      rw [← h4, ← hvj, hRv]
    have hvj0 : v j = 0 := (mul_eq_zero.mp h3).resolve_right hc
    rw [hvj, hvj0, zero_smul]
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective
      (f := (L : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ)))).mp hinj
  refine ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), ?_⟩
  rw [ContinuousLinearEquiv.coe_ofBijective]
  exact hL

/-- **Implicit function theorem for a polynomial in one coordinate.** Near a zero `p` of `R` where
`pderiv j R` does not vanish, inside a box around `p` contained in a given open set, the zero set
of `R` is the graph of a smooth function of the other coordinates. -/
theorem gc_exists_implicit (R : MvPolynomial (Fin (k + 1)) ℝ) (j : Fin (k + 1))
    (p : Fin (k + 1) → ℝ) (hp : eval p R = 0) (hp' : eval p (pderiv j R) ≠ 0)
    {W : Set (Fin (k + 1) → ℝ)} (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ (r a b : ℝ) (γ : (Fin k → ℝ) → ℝ), 0 < r ∧
      ContDiffOn ℝ ∞ γ (sqBall (j.removeNth p) r) ∧
      (∀ x ∈ sqBall (j.removeNth p) r, γ x ∈ Ioo a b) ∧ p j ∈ Ioo a b ∧
      ∀ y : Fin (k + 1) → ℝ, j.removeNth y ∈ sqBall (j.removeNth p) r → y j ∈ Ioo a b →
        (y ∈ W ∧ (eval y R = 0 ↔ y j = γ (j.removeNth y))) := by
  obtain ⟨D, hD⟩ := gc_exists_equiv_hasFDerivAt R j p hp'
  have hH : ContDiff ℝ ∞ (gcH R j) := contDiff_gcH R j
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨e, he_fun, hpS⟩ : ∃ e : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ),
      (e : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) = gcH R j ∧ p ∈ e.source :=
    ⟨hH.contDiffAt.toOpenPartialHomeomorph (gcH R j) hD hn, rfl,
      hH.contDiffAt.mem_toOpenPartialHomeomorph_source hD hn⟩
  have he_coe : ∀ y, e y = j.insertNth (eval y R) (j.removeNth y) := fun y => by
    rw [he_fun, gcH_eq_insertNth]
  have hW₁ : IsOpen (W ∩ e.source ∩ {y | eval y (pderiv j R) ≠ 0}) :=
    (hW.inter e.open_source).inter
      (isOpen_ne_fun (contDiff_eval (pderiv j R)).continuous continuous_const)
  obtain ⟨r₁, hr₁, ε, hε, hbox⟩ := gc_exists_box_subset hW₁ j (p := p) ⟨⟨hpW, hpS⟩, hp'⟩
  have hT : IsOpen (e.target ∩
      e.symm ⁻¹' {y : Fin (k + 1) → ℝ | y j ∈ Ioo (p j - ε) (p j + ε)}) :=
    e.isOpen_inter_preimage_symm (isOpen_Ioo.preimage (continuous_apply j))
  have hins : Continuous (fun x : Fin k → ℝ => (j.insertNth (0 : ℝ) x : Fin (k + 1) → ℝ)) :=
    (gc_contDiff_insertNth_zero j).continuous
  have hz₀ : (j.insertNth (0 : ℝ) (j.removeNth p) : Fin (k + 1) → ℝ) = e p := by
    rw [he_coe, hp]
  have hmem : (j.insertNth (0 : ℝ) (j.removeNth p) : Fin (k + 1) → ℝ) ∈ e.target ∩
      e.symm ⁻¹' {y : Fin (k + 1) → ℝ | y j ∈ Ioo (p j - ε) (p j + ε)} := by
    rw [hz₀]
    refine ⟨e.map_source hpS, ?_⟩
    show e.symm (e p) j ∈ Ioo (p j - ε) (p j + ε)
    rw [e.left_inv hpS]
    constructor <;> linarith
  obtain ⟨r₂, hr₂, hball⟩ :=
    exists_sqBall_subset (hT.preimage hins) (c := j.removeNth p) hmem
  -- the properties of the candidate point over `x`
  have key : ∀ x ∈ sqBall (j.removeNth p) (min r₁ r₂),
      (j.insertNth (0 : ℝ) x : Fin (k + 1) → ℝ) ∈ e.target ∧
      e.symm (j.insertNth (0 : ℝ) x) j ∈ Ioo (p j - ε) (p j + ε) ∧
      j.removeNth (e.symm (j.insertNth (0 : ℝ) x)) = x ∧
      eval (e.symm (j.insertNth (0 : ℝ) x)) R = 0 ∧
      e.symm (j.insertNth (0 : ℝ) x) ∈ W ∩ e.source ∩ {y | eval y (pderiv j R) ≠ 0} := by
    intro x hx
    have h2 := hball (sqBall_subset_sqBall (min_le_right _ _) hx)
    have hzT : (j.insertNth (0 : ℝ) x : Fin (k + 1) → ℝ) ∈ e.target := h2.1
    have hw : e.symm (j.insertNth (0 : ℝ) x) j ∈ Ioo (p j - ε) (p j + ε) := h2.2
    have hew := e.right_inv hzT
    rw [he_coe, Fin.insertNth_inj] at hew
    refine ⟨hzT, hw, hew.2, hew.1, ?_⟩
    exact hbox _ (by rw [hew.2]; exact sqBall_subset_sqBall (min_le_left _ _) hx) hw
  refine ⟨min r₁ r₂, p j - ε, p j + ε, fun x => e.symm (j.insertNth (0 : ℝ) x) j,
    lt_min hr₁ hr₂, ?_, fun x hx => (key x hx).2.1, by constructor <;> linarith, ?_⟩
  · intro x hx
    obtain ⟨hzT, hw, hrem, hev, hW1⟩ := key x hx
    obtain ⟨D', hD'⟩ := gc_exists_equiv_hasFDerivAt R j _ hW1.2
    have hD'' : HasFDerivAt (e : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
        (D' : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ))
        (e.symm (j.insertNth (0 : ℝ) x)) := by
      rw [he_fun]
      exact hD'
    have hHe : ContDiffAt ℝ ∞ (e : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
        (e.symm (j.insertNth (0 : ℝ) x)) := by
      rw [he_fun]
      exact hH.contDiffAt
    have hsymm : ContDiffAt ℝ ∞ e.symm (j.insertNth (0 : ℝ) x : Fin (k + 1) → ℝ) :=
      e.contDiffAt_symm hzT hD'' hHe
    have hcomp : ContDiffAt ℝ ∞
        (fun x : Fin k → ℝ => e.symm (j.insertNth (0 : ℝ) x : Fin (k + 1) → ℝ)) x :=
      hsymm.comp x (gc_contDiff_insertNth_zero j).contDiffAt
    exact ((contDiffAt_pi.mp hcomp) j).contDiffWithinAt
  · intro y hy1 hy2
    have hyW := hbox y (sqBall_subset_sqBall (min_le_left _ _) hy1) hy2
    obtain ⟨hzT, hw, hrem, hev, hW1⟩ := key _ hy1
    refine ⟨hyW.1.1, fun hy0 => ?_, fun hyj => ?_⟩
    · have hey : e y = j.insertNth (0 : ℝ) (j.removeNth y) := by
        rw [he_coe, hy0]
      show y j = e.symm (j.insertNth (0 : ℝ) (j.removeNth y)) j
      rw [← hey, e.left_inv hyW.1.2]
    · have hyj' : y j = e.symm (j.insertNth (0 : ℝ) (j.removeNth y)) j := hyj
      have h1 := Fin.insertNth_self_removeNth j (e.symm (j.insertNth (0 : ℝ) (j.removeNth y)))
      rw [hrem, ← hyj', Fin.insertNth_self_removeNth] at h1
      rw [← h1] at hev
      exact hev

end Implicit

/-! ### The frontier fills the graph -/

section Frontier

/-- If an open set `B` meeting the frontier of a regular open set `Ω` is covered by a set `G` and
two preconnected sets disjoint from the frontier, both accumulating at every point of `G`, then
`G` is contained in the frontier. -/
lemma gc_subset_frontier {X : Type*} [TopologicalSpace X] {Ω B G Bp Bm : Set X}
    (hΩ : IsOpen Ω) (hreg : interior (closure Ω) = Ω) (hB : IsOpen B)
    (hcov : B ⊆ G ∪ Bp ∪ Bm) (hBp : IsPreconnected Bp) (hBm : IsPreconnected Bm)
    (hBpM : Disjoint Bp (frontier Ω)) (hBmM : Disjoint Bm (frontier Ω))
    (hGp : G ⊆ closure Bp) (hGm : G ⊆ closure Bm) {p : X} (hpB : p ∈ B)
    (hpM : p ∈ frontier Ω) : G ⊆ frontier Ω := by
  have hfr : frontier Ω = closure Ω \ Ω := hΩ.frontier_eq
  have key : ∀ S : Set X, IsPreconnected S → Disjoint S (frontier Ω) →
      S ⊆ Ω ∨ S ⊆ (closure Ω)ᶜ := by
    intro S hS hSd
    refine hS.subset_or_subset hΩ isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) fun y hy => ?_
    by_cases hyc : y ∈ closure Ω
    · refine Or.inl (by_contra fun hyΩ => ?_)
      exact Set.disjoint_left.mp hSd hy (by rw [hfr]; exact ⟨hyc, hyΩ⟩)
    · exact Or.inr hyc
  have hpM' : p ∈ closure Ω \ Ω := by rwa [hfr] at hpM
  obtain ⟨hpc, hpΩ⟩ := hpM'
  rcases key Bp hBp hBpM with hp | hp <;> rcases key Bm hBm hBmM with hm | hm
  · exfalso
    have h1 : B ⊆ closure Ω := by
      intro y hy
      rcases hcov hy with (hG | h) | h
      · exact closure_mono hp (hGp hG)
      · exact subset_closure (hp h)
      · exact subset_closure (hm h)
    have h2 : B ⊆ interior (closure Ω) := interior_maximal h1 hB
    rw [hreg] at h2
    exact hpΩ (h2 hpB)
  · intro g hg
    rw [hfr]
    refine ⟨closure_mono hp (hGp hg), fun hgΩ => ?_⟩
    obtain ⟨y, hyΩ, hym⟩ := mem_closure_iff.mp (hGm hg) Ω hΩ hgΩ
    exact hm hym (subset_closure hyΩ)
  · intro g hg
    rw [hfr]
    refine ⟨closure_mono hm (hGm hg), fun hgΩ => ?_⟩
    obtain ⟨y, hyΩ, hyp⟩ := mem_closure_iff.mp (hGp hg) Ω hΩ hgΩ
    exact hp hyp (subset_closure hyΩ)
  · exfalso
    obtain ⟨y, hyB, hyΩ⟩ := mem_closure_iff.mp hpc B hB hpB
    rcases hcov hyB with (hG | h) | h
    · obtain ⟨y', hy'Ω, hy'p⟩ := mem_closure_iff.mp (hGp hG) Ω hΩ hyΩ
      exact hp hy'p (subset_closure hy'Ω)
    · exact hp h (subset_closure hyΩ)
    · exact hm h (subset_closure hyΩ)

variable {k : ℕ}

/-- The region strictly between the graphs of `f` and `g` over `U`, in the `j`-th coordinate. -/
def gcBetween (j : Fin (k + 1)) (U : Set (Fin k → ℝ)) (f g : (Fin k → ℝ) → ℝ) :
    Set (Fin (k + 1) → ℝ) :=
  {y | j.removeNth y ∈ U ∧ f (j.removeNth y) < y j ∧ y j < g (j.removeNth y)}

lemma mem_gcBetween {j : Fin (k + 1)} {U : Set (Fin k → ℝ)} {f g : (Fin k → ℝ) → ℝ}
    {y : Fin (k + 1) → ℝ} :
    y ∈ gcBetween j U f g ↔
      j.removeNth y ∈ U ∧ f (j.removeNth y) < y j ∧ y j < g (j.removeNth y) := Iff.rfl

lemma gc_isPreconnected_between {U : Set (Fin k → ℝ)} (hU : IsPreconnected U)
    {f g : (Fin k → ℝ) → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfg : ∀ x ∈ U, f x < g x) (j : Fin (k + 1)) : IsPreconnected (gcBetween j U f g) := by
  have h1 : IsPreconnected (U ×ˢ Ioo (0 : ℝ) 1) := hU.prod isPreconnected_Ioo
  have hf' : ContinuousOn (fun v : (Fin k → ℝ) × ℝ => f v.1) (U ×ˢ Ioo (0 : ℝ) 1) :=
    hf.comp continuousOn_fst fun v hv => hv.1
  have hg' : ContinuousOn (fun v : (Fin k → ℝ) × ℝ => g v.1) (U ×ˢ Ioo (0 : ℝ) 1) :=
    hg.comp continuousOn_fst fun v hv => hv.1
  have hΦ : ContinuousOn (fun v : (Fin k → ℝ) × ℝ =>
      (j.insertNth (f v.1 + v.2 * (g v.1 - f v.1)) v.1 : Fin (k + 1) → ℝ))
      (U ×ˢ Ioo (0 : ℝ) 1) :=
    ContinuousOn.finInsertNth j (hf'.add (continuousOn_snd.mul (hg'.sub hf'))) continuousOn_fst
  have himg := h1.image _ hΦ
  convert himg using 1
  ext y
  simp only [mem_gcBetween, mem_image, mem_prod, Set.mem_Ioo, Prod.exists]
  constructor
  · rintro ⟨hx, h1, h2⟩
    have hpos : 0 < g (j.removeNth y) - f (j.removeNth y) := by linarith
    have hval : f (j.removeNth y) + (y j - f (j.removeNth y)) /
        (g (j.removeNth y) - f (j.removeNth y)) * (g (j.removeNth y) - f (j.removeNth y)) =
        y j := by
      rw [div_mul_cancel₀ _ hpos.ne']
      ring
    refine ⟨j.removeNth y, (y j - f (j.removeNth y)) / (g (j.removeNth y) - f (j.removeNth y)),
      ⟨hx, div_pos (by linarith) hpos, (div_lt_one hpos).mpr (by linarith)⟩, ?_⟩
    rw [hval, Fin.insertNth_self_removeNth]
  · rintro ⟨x, τ, ⟨hx, hτ0, hτ1⟩, rfl⟩
    have hpos := hfg x hx
    simp only [Fin.removeNth_insertNth, Fin.insertNth_apply_same]
    have h3 := mul_pos hτ0 (sub_pos.mpr hpos)
    have h4 := mul_pos (sub_pos.mpr hτ1) (sub_pos.mpr hpos)
    refine ⟨hx, by linarith, by nlinarith⟩

/-- A point of the lower graph is a limit of points of the region between the graphs. -/
lemma gc_mem_closure_between_of_eq_left {U : Set (Fin k → ℝ)} {f g : (Fin k → ℝ) → ℝ}
    (j : Fin (k + 1)) {y : Fin (k + 1) → ℝ} (hy : j.removeNth y ∈ U)
    (hyf : y j = f (j.removeNth y)) (hfg : f (j.removeNth y) < g (j.removeNth y)) :
    y ∈ closure (gcBetween j U f g) := by
  have hcont : Continuous (fun s : ℝ => (j.insertNth s (j.removeNth y) : Fin (k + 1) → ℝ)) :=
    Continuous.finInsertNth j continuous_id continuous_const
  have hcl : y j ∈ closure (Ioo (f (j.removeNth y)) (g (j.removeNth y))) := by
    rw [closure_Ioo hfg.ne, hyf]
    exact left_mem_Icc.mpr hfg.le
  have hmaps : MapsTo (fun s : ℝ => (j.insertNth s (j.removeNth y) : Fin (k + 1) → ℝ))
      (Ioo (f (j.removeNth y)) (g (j.removeNth y))) (gcBetween j U f g) := by
    intro s hs
    simp only [mem_gcBetween, Fin.removeNth_insertNth, Fin.insertNth_apply_same]
    exact ⟨hy, hs.1, hs.2⟩
  have h := map_mem_closure hcont hcl hmaps
  simp only [Fin.insertNth_self_removeNth] at h
  exact h

/-- A point of the upper graph is a limit of points of the region between the graphs. -/
lemma gc_mem_closure_between_of_eq_right {U : Set (Fin k → ℝ)} {f g : (Fin k → ℝ) → ℝ}
    (j : Fin (k + 1)) {y : Fin (k + 1) → ℝ} (hy : j.removeNth y ∈ U)
    (hyg : y j = g (j.removeNth y)) (hfg : f (j.removeNth y) < g (j.removeNth y)) :
    y ∈ closure (gcBetween j U f g) := by
  have hcont : Continuous (fun s : ℝ => (j.insertNth s (j.removeNth y) : Fin (k + 1) → ℝ)) :=
    Continuous.finInsertNth j continuous_id continuous_const
  have hcl : y j ∈ closure (Ioo (f (j.removeNth y)) (g (j.removeNth y))) := by
    rw [closure_Ioo hfg.ne, hyg]
    exact right_mem_Icc.mpr hfg.le
  have hmaps : MapsTo (fun s : ℝ => (j.insertNth s (j.removeNth y) : Fin (k + 1) → ℝ))
      (Ioo (f (j.removeNth y)) (g (j.removeNth y))) (gcBetween j U f g) := by
    intro s hs
    simp only [mem_gcBetween, Fin.removeNth_insertNth, Fin.insertNth_apply_same]
    exact ⟨hy, hs.1, hs.2⟩
  have h := map_mem_closure hcont hcl hmaps
  simp only [Fin.insertNth_self_removeNth] at h
  exact h

/-- If the frontier of a regular open set lies, inside a box which it meets, in the graph of a
continuous function, then it fills the whole graph. -/
theorem gc_mem_frontier_iff {Ω : Set (Fin (k + 1) → ℝ)} (hΩ : IsOpen Ω)
    (hreg : interior (closure Ω) = Ω) (j : Fin (k + 1)) {c : Fin k → ℝ} {r a b : ℝ}
    {γ : (Fin k → ℝ) → ℝ} (hγ : ContinuousOn γ (sqBall c r))
    (hIoo : ∀ x ∈ sqBall c r, γ x ∈ Ioo a b)
    (hsub : ∀ y : Fin (k + 1) → ℝ, j.removeNth y ∈ sqBall c r → y j ∈ Ioo a b →
      y ∈ frontier Ω → y j = γ (j.removeNth y))
    {p : Fin (k + 1) → ℝ} (hpM : p ∈ frontier Ω) (hpc : j.removeNth p ∈ sqBall c r)
    (hpj : p j ∈ Ioo a b) :
    ∀ y : Fin (k + 1) → ℝ, j.removeNth y ∈ sqBall c r → y j ∈ Ioo a b →
      (y ∈ frontier Ω ↔ y j = γ (j.removeNth y)) := by
  intro y hy1 hy2
  refine ⟨hsub y hy1 hy2, fun hyj => ?_⟩
  have hU : IsPreconnected (sqBall c r) := (convex_sqBall c r).isPreconnected
  have hBp : IsPreconnected (gcBetween j (sqBall c r) γ fun _ => b) :=
    gc_isPreconnected_between hU hγ continuousOn_const (fun x hx => (hIoo x hx).2) j
  have hBm : IsPreconnected (gcBetween j (sqBall c r) (fun _ => a) γ) :=
    gc_isPreconnected_between hU continuousOn_const hγ (fun x hx => (hIoo x hx).1) j
  have hG : {z : Fin (k + 1) → ℝ | j.removeNth z ∈ sqBall c r ∧ z j = γ (j.removeNth z)} ⊆
      frontier Ω := by
    refine gc_subset_frontier hΩ hreg (gc_isOpen_boxSet j c r a b) ?_ hBp hBm ?_ ?_ ?_ ?_
      (show p ∈ {y : Fin (k + 1) → ℝ | j.removeNth y ∈ sqBall c r ∧ y j ∈ Ioo a b} from
        ⟨hpc, hpj⟩) hpM
    · rintro z ⟨hz1, hz2⟩
      rcases lt_trichotomy (z j) (γ (j.removeNth z)) with h | h | h
      · exact Or.inr ⟨hz1, hz2.1, h⟩
      · exact Or.inl (Or.inl ⟨hz1, h⟩)
      · exact Or.inl (Or.inr ⟨hz1, h, hz2.2⟩)
    · refine Set.disjoint_left.mpr fun z hz hzM => ?_
      obtain ⟨hz1, hz2, hz3⟩ := hz
      have hz3' : z j < b := hz3
      have := hsub z hz1 ⟨(hIoo _ hz1).1.trans hz2, hz3'⟩ hzM
      linarith
    · refine Set.disjoint_left.mpr fun z hz hzM => ?_
      obtain ⟨hz1, hz2, hz3⟩ := hz
      have hz2' : a < z j := hz2
      have := hsub z hz1 ⟨hz2', hz3.trans (hIoo _ hz1).2⟩ hzM
      linarith
    · rintro z ⟨hz1, hz2⟩
      exact gc_mem_closure_between_of_eq_left j hz1 hz2 (hIoo _ hz1).2
    · rintro z ⟨hz1, hz2⟩
      exact gc_mem_closure_between_of_eq_right j hz1 hz2 (hIoo _ hz1).1
  exact hG ⟨hy1, hyj⟩

end Frontier

/-- **A smooth graph chart of the frontier of a regular open set.** If the frontier of a regular
open set `Ω` meets an open set `O` and, inside `O`, lies in the zero set of a nonzero polynomial,
then some box inside `O` meets the frontier exactly in the graph of a smooth function. -/
theorem exists_graphChart {k : ℕ} {Ω : Set (Fin (k + 1) → ℝ)} (hΩ : IsOpen Ω)
    (hreg : interior (closure Ω) = Ω) {O : Set (Fin (k + 1) → ℝ)} (hO : IsOpen O)
    (hne : (frontier Ω ∩ O).Nonempty) {P : MvPolynomial (Fin (k + 1)) ℝ} (hP : P ≠ 0)
    (hPM : ∀ y ∈ frontier Ω ∩ O, eval y P = 0) :
    ∃ ch : GraphChart k (frontier Ω), ch.box ⊆ O := by
  classical
  -- a polynomial of minimal degree vanishing on a relatively open piece of the frontier
  have hQ : ∃ δ : ℕ, ∃ R : MvPolynomial (Fin (k + 1)) ℝ, R ≠ 0 ∧ R.totalDegree = δ ∧
      ∃ O' : Set (Fin (k + 1) → ℝ), O' ⊆ O ∧ IsOpen O' ∧ (frontier Ω ∩ O').Nonempty ∧
        ∀ y ∈ frontier Ω ∩ O', eval y R = 0 :=
    ⟨P.totalDegree, P, hP, rfl, O, Subset.rfl, hO, hne, hPM⟩
  obtain ⟨R, hR, hRdeg, O', hO'O, hO', ⟨p₁, hp₁⟩, hRM⟩ := Nat.find_spec hQ
  obtain ⟨j, hj, hjdeg⟩ := exists_pderiv_ne_zero_of_eval_eq_zero hR (hRM p₁ hp₁)
  have hmin := Nat.find_min hQ (m := (pderiv j R).totalDegree) (by rw [← hRdeg]; exact hjdeg)
  have hex : ∃ p ∈ frontier Ω ∩ O', eval p (pderiv j R) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hmin ⟨pderiv j R, hj, rfl, O', hO'O, hO', ⟨p₁, hp₁⟩, hcon⟩
  obtain ⟨p, ⟨hpM, hpO'⟩, hpd⟩ := hex
  -- the implicit function theorem
  obtain ⟨r, a, b, γ, hr, hγ, hIoo, hpj, hbox⟩ :=
    gc_exists_implicit R j p (hRM p ⟨hpM, hpO'⟩) hpd hO' hpO'
  -- the frontier fills the graph
  have hmem := gc_mem_frontier_iff hΩ hreg j hγ.continuousOn hIoo
    (fun y hy1 hy2 hyM => (hbox y hy1 hy2).2.mp (hRM y ⟨hyM, (hbox y hy1 hy2).1⟩))
    hpM (mem_sqBall_self hr) hpj
  exact ⟨⟨j, j.removeNth p, r, a, b, γ, hr, hγ, hIoo, hmem⟩,
    fun y hy => hO'O (hbox y hy.1 hy.2).1⟩

end PNTF.Semialgebraic
