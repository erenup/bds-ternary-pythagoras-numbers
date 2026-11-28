import Mathlib
import PNTF.Forms
import PNTF.Apolar
import PNTF.Boundary
import PNTF.Duality
import PNTF.HomogeneousProper
import PNTF.TernaryCoordinates

/-!
# Smooth boundary families and complete ternary lifts

Boundary data from a smooth good chart of the main boundary: the conditions (B1)–(B4) at the
points of the chart, smooth families of boundary cores, and the tangent lift on a slice with
constant Hilbert function. The shared coordinate declarations are imported from
`PNTF.TernaryCoordinates`.

The main entry is `PNTF.BoundaryFamilyDraft.exists_boundaryData_of_smooth_good_chart`.
The existence of such a chart is proved in `PNTF/TernaryGoodChart.lean`.
-/

-- `MvPolynomial` is open in the whole file.
open MvPolynomial


/-! Algebraic strict equality from a positive-semidefinite perturbation. -/

noncomputable section

namespace PNTF.BoundarySecondOrderDraft

/-- FORMALIZATION NOTE: a zero vector for a nonnegative symmetric bilinear
form is in its radical. This is used on the full tuple space, not just syzygies. -/
lemma apply_eq_zero_of_nonneg_of_self_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ v w, B v w = B w v)
    (hpos : ∀ v, 0 ≤ B v v) (v : V) (hv : B v v = 0) :
    ∀ w, B v w = 0 := by
  intro w
  -- The quadratic t ↦ B (v + t • w) (v + t • w) is everywhere nonnegative.
  have hquad : ∀ t : ℝ, 0 ≤ B w w * (t * t) + (2 * B v w) * t + B v v := by
    intro t
    have h := hpos (v + t • w)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
    rw [hB w v] at h
    linear_combination h
  -- Hence its discriminant is nonpositive; with B v v = 0 this forces B v w = 0.
  have hd := discrim_le_zero (a := B w w) (b := 2 * B v w) (c := B v v) hquad
  simp only [discrim, hv, mul_zero, sub_zero] at hd
  have hsq : (2 * B v w) ^ 2 = 0 := le_antisymm hd (sq_nonneg _)
  have h2 : 2 * B v w = 0 := sq_eq_zero_iff.mp hsq
  linarith

/-- FORMALIZATION NOTE: a single positive perturbation parameter suffices.
On the radical of Q, nonnegativity of Q - ε R gives R ≤ 0; equality then
forces the vector into the full radical of R. -/
lemma nonpos_and_radical_of_pos_pencil
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q R : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hQ : ∀ v w, Q v w = Q w v) (hR : ∀ v w, R v w = R w v)
    (ε : ℝ) (hε : 0 < ε) (hpos : ∀ v, 0 ≤ Q v v - ε * R v v)
    (v : V) (hv : ∀ w, Q v w = 0) :
    R v v ≤ 0 ∧ (R v v = 0 → ∀ w, R v w = 0) := by
  have hQ0 : Q v v = 0 := hv v
  -- Nonnegativity of Q - ε R at v, with Q v v = 0 and ε > 0, gives R v v ≤ 0.
  have hnonpos : R v v ≤ 0 := by
    by_contra h
    have hlt : 0 < R v v := not_le.mp h
    have hmul : 0 < ε * R v v := mul_pos hε hlt
    have hp := hpos v
    linarith [hQ0]
  refine ⟨hnonpos, fun hR0 w => ?_⟩
  -- The pencil Q - ε R is a nonnegative symmetric form vanishing at v,
  -- so the first lemma puts v in its full radical.
  have hsymm : ∀ x y, (Q - ε • R) x y = (Q - ε • R) y x := by
    intro x y
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hQ x y, hR x y]
  have hpos' : ∀ x, 0 ≤ (Q - ε • R) x x := by
    intro x
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using hpos x
  have hv0 : (Q - ε • R) v v = 0 := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hQ0, hR0, mul_zero,
      sub_zero]
  have hP := apply_eq_zero_of_nonneg_of_self_eq_zero (Q - ε • R) hsymm hpos' v hv0 w
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hP
  have hεR : ε * R v w = 0 := by linarith [hv w]
  exact (mul_eq_zero.mp hεR).resolve_left (ne_of_gt hε)

end PNTF.BoundarySecondOrderDraft

/-! Local minima along lines give the positive perturbation used in B2. -/

noncomputable section

namespace PNTF.BoundarySecondOrderDraft

/-- FORMALIZATION NOTE: the quadratic coefficient of a quartic with no
constant or linear term is nonnegative at a local minimum at zero. -/
lemma quadratic_coefficient_nonneg_of_local_min
    (a b c : ℝ)
    (hmin : IsLocalMin (fun t : ℝ => a * t ^ 2 + b * t ^ 3 + c * t ^ 4) 0) :
    0 ≤ a := by
  by_contra ha
  have ha' : a < 0 := not_le.mp ha
  -- By continuity, g(t) = a + b t + c t² stays negative near 0 since g(0) = a < 0.
  have hneg : Filter.Eventually (fun t : ℝ => a + b * t + c * t ^ 2 < 0) (nhds 0) := by
    have hcont : ContinuousAt (fun t : ℝ => a + b * t + c * t ^ 2) 0 := by fun_prop
    have hmem : Set.Iio (0 : ℝ) ∈ nhds ((fun t : ℝ => a + b * t + c * t ^ 2) 0) := by
      have h0 : (fun t : ℝ => a + b * t + c * t ^ 2) 0 = a := by ring
      rw [h0]
      exact Iio_mem_nhds ha'
    simpa using hcont.eventually_mem hmem
  -- The local minimum gives f(t) ≥ f(0) = 0 near 0.
  have hge : Filter.Eventually (fun t : ℝ => 0 ≤ a * t ^ 2 + b * t ^ 3 + c * t ^ 4) (nhds 0) := by
    have h0 : (fun t : ℝ => a * t ^ 2 + b * t ^ 3 + c * t ^ 4) 0 = 0 := by ring
    simpa [IsLocalMin, IsMinFilter, h0] using hmin
  -- Choose a negative t where both hold: f(t) = t² g(t) < 0 contradicts f(t) ≥ 0.
  obtain ⟨t, ht0, ht⟩ := (hge.and hneg).exists_lt
  have hfac : a * t ^ 2 + b * t ^ 3 + c * t ^ 4 = t ^ 2 * (a + b * t + c * t ^ 2) := by ring
  have hlt : a * t ^ 2 + b * t ^ 3 + c * t ^ 4 < 0 := by
    rw [hfac]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (ne_of_lt ht0)) ht.2
  linarith [ht.1]

/-- FORMALIZATION NOTE: expand squared distance along a quadratic map.
P may be any symmetric bilinear form; for an inner product this is the
usual distance to the normal-offset point B(h,h) + ε f. No topology on
the algebraic spaces is needed because the minima are tested on real lines. -/
lemma pencil_nonneg_of_line_minima
    {V Y : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Y] [Module ℝ Y]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] Y) (hB : ∀ v w, B v w = B w v)
    (P : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (hP : ∀ y z, P y z = P z y)
    (h : V) (f : Y) (ε : ℝ)
    (hnormal : ∀ a, P f (B h a) = 0)
    (hmin : ∀ a : V, IsLocalMin (fun t : ℝ =>
      P (B (h + t • a) (h + t • a) - (B h h + ε • f))
        (B (h + t • a) (h + t • a) - (B h h + ε • f))) 0) :
    ∀ a, 0 ≤ 2 * P (B h a) (B h a) - ε * P f (B a a) := by
  intro a
  -- Bilinearity and symmetry expand the moving point B(h + t a, h + t a).
  have hBhh : ∀ t : ℝ, B (h + t • a) (h + t • a) =
      B h h + t • B h a + t • B h a + (t * t) • B a a := by
    intro t
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add,
      smul_smul, hB a h]
    abel
  have hu : ∀ t : ℝ, B (h + t • a) (h + t • a) - (B h h + ε • f) =
      t • B h a + t • B h a + (t * t) • B a a - ε • f := by
    intro t
    rw [hBhh t]
    abel
  -- Expand P(u(t), u(t)); the linear term vanishes by the normality hypothesis.
  have hF : ∀ t : ℝ,
      P (B (h + t • a) (h + t • a) - (B h h + ε • f))
        (B (h + t • a) (h + t • a) - (B h h + ε • f)) =
      ε ^ 2 * P f f +
        (2 * (2 * P (B h a) (B h a) - ε * P f (B a a))) * t ^ 2 +
        (4 * P (B h a) (B a a)) * t ^ 3 + P (B a a) (B a a) * t ^ 4 := by
    intro t
    rw [hu t]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hP (B a a) (B h a), hP (B h a) f, hP (B a a) f,
      hnormal a]
    ring
  -- Subtract the constant ε² P(f, f) and apply the quartic coefficient lemma.
  have hkey : IsLocalMin (fun t : ℝ =>
      (2 * (2 * P (B h a) (B h a) - ε * P f (B a a))) * t ^ 2 +
      (4 * P (B h a) (B a a)) * t ^ 3 + P (B a a) (B a a) * t ^ 4) 0 := by
    have hf := hmin a
    simp only [hF] at hf
    simp only [IsLocalMin, IsMinFilter] at hf
    simp only [IsLocalMin, IsMinFilter]
    refine hf.mono (fun t ht => ?_)
    ring_nf at ht ⊢
    linarith
  have hA : 0 ≤ 2 * (2 * P (B h a) (B h a) - ε * P f (B a a)) :=
    quadratic_coefficient_nonneg_of_local_min _ _ _ hkey
  linarith

end PNTF.BoundarySecondOrderDraft

/-! Algebraic identification of the two quadratic forms in the ternary
boundary second-order argument. -/

noncomputable section

namespace PNTF.BoundarySecondOrderDraft

open TernarySumSqDraft

/-- FORMALIZATION NOTE: the tuple bilinear form is the sum of apolar pairings. -/
lemma functional_tupleProduct_eq_sum_pair {d r : ℕ} (L : Functional d)
    (a b : Fin r → Sk d) :
    L (tupleProduct d r a b) = ∑ k, pair L d d (a k) (b k) := by
  rw [← Functional.ev_coe, tupleProduct_coe, map_sum]
  rfl

/-- FORMALIZATION NOTE: the diagonal is the exact sum-of-squares expression
used by the existing `BoundaryCore.syz_nonpos` field. -/
lemma functional_tupleProduct_self {d r : ℕ} (L : Functional d) (a : Fin r → Sk d) :
    L (tupleProduct d r a a) = L.ev (∑ k, (a k : S) ^ 2) := by
  rw [← Functional.ev_coe, tupleProduct_coe]
  simp only [pow_two]

/-- FORMALIZATION NOTE: identify multiplication by the representation tuple
with the existing tangent map, including its polynomial codomain. -/
lemma tupleProduct_left_coe {d : ℕ} (h a : Fin (d + 1) → Sk d) :
    (tupleProduct d (d + 1) h a : S) = sumMulH h a := by
  rw [tupleProduct_coe, sumMulH_apply]
  simp only [mul_comm]

/-- FORMALIZATION NOTE: a syzygy is in the kernel of the tuple product at h. -/
lemma tupleProduct_eq_zero_of_mem_syz {d : ℕ}
    (h a : Fin (d + 1) → Sk d) (ha : a ∈ Syz h) :
    tupleProduct d (d + 1) h a = 0 := by
  apply Subtype.ext
  change (tupleProduct d (d + 1) h a : S) = 0
  rw [tupleProduct_left_coe]
  exact ha

/-- FORMALIZATION NOTE: membership of every h_k in J_d makes L normal to
the full image of the differential of the square map at h. -/
lemma functional_tupleProduct_eq_zero_of_mem_J {d r : ℕ}
    (L : Functional d) (h : Fin r → Sk d) (hh : ∀ k, h k ∈ J L d)
    (a : Fin r → Sk d) : L (tupleProduct d r h a) = 0 := by
  rw [functional_tupleProduct_eq_sum_pair]
  apply Finset.sum_eq_zero
  intro k _
  have hk := hh k
  simp only [mem_J] at hk
  change L.ev ((h k : S) * (a k : S)) = 0
  apply hk (by omega) (a k : S)
  simpa only [show 2 * d - d = d by omega] using (a k).property

/-- FORMALIZATION NOTE: testing the radical against single-component tuples
gives the full apolar-kernel conclusion for every component. -/
lemma mem_J_of_tuple_pair_zero {d r : ℕ} (L : Functional d) (a : Fin r → Sk d)
    (ha : ∀ b : Fin r → Sk d, L (tupleProduct d r a b) = 0) :
    ∀ k, a k ∈ J L d := by
  classical
  intro k
  have hpair (g : Sk d) : pair L d d (a k) g = 0 := by
    have ht := ha (Pi.single k g)
    rw [functional_tupleProduct_eq_sum_pair] at ht
    rw [Finset.sum_eq_single k] at ht
    · simpa using ht
    · intro j _ hj
      simp [hj]
    · simp
  simp only [mem_J]
  intro _ g hg
  have hg' : g ∈ Sk d := by
    simpa only [show 2 * d - d = d by omega] using hg
  exact hpair ⟨g, hg'⟩

/-- FORMALIZATION NOTE: squared distance to q in a chosen symmetric
bilinear form P. When P is an inner product this is the usual squared distance;
it is expressed algebraically to avoid global norms on spaces of forms. -/
def squareDistance {d r : ℕ}
    (P : Sk (2 * d) →ₗ[ℝ] Sk (2 * d) →ₗ[ℝ] ℝ)
    (q : Sk (2 * d)) (a : Fin r → Sk d) : ℝ :=
  P (tupleProduct d r a a - q) (tupleProduct d r a a - q)

end PNTF.BoundarySecondOrderDraft

/-! The full B2 statement, including its strict equality condition, from
local distance minima, which are a hypothesis. -/

noncomputable section

namespace PNTF.BoundarySecondOrderDraft

open TernarySumSqDraft

/-- FORMALIZATION NOTE: a positive-semidefinite pencil on the entire tuple
space gives exactly the existing B2 field, including componentwise membership
in the apolar ideal in the equality case. -/
lemma syz_nonpos_and_eq_of_pos_pencil {d : ℕ}
    (L : Functional d) (h : Fin (d + 1) → Sk d)
    (P : Sk (2 * d) →ₗ[ℝ] Sk (2 * d) →ₗ[ℝ] ℝ)
    (hP : ∀ y z, P y z = P z y) (ε : ℝ) (hε : 0 < ε)
    (hpos : ∀ a : Fin (d + 1) → Sk d,
      0 ≤ 2 * P (tupleProduct d (d + 1) h a) (tupleProduct d (d + 1) h a) -
        ε * L (tupleProduct d (d + 1) a a)) :
    ∀ a ∈ Syz h, L.ev (∑ k, (a k : S) ^ 2) ≤ 0 ∧
      (L.ev (∑ k, (a k : S) ^ 2) = 0 → ∀ k, a k ∈ J L d) := by
  let Q : (Fin (d + 1) → Sk d) →ₗ[ℝ] (Fin (d + 1) → Sk d) →ₗ[ℝ] ℝ :=
    (2 : ℝ) • P.compl₁₂ (tupleProduct d (d + 1) h) (tupleProduct d (d + 1) h)
  let R : (Fin (d + 1) → Sk d) →ₗ[ℝ] (Fin (d + 1) → Sk d) →ₗ[ℝ] ℝ :=
    (tupleProduct d (d + 1)).compr₂ L
  have hQval (a b : Fin (d + 1) → Sk d) :
      Q a b = 2 * P (tupleProduct d (d + 1) h a) (tupleProduct d (d + 1) h b) := rfl
  have hRval (a b : Fin (d + 1) → Sk d) : R a b = L (tupleProduct d (d + 1) a b) := rfl
  have hQsym (a b : Fin (d + 1) → Sk d) : Q a b = Q b a := by
    simp only [hQval, hP (tupleProduct d (d + 1) h a) (tupleProduct d (d + 1) h b)]
  have hRsym (a b : Fin (d + 1) → Sk d) : R a b = R b a := by
    rw [hRval, hRval, tupleProduct_symm a b]
  intro a ha
  have hz := tupleProduct_eq_zero_of_mem_syz h a ha
  have hQa (b : Fin (d + 1) → Sk d) : Q a b = 0 := by
    simp only [hQval, hz, map_zero, LinearMap.zero_apply, mul_zero]
  obtain ⟨hnonpos, hrad⟩ := nonpos_and_radical_of_pos_pencil Q R hQsym hRsym ε hε
    (fun b => by simpa only [hQval, hRval] using hpos b) a hQa
  constructor
  · simpa only [hRval, functional_tupleProduct_self] using hnonpos
  · intro heq
    apply mem_J_of_tuple_pair_zero L a
    have hRaa : R a a = 0 := by
      simpa only [hRval, functional_tupleProduct_self] using heq
    exact hrad hRaa

/-- FORMALIZATION NOTE: B1 normality and local minima of squared distance
along every representation line imply the full B2 condition. A single positive
normal-offset parameter is sufficient. -/
lemma syz_nonpos_and_eq_of_distance_line_minima {d : ℕ}
    (L : Functional d) (h : Fin (d + 1) → Sk d)
    (hh : ∀ k, h k ∈ J L d)
    (P : Sk (2 * d) →ₗ[ℝ] Sk (2 * d) →ₗ[ℝ] ℝ)
    (hP : ∀ y z, P y z = P z y)
    (f : Sk (2 * d)) (hLf : P f = L) (ε : ℝ) (hε : 0 < ε)
    (hmin : ∀ a : Fin (d + 1) → Sk d,
      IsLocalMin (fun t : ℝ => squareDistance P
        (tupleProduct d (d + 1) h h + ε • f) (h + t • a)) 0) :
    ∀ a ∈ Syz h, L.ev (∑ k, (a k : S) ^ 2) ≤ 0 ∧
      (L.ev (∑ k, (a k : S) ^ 2) = 0 → ∀ k, a k ∈ J L d) := by
  apply syz_nonpos_and_eq_of_pos_pencil L h P hP ε hε
  have hnormal (a : Fin (d + 1) → Sk d) : P f (tupleProduct d (d + 1) h a) = 0 := by
    rw [hLf]
    exact functional_tupleProduct_eq_zero_of_mem_J L h hh a
  have hpencil := pencil_nonneg_of_line_minima (tupleProduct d (d + 1))
    tupleProduct_symm P hP h f ε hnormal hmin
  simpa only [hLf] using hpencil

end PNTF.BoundarySecondOrderDraft

/-! A local quadratic Taylor bound for a twice continuously differentiable
real-valued function. -/

noncomputable section
open Filter Topology

namespace PNTF.BoundaryNearestPointDraft

/-- FORMALIZATION NOTE: a C² defining function has a uniformly quadratic
first-order remainder near the base point. This supplies a quantitative local
support estimate, rather than assuming a nearest-point property. -/
lemma exists_quadratic_remainder_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (p : E) (hF : ContDiffAt ℝ 2 F p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 p,
      ‖F y - F p - (fderiv ℝ F p) (y - p)‖ ≤ C * ‖y - p‖ ^ 2 := by
  -- `F` is C², so its derivative is C¹ at `p`, hence locally Lipschitz there.
  have hder : ContDiffAt ℝ 1 (fderiv ℝ F) p := hF.fderiv_right_succ (n := 1)
  obtain ⟨K, t, ht, hlip⟩ := hder.exists_lipschitzOnWith
  -- Choose a ball around `p` on which `F` is C² and `fderiv ℝ F` is K-Lipschitz.
  obtain ⟨s, hs, h2s⟩ := hF.contDiffOn le_rfl (by simp)
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs ht)
  have hdiff : DifferentiableOn ℝ F (Metric.ball p r) :=
    (h2s.mono fun x hx => (hr hx).1).differentiableOn (by simp)
  refine ⟨(K : ℝ) + 1, by positivity, Filter.eventually_of_mem (Metric.ball_mem_nhds p r0) ?_⟩
  intro y hy
  have hseg : segment ℝ p y ⊆ Metric.ball p r :=
    (convex_ball p r).segment_subset (Metric.mem_ball_self r0) hy
  have hpt : p ∈ t := (hr (Metric.mem_ball_self r0)).2
  -- On the segment `[p, y]`, the derivative differs from `fderiv ℝ F p` by at most `K * ‖y - p‖`.
  have hbound : ∀ x ∈ segment ℝ p y, ‖fderiv ℝ F x - fderiv ℝ F p‖ ≤ (K : ℝ) * ‖y - p‖ := by
    intro x hx
    refine (hlip.norm_sub_le (hr (hseg hx)).2 hpt).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hx) K.coe_nonneg
  -- The mean value inequality on the segment gives the quadratic bound with constant `K`.
  have hmvt := (convex_segment p y).norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx => (hdiff x (hseg hx)).differentiableAt (Metric.isOpen_ball.mem_nhds (hseg hx)))
    hbound (left_mem_segment ℝ p y) (right_mem_segment ℝ p y)
  calc ‖F y - F p - fderiv ℝ F p (y - p)‖
      ≤ (K : ℝ) * ‖y - p‖ * ‖y - p‖ := hmvt
    _ ≤ ((K : ℝ) + 1) * ‖y - p‖ ^ 2 := by
      rw [mul_assoc, ← pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end PNTF.BoundaryNearestPointDraft

/-! Quadratic normal support gives local nearest points for small positive
normal offsets. -/

noncomputable section
open Filter Topology
open scoped InnerProductSpace

namespace PNTF.BoundaryNearestPointDraft

/-- FORMALIZATION NOTE: expand the distance to a normal offset. A quadratic
upper bound on the normal component gives the exact distance lower bound. -/
lemma norm_sub_sq_lower_bound_of_support
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p f y : E) (C ε : ℝ) (hε : 0 ≤ ε)
    (hsupport : ⟪f, y - p⟫_ℝ ≤ C * ‖y - p‖ ^ 2) :
    ‖p - (p + ε • f)‖ ^ 2 + (1 - 2 * ε * C) * ‖y - p‖ ^ 2 ≤
      ‖y - (p + ε • f)‖ ^ 2 := by
  have hoffset : p - (p + ε • f) = -(ε • f) := by abel
  have hdiff : y - (p + ε • f) = (y - p) - ε • f := by abel
  have hnorm : ‖p - (p + ε • f)‖ ^ 2 = ε ^ 2 * ‖f‖ ^ 2 := by
    rw [hoffset, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    ring
  have hexpand : ‖y - (p + ε • f)‖ ^ 2 =
      ‖y - p‖ ^ 2 - 2 * ε * ⟪f, y - p⟫_ℝ + ε ^ 2 * ‖f‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real, real_inner_smul_right, real_inner_comm f (y - p),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    ring
  rw [hnorm, hexpand]
  have hmul := mul_le_mul_of_nonneg_left hsupport hε
  ring_nf at hmul ⊢
  linarith

/-- FORMALIZATION NOTE: a local quadratic support estimate gives a positive
interval of normal offsets for which p locally minimizes squared distance on S. -/
lemma exists_localMin_norm_sq_of_quadratic_support
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (p f : E) (C : ℝ) (hC : 0 < C)
    (hsupport : ∀ᶠ y in 𝓝[S] p, ⟪f, y - p⟫_ℝ ≤ C * ‖y - p‖ ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      IsLocalMinOn (fun y => ‖y - (p + ε • f)‖ ^ 2) S p := by
  use 1 / (2 * C)
  constructor
  · exact one_div_pos.mpr (by positivity)
  · intro ε hε hεδ
    have h2C : 0 < 2 * C := by positivity
    have hcoef : 0 ≤ 1 - 2 * ε * C := by
      have hlt : 2 * ε * C < 1 := by
        rw [show (2 : ℝ) * ε * C = ε * (2 * C) by ring]
        exact (lt_div_iff₀ h2C).mp hεδ
      linarith
    simp only [IsLocalMinOn, IsMinFilter]
    filter_upwards [hsupport] with y hy
    show ‖p - (p + ε • f)‖ ^ 2 ≤ ‖y - (p + ε • f)‖ ^ 2
    have hlower := norm_sub_sq_lower_bound_of_support p f y C ε (le_of_lt hε) hy
    have hnonneg : 0 ≤ (1 - 2 * ε * C) * ‖y - p‖ ^ 2 :=
      mul_nonneg hcoef (sq_nonneg _)
    linarith

end PNTF.BoundaryNearestPointDraft

/-! Removing thin branches before using a smooth one-sided boundary.
The thin part is S minus the closure of its interior. -/

noncomputable section
open Filter Topology Set

namespace PNTF.BoundaryNearestPointDraft

/-- FORMALIZATION NOTE: a locally valid weak inequality extends to the
closure of a set at nearby continuity points. Only local continuity is needed. -/
lemma eventually_le_on_closure {E : Type*} [TopologicalSpace E]
    (S : Set E) (F : E → ℝ) (p : E) (c : ℝ)
    (hcont : ∀ᶠ y in 𝓝 p, ContinuousAt F y)
    (hside : ∀ᶠ y in 𝓝 p, y ∈ S → F y ≤ c) :
    ∀ᶠ y in 𝓝 p, y ∈ closure S → F y ≤ c := by
  obtain ⟨U, hU, hopen, hpU⟩ := eventually_nhds_iff.mp hside
  filter_upwards [hcont, hopen.mem_nhds hpU] with y hycont hyU
  intro hy
  apply ContinuousWithinAt.closure_le (hopen.closure_inter ⟨hy, hyU⟩)
    hycont.continuousWithinAt continuousWithinAt_const
  intro z hz
  exact hU z hz.2 hz.1

/-- FORMALIZATION NOTE: after removing thin branches, a continuous defining
function's local sign on the interior extends to the entire closed set. -/
lemma eventually_le_on_set_of_interior_side {E : Type*} [TopologicalSpace E]
    (S : Set E) (hS : IsClosed S) (F : E → ℝ) (p : E) (c : ℝ)
    (hp : p ∉ closure (thinPart S))
    (hcont : ∀ᶠ y in 𝓝 p, ContinuousAt F y)
    (hside : ∀ᶠ y in 𝓝 p, y ∈ interior S → F y ≤ c) :
    ∀ᶠ y in 𝓝 p, y ∈ S → F y ≤ c := by
  filter_upwards [eventually_mem_iff_closure_interior S hS p hp,
    eventually_le_on_closure (interior S) F p c hcont hside] with y hy hle
  intro hyS
  exact hle (hy.mp hyS)

end PNTF.BoundaryNearestPointDraft

/-! A smooth one-sided defining function supplies local nearest points.
The geometric assumptions are differentiability and a local sign. -/

noncomputable section
open Filter Topology
open scoped InnerProductSpace

namespace PNTF.BoundaryNearestPointDraft

/-- FORMALIZATION NOTE: a C² function whose differential is represented by f
and whose value on S is locally bounded above by its value at p gives all
sufficiently small positive normal offsets the required local minimum. -/
lemma exists_localMin_norm_sq_of_contDiffAt_of_side
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (F : E → ℝ) (p f : E)
    (hF : ContDiffAt ℝ 2 F p) (hder : HasFDerivAt F (innerSL ℝ f) p)
    (hside : ∀ᶠ y in 𝓝[S] p, F y ≤ F p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      IsLocalMinOn (fun y => ‖y - (p + ε • f)‖ ^ 2) S p := by
  obtain ⟨C, hC, hbound⟩ := exists_quadratic_remainder_bound F p hF
  apply exists_localMin_norm_sq_of_quadratic_support S p f C hC
  filter_upwards [hbound.filter_mono nhdsWithin_le_nhds, hside] with y hy hyle
  have habs : |F y - F p - ⟪f, y - p⟫_ℝ| ≤ C * ‖y - p‖ ^ 2 := by
    simpa only [hder.fderiv, innerSL_apply_apply, Real.norm_eq_abs] using hy
  have hlo := (abs_le.mp habs).1
  linarith

/-- FORMALIZATION NOTE: near a point avoiding the thin-part closure, the
one-sided defining-function input need only hold on the interior of S. -/
lemma exists_localMin_norm_sq_of_interior_side
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) (hS : IsClosed S) (F : E → ℝ) (p f : E)
    (hF : ContDiffAt ℝ 2 F p) (hder : HasFDerivAt F (innerSL ℝ f) p)
    (hp : p ∉ closure (thinPart S))
    (hside : ∀ᶠ y in 𝓝 p, y ∈ interior S → F y ≤ F p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      IsLocalMinOn (fun y => ‖y - (p + ε • f)‖ ^ 2) S p := by
  apply exists_localMin_norm_sq_of_contDiffAt_of_side S F p f hF hder
  have hcont : ∀ᶠ y in 𝓝 p, ContinuousAt F y :=
    (hF.eventually (by norm_num)).mono (fun _ hy => hy.continuousAt)
  have hfull := eventually_le_on_set_of_interior_side S hS F p (F p) hp hcont hside
  filter_upwards [hfull.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyS
  exact hy hyS

end PNTF.BoundaryNearestPointDraft

/-! Local distance minima on an algebraic quadratic image pull back along
representation lines. The representation space needs no topology. -/

noncomputable section
open Filter Topology
open scoped InnerProductSpace

namespace PNTF.BoundaryNearestPointDraft

/-- FORMALIZATION NOTE: a quadratic image of an affine real line is continuous,
even when the source vector space is kept purely algebraic. -/
lemma continuous_quadratic_line
    {V Y : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] Y) (h a : V) :
    Continuous (fun t : ℝ => B (h + t • a) (h + t • a)) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_add, smul_smul]
  fun_prop

/-- FORMALIZATION NOTE: local nearest points on the quadratic image give the
full-space nonnegative pencil used in the strict second-order argument. -/
lemma pencil_nonneg_of_localMin_on_range
    {V Y : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] Y) (hB : ∀ v w, B v w = B w v)
    (h : V) (f : Y) (ε : ℝ) (hnormal : ∀ a, ⟪f, B h a⟫_ℝ = 0)
    (hmin : IsLocalMinOn (fun y => ‖y - (B h h + ε • f)‖ ^ 2)
      (Set.range (fun v => B v v)) (B h h)) :
    ∀ a, 0 ≤ 2 * ⟪B h a, B h a⟫_ℝ - ε * ⟪f, B a a⟫_ℝ := by
  apply BoundarySecondOrderDraft.pencil_nonneg_of_line_minima B hB (innerₗ Y)
    (fun y z => (real_inner_comm y z).symm) h f ε hnormal
  intro a
  have ht : Tendsto (fun t : ℝ => B (h + t • a) (h + t • a)) (𝓝 0)
      (𝓝[Set.range (fun v => B v v)] (B h h)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [ContinuousAt, zero_smul, add_zero] using
        (continuous_quadratic_line B h a).continuousAt (x := (0 : ℝ))
    · exact Eventually.of_forall (fun t => ⟨h + t • a, rfl⟩)
  have hpull := ht.eventually hmin
  simpa only [IsLocalMin, IsMinFilter, innerₗ_apply_apply, real_inner_self_eq_norm_sq,
    zero_smul, add_zero] using hpull

end PNTF.BoundaryNearestPointDraft

/-! Smooth one-sided defining functions imply the full ternary boundary
second-order condition. No local-minimum hypothesis is needed. -/

noncomputable section
open Filter Topology
open scoped InnerProductSpace

namespace PNTF.BoundaryNearestPointDraft

open TernarySumSqDraft BoundarySecondOrderDraft

/-- FORMALIZATION NOTE: transfer a nearest-point input in arbitrary inner-product
coordinates to the strict B2 statement proved above. -/
lemma syz_nonpos_and_eq_of_localMin_in_inner_coordinates
    {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (e : Sk (2 * d) ≃ₗ[ℝ] Y) (L : Functional d) (h : Fin (d + 1) → Sk d)
    (hh : ∀ k, h k ∈ J L d) (f : Y)
    (hLf : ∀ y : Sk (2 * d), ⟪f, e y⟫_ℝ = L y) (ε : ℝ) (hε : 0 < ε)
    (hmin : IsLocalMinOn (fun y => ‖y - (e (tupleProduct d (d + 1) h h) + ε • f)‖ ^ 2)
      (squareImage e) (e (tupleProduct d (d + 1) h h))) :
    ∀ a ∈ Syz h, L.ev (∑ k, (a k : S) ^ 2) ≤ 0 ∧
      (L.ev (∑ k, (a k : S) ^ 2) = 0 → ∀ k, a k ∈ J L d) := by
  let P := (innerₗ Y).compl₁₂ e.toLinearMap e.toLinearMap
  apply syz_nonpos_and_eq_of_pos_pencil L h P
    (fun y z => (real_inner_comm (e y) (e z)).symm) ε hε
  let B := (tupleProduct d (d + 1)).compr₂ e.toLinearMap
  have hB (a b : Fin (d + 1) → Sk d) : B a b = B b a := by
    change e (tupleProduct d (d + 1) a b) = e (tupleProduct d (d + 1) b a)
    rw [tupleProduct_symm a b]
  have hnormal (a : Fin (d + 1) → Sk d) : ⟪f, B h a⟫_ℝ = 0 := by
    change ⟪f, e (tupleProduct d (d + 1) h a)⟫_ℝ = 0
    rw [hLf]
    exact functional_tupleProduct_eq_zero_of_mem_J L h hh a
  have hpencil := pencil_nonneg_of_localMin_on_range B hB h f ε hnormal hmin
  intro a
  change 0 ≤ 2 * ⟪e (tupleProduct d (d + 1) h a),
    e (tupleProduct d (d + 1) h a)⟫_ℝ - ε * L (tupleProduct d (d + 1) a a)
  simpa only [B, LinearMap.compr₂_apply, LinearEquiv.coe_toLinearMap, hLf] using hpencil a

/-- FORMALIZATION NOTE: C² regularity, the normal differential, and a local
closed-side inequality imply strict B2; no distance minimum is assumed. -/
lemma syz_nonpos_and_eq_of_smooth_side
    {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (e : Sk (2 * d) ≃ₗ[ℝ] Y) (L : Functional d) (h : Fin (d + 1) → Sk d)
    (hh : ∀ k, h k ∈ J L d) (f : Y)
    (hLf : ∀ y : Sk (2 * d), ⟪f, e y⟫_ℝ = L y) (F : Y → ℝ)
    (hF : ContDiffAt ℝ 2 F (e (tupleProduct d (d + 1) h h)))
    (hder : HasFDerivAt F (innerSL ℝ f) (e (tupleProduct d (d + 1) h h)))
    (hside : ∀ᶠ y in 𝓝[squareImage e] (e (tupleProduct d (d + 1) h h)),
      F y ≤ F (e (tupleProduct d (d + 1) h h))) :
    ∀ a ∈ Syz h, L.ev (∑ k, (a k : S) ^ 2) ≤ 0 ∧
      (L.ev (∑ k, (a k : S) ^ 2) = 0 → ∀ k, a k ∈ J L d) := by
  obtain ⟨δ, hδ, hmin⟩ := exists_localMin_norm_sq_of_contDiffAt_of_side
    (squareImage e) F (e (tupleProduct d (d + 1) h h)) f hF hder hside
  exact syz_nonpos_and_eq_of_localMin_in_inner_coordinates e L h hh f hLf
    (δ / 2) (by linarith) (hmin (δ / 2) (by linarith) (by linarith))

/-- FORMALIZATION NOTE: after avoiding thin branches, it suffices to know
the smooth defining function's sign on the interior of the square image. -/
lemma syz_nonpos_and_eq_of_smooth_interior_side
    {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (e : Sk (2 * d) ≃ₗ[ℝ] Y) (L : Functional d) (h : Fin (d + 1) → Sk d)
    (hh : ∀ k, h k ∈ J L d) (f : Y)
    (hLf : ∀ y : Sk (2 * d), ⟪f, e y⟫_ℝ = L y) (F : Y → ℝ)
    (hclosed : IsClosed (squareImage e))
    (hF : ContDiffAt ℝ 2 F (e (tupleProduct d (d + 1) h h)))
    (hder : HasFDerivAt F (innerSL ℝ f) (e (tupleProduct d (d + 1) h h)))
    (hp : e (tupleProduct d (d + 1) h h) ∉ closure (thinPart (squareImage e)))
    (hside : ∀ᶠ y in 𝓝 (e (tupleProduct d (d + 1) h h)), y ∈ interior (squareImage e) →
      F y ≤ F (e (tupleProduct d (d + 1) h h))) :
    ∀ a ∈ Syz h, L.ev (∑ k, (a k : S) ^ 2) ≤ 0 ∧
      (L.ev (∑ k, (a k : S) ^ 2) = 0 → ∀ k, a k ∈ J L d) := by
  obtain ⟨δ, hδ, hmin⟩ := exists_localMin_norm_sq_of_interior_side
    (squareImage e) hclosed F (e (tupleProduct d (d + 1) h h)) f hF hder hp hside
  exact syz_nonpos_and_eq_of_localMin_in_inner_coordinates e L h hh f hLf
    (δ / 2) (by linarith) (hmin (δ / 2) (by linarith) (by linarith))

end PNTF.BoundaryNearestPointDraft

/-! Completing split tangent coordinates by a transverse scalar coordinate. -/

noncomputable section
open Set

namespace PNTF.BoundaryDefiningFunctionDraft

/-- FORMALIZATION NOTE: a left inverse of the tangent parametrization together
with a nonzero normal functional gives bijective ambient product coordinates. -/
lemma bijective_normal_coordinates
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : E →L[ℝ] Y) (R : Y →L[ℝ] E) (L : Y →L[ℝ] ℝ)
    (hleft : ∀ x, R (P x) = x) (hL : L ≠ 0)
    (hker : ∀ y, L y = 0 ↔ y ∈ LinearMap.range P.toLinearMap) :
    Function.Bijective (fun y => (R y, L y)) := by
  -- Pick a transverse vector `v` with `L v = 1`, using `L ≠ 0`.
  obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
    by_contra h
    apply hL
    ext y
    by_contra hy
    exact h ⟨y, hy⟩
  set v := (L w)⁻¹ • w with hv_def
  have hv : L v = 1 := by
    rw [hv_def, map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  -- Everything in the range of `P` is killed by `L`.
  have hP : ∀ x, L (P x) = 0 := fun x => (hker (P x)).mpr ⟨x, rfl⟩
  constructor
  · -- Injectivity: equal coordinates force `y - z ∈ ker L = range P`,
    -- then apply the left inverse `R` to recover `y - z = 0`.
    intro y z h
    have hR : R y = R z := congrArg Prod.fst h
    have hLyz : L y = L z := congrArg Prod.snd h
    have hsub : L (y - z) = 0 := by rw [map_sub, hLyz, sub_self]
    obtain ⟨a, ha⟩ := (hker (y - z)).mp hsub
    have ha' : y - z = P a := ha.symm
    have ha0 : a = 0 := by
      have h1 : R (y - z) = R (P a) := congrArg R ha'
      rw [map_sub, hR, sub_self, hleft] at h1
      exact h1.symm
    have hyz : y - z = 0 := by rw [ha', ha0, map_zero]
    exact sub_eq_zero.mp hyz
  · -- Surjectivity: the preimage of `(x, t)` is `P (x - t • R v) + t • v`.
    rintro ⟨x, t⟩
    refine ⟨P (x - t • R v) + t • v, ?_⟩
    simp only [Prod.mk.injEq]
    constructor
    · simp only [map_add, map_smul, hleft]
      abel
    · simp only [map_add, map_smul, hP, hv, smul_eq_mul, zero_add, mul_one]

/-- FORMALIZATION NOTE: in finite-dimensional coordinates the algebraic
completion is a continuous linear equivalence, as needed for the inverse function theorem. -/
lemma exists_normal_coordinates_equiv
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (P : E →L[ℝ] Y) (R : Y →L[ℝ] E) (L : Y →L[ℝ] ℝ)
    (hleft : ∀ x, R (P x) = x) (hL : L ≠ 0)
    (hker : ∀ y, L y = 0 ↔ y ∈ LinearMap.range P.toLinearMap) :
    ∃ e : Y ≃L[ℝ] E × ℝ, ∀ y, e y = (R y, L y) := by
  -- The coordinate map is the linear map `R.prod L`; by the first lemma it is
  -- bijective, hence a linear equivalence, which is continuous in finite dimension.
  let e : Y ≃ₗ[ℝ] E × ℝ :=
    LinearEquiv.ofBijective (R.prod L).toLinearMap
      (bijective_normal_coordinates P R L hleft hL hker)
  exact ⟨e.toContinuousLinearEquiv, fun _ => rfl⟩

end PNTF.BoundaryDefiningFunctionDraft

/-! Connected sides of a local boundary chart determine a one-sided sign. -/

noncomputable section
open Set Topology

namespace PNTF.BoundaryDefiningFunctionDraft

/-- FORMALIZATION NOTE: a connected region disjoint from the boundary of a
closed set and containing an exterior point lies entirely outside that set. -/
lemma subset_compl_of_preconnected_avoids_frontier
    {Y : Type*} [TopologicalSpace Y] (S A : Set Y) (hS : IsClosed S)
    (hA : IsPreconnected A) (havoid : Disjoint A (frontier S))
    (hout : (A \ S).Nonempty) : A ⊆ Sᶜ := by
  dsimp only [IsPreconnected] at hA
  have hfr : frontier S = S \ interior S := by
    change closure S \ interior S = S \ interior S
    rw [hS.closure_eq]
  have hinter : ∀ x ∈ A, x ∈ S → x ∈ interior S := by
    intro x hxA hxS
    by_contra hxi
    exact Set.disjoint_left.mp havoid hxA (by rw [hfr]; exact ⟨hxS, hxi⟩)
  have hcover : A ⊆ interior S ∪ Sᶜ := by
    intro x hx
    by_cases hxS : x ∈ S
    · left
      exact hinter x hx hxS
    · right
      exact hxS
  have hne : (A ∩ Sᶜ).Nonempty := by
    obtain ⟨x, hxA, hxS⟩ := hout
    exact ⟨x, hxA, hxS⟩
  have hempty : ¬(A ∩ interior S).Nonempty := by
    intro hne'
    obtain ⟨z, hzA, hz⟩ := hA (interior S) Sᶜ isOpen_interior hS.isOpen_compl hcover hne' hne
    exact hz.2 (interior_subset hz.1)
  intro x hxA
  by_cases hxS : x ∈ S
  · exact (hempty ⟨x, hxA, hinter x hxA hxS⟩).elim
  · exact hxS

/-- FORMALIZATION NOTE: if the zero set describes the boundary locally and
both strict sign regions are connected, the closed set occupies at most one side. -/
lemma exists_side_of_preconnected_signs
    {Y : Type*} [TopologicalSpace Y] (S U : Set Y) (F : Y → ℝ) (p : Y)
    (hS : IsClosed S) (hU : IsOpen U) (hpU : p ∈ U) (hp : p ∈ frontier S)
    (hzero : ∀ y ∈ U, F y = 0 → y ∈ S)
    (hfront : ∀ y ∈ U, y ∈ frontier S → F y = 0)
    (hpos : IsPreconnected {y | y ∈ U ∧ 0 < F y})
    (hneg : IsPreconnected {y | y ∈ U ∧ F y < 0}) :
    (∀ y ∈ S ∩ U, F y ≤ 0) ∨ (∀ y ∈ S ∩ U, 0 ≤ F y) := by
  -- p ∈ frontier S implies p ∈ closure (Sᶜ), so the open neighbourhood U meets Sᶜ.
  have hpc : p ∈ closure (Sᶜ) := by
    have hp' : p ∈ closure S \ interior S := hp
    have hi : interior S = (closure (Sᶜ))ᶜ := by simp
    rw [hi] at hp'
    by_contra h
    exact hp'.2 h
  obtain ⟨y, hyU, hyS⟩ : (U ∩ Sᶜ).Nonempty := mem_closure_iff.mp hpc U hU hpU
  have hFy : F y ≠ 0 := fun hF0 => hyS (hzero y hyU hF0)
  rcases lt_trichotomy (F y) 0 with hnegy | hF0 | hposy
  · -- F y < 0: the negative sign region avoids frontier S and contains an exterior
    -- point, hence lies entirely in Sᶜ; so S ∩ U can only carry F ≥ 0.
    right
    have hdis : Disjoint {z | z ∈ U ∧ F z < 0} (frontier S) := by
      rw [Set.disjoint_left]
      intro z hz hfz
      exact ne_of_lt hz.2 (hfront z hz.1 hfz)
    have hout : ({z | z ∈ U ∧ F z < 0} \ S).Nonempty := ⟨y, ⟨hyU, hnegy⟩, hyS⟩
    have hsub :=
      subset_compl_of_preconnected_avoids_frontier S {z | z ∈ U ∧ F z < 0} hS hneg hdis hout
    intro w hw
    by_contra hlt
    have hw' : w ∈ {z | z ∈ U ∧ F z < 0} := ⟨hw.2, not_le.mp hlt⟩
    exact hsub hw' hw.1
  · exact (hFy hF0).elim
  · -- 0 < F y: symmetric argument with the positive sign region.
    left
    have hdis : Disjoint {z | z ∈ U ∧ 0 < F z} (frontier S) := by
      rw [Set.disjoint_left]
      intro z hz hfz
      exact ne_of_gt hz.2 (hfront z hz.1 hfz)
    have hout : ({z | z ∈ U ∧ 0 < F z} \ S).Nonempty := ⟨y, ⟨hyU, hposy⟩, hyS⟩
    have hsub :=
      subset_compl_of_preconnected_avoids_frontier S {z | z ∈ U ∧ 0 < F z} hS hpos hdis hout
    intro w hw
    by_contra hlt
    have hw' : w ∈ {z | z ∈ U ∧ 0 < F z} := ⟨hw.2, not_le.mp hlt⟩
    exact hsub hw' hw.1

end PNTF.BoundaryDefiningFunctionDraft

/-! A normal defining function obtained from a parametrization and ambient inverse coordinates. -/

noncomputable section
open Filter Topology

namespace PNTF.BoundaryDefiningFunctionDraft

/-- FORMALIZATION NOTE: the residual from the chart retraction, measured by the
normal functional. Its differential is the prescribed normal at the base point. -/
def normalFunction {E Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ : E → Y) (ψ : Y → E) (L : Y →L[ℝ] ℝ) (y : Y) : ℝ :=
  L (y - φ (ψ y))

/-- FORMALIZATION NOTE: the residual vanishes at every point where the inverse
coordinate identity holds. -/
lemma normalFunction_apply_chart
    {E Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ : E → Y) (ψ : Y → E) (L : Y →L[ℝ] ℝ) (x : E)
    (hleft : ψ (φ x) = x) : normalFunction φ ψ L (φ x) = 0 := by
  simp [normalFunction, hleft]

/-- FORMALIZATION NOTE: differentiating the local inverse coordinate identity
gives a left inverse of the tangent parametrization. -/
lemma derivative_left_inverse
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ : E → Y) (ψ : Y → E) (x : E) (P : E →L[ℝ] Y) (R : Y →L[ℝ] E)
    (hφ : HasFDerivAt φ P x) (hψ : HasFDerivAt ψ R (φ x))
    (hleft : ∀ᶠ z in 𝓝 x, ψ (φ z) = z) : R.comp P = ContinuousLinearMap.id ℝ E := by
  have hcomp : HasFDerivAt (fun z => z) (R.comp P) x :=
    (hψ.comp x hφ).congr_of_eventuallyEq (hleft.mono (fun _ h => h.symm))
  exact hcomp.unique (hasFDerivAt_id x)

/-- FORMALIZATION NOTE: the chart residual inherits C² regularity locally. -/
lemma contDiffAt_normalFunction
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ : E → Y) (ψ : Y → E) (L : Y →L[ℝ] ℝ) (x : E)
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ (φ x))
    (hleft : ψ (φ x) = x) : ContDiffAt ℝ 2 (normalFunction φ ψ L) (φ x) := by
  have hφ' : ContDiffAt ℝ 2 φ (ψ (φ x)) := by simpa only [hleft] using hφ
  exact L.contDiff.contDiffAt.comp (φ x) (contDiffAt_id.sub (hφ'.comp (φ x) hψ))

/-- FORMALIZATION NOTE: the normal annihilates the tangent image, so the
derivative of the chart-retraction term disappears after applying the normal. -/
lemma hasFDerivAt_normalFunction
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ : E → Y) (ψ : Y → E) (L : Y →L[ℝ] ℝ) (x : E)
    (P : E →L[ℝ] Y) (R : Y →L[ℝ] E)
    (hφ : HasFDerivAt φ P x) (hψ : HasFDerivAt ψ R (φ x))
    (hleft : ψ (φ x) = x) (hnormal : ∀ z, L (P z) = 0) :
    HasFDerivAt (normalFunction φ ψ L) L (φ x) := by
  have hφ' : HasFDerivAt φ P (ψ (φ x)) := by simpa only [hleft] using hφ
  have hder := L.hasFDerivAt.comp (φ x) ((hasFDerivAt_id (φ x)).sub (hφ'.comp (φ x) hψ))
  have heq : L.comp (ContinuousLinearMap.id ℝ Y - P.comp R) = L := by
    ext y
    simp [hnormal]
  rw [heq] at hder
  convert hder using 1
  rfl

end PNTF.BoundaryDefiningFunctionDraft

/-! The inverse function theorem straightens the normal defining function. -/

noncomputable section
open Filter Topology Set

namespace PNTF.BoundaryDefiningFunctionDraft

/-- FORMALIZATION NOTE: the parametrization and its ambient inverse coordinates
produce a local ambient chart whose last coordinate is the normal defining function. -/
lemma exists_normal_chart
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (φ : E → Y) (ψ : Y → E) (L : Y →L[ℝ] ℝ) (x : E)
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ (φ x))
    (hleft : ∀ᶠ z in 𝓝 x, ψ (φ z) = z) (hL : L ≠ 0)
    (hker : ∀ y, L y = 0 ↔ y ∈ LinearMap.range (fderiv ℝ φ x).toLinearMap) :
    ∃ e : OpenPartialHomeomorph Y (E × ℝ), φ x ∈ e.source ∧
      ∀ y, e y = (ψ y, normalFunction φ ψ L y) := by
  have hleftx := hleft.self_of_nhds
  have hdφ := (hφ.differentiableAt (by norm_num)).hasFDerivAt
  have hdψ := (hψ.differentiableAt (by norm_num)).hasFDerivAt
  have hsplit := derivative_left_inverse φ ψ x _ _ hdφ hdψ hleft
  obtain ⟨a, ha⟩ := exists_normal_coordinates_equiv (fderiv ℝ φ x)
    (fderiv ℝ ψ (φ x)) L (fun z => congrArg (fun T : E →L[ℝ] E => T z) hsplit) hL hker
  have hnormal (z : E) : L ((fderiv ℝ φ x) z) = 0 := (hker _).mpr ⟨z, rfl⟩
  have hdF := hasFDerivAt_normalFunction φ ψ L x _ _ hdφ hdψ hleftx hnormal
  have hF := contDiffAt_normalFunction φ ψ L x hφ hψ hleftx
  let g : Y → E × ℝ := fun y => (ψ y, normalFunction φ ψ L y)
  have hder : HasFDerivAt g (a : Y →L[ℝ] E × ℝ) (φ x) := by
    have heq : (fderiv ℝ ψ (φ x)).prod L = (a : Y →L[ℝ] E × ℝ) := by
      apply ContinuousLinearMap.ext
      intro y
      exact (ha y).symm
    simpa only [heq] using hdψ.prodMk hdF
  have hg : ContDiffAt ℝ 2 g (φ x) := hψ.prodMk hF
  exact ⟨hg.toOpenPartialHomeomorph g hder (by norm_num),
    hg.mem_toOpenPartialHomeomorph_source hder (by norm_num), fun _ => rfl⟩

/-- FORMALIZATION NOTE: local injectivity of the ambient chart makes the
normal residual's zero set exactly the fixed set of the chart retraction. -/
lemma eventually_normalFunction_eq_zero_iff
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ : E → Y) (ψ : Y → E) (L : Y →L[ℝ] ℝ) (x : E)
    (hφ : ContinuousAt φ x) (hψ : ContinuousAt ψ (φ x))
    (hleft : ∀ᶠ z in 𝓝 x, ψ (φ z) = z)
    (e : OpenPartialHomeomorph Y (E × ℝ)) (hp : φ x ∈ e.source)
    (he : ∀ y, e y = (ψ y, normalFunction φ ψ L y)) :
    ∀ᶠ y in 𝓝 (φ x), normalFunction φ ψ L y = 0 ↔ φ (ψ y) = y := by
  have hx := hleft.self_of_nhds
  have htψ : Tendsto ψ (𝓝 (φ x)) (𝓝 x) := by simpa only [ContinuousAt, hx] using hψ
  have htφψ : Tendsto (fun y => φ (ψ y)) (𝓝 (φ x)) (𝓝 (φ x)) := hφ.tendsto.comp htψ
  filter_upwards [e.open_source.mem_nhds hp, htφψ.eventually (e.open_source.mem_nhds hp),
    htψ.eventually hleft] with y hy hry hly
  constructor
  · intro hzero
    apply e.injOn hry hy
    rw [he, he, hly, normalFunction_apply_chart φ ψ L (ψ y) hly, hzero]
  · intro hfix
    simp [normalFunction, hfix]

/-- FORMALIZATION NOTE: a chart whose image is the local boundary identifies
that boundary with the fixed points of its retraction near the base point. -/
lemma eventually_mem_iff_retraction
    {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    (φ : E → Y) (ψ : Y → E) (x : E) (U : Set E) (W M : Set Y)
    (hU : U ∈ 𝓝 x) (hW : W ∈ 𝓝 (φ x)) (hψ : ContinuousAt ψ (φ x))
    (hx : ψ (φ x) = x) (himage : φ '' U = M ∩ W)
    (hleft : ∀ z ∈ U, ψ (φ z) = z) :
    ∀ᶠ y in 𝓝 (φ x), y ∈ M ↔ φ (ψ y) = y := by
  have htψ : Tendsto ψ (𝓝 (φ x)) (𝓝 x) := by simpa only [ContinuousAt, hx] using hψ
  filter_upwards [hW, htψ.eventually hU] with y hyW hyU
  constructor
  · intro hyM
    obtain ⟨z, hz, rfl⟩ := himage.symm ▸ (show y ∈ M ∩ W from ⟨hyM, hyW⟩)
    rw [hleft z hz]
  · intro hfix
    have hmem : φ (ψ y) ∈ M ∩ W := himage ▸ mem_image_of_mem φ hyU
    simpa only [hfix] using hmem.1

end PNTF.BoundaryDefiningFunctionDraft

/-! Small convex target neighborhoods give connected strict sign regions in a local chart. -/

noncomputable section
open Filter Topology Set

namespace PNTF.BoundaryDefiningFunctionDraft

/-- FORMALIZATION NOTE: convex intervals in the last coordinate pull back to
connected regions when the remaining target neighborhood is convex. -/
lemma isPreconnected_chart_sign_region
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y (E × ℝ)) (F : Y → ℝ)
    (hcoord : ∀ y ∈ e.source, (e y).2 = F y)
    (T : Set (E × ℝ)) (hT : T ⊆ e.target) (hconv : Convex ℝ T)
    (I : Set ℝ) (hI : Convex ℝ I) :
    IsPreconnected {y | y ∈ e.symm '' T ∧ F y ∈ I} := by
  have hvalue (z : E × ℝ) (hz : z ∈ T) : F (e.symm z) = z.2 :=
    (hcoord _ (e.map_target (hT hz))).symm.trans (congrArg Prod.snd (e.right_inv (hT hz)))
  have heq : {y | y ∈ e.symm '' T ∧ F y ∈ I} =
      e.symm '' (T ∩ (Prod.snd ⁻¹' I)) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hI⟩
      exact ⟨z, ⟨hz, by simpa only [hvalue z hz, mem_preimage] using hI⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hI⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, by simpa only [hvalue z hz, mem_preimage] using hI⟩
  rw [heq]
  exact (hconv.inter (hI.linear_preimage (LinearMap.snd ℝ E ℝ))).isPreconnected.image
    e.symm (e.continuousOn_symm.mono (fun _ hz => hT hz.1))

/-- FORMALIZATION NOTE: inside any prescribed neighborhood, a local product
chart has a smaller open neighborhood with connected positive and negative sides. -/
lemma exists_open_nhds_preconnected_signs
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y (E × ℝ)) (F : Y → ℝ) (p : Y)
    (hp : p ∈ e.source) (hcoord : ∀ y ∈ e.source, (e y).2 = F y)
    (V : Set Y) (hV : V ∈ 𝓝 p) :
    ∃ U : Set Y, IsOpen U ∧ p ∈ U ∧ U ⊆ V ∧
      IsPreconnected {y | y ∈ U ∧ 0 < F y} ∧
      IsPreconnected {y | y ∈ U ∧ F y < 0} := by
  have hn : e.target ∩ e.symm ⁻¹' V ∈ 𝓝 (e p) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hp)) (e.tendsto_symm hp hV)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  have hT : Metric.ball (e p) r ⊆ e.target := fun _ hz => (hball hz).1
  refine ⟨e.symm '' Metric.ball (e p) r, ?_, ?_, ?_, ?_, ?_⟩
  · exact (e.symm.isOpen_image_iff_of_subset_source hT).mpr Metric.isOpen_ball
  · exact ⟨e p, Metric.mem_ball_self hr, e.left_inv hp⟩
  · rintro y ⟨z, hz, rfl⟩
    exact (hball hz).2
  · exact isPreconnected_chart_sign_region e F hcoord _ hT (convex_ball _ _)
      (Ioi 0) (convex_Ioi 0)
  · exact isPreconnected_chart_sign_region e F hcoord _ hT (convex_ball _ _)
      (Iio 0) (convex_Iio 0)

end PNTF.BoundaryDefiningFunctionDraft

/-! A smooth chart of the main boundary supplies a one-sided normal defining function. -/

noncomputable section
open Filter Topology Set

namespace PNTF.BoundaryDefiningFunctionDraft

open BoundaryNearestPointDraft

/-- FORMALIZATION NOTE: after thin branches are removed, the boundary of the
closed set locally equals the boundary of its interior, which the smooth chart parametrizes. -/
lemma eventually_frontier_iff_of_avoids_thinPart
    {Y : Type*} [TopologicalSpace Y] (S : Set Y) (hS : IsClosed S) (p : Y)
    (hp : p ∉ closure (thinPart S)) :
    ∀ᶠ y in 𝓝 p, y ∈ frontier S ↔ y ∈ frontier (interior S) := by
  filter_upwards [eventually_mem_iff_closure_interior S hS p hp] with y hy
  simp only [hS.frontier_eq, isOpen_interior.frontier_eq, Set.mem_sdiff]
  exact and_congr_left (fun _ => hy)

/-- FORMALIZATION NOTE: a local product chart whose zero slice is the boundary
puts a closed set on one weak-sign side near a boundary point. -/
lemma eventually_side_of_normal_chart
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
    (S : Set Y) (hS : IsClosed S) (F : Y → ℝ) (p : Y) (hp : p ∈ frontier S)
    (e : OpenPartialHomeomorph Y (E × ℝ)) (hpe : p ∈ e.source)
    (hcoord : ∀ y ∈ e.source, (e y).2 = F y)
    (hzero : ∀ᶠ y in 𝓝 p, F y = 0 ↔ y ∈ frontier S) :
    (∀ᶠ y in 𝓝 p, y ∈ S → F y ≤ 0) ∨ (∀ᶠ y in 𝓝 p, y ∈ S → 0 ≤ F y) := by
  obtain ⟨V, hV, hopenV, hpV⟩ := eventually_nhds_iff.mp hzero
  obtain ⟨U, hU, hpU, hUV, hpos, hneg⟩ :=
    exists_open_nhds_preconnected_signs e F p hpe hcoord V (hopenV.mem_nhds hpV)
  have hzeroS (y : Y) (hy : y ∈ U) (hz : F y = 0) : y ∈ S := by
    have hfront := (hV y (hUV hy)).mp hz
    simpa only [hS.closure_eq] using frontier_subset_closure hfront
  have hfront (y : Y) (hy : y ∈ U) (hf : y ∈ frontier S) : F y = 0 :=
    (hV y (hUV hy)).mpr hf
  rcases exists_side_of_preconnected_signs S U F p hS hU hpU hp hzeroS hfront hpos hneg with h | h
  · exact Or.inl ((hU.eventually_mem hpU).mono (fun y hy hyS => h y ⟨hyS, hy⟩))
  · exact Or.inr ((hU.eventually_mem hpU).mono (fun y hy hyS => h y ⟨hyS, hy⟩))

/-- FORMALIZATION NOTE: the smooth parametrization and ambient inverse chart,
the tangent-normal kernel identity, and thin-branch avoidance supply all defining-function
data, including the one-sided sign up to normal orientation. -/
lemma normal_data_of_smooth_boundary_chart
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (S : Set Y) (hS : IsClosed S) (φ : E → Y) (ψ : Y → E)
    (L : Y →L[ℝ] ℝ) (x : E) (U : Set E) (W : Set Y)
    (hU : U ∈ 𝓝 x) (hW : W ∈ 𝓝 (φ x))
    (himage : φ '' U = frontier (interior S) ∩ W)
    (hleft : ∀ z ∈ U, ψ (φ z) = z)
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ (φ x))
    (hL : L ≠ 0)
    (hker : ∀ y, L y = 0 ↔ y ∈ LinearMap.range (fderiv ℝ φ x).toLinearMap)
    (hthin : φ x ∉ closure (thinPart S)) :
    ContDiffAt ℝ 2 (normalFunction φ ψ L) (φ x) ∧
    HasFDerivAt (normalFunction φ ψ L) L (φ x) ∧
    normalFunction φ ψ L (φ x) = 0 ∧
    ((∀ᶠ y in 𝓝 (φ x), y ∈ S → normalFunction φ ψ L y ≤ 0) ∨
      (∀ᶠ y in 𝓝 (φ x), y ∈ S → 0 ≤ normalFunction φ ψ L y)) := by
  have hxU := mem_of_mem_nhds hU
  have hx := hleft x hxU
  have hleft' : ∀ᶠ z in 𝓝 x, ψ (φ z) = z := eventually_of_mem hU hleft
  have hpM : φ x ∈ frontier (interior S) := by
    have hmem := himage ▸ mem_image_of_mem φ hxU
    exact hmem.1
  obtain ⟨e, hpe, he⟩ := exists_normal_chart φ ψ L x hφ hψ hleft' hL hker
  have hzero := eventually_normalFunction_eq_zero_iff φ ψ L x hφ.continuousAt
    hψ.continuousAt hleft' e hpe he
  have hmem := eventually_mem_iff_retraction φ ψ x U W (frontier (interior S))
    hU hW hψ.continuousAt hx himage hleft
  have hfront := eventually_frontier_iff_of_avoids_thinPart S hS (φ x) hthin
  have hzero' : ∀ᶠ y in 𝓝 (φ x), normalFunction φ ψ L y = 0 ↔ y ∈ frontier S := by
    filter_upwards [hzero, hmem, hfront] with y hz hm hf
    exact hz.trans (hm.symm.trans hf.symm)
  refine ⟨contDiffAt_normalFunction φ ψ L x hφ hψ hx, ?_,
    normalFunction_apply_chart φ ψ L x hx, ?_⟩
  · exact hasFDerivAt_normalFunction φ ψ L x _ _
      (hφ.differentiableAt (by norm_num)).hasFDerivAt
      (hψ.differentiableAt (by norm_num)).hasFDerivAt hx
      (fun z => (hker _).mpr ⟨z, rfl⟩)
  · exact eventually_side_of_normal_chart S hS _ (φ x) (frontier_interior_subset hpM)
      e hpe (fun y _ => congrArg Prod.snd (he y)) hzero'

end PNTF.BoundaryDefiningFunctionDraft

/-! Normal functionals of codimension-one subspaces and split tangent maps. -/

noncomputable section

namespace PNTF.BoundaryNormalDraft

/-- Auxiliary: a nonzero real linear functional is surjective. -/
private lemma surjective_of_ne_zero_real
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (φ : Y →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) :
    Function.Surjective φ := by
  intro r
  have hx : ∃ x, φ x ≠ 0 := by
    contrapose! hφ
    ext x
    exact hφ x
  obtain ⟨x, hx⟩ := hx
  refine ⟨(r / φ x) • x, ?_⟩
  rw [LinearMap.map_smul, smul_eq_mul]
  field_simp

/-- FORMALIZATION NOTE: every real hyperplane is the kernel of a nonzero
continuous linear functional. -/
lemma exists_normal_of_codim_one
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (T : Submodule ℝ Y) (hdim : Module.finrank ℝ T + 1 = Module.finrank ℝ Y) :
    ∃ L : Y →L[ℝ] ℝ, L ≠ 0 ∧ LinearMap.ker L.toLinearMap = T := by
  have hTlt : T < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop, finrank_top] at hdim
    omega
  obtain ⟨φ, hφne, hφmap⟩ := T.exists_dual_map_eq_bot_of_lt_top hTlt inferInstance
  have hTker : T ≤ LinearMap.ker φ := LinearMap.le_ker_iff_map.mpr hφmap
  have hnull := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top_of_surjective φ (surjective_of_ne_zero_real φ hφne),
    finrank_top, CommSemiring.finrank_self] at hnull
  have hfeq : Module.finrank ℝ T = Module.finrank ℝ (LinearMap.ker φ) := by omega
  have hker : LinearMap.ker φ = T := (Submodule.eq_of_le_of_finrank_eq hTker hfeq).symm
  refine ⟨LinearMap.toContinuousLinearMap φ, ?_, ?_⟩
  · intro h
    apply hφne
    have := congrArg LinearMap.toContinuousLinearMap.symm h
    simpa using this
  · simp [hker]

/-- FORMALIZATION NOTE: a split tangent parametrization of dimension one less
than the ambient space supplies the normal-kernel input of the defining-function argument. -/
lemma exists_normal_of_split_tangent
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (P : E →L[ℝ] Y) (R : Y →L[ℝ] E) (hleft : ∀ z, R (P z) = z)
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ Y) :
    ∃ L : Y →L[ℝ] ℝ, L ≠ 0 ∧
      ∀ y, L y = 0 ↔ y ∈ LinearMap.range P.toLinearMap := by
  have hinj : Function.Injective P.toLinearMap := Function.LeftInverse.injective hleft
  have hfr : Module.finrank ℝ (LinearMap.range P.toLinearMap) = Module.finrank ℝ E :=
    LinearMap.finrank_range_of_inj hinj
  obtain ⟨L, hLne, hLker⟩ := exists_normal_of_codim_one (LinearMap.range P.toLinearMap) (by omega)
  refine ⟨L, hLne, ?_⟩
  intro y
  change L.toLinearMap y = 0 ↔ y ∈ LinearMap.range P.toLinearMap
  simp only [← LinearMap.mem_ker, hLker]

/-- FORMALIZATION NOTE: once first-order stationarity gives containment in
the normal kernel, the expected differential rank gives equality. -/
lemma range_eq_ker_of_codim_one
    {V Y : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (D : V →ₗ[ℝ] Y) (L : Y →L[ℝ] ℝ) (hL : L ≠ 0)
    (hdim : Module.finrank ℝ (LinearMap.range D) + 1 = Module.finrank ℝ Y)
    (hnormal : ∀ v, L (D v) = 0) :
    LinearMap.range D = LinearMap.ker L.toLinearMap := by
  have hLne : L.toLinearMap ≠ 0 := fun h => hL (ContinuousLinearMap.coe_injective h)
  have hnull := L.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top_of_surjective L.toLinearMap
      (surjective_of_ne_zero_real L.toLinearMap hLne),
    finrank_top, CommSemiring.finrank_self] at hnull
  have hle : LinearMap.range D ≤ LinearMap.ker L.toLinearMap := by
    rintro v ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    exact hnormal w
  apply Submodule.eq_of_le_of_finrank_eq hle
  omega

end PNTF.BoundaryNormalDraft

/-! A one-sided defining function annihilates the differential of the image map. -/

noncomputable section
open Filter Topology Set

namespace PNTF.BoundaryNormalDraft

/-- FORMALIZATION NOTE: pull the local side inequality back along the image
map and use Fermat's theorem at the resulting scalar local maximum. -/
lemma comp_derivative_eq_zero_of_local_side
    {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V → Y) (D : V →L[ℝ] Y) (h : V) (F : Y → ℝ) (L : Y →L[ℝ] ℝ)
    (hΦ : HasFDerivAt Φ D h) (hF : HasFDerivAt F L (Φ h))
    (hside : ∀ᶠ y in 𝓝 (Φ h), y ∈ range Φ → F y ≤ F (Φ h)) :
    L.comp D = 0 := by
  have hmax : IsLocalMax (fun v => F (Φ v)) h := by
    filter_upwards [hΦ.continuousAt.eventually hside] with v hv
    exact hv (mem_range_self v)
  exact hmax.hasFDerivAt_eq_zero (hF.comp h hΦ)

/-- FORMALIZATION NOTE: the differential of a symmetric quadratic image is
twice its polarized multiplication map. -/
lemma hasFDerivAt_quadratic
    {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : V →L[ℝ] V →L[ℝ] Y) (hB : ∀ a b, B a b = B b a) (h : V) :
    HasFDerivAt (fun v => B v v) ((2 : ℝ) • B h) h := by
  have heq : B.precompR V h (ContinuousLinearMap.id ℝ V) +
      B.precompL V (ContinuousLinearMap.id ℝ V) h = (2 : ℝ) • B h := by
    apply ContinuousLinearMap.ext
    intro v
    change B h v + B v h = (2 : ℝ) • B h v
    rw [hB v h, two_smul]
  simpa only [id_eq, heq] using
    B.hasFDerivAt_of_bilinear (hasFDerivAt_id h) (hasFDerivAt_id h)

/-- FORMALIZATION NOTE: multiplication by the representation tuple is
annihilated by the oriented normal; this is the first-order boundary condition. -/
lemma normal_quadratic_image_of_local_side
    {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : V →L[ℝ] V →L[ℝ] Y) (hB : ∀ a b, B a b = B b a) (h : V)
    (F : Y → ℝ) (L : Y →L[ℝ] ℝ) (hF : HasFDerivAt F L (B h h))
    (hside : ∀ᶠ y in 𝓝 (B h h), y ∈ range (fun v => B v v) → F y ≤ F (B h h)) :
    ∀ a, L (B h a) = 0 := by
  have hzero := comp_derivative_eq_zero_of_local_side (fun v => B v v) _ h F L
    (hasFDerivAt_quadratic B hB h) hF hside
  intro a
  have ha := congrArg (fun T : V →L[ℝ] ℝ => T a) hzero
  have ha' : (2 : ℝ) * L (B h a) = 0 := by simpa using ha
  linarith

/-- FORMALIZATION NOTE: the nonzero factor two does not affect the differential image. -/
lemma range_fderiv_quadratic
    {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : V →L[ℝ] V →L[ℝ] Y) (hB : ∀ a b, B a b = B b a) (h : V) :
    LinearMap.range (fderiv ℝ (fun v => B v v) h).toLinearMap =
      LinearMap.range (B h).toLinearMap := by
  rw [(hasFDerivAt_quadratic B hB h).fderiv]
  exact LinearMap.range_smul (B h).toLinearMap 2 (by norm_num)

end PNTF.BoundaryNormalDraft

/-! A codimension-one boundary chart supplies its own oriented normal and defining function. -/

noncomputable section
open Filter Topology Set

namespace PNTF.BoundaryNormalDraft

open BoundaryDefiningFunctionDraft BoundaryNearestPointDraft

/-- FORMALIZATION NOTE: the left-inverse identity makes the chart differential
injective, so the dimension equation supplies its nonzero normal without a kernel hypothesis. -/
lemma exists_normal_of_boundary_chart
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (φ : E → Y) (ψ : Y → E) (x : E)
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ (φ x))
    (hleft : ∀ᶠ z in 𝓝 x, ψ (φ z) = z)
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ Y) :
    ∃ L : Y →L[ℝ] ℝ, L ≠ 0 ∧
      ∀ y, L y = 0 ↔ y ∈ LinearMap.range (fderiv ℝ φ x).toLinearMap := by
  have hsplit := derivative_left_inverse φ ψ x _ _
    (hφ.differentiableAt (by norm_num)).hasFDerivAt
    (hψ.differentiableAt (by norm_num)).hasFDerivAt hleft
  exact exists_normal_of_split_tangent (fderiv ℝ φ x) (fderiv ℝ ψ (φ x))
    (fun z => congrArg (fun T : E →L[ℝ] E => T z) hsplit) hdim

/-- FORMALIZATION NOTE: select and orient the normal at a smooth hypersurface
point. The resulting function has the closed set on its weak negative side. -/
lemma exists_oriented_normal_data_of_boundary_chart
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (S : Set Y) (hS : IsClosed S) (φ : E → Y) (ψ : Y → E)
    (x : E) (U : Set E) (W : Set Y)
    (hU : U ∈ 𝓝 x) (hW : W ∈ 𝓝 (φ x))
    (himage : φ '' U = frontier (interior S) ∩ W)
    (hleft : ∀ z ∈ U, ψ (φ z) = z)
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ (φ x))
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ Y)
    (hthin : φ x ∉ closure (thinPart S)) :
    ∃ (L : Y →L[ℝ] ℝ) (F : Y → ℝ), L ≠ 0 ∧
      (∀ y, L y = 0 ↔ y ∈ LinearMap.range (fderiv ℝ φ x).toLinearMap) ∧
      ContDiffAt ℝ 2 F (φ x) ∧ HasFDerivAt F L (φ x) ∧ F (φ x) = 0 ∧
      (∀ᶠ y in 𝓝 (φ x), y ∈ S → F y ≤ 0) := by
  obtain ⟨L, hL, hker⟩ := exists_normal_of_boundary_chart φ ψ x hφ hψ
    (eventually_of_mem hU hleft) hdim
  obtain ⟨hF, hdF, hFp, hside⟩ := normal_data_of_smooth_boundary_chart S hS φ ψ L x U W
    hU hW himage hleft hφ hψ hL hker hthin
  rcases hside with hside | hside
  · exact ⟨L, normalFunction φ ψ L, hL, hker, hF, hdF, hFp, hside⟩
  · refine ⟨-L, (fun y => -normalFunction φ ψ L y), neg_ne_zero.mpr hL,
      ?_, hF.neg, ?_, by simp only [hFp, neg_zero], ?_⟩
    · intro y
      change -L y = 0 ↔ y ∈ LinearMap.range (fderiv ℝ φ x).toLinearMap
      simpa only [neg_eq_zero] using hker y
    · convert hdF.neg using 1
    · filter_upwards [hside] with y hy hyS
      exact neg_nonpos.mpr (hy hyS)

end PNTF.BoundaryNormalDraft

/-! The one-sided first-order condition in coordinates of ternary forms. -/

noncomputable section
open Filter Topology Set
open scoped InnerProductSpace

namespace PNTF.BoundaryNormalDraft

open TernarySumSqDraft BoundarySecondOrderDraft BoundaryNearestPointDraft

/-- FORMALIZATION NOTE: the square differential image is exactly the degree-2d
product space generated by the representation, transported to ambient coordinates. -/
lemma range_coordinate_square_derivative {d n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : Module.Basis (Fin n) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] Y)
    (h : Fin (d + 1) → Sk d) :
    LinearMap.range
        (fderiv ℝ (fun u => coordinateTupleProduct b e (d + 1) u u)
          (fun i => b.equivFun (h i))).toLinearMap =
      (LinearMap.range (tupleProduct d (d + 1) h)).map e.toLinearMap := by
  rw [range_fderiv_quadratic _ (coordinateTupleProduct_symm b e)]
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨tupleProduct d (d + 1) h (fun i => b.equivFun.symm (u i)),
      ⟨fun i => b.equivFun.symm (u i), rfl⟩, ?_⟩
    simp only [coordinateTupleProduct_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe]
  · rintro ⟨z, ⟨a, rfl⟩, rfl⟩
    refine ⟨fun i => b.equivFun (a i), ?_⟩
    simp only [coordinateTupleProduct_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.coe_toLinearMap, ContinuousLinearMap.coe_coe]

/-- FORMALIZATION NOTE: the scalar first-order condition, tested on every tuple
variation, puts each representation component in the apolar ideal. -/
lemma mem_J_of_smooth_side {d n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : Module.Basis (Fin n) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] Y)
    (L : Functional d) (h : Fin (d + 1) → Sk d) (Λ : Y →L[ℝ] ℝ)
    (hΛ : ∀ y : Sk (2 * d), Λ (e y) = L y) (F : Y → ℝ)
    (hF : HasFDerivAt F Λ (e (tupleProduct d (d + 1) h h)))
    (hside : ∀ᶠ y in 𝓝 (e (tupleProduct d (d + 1) h h)),
      y ∈ squareImage e → F y ≤ F (e (tupleProduct d (d + 1) h h))) :
    ∀ k, h k ∈ J L d := by
  let u : Fin (d + 1) → Fin n → ℝ := fun i => b.equivFun (h i)
  have hu : coordinateTupleProduct b e (d + 1) u u = e (tupleProduct d (d + 1) h h) := by
    simp only [coordinateTupleProduct_apply, u, LinearEquiv.symm_apply_apply]
  have hF' : HasFDerivAt F Λ (coordinateTupleProduct b e (d + 1) u u) := hu.symm ▸ hF
  have hside' : ∀ᶠ y in 𝓝 (coordinateTupleProduct b e (d + 1) u u),
      y ∈ range (fun v => coordinateTupleProduct b e (d + 1) v v) →
        F y ≤ F (coordinateTupleProduct b e (d + 1) u u) := by
    simpa only [hu, range_coordinate_square] using hside
  have hnormal := normal_quadratic_image_of_local_side (coordinateTupleProduct b e (d + 1))
    (coordinateTupleProduct_symm b e) u F Λ hF' hside'
  apply mem_J_of_tuple_pair_zero L h
  intro a
  have ha := hnormal (fun i => b.equivFun (a i))
  simpa only [coordinateTupleProduct_apply, u, LinearEquiv.symm_apply_apply, hΛ] using ha

/-- FORMALIZATION NOTE: combine the newly proved first-order condition with
the full strict second-order theorem, using the same oriented normal. -/
lemma first_second_order_of_smooth_side {d n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (b : Module.Basis (Fin n) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] Y)
    (L : Functional d) (h : Fin (d + 1) → Sk d) (f : Y)
    (hLf : ∀ y : Sk (2 * d), ⟪f, e y⟫_ℝ = L y) (F : Y → ℝ)
    (hF : ContDiffAt ℝ 2 F (e (tupleProduct d (d + 1) h h)))
    (hder : HasFDerivAt F (innerSL ℝ f) (e (tupleProduct d (d + 1) h h)))
    (hside : ∀ᶠ y in 𝓝 (e (tupleProduct d (d + 1) h h)),
      y ∈ squareImage e → F y ≤ F (e (tupleProduct d (d + 1) h h))) :
    (∀ k, h k ∈ J L d) ∧
    (∀ a ∈ Syz h, L.ev (∑ k, (a k : S) ^ 2) ≤ 0 ∧
      (L.ev (∑ k, (a k : S) ^ 2) = 0 → ∀ k, a k ∈ J L d)) := by
  have hh := mem_J_of_smooth_side b e L h (innerSL ℝ f) hLf F hder hside
  refine ⟨hh, syz_nonpos_and_eq_of_smooth_side e L h hh f hLf F hF hder ?_⟩
  filter_upwards [hside.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyS
  exact hy hyS

end PNTF.BoundaryNormalDraft

/-! Codimension-one boundary charts give the first and strict second-order conditions. -/

noncomputable section
open Filter Topology Set
open scoped InnerProductSpace

namespace PNTF.BoundaryNormalDraft

open TernarySumSqDraft BoundarySecondOrderDraft BoundaryNearestPointDraft

/-- FORMALIZATION NOTE: the expected rank upgrades first-order annihilation
to equality between the representation product space and the normal kernel. -/
lemma product_range_eq_ker_of_smooth_side_and_rank {d n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (b : Module.Basis (Fin n) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] Y)
    (L : Functional d) (h : Fin (d + 1) → Sk d) (Λ : Y →L[ℝ] ℝ) (hΛne : Λ ≠ 0)
    (hΛ : ∀ y : Sk (2 * d), Λ (e y) = L y) (F : Y → ℝ)
    (hF : HasFDerivAt F Λ (e (tupleProduct d (d + 1) h h)))
    (hside : ∀ᶠ y in 𝓝 (e (tupleProduct d (d + 1) h h)),
      y ∈ squareImage e → F y ≤ F (e (tupleProduct d (d + 1) h h)))
    (hrank : Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun u => coordinateTupleProduct b e (d + 1) u u)
        (fun i => b.equivFun (h i))).toLinearMap) + 1 = Module.finrank ℝ Y) :
    LinearMap.range (tupleProduct d (d + 1) h) = LinearMap.ker L := by
  let u : Fin (d + 1) → Fin n → ℝ := fun i => b.equivFun (h i)
  let Φ := fun v => coordinateTupleProduct b e (d + 1) v v
  have hu : Φ u = e (tupleProduct d (d + 1) h h) := by
    simp only [Φ, coordinateTupleProduct_apply, u, LinearEquiv.symm_apply_apply]
  have hΦ : HasFDerivAt Φ (fderiv ℝ Φ u) u :=
    (hasFDerivAt_quadratic _ (coordinateTupleProduct_symm b e) u).differentiableAt.hasFDerivAt
  have hside' : ∀ᶠ y in 𝓝 (Φ u), y ∈ range Φ → F y ≤ F (Φ u) := by
    simpa only [hu, Φ, range_coordinate_square] using hside
  have hzero := comp_derivative_eq_zero_of_local_side Φ _ u F Λ hΦ (hu.symm ▸ hF) hside'
  have hrange := range_eq_ker_of_codim_one (fderiv ℝ Φ u).toLinearMap Λ hΛne hrank
    (fun v => congrArg (fun T : (Fin (d + 1) → Fin n → ℝ) →L[ℝ] ℝ => T v) hzero)
  have hrange' : (LinearMap.range (tupleProduct d (d + 1) h)).map e.toLinearMap =
      LinearMap.ker Λ.toLinearMap := by
    rw [← range_coordinate_square_derivative b e h]
    exact hrange
  ext y
  constructor
  · intro hy
    have hm : e y ∈ LinearMap.ker Λ.toLinearMap := hrange' ▸ ⟨y, hy, rfl⟩
    change L y = 0
    rw [← hΛ]
    exact hm
  · intro hy
    have hm : e y ∈ (LinearMap.range (tupleProduct d (d + 1) h)).map e.toLinearMap := by
      rw [hrange']
      change Λ (e y) = 0
      rw [hΛ]
      exact hy
    obtain ⟨z, hz, he⟩ := hm
    exact e.injective he ▸ hz

/-- FORMALIZATION NOTE: this is the exact polynomial formulation of the
kernel field required by `BoundaryCore`. -/
lemma polynomial_kernel_eq_of_product_range {d : ℕ}
    (L : Functional d) (h : Fin (d + 1) → Sk d)
    (hker : LinearMap.range (tupleProduct d (d + 1) h) = LinearMap.ker L) :
    ∀ f ∈ Sk (2 * d), L.ev f = 0 ↔
      ∃ a : Fin (d + 1) → Sk d, f = ∑ k, (a k : S) * h k := by
  intro f hf
  have hev : L.ev f = L ⟨f, hf⟩ := Functional.ev_coe L ⟨f, hf⟩
  rw [hev]
  constructor
  · intro hz
    have hm : (⟨f, hf⟩ : Sk (2 * d)) ∈ LinearMap.range (tupleProduct d (d + 1) h) :=
      hker.symm ▸ hz
    obtain ⟨a, ha⟩ := hm
    refine ⟨a, ?_⟩
    have he := congrArg (fun z : Sk (2 * d) => (z : S)) ha
    simpa only [tupleProduct_left_coe, sumMulH_apply] using he.symm
  · rintro ⟨a, ha⟩
    apply hker ▸ (show (⟨f, hf⟩ : Sk (2 * d)) ∈
      LinearMap.range (tupleProduct d (d + 1) h) from ?_)
    refine ⟨a, ?_⟩
    apply Subtype.ext
    simpa only [tupleProduct_left_coe, sumMulH_apply] using ha.symm

/-- FORMALIZATION NOTE: the chart dimension, smooth inverse coordinates,
thin-branch avoidance and the expected square-map rank suffice for the
normal, all first-order fields and strict B2. The normal is chosen with the geometric orientation. -/
lemma exists_boundary_conditions_of_chart_and_rank
    {d n : ℕ} {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (b : Module.Basis (Fin n) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] Y)
    (h : Fin (d + 1) → Sk d) (hS : IsClosed (squareImage e))
    (φ : E → Y) (ψ : Y → E) (x : E) (U : Set E) (W : Set Y)
    (hU : U ∈ 𝓝 x) (hW : W ∈ 𝓝 (φ x))
    (himage : φ '' U = frontier (interior (squareImage e)) ∩ W)
    (hleft : ∀ z ∈ U, ψ (φ z) = z)
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ (φ x))
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ Y)
    (hthin : φ x ∉ closure (thinPart (squareImage e)))
    (hrep : φ x = e (tupleProduct d (d + 1) h h))
    (hrank : Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun u => coordinateTupleProduct b e (d + 1) u u)
        (fun i => b.equivFun (h i))).toLinearMap) + 1 = Module.finrank ℝ Y) :
    ∃ L : Functional d, L ≠ 0 ∧ (∀ k, h k ∈ J L d) ∧
      (∀ y, L y = 0 ↔ e y ∈ LinearMap.range (fderiv ℝ φ x).toLinearMap) ∧
      (∀ f ∈ Sk (2 * d), L.ev f = 0 ↔
        ∃ a : Fin (d + 1) → Sk d, f = ∑ k, (a k : S) * h k) ∧
      (∀ a ∈ Syz h, L.ev (∑ k, (a k : S) ^ 2) ≤ 0 ∧
        (L.ev (∑ k, (a k : S) ^ 2) = 0 → ∀ k, a k ∈ J L d)) := by
  obtain ⟨Λ, F, hΛ, hker, hF, hdF, hFp, hside⟩ :=
    exists_oriented_normal_data_of_boundary_chart (squareImage e) hS φ ψ x U W
      hU hW himage hleft hφ hψ hdim hthin
  let L : Functional d := Λ.toLinearMap.comp e.toLinearMap
  have hcompat (y : Sk (2 * d)) : Λ (e y) = L y := rfl
  have hL : L ≠ 0 := by
    intro hz
    apply hΛ
    ext y
    change Λ y = 0
    have he := congrArg (fun ℓ : Functional d => ℓ (e.symm y)) hz
    simpa only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ContinuousLinearMap.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.zero_apply] using he
  have hF' : ContDiffAt ℝ 2 F (e (tupleProduct d (d + 1) h h)) := hrep ▸ hF
  have hdF' : HasFDerivAt F Λ (e (tupleProduct d (d + 1) h h)) := hrep ▸ hdF
  have hside' : ∀ᶠ y in 𝓝 (e (tupleProduct d (d + 1) h h)),
      y ∈ squareImage e → F y ≤ F (e (tupleProduct d (d + 1) h h)) := by
    rw [← hrep, hFp]
    exact hside
  let f := (InnerProductSpace.toDual ℝ Y).symm Λ
  have hf : innerSL ℝ f = Λ := by
    ext y
    exact InnerProductSpace.toDual_symm_apply
  have hLf (y : Sk (2 * d)) : ⟪f, e y⟫_ℝ = L y := by
    change (innerSL ℝ f) (e y) = L y
    rw [hf, hcompat]
  obtain ⟨hh, hsecond⟩ := first_second_order_of_smooth_side b e L h f hLf F hF'
    (hf.symm ▸ hdF') hside'
  have hrange := product_range_eq_ker_of_smooth_side_and_rank b e L h Λ hΛ hcompat F
    hdF' hside' hrank
  exact ⟨L, hL, hh, fun y => hker (e y),
    polynomial_kernel_eq_of_product_range L h hrange, hsecond⟩

end PNTF.BoundaryNormalDraft

/-! Transport the proved closedness of ternary square images to arbitrary
finite-dimensional inner-product coordinates and discharge that input. -/

noncomputable section
open Filter Topology
open scoped InnerProductSpace

namespace PNTF.BoundaryNearestPointDraft

open TernarySumSqDraft

/-- FORMALIZATION NOTE: strict B2 needs only a smooth
interior-side description and avoidance of the thin-part closure; closedness
of the actual ternary square image is supplied by the properness proof. -/
lemma syz_nonpos_and_eq_of_good_smooth_interior_side
    {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    (e : Sk (2 * d) ≃ₗ[ℝ] Y) (L : Functional d) (h : Fin (d + 1) → Sk d)
    (hh : ∀ k, h k ∈ J L d) (f : Y)
    (hLf : ∀ y : Sk (2 * d), ⟪f, e y⟫_ℝ = L y) (F : Y → ℝ)
    (hF : ContDiffAt ℝ 2 F (e (tupleProduct d (d + 1) h h)))
    (hder : HasFDerivAt F (innerSL ℝ f) (e (tupleProduct d (d + 1) h h)))
    (hp : e (tupleProduct d (d + 1) h h) ∉ closure (thinPart (squareImage e)))
    (hside : ∀ᶠ y in 𝓝 (e (tupleProduct d (d + 1) h h)), y ∈ interior (squareImage e) →
      F y ≤ F (e (tupleProduct d (d + 1) h h))) :
    ∀ a ∈ Syz h, L.ev (∑ k, (a k : S) ^ 2) ≤ 0 ∧
      (L.ev (∑ k, (a k : S) ^ 2) = 0 → ∀ k, a k ∈ J L d) := by
  exact syz_nonpos_and_eq_of_smooth_interior_side e L h hh f hLf F
    (isClosed_squareImage e) hF hder hp hside

end PNTF.BoundaryNearestPointDraft

/-! Linear independence of a boundary representation from the second-order
sign and one positive square. This is the B4 step, without choosing rotations. -/

noncomputable section

namespace PNTF.BoundarySecondOrderDraft

/-- FORMALIZATION NOTE: the existing positive-index part of B3 supplies a
positive square direction before passing to the apolar quotient. -/
lemma exists_pos_square_of_one_le_sigPos {d : ℕ} (L : Functional d)
    (hpos : 1 ≤ sigPos (QA L)) : ∃ g : Sk d, 0 < L.ev ((g : S) ^ 2) := by
  rw [sigPos_QA_eq] at hpos
  obtain ⟨V, hV, hdef⟩ := exists_finrank_eq_sigPos_and_posDef (QL L)
  have hdim : 0 < Module.finrank ℝ V := by omega
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨v, ?_⟩
  have ht := hdef v hv
  change 0 < L.ev (((v : Sk d) : S) * ((v : Sk d) : S)) at ht
  simpa only [pow_two] using ht

/-- FORMALIZATION NOTE: a scalar relation among the h_k, multiplied by a
positive-square direction, is a syzygy. The second-order sign forces every
coefficient of that relation to vanish, giving the existing B4 field. -/
lemma linearIndependent_of_syz_nonpos_of_pos_square {d : ℕ}
    (L : Functional d) (h : Fin (d + 1) → Sk d)
    (hsyz : ∀ a ∈ Syz h, L.ev (∑ k, (a k : S) ^ 2) ≤ 0)
    (g : Sk d) (hg : 0 < L.ev ((g : S) ^ 2)) :
    LinearIndependent ℝ (fun k => (h k : S)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let a : Fin (d + 1) → Sk d := fun k => c k • g
  have ha : a ∈ Syz h := by
    change ∑ k, (a k : S) * (h k : S) = 0
    have heq : (∑ k, (a k : S) * (h k : S)) =
        (g : S) * (∑ k, c k • (h k : S)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [a, SetLike.val_smul, smul_mul_assoc, mul_smul_comm]
    rw [heq, hc, mul_zero]
  have hvalue : L.ev (∑ k, (a k : S) ^ 2) =
      (∑ k, c k ^ 2) * L.ev ((g : S) ^ 2) := by
    simp only [a, SetLike.val_smul, smul_pow, map_sum, map_smul, smul_eq_mul,
      Finset.sum_mul]
  have hs := hsyz a ha
  rw [hvalue] at hs
  have hnonneg : 0 ≤ ∑ k, c k ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg (c k))
  have hzero : ∑ k, c k ^ 2 = 0 := by nlinarith
  intro k
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j))).mp hzero
    k (Finset.mem_univ k)
  exact sq_eq_zero_iff.mp hk

/-- FORMALIZATION NOTE: B4 follows from the nonpositive part of B2 and the
positive-index part of B3. This conclusion has exactly the existing field type. -/
lemma linearIndependent_of_syz_nonpos_of_one_le_sigPos {d : ℕ}
    (L : Functional d) (h : Fin (d + 1) → Sk d)
    (hsyz : ∀ a ∈ Syz h, L.ev (∑ k, (a k : S) ^ 2) ≤ 0)
    (hpos : 1 ≤ sigPos (QA L)) : LinearIndependent ℝ (fun k => (h k : S)) := by
  obtain ⟨g, hg⟩ := exists_pos_square_of_one_le_sigPos L hpos
  exact linearIndependent_of_syz_nonpos_of_pos_square L h hsyz g hg

end PNTF.BoundarySecondOrderDraft

/-! An interior point of the full ternary square cone forces every nonzero
annihilating functional to take both signs on squares. -/

noncomputable section
open Filter Topology Set

namespace PNTF.BoundaryIndexDraft

/-- FORMALIZATION NOTE: a topological interior point allows a small positive
perturbation in every algebraic direction. -/
lemma exists_add_smul_mem_sosCone {d : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : Sk (2 * d) ≃ₗ[ℝ] Y) (p : Sk (2 * d))
    (hp : e p ∈ interior (sosConeCoordinates e)) (f : Sk (2 * d)) :
    ∃ ε : ℝ, 0 < ε ∧ ((p + ε • f : Sk (2 * d)) : S) ∈ sosCone d := by
  have hnhds := mem_interior_iff_mem_nhds.mp hp
  have hcont : Continuous (fun ε : ℝ => e p + ε • e f) := by fun_prop
  have hevent : ∀ᶠ ε in 𝓝 (0 : ℝ), e p + ε • e f ∈ sosConeCoordinates e :=
    hcont.continuousAt.eventually_mem (by simpa using hnhds)
  obtain ⟨ε, hε, hpos⟩ := ((eventually_nhdsWithin_of_eventually_nhds hevent :
    ∀ᶠ ε in 𝓝[Set.Ioi 0] (0 : ℝ), _).and self_mem_nhdsWithin).exists
  refine ⟨ε, hpos, (mem_sosConeCoordinates e _).mp ?_⟩
  simpa only [map_add, map_smul] using hε

/-- FORMALIZATION NOTE: nonnegativity on individual squares extends to every
finite sum, including sums of arbitrary length. -/
lemma functional_nonneg_on_sosCone {d : ℕ} (L : Functional d)
    (H : ∀ g : Sk d, 0 ≤ L.ev ((g : S) ^ 2)) {p : S} (hp : p ∈ sosCone d) :
    0 ≤ L.ev p := by
  obtain ⟨r, h, hh, rfl⟩ := hp
  rw [map_sum]
  exact Finset.sum_nonneg (fun k _ => H ⟨h k, hh k⟩)

/-- FORMALIZATION NOTE: nonpositivity on individual squares extends to all sums. -/
lemma functional_nonpos_on_sosCone {d : ℕ} (L : Functional d)
    (H : ∀ g : Sk d, L.ev ((g : S) ^ 2) ≤ 0) {p : S} (hp : p ∈ sosCone d) :
    L.ev p ≤ 0 := by
  obtain ⟨r, h, hh, rfl⟩ := hp
  rw [map_sum]
  exact Finset.sum_nonpos (fun k _ => H ⟨h k, hh k⟩)

/-- FORMALIZATION NOTE: if a nonzero functional vanishes at an algebraic
interior point, neither sign can hold on all squares. -/
lemma exists_neg_and_pos_square_of_algebraic_interior {d : ℕ}
    (L : Functional d) (hL : L ≠ 0) (p : Sk (2 * d)) (hLp : L p = 0)
    (hp : ∀ f : Sk (2 * d), ∃ ε : ℝ,
      0 < ε ∧ ((p + ε • f : Sk (2 * d)) : S) ∈ sosCone d) :
    (∃ g : Sk d, L.ev ((g : S) ^ 2) < 0) ∧
      ∃ g : Sk d, 0 < L.ev ((g : S) ^ 2) := by
  constructor
  · by_contra hc
    have H : ∀ g : Sk d, 0 ≤ L.ev ((g : S) ^ 2) :=
      fun g => not_lt.mp (fun hg => hc ⟨g, hg⟩)
    apply hL
    have key (f : Sk (2 * d)) : 0 ≤ L f := by
      obtain ⟨ε, hε, hm⟩ := hp f
      have hsign := functional_nonneg_on_sosCone L H hm
      rw [Functional.ev_coe, map_add, map_smul, hLp, zero_add, smul_eq_mul] at hsign
      exact nonneg_of_mul_nonneg_right hsign hε
    ext f
    have h₁ := key f
    have h₂ := key (-f)
    rw [map_neg] at h₂
    change L f = 0
    linarith
  · by_contra hc
    have H : ∀ g : Sk d, L.ev ((g : S) ^ 2) ≤ 0 :=
      fun g => not_lt.mp (fun hg => hc ⟨g, hg⟩)
    apply hL
    have key (f : Sk (2 * d)) : L f ≤ 0 := by
      obtain ⟨ε, hε, hm⟩ := hp f
      have hsign := functional_nonpos_on_sosCone L H hm
      rw [Functional.ev_coe, map_add, map_smul, hLp, zero_add, smul_eq_mul] at hsign
      exact nonpos_of_mul_nonpos_right hsign hε
    ext f
    have h₁ := key f
    have h₂ := key (-f)
    rw [map_neg] at h₂
    change L f = 0
    linarith

/-- FORMALIZATION NOTE: coordinate interior is sufficient to produce both
square signs, with no preassigned orientation of the functional. -/
lemma exists_neg_and_pos_square_of_interior {d : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : Sk (2 * d) ≃ₗ[ℝ] Y) (L : Functional d) (hL : L ≠ 0)
    (p : Sk (2 * d)) (hLp : L p = 0)
    (hp : e p ∈ interior (sosConeCoordinates e)) :
    (∃ g : Sk d, L.ev ((g : S) ^ 2) < 0) ∧
      ∃ g : Sk d, 0 < L.ev ((g : S) ^ 2) :=
  exists_neg_and_pos_square_of_algebraic_interior L hL p hLp
    (exists_add_smul_mem_sosCone e p hp)

end PNTF.BoundaryIndexDraft

/-! Positive and negative square directions give the two boundary inertia bounds. -/

noncomputable section

namespace PNTF.BoundaryIndexDraft

/-- FORMALIZATION NOTE: a positive vector spans a positive-definite line. -/
lemma one_le_sigPos_of_pos
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (v : V) (hv : 0 < Q v) : 1 ≤ sigPos Q := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  have hpos : (Q.restrict (Submodule.span ℝ {v})).PosDef := by
    rintro ⟨x, hx⟩ hx0
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have ha : a ≠ 0 := by
      rintro rfl
      exact hx0 (by simp)
    rw [QuadraticMap.restrict_apply, Q.map_smul, smul_eq_mul]
    exact mul_pos (mul_self_pos.mpr ha) hv
  have := le_sigPos_of_posDef Q hpos
  rwa [finrank_span_singleton hv0] at this

/-- FORMALIZATION NOTE: a negative vector spans a negative-definite line. -/
lemma one_le_sigNeg_of_neg
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (v : V) (hv : Q v < 0) : 1 ≤ sigNeg Q := by
  have := one_le_sigPos_of_pos (-Q) v (by simpa using neg_pos.mpr hv)
  rwa [sigPos_neg] at this

/-- FORMALIZATION NOTE: passing to the apolar quotient preserves the positive index. -/
lemma one_le_sigPos_QA_of_pos_square {d : ℕ} (L : Functional d)
    (g : Sk d) (hg : 0 < L.ev ((g : S) ^ 2)) : 1 ≤ sigPos (QA L) := by
  rw [sigPos_QA_eq]
  apply one_le_sigPos_of_pos (QL L) g
  simpa [QL, pow_two] using hg

/-- FORMALIZATION NOTE: passing to the apolar quotient preserves the negative index. -/
lemma one_le_sigNeg_QA_of_neg_square {d : ℕ} (L : Functional d)
    (g : Sk d) (hg : L.ev ((g : S) ^ 2) < 0) : 1 ≤ sigNeg (QA L) := by
  rw [sigNeg_QA_eq]
  apply one_le_sigNeg_of_neg (QL L) g
  simpa [QL, pow_two] using hg

end PNTF.BoundaryIndexDraft

/-! Interior square-cone geometry supplies B3 and then the already proved B4. -/

noncomputable section
open Set

namespace PNTF.BoundaryIndexDraft

open TernarySumSqDraft BoundarySecondOrderDraft

/-- FORMALIZATION NOTE: first-order apolar membership makes the normal vanish
at the represented boundary point. -/
lemma functional_tupleProduct_self_eq_zero {d r : ℕ}
    (L : Functional d) (h : Fin r → Sk d) (hh : ∀ k, h k ∈ J L d) :
    L (tupleProduct d r h h) = 0 := by
  rw [functional_tupleProduct_eq_sum_pair]
  exact Finset.sum_eq_zero (fun k _ => pair_eq_zero_of_mem_J (hh k) (h k))

/-- FORMALIZATION NOTE: the nonzero boundary normal has both inertia indices
positive because the represented point lies inside the full square cone. -/
lemma one_le_indices_of_interior {d r : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : Sk (2 * d) ≃ₗ[ℝ] Y) (L : Functional d) (hL : L ≠ 0)
    (h : Fin r → Sk d) (hh : ∀ k, h k ∈ J L d)
    (hp : e (tupleProduct d r h h) ∈ interior (sosConeCoordinates e)) :
    1 ≤ sigPos (QA L) ∧ 1 ≤ sigNeg (QA L) := by
  obtain ⟨⟨gneg, hneg⟩, ⟨gpos, hpos⟩⟩ := exists_neg_and_pos_square_of_interior
    e L hL (tupleProduct d r h h) (functional_tupleProduct_self_eq_zero L h hh) hp
  exact ⟨one_le_sigPos_QA_of_pos_square L gpos hpos,
    one_le_sigNeg_QA_of_neg_square L gneg hneg⟩

/-- FORMALIZATION NOTE: B3 from interior geometry and the sign part of B2
together imply the paper's linear independence condition B4. -/
lemma indices_and_linearIndependent_of_interior {d : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : Sk (2 * d) ≃ₗ[ℝ] Y) (L : Functional d) (hL : L ≠ 0)
    (h : Fin (d + 1) → Sk d) (hh : ∀ k, h k ∈ J L d)
    (hp : e (tupleProduct d (d + 1) h h) ∈ interior (sosConeCoordinates e))
    (hsyz : ∀ a ∈ Syz h, L.ev (∑ k, (a k : S) ^ 2) ≤ 0) :
    (1 ≤ sigPos (QA L)) ∧ (1 ≤ sigNeg (QA L)) ∧
      LinearIndependent ℝ (fun k => (h k : S)) := by
  obtain ⟨hpos, hneg⟩ := one_le_indices_of_interior e L hL h hh hp
  exact ⟨hpos, hneg, linearIndependent_of_syz_nonpos_of_one_le_sigPos L h hsyz hpos⟩

end PNTF.BoundaryIndexDraft

/-! Boundary charts at interior points of the full square cone give B3 and B4;
adding the remaining no-common-zero input produces the existing BoundaryCore. -/

noncomputable section
open Filter Topology Set

namespace PNTF.BoundaryIndexDraft

open TernarySumSqDraft BoundarySecondOrderDraft BoundaryNearestPointDraft BoundaryNormalDraft

/-- FORMALIZATION NOTE: the actual square image is closed by properness.
Together with an interior point of the full cone, the chart and expected rank
produce all boundary fields except the complex base-locus condition. -/
lemma exists_boundary_conditions_of_interior_chart_and_rank
    {d n : ℕ} {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (b : Module.Basis (Fin n) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] Y)
    (h : Fin (d + 1) → Sk d)
    (φ : E → Y) (ψ : Y → E) (x : E) (U : Set E) (W : Set Y)
    (hU : U ∈ 𝓝 x) (hW : W ∈ 𝓝 (φ x))
    (himage : φ '' U = frontier (interior (squareImage e)) ∩ W)
    (hleft : ∀ z ∈ U, ψ (φ z) = z)
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ (φ x))
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ Y)
    (hthin : φ x ∉ closure (thinPart (squareImage e)))
    (hrep : φ x = e (tupleProduct d (d + 1) h h))
    (hp : φ x ∈ interior (sosConeCoordinates e))
    (hrank : Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun u => coordinateTupleProduct b e (d + 1) u u)
        (fun i => b.equivFun (h i))).toLinearMap) + 1 = Module.finrank ℝ Y) :
    ∃ L : Functional d, L ≠ 0 ∧ (∀ k, h k ∈ J L d) ∧
      (∀ y, L y = 0 ↔ e y ∈ LinearMap.range (fderiv ℝ φ x).toLinearMap) ∧
      (∀ f ∈ Sk (2 * d), L.ev f = 0 ↔
        ∃ a : Fin (d + 1) → Sk d, f = ∑ k, (a k : S) * h k) ∧
      (∀ a ∈ Syz h, L.ev (∑ k, (a k : S) ^ 2) ≤ 0 ∧
        (L.ev (∑ k, (a k : S) ^ 2) = 0 → ∀ k, a k ∈ J L d)) ∧
      (1 ≤ sigPos (QA L)) ∧ (1 ≤ sigNeg (QA L)) ∧
      LinearIndependent ℝ (fun k => (h k : S)) := by
  obtain ⟨L, hL, hh, htangent, hker, hsecond⟩ :=
    exists_boundary_conditions_of_chart_and_rank b e h (isClosed_squareImage e)
      φ ψ x U W hU hW himage hleft hφ hψ hdim hthin hrep hrank
  obtain ⟨hpos, hneg, hindep⟩ := indices_and_linearIndependent_of_interior e L hL h hh
    (hrep ▸ hp) (fun a ha => (hsecond a ha).1)
  exact ⟨L, hL, hh, htangent, hker, hsecond, hpos, hneg, hindep⟩

/-- FORMALIZATION NOTE: a `BoundaryCore` constructed from
explicit geometric inputs; complex base-locus avoidance is an input here.
The representation and tangent identification are kept for the lifting step. -/
lemma exists_boundaryCore_of_interior_chart_and_rank
    {d n : ℕ} {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (b : Module.Basis (Fin n) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] Y)
    (h : Fin (d + 1) → Sk d)
    (φ : E → Y) (ψ : Y → E) (x : E) (U : Set E) (W : Set Y)
    (hU : U ∈ 𝓝 x) (hW : W ∈ 𝓝 (φ x))
    (himage : φ '' U = frontier (interior (squareImage e)) ∩ W)
    (hleft : ∀ z ∈ U, ψ (φ z) = z)
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ (φ x))
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ Y)
    (hthin : φ x ∉ closure (thinPart (squareImage e)))
    (hrep : φ x = e (tupleProduct d (d + 1) h h))
    (hp : φ x ∈ interior (sosConeCoordinates e))
    (hrank : Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun u => coordinateTupleProduct b e (d + 1) u u)
        (fun i => b.equivFun (h i))).toLinearMap) + 1 = Module.finrank ℝ Y)
    (hno : ¬ HasCommonComplexZero (Set.range fun k => (h k : S))) :
    ∃ B : BoundaryCore d, B.h = h ∧
      ∀ y, B.L y = 0 ↔ e y ∈ LinearMap.range (fderiv ℝ φ x).toLinearMap := by
  obtain ⟨L, hL, hh, htangent, hker, hsecond, hpos, hneg, hindep⟩ :=
    exists_boundary_conditions_of_interior_chart_and_rank b e h φ ψ x U W
      hU hW himage hleft hφ hψ hdim hthin hrep hp hrank
  let B : BoundaryCore d := {
    L := L
    L_ne_zero := hL
    h := h
    h_mem := hh
    ker_eq := hker
    noCommonZero := hno
    syz_nonpos := hsecond
    one_le_sigPos := hpos
    one_le_sigNeg := hneg
    linIndep := hindep }
  exact ⟨B, rfl, htangent⟩

end PNTF.BoundaryIndexDraft

/-! A hyperplane product space and an indefinite square functional exclude
common complex zeros of the representation. -/

noncomputable section
open MvPolynomial

namespace PNTF.BoundaryBaseLocusDraft

/-- FORMALIZATION NOTE: a linear map annihilating the kernel of a nonzero
real functional factors through that functional. -/
lemma exists_smul_factor_of_ker_le
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : V →ₗ[ℝ] ℝ) (hL : L ≠ 0) (E : V →ₗ[ℝ] W)
    (hker : ∀ v, L v = 0 → E v = 0) : ∃ c : W, ∀ v, E v = L v • c := by
  have hex : ∃ v, L v ≠ 0 := by
    contrapose! hL
    ext v
    exact hL v
  obtain ⟨w, hw⟩ := hex
  let u := (L w)⁻¹ • w
  have hu : L u = 1 := by simp [u, hw]
  refine ⟨E u, fun v => ?_⟩
  have hz : L (v - L v • u) = 0 := by simp [hu]
  have he := hker _ hz
  rw [map_sub, map_smul] at he
  exact sub_eq_zero.mp he

/-- FORMALIZATION NOTE: evaluation at a nonzero projective representative
does not vanish on any whole homogeneous degree. -/
lemma exists_homogeneous_aeval_ne_zero (m : ℕ) (z : Fin 3 → ℂ) (hz : z ≠ 0) :
    ∃ f : Sk m, aeval z (f : S) ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    contrapose! hz
    ext j
    exact hz j
  refine ⟨⟨X j ^ m, isHomogeneous_X_pow j m⟩, ?_⟩
  simpa only [map_pow, aeval_X] using pow_ne_zero m hj

/-- FORMALIZATION NOTE: multiplicative complex evaluation, if it is a scalar
multiple of a real functional, forces a rank-one identity on square values. -/
lemma square_pair_identity_of_aeval_factor {d : ℕ} (L : Functional d)
    (z : Fin 3 → ℂ) (c : ℂ) (hc : c ≠ 0)
    (hfactor : ∀ f ∈ Sk (2 * d), aeval z f = (L.ev f : ℂ) * c)
    (g h : Sk d) :
    L.ev ((g : S) ^ 2) * L.ev ((h : S) ^ 2) = L.ev ((g : S) * h) ^ 2 := by
  have hgg : (g : S) ^ 2 ∈ Sk (2 * d) := by
    simpa only [pow_two, two_mul] using mul_mem_Sk g.property g.property
  have hhh : (h : S) ^ 2 ∈ Sk (2 * d) := by
    simpa only [pow_two, two_mul] using mul_mem_Sk h.property h.property
  have hgh : (g : S) * h ∈ Sk (2 * d) := by
    simpa only [two_mul] using mul_mem_Sk g.property h.property
  have he : (((L.ev ((g : S) ^ 2) * L.ev ((h : S) ^ 2)) : ℝ) : ℂ) * c ^ 2 =
      (((L.ev ((g : S) * h) ^ 2) : ℝ) : ℂ) * c ^ 2 := by
    calc
      _ = ((L.ev ((g : S) ^ 2) : ℂ) * c) *
          ((L.ev ((h : S) ^ 2) : ℂ) * c) := by push_cast; ring
      _ = aeval z ((g : S) ^ 2) * aeval z ((h : S) ^ 2) := by
        rw [hfactor _ hgg, hfactor _ hhh]
      _ = (aeval z ((g : S) * (h : S))) ^ 2 := by rw [map_mul, map_pow, map_pow]; ring
      _ = ((L.ev ((g : S) * (h : S)) : ℂ) * c) ^ 2 := by rw [hfactor _ hgh]
      _ = _ := by push_cast; ring
  have he' := mul_right_cancel₀ (pow_ne_zero 2 hc) he
  exact_mod_cast he'

/-- FORMALIZATION NOTE: a common complex zero would make evaluation factor
through the normal. The square-pair identity contradicts opposite square signs. -/
lemma noCommonZero_of_kernel_and_square_signs {d : ℕ}
    (L : Functional d) (hL : L ≠ 0) (h : Fin (d + 1) → Sk d)
    (hker : ∀ f ∈ Sk (2 * d), L.ev f = 0 →
      ∃ a : Fin (d + 1) → Sk d, f = ∑ k, (a k : S) * h k)
    (hpos : ∃ g : Sk d, 0 < L.ev ((g : S) ^ 2))
    (hneg : ∃ g : Sk d, L.ev ((g : S) ^ 2) < 0) :
    ¬ HasCommonComplexZero (Set.range fun k => (h k : S)) := by
  rintro ⟨z, hz, hzero⟩
  let E : Sk (2 * d) →ₗ[ℝ] ℂ := (aeval z).toLinearMap.comp (Sk (2 * d)).subtype
  have hEker (f : Sk (2 * d)) (hf : L f = 0) : E f = 0 := by
    obtain ⟨a, ha⟩ := hker f f.property (by simpa only [Functional.ev_coe] using hf)
    change aeval z (f : S) = 0
    rw [ha, map_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [map_mul, hzero (h k) (Set.mem_range_self k), mul_zero]
  obtain ⟨c, hfactor⟩ := exists_smul_factor_of_ker_le L hL E hEker
  have hc : c ≠ 0 := by
    intro hc
    obtain ⟨f, hf⟩ := exists_homogeneous_aeval_ne_zero (2 * d) z hz
    apply hf
    have he := hfactor f
    change aeval z (f : S) = L f • c at he
    simpa only [hc, smul_zero] using he
  have hfactor' (f : S) (hf : f ∈ Sk (2 * d)) : aeval z f = (L.ev f : ℂ) * c := by
    have he := hfactor ⟨f, hf⟩
    change aeval z f = L ⟨f, hf⟩ • c at he
    rw [← Functional.ev_coe] at he
    simpa only [Complex.real_smul] using he
  obtain ⟨gpos, hgpos⟩ := hpos
  obtain ⟨gneg, hgneg⟩ := hneg
  have he := square_pair_identity_of_aeval_factor L z c hc hfactor' gpos gneg
  have hn := mul_neg_of_pos_of_neg hgpos hgneg
  rw [he] at hn
  exact (not_lt_of_ge (sq_nonneg _)) hn

end PNTF.BoundaryBaseLocusDraft

/-! All BoundaryCore fields follow from the good-chart and expected-rank
inputs at an interior point of the full square cone. -/

noncomputable section
open Filter Topology Set

namespace PNTF.BoundaryBaseLocusDraft

open TernarySumSqDraft BoundarySecondOrderDraft BoundaryNearestPointDraft
  BoundaryNormalDraft BoundaryIndexDraft

/-- FORMALIZATION NOTE: first-order vanishing at a cone interior point gives
both square signs, and the kernel/product-space identification excludes the base locus. -/
lemma noCommonZero_of_kernel_and_interior {d : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : Sk (2 * d) ≃ₗ[ℝ] Y) (L : Functional d) (hL : L ≠ 0)
    (h : Fin (d + 1) → Sk d) (hh : ∀ k, h k ∈ J L d)
    (hker : ∀ f ∈ Sk (2 * d), L.ev f = 0 →
      ∃ a : Fin (d + 1) → Sk d, f = ∑ k, (a k : S) * h k)
    (hp : e (tupleProduct d (d + 1) h h) ∈ interior (sosConeCoordinates e)) :
    ¬ HasCommonComplexZero (Set.range fun k => (h k : S)) := by
  obtain ⟨hneg, hpos⟩ := exists_neg_and_pos_square_of_interior e L hL
    (tupleProduct d (d + 1) h h) (functional_tupleProduct_self_eq_zero L h hh) hp
  exact noCommonZero_of_kernel_and_square_signs L hL h hker hpos hneg

/-- FORMALIZATION NOTE: construct a complete `BoundaryCore` from a
good hypersurface chart and the expected square-map rank. No common-zero,
signature, independence, normal, first-order or second-order input is needed.
The given representation and tangent identification are kept. -/
lemma exists_boundaryCore_of_good_chart
    {d n : ℕ} {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (b : Module.Basis (Fin n) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] Y)
    (h : Fin (d + 1) → Sk d)
    (φ : E → Y) (ψ : Y → E) (x : E) (U : Set E) (W : Set Y)
    (hU : U ∈ 𝓝 x) (hW : W ∈ 𝓝 (φ x))
    (himage : φ '' U = frontier (interior (squareImage e)) ∩ W)
    (hleft : ∀ z ∈ U, ψ (φ z) = z)
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ (φ x))
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ Y)
    (hthin : φ x ∉ closure (thinPart (squareImage e)))
    (hrep : φ x = e (tupleProduct d (d + 1) h h))
    (hp : φ x ∈ interior (sosConeCoordinates e))
    (hrank : Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun u => coordinateTupleProduct b e (d + 1) u u)
        (fun i => b.equivFun (h i))).toLinearMap) + 1 = Module.finrank ℝ Y) :
    ∃ B : BoundaryCore d, B.h = h ∧
      ∀ y, B.L y = 0 ↔ e y ∈ LinearMap.range (fderiv ℝ φ x).toLinearMap := by
  obtain ⟨L, hL, hh, htangent, hker, hsecond, hpos, hneg, hindep⟩ :=
    exists_boundary_conditions_of_interior_chart_and_rank b e h φ ψ x U W
      hU hW himage hleft hφ hψ hdim hthin hrep hp hrank
  have hno := noCommonZero_of_kernel_and_interior e L hL h hh
    (fun f hf => (hker f hf).mp) (hrep ▸ hp)
  let B : BoundaryCore d := {
    L := L
    L_ne_zero := hL
    h := h
    h_mem := hh
    ker_eq := hker
    noCommonZero := hno
    syz_nonpos := hsecond
    one_le_sigPos := hpos
    one_le_sigNeg := hneg
    linIndep := hindep }
  exact ⟨B, rfl, htangent⟩

end PNTF.BoundaryBaseLocusDraft

/-! Boundary cores preserving a prescribed, oriented normal functional. -/

noncomputable section
open Filter Topology Set
open scoped InnerProductSpace

namespace PNTF.BoundaryFamilyDraft

open TernarySumSqDraft BoundarySecondOrderDraft BoundaryNearestPointDraft BoundaryNormalDraft
  BoundaryIndexDraft BoundaryBaseLocusDraft

/-- FORMALIZATION NOTE: retain the given normal rather than choosing a new one
at each point. This is the pointwise input for a smooth family of boundary cores. -/
lemma exists_boundaryCore_of_prescribed_smooth_side
    {d n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    (b : Module.Basis (Fin n) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] Y)
    (L : Functional d) (hL : L ≠ 0) (h : Fin (d + 1) → Sk d)
    (Λ : Y →L[ℝ] ℝ) (hΛ : ∀ y : Sk (2 * d), Λ (e y) = L y)
    (F : Y → ℝ)
    (hF : ContDiffAt ℝ 2 F (e (tupleProduct d (d + 1) h h)))
    (hder : HasFDerivAt F Λ (e (tupleProduct d (d + 1) h h)))
    (hside : ∀ᶠ y in 𝓝 (e (tupleProduct d (d + 1) h h)),
      y ∈ squareImage e → F y ≤ F (e (tupleProduct d (d + 1) h h)))
    (hp : e (tupleProduct d (d + 1) h h) ∈ interior (sosConeCoordinates e))
    (hrank : Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun u => coordinateTupleProduct b e (d + 1) u u)
        (fun i => b.equivFun (h i))).toLinearMap) + 1 = Module.finrank ℝ Y) :
    ∃ B : BoundaryCore d, B.L = L ∧ B.h = h := by
  have hΛne : Λ ≠ 0 := by
    intro hz
    apply hL
    ext y
    rw [← hΛ, hz]
    rfl
  let f := (InnerProductSpace.toDual ℝ Y).symm Λ
  have hf : innerSL ℝ f = Λ := by
    ext y
    exact InnerProductSpace.toDual_symm_apply
  have hLf (y : Sk (2 * d)) : ⟪f, e y⟫_ℝ = L y := by
    change (innerSL ℝ f) (e y) = L y
    rw [hf, hΛ]
  obtain ⟨hh, hsecond⟩ := first_second_order_of_smooth_side b e L h f hLf F hF
    (hf.symm ▸ hder) hside
  have hrange := product_range_eq_ker_of_smooth_side_and_rank b e L h Λ hΛne hΛ
    F hder hside hrank
  have hker := polynomial_kernel_eq_of_product_range L h hrange
  obtain ⟨hpos, hneg, hindep⟩ := indices_and_linearIndependent_of_interior e L hL h hh
    hp (fun a ha => (hsecond a ha).1)
  have hno := noCommonZero_of_kernel_and_interior e L hL h hh
    (fun g hg => (hker g hg).mp) hp
  let B : BoundaryCore d := {
    L := L
    L_ne_zero := hL
    h := h
    h_mem := hh
    ker_eq := hker
    noCommonZero := hno
    syz_nonpos := hsecond
    one_le_sigPos := hpos
    one_le_sigNeg := hneg
    linIndep := hindep }
  exact ⟨B, rfl, rfl⟩

end PNTF.BoundaryFamilyDraft

/-! One oriented defining function supplies a coherent normal family on a subchart. -/

noncomputable section
open Filter Topology Set
open scoped ContDiff

namespace PNTF.BoundaryFamilyDraft

open BoundaryDefiningFunctionDraft BoundaryNearestPointDraft BoundaryNormalDraft

/-- FORMALIZATION NOTE: keep the vanishing of the defining function on the
whole chart when choosing its orientation at one point. -/
lemma exists_oriented_defining_function_vanishing_on_chart
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (S : Set Y) (hS : IsClosed S) (φ : E → Y) (ψ : Y → E)
    (x : E) (U : Set E) (W : Set Y)
    (hU : U ∈ 𝓝 x) (hW : W ∈ 𝓝 (φ x))
    (himage : φ '' U = frontier (interior S) ∩ W)
    (hleft : ∀ z ∈ U, ψ (φ z) = z)
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ (φ x))
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ Y)
    (hthin : φ x ∉ closure (thinPart S)) :
    ∃ F : Y → ℝ, ContDiffAt ℝ 2 F (φ x) ∧ fderiv ℝ F (φ x) ≠ 0 ∧
      (∀ z ∈ U, F (φ z) = 0) ∧
      (∀ᶠ y in 𝓝 (φ x), y ∈ S → F y ≤ 0) := by
  obtain ⟨Λ, hΛ, hker⟩ := exists_normal_of_boundary_chart φ ψ x hφ hψ
    (eventually_of_mem hU hleft) hdim
  obtain ⟨hF, hdF, _, hside⟩ := normal_data_of_smooth_boundary_chart S hS φ ψ Λ x U W
    hU hW himage hleft hφ hψ hΛ hker hthin
  have hzero : ∀ z ∈ U, normalFunction φ ψ Λ (φ z) = 0 :=
    fun z hz => normalFunction_apply_chart φ ψ Λ z (hleft z hz)
  rcases hside with hside | hside
  · refine ⟨normalFunction φ ψ Λ, hF, ?_, hzero, hside⟩
    rw [hdF.fderiv]
    exact hΛ
  · refine ⟨fun y => -normalFunction φ ψ Λ y, hF.neg, ?_, ?_, ?_⟩
    · have hdneg : HasFDerivAt (fun y => -normalFunction φ ψ Λ y) (-Λ) (φ x) := hdF.neg
      rw [hdneg.fderiv]
      exact neg_ne_zero.mpr hΛ
    · intro z hz
      simp only [hzero z hz, neg_zero]
    · filter_upwards [hside] with y hy hyS
      exact neg_nonpos.mpr (hy hyS)

/-- FORMALIZATION NOTE: regularity, a nonzero differential and the chosen weak
side hold simultaneously on one ambient open neighborhood. -/
lemma exists_open_regular_side
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Set Y) (F : Y → ℝ) (p : Y)
    (hF : ContDiffAt ℝ 2 F p) (hreg : fderiv ℝ F p ≠ 0)
    (hside : ∀ᶠ y in 𝓝 p, y ∈ S → F y ≤ 0) :
    ∃ A : Set Y, IsOpen A ∧ p ∈ A ∧ ContDiffOn ℝ 2 F A ∧
      (∀ y ∈ A, fderiv ℝ F y ≠ 0) ∧ (∀ y ∈ A, y ∈ S → F y ≤ 0) := by
  have hnear : ∀ᶠ y in 𝓝 p,
      ContDiffAt ℝ 2 F y ∧ fderiv ℝ F y ≠ 0 ∧ (y ∈ S → F y ≤ 0) :=
    (hF.eventually (by norm_num)).and
      (((hF.continuousAt_fderiv (by norm_num)).eventually_ne hreg).and hside)
  obtain ⟨A, hA, hopen, hp⟩ := eventually_nhds_iff.mp hnear
  exact ⟨A, hopen, hp, fun y hy => (hA y hy).1.contDiffWithinAt,
    fun y hy => (hA y hy).2.1, fun y hy => (hA y hy).2.2⟩

/-- FORMALIZATION NOTE: shrink a good chart once so that the differential of
one oriented defining function is nonzero and varies C¹ on the entire subchart. -/
lemma exists_regular_defining_subchart
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (S : Set Y) (hS : IsClosed S) (φ : E → Y) (ψ : Y → E)
    (U : Set E) (W : Set Y) (x : E) (hU : IsOpen U) (hx : x ∈ U)
    (hW : IsOpen W) (himage : φ '' U = frontier (interior S) ∩ W)
    (hleft : ∀ z ∈ U, ψ (φ z) = z)
    (hφ : ContDiffOn ℝ 2 φ U) (hψ : ContDiffOn ℝ 2 ψ W)
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ Y)
    (hthin : φ x ∉ closure (thinPart S)) :
    ∃ (V : Set E) (A : Set Y) (F : Y → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsOpen A ∧ MapsTo φ V A ∧
      ContDiffOn ℝ 2 F A ∧ (∀ z ∈ V, F (φ z) = 0) ∧
      (∀ y ∈ A, fderiv ℝ F y ≠ 0) ∧ (∀ y ∈ A, y ∈ S → F y ≤ 0) ∧
      ContDiffOn ℝ 1 (fun z => fderiv ℝ F (φ z)) V := by
  have hxW : φ x ∈ W := (himage ▸ mem_image_of_mem φ hx).2
  obtain ⟨F, hF, hreg, hzero, hside⟩ :=
    exists_oriented_defining_function_vanishing_on_chart S hS φ ψ x U W
      (hU.mem_nhds hx) (hW.mem_nhds hxW) himage hleft
      (hφ.contDiffAt (hU.mem_nhds hx)) (hψ.contDiffAt (hW.mem_nhds hxW)) hdim hthin
  obtain ⟨A, hA, hpA, hFA, hregA, hsideA⟩ := exists_open_regular_side S F (φ x) hF hreg hside
  have hpre : φ ⁻¹' A ∈ 𝓝 x :=
    (hφ.continuousOn.continuousAt (hU.mem_nhds hx)).eventually_mem (hA.mem_nhds hpA)
  obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) hpre)
  have hVU : V ⊆ U := fun z hz => (hVsub hz).1
  have hVA : MapsTo φ V A := fun z hz => (hVsub hz).2
  refine ⟨V, A, F, hV, hxV, hVU, hA, hVA, hFA,
    fun z hz => hzero z (hVU hz), hregA, hsideA, ?_⟩
  exact (hFA.fderiv_of_isOpen hA (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).comp
    ((hφ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).mono hVU) hVA

end PNTF.BoundaryFamilyDraft

/-! Actual chart differentials give the tangent-kernel equivalence used by lifting. -/

noncomputable section
open Filter Topology Set

namespace PNTF.BoundaryFamilyDraft

open BoundaryDefiningFunctionDraft BoundaryNormalDraft

/-- FORMALIZATION NOTE: vanishing on a split codimension-one chart identifies
the kernel of the prescribed defining-function differential with the tangent image. -/
lemma tangent_range_eq_ker_of_vanishing
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (φ : E → Y) (ψ : Y → E) (x : E) (F : Y → ℝ) (Λ : Y →L[ℝ] ℝ)
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ (φ x))
    (hleft : ∀ᶠ z in 𝓝 x, ψ (φ z) = z)
    (hF : HasFDerivAt F Λ (φ x)) (hΛ : Λ ≠ 0)
    (hzero : ∀ᶠ z in 𝓝 x, F (φ z) = 0)
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ Y) :
    Function.Injective (fderiv ℝ φ x) ∧
      LinearMap.range (fderiv ℝ φ x).toLinearMap = LinearMap.ker Λ.toLinearMap := by
  have hsplit := derivative_left_inverse φ ψ x _ _ hφ.hasFDerivAt hψ.hasFDerivAt hleft
  have hinj : Function.Injective (fderiv ℝ φ x) :=
    Function.LeftInverse.injective
      (fun z => congrArg (fun T : E →L[ℝ] E => T z) hsplit)
  have hfr : Module.finrank ℝ (LinearMap.range (fderiv ℝ φ x).toLinearMap) =
      Module.finrank ℝ E := LinearMap.finrank_range_of_inj hinj
  have hconst : HasFDerivAt (fun _ : E => (0 : ℝ)) (Λ.comp (fderiv ℝ φ x)) x :=
    (hF.comp x hφ.hasFDerivAt).congr_of_eventuallyEq (hzero.mono (fun _ h => h.symm))
  have hcomp := hconst.unique (hasFDerivAt_const (0 : ℝ) x)
  exact ⟨hinj, range_eq_ker_of_codim_one _ Λ hΛ (by omega)
    (fun z => congrArg (fun T : E →L[ℝ] ℝ => T z) hcomp)⟩

/-- FORMALIZATION NOTE: transport the actual differential into an algebraic
kernel, preserving every scalar derivative required by the lifting argument. -/
lemma exists_tangent_equiv_with_scalar_derivative
    {E Y A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    [AddCommGroup A] [Module ℝ A]
    (e : A ≃ₗ[ℝ] Y) (L : A →ₗ[ℝ] ℝ) (φ : E → Y) (x : E)
    (hφ : DifferentiableAt ℝ φ x) (hinj : Function.Injective (fderiv ℝ φ x))
    (hker : ∀ a, L a = 0 ↔ e a ∈ LinearMap.range (fderiv ℝ φ x).toLinearMap) :
    ∃ τ : E ≃ₗ[ℝ] LinearMap.ker L, ∀ ν : Module.Dual ℝ A,
      HasFDerivAt (fun z => ν (e.symm (φ z)))
        (LinearMap.toContinuousLinearMap
          (ν.comp ((LinearMap.ker L).subtype.comp τ.toLinearMap))) x := by
  let D : E →ₗ[ℝ] A := e.symm.toLinearMap.comp (fderiv ℝ φ x).toLinearMap
  have hDker (z : E) : D z ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker, hker]
    simpa only [D, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] using
      (LinearMap.mem_range_self (fderiv ℝ φ x).toLinearMap z)
  let T : E →ₗ[ℝ] LinearMap.ker L := D.codRestrict (LinearMap.ker L) hDker
  have hTinj : Function.Injective T := by
    intro z w h
    apply hinj
    have he := congrArg (fun a : LinearMap.ker L => e (a : A)) h
    simpa only [T, D, LinearMap.codRestrict_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      ContinuousLinearMap.coe_coe] using he
  have hTsurj : Function.Surjective T := by
    intro a
    obtain ⟨z, hz⟩ := (hker a).mp a.property
    have hz' : (fderiv ℝ φ x) z = e (a : A) := by
      simpa only [ContinuousLinearMap.coe_coe] using hz
    refine ⟨z, Subtype.ext ?_⟩
    change e.symm ((fderiv ℝ φ x) z) = (a : A)
    rw [hz', e.symm_apply_apply]
  let τ : E ≃ₗ[ℝ] LinearMap.ker L := LinearEquiv.ofBijective T ⟨hTinj, hTsurj⟩
  refine ⟨τ, fun ν => ?_⟩
  let νe : Y →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (ν.comp e.symm.toLinearMap)
  have hd := νe.hasFDerivAt.comp x hφ.hasFDerivAt
  have hmap : LinearMap.toContinuousLinearMap
      (ν.comp ((LinearMap.ker L).subtype.comp τ.toLinearMap)) =
      νe.comp (fderiv ℝ φ x) := by
    ext z
    rfl
  rw [hmap]
  exact hd

end PNTF.BoundaryFamilyDraft

/-!
# Tangent lifts for apolar ideals

Constant-rank kernel sections (root namespace `ConstantRankKernel`), the algebraic and curve
steps of the lift and scalar calculus, followed by the concrete surjectivity argument and the
boundary lift.
-/

noncomputable section
open Filter Topology
namespace ConstantRankKernel

/-- FORMALIZATION NOTE: algebraic correction step for the local section. -/
lemma correction_mem_ker
    {E F H : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (A : E →ₗ[ℝ] F) (i : H →ₗ[ℝ] E) (Q : F →ₗ[ℝ] H)
    (e : H ≃ₗ[ℝ] H) (he : e.toLinearMap = Q.comp (A.comp i))
    (hrank : Module.finrank ℝ (LinearMap.range A) = Module.finrank ℝ H)
    (v : E) : A (v - i (e.symm (Q (A v)))) = 0 := by
  have hcomp : Function.Injective (Q.comp (A.comp i)) := by
    rw [← he]
    exact e.injective
  have hinj : Function.Injective (A.comp i) := Function.Injective.of_comp (f := Q) hcomp
  have hrange : LinearMap.range (A.comp i) = LinearMap.range A :=
    Submodule.eq_of_le_of_finrank_eq (LinearMap.range_comp_le_range i A)
      (by rw [LinearMap.finrank_range_of_inj hinj, hrank])
  obtain ⟨w, hw⟩ : ∃ w : H, A (i w) = A v := by
    have hv : A v ∈ LinearMap.range (A.comp i) := by
      rw [hrange]
      exact LinearMap.mem_range.mpr ⟨v, rfl⟩
    simpa [LinearMap.comp_apply] using LinearMap.mem_range.mp hv
  have hQ : e w = Q (A v) := by
    have he' : e w = Q (A (i w)) := by
      simpa [LinearMap.comp_apply] using congrArg (fun f : H →ₗ[ℝ] H => f w) he
    exact he'.trans (congrArg Q hw)
  have hw' : w = e.symm (Q (A v)) := by
    rw [← hQ]
    exact (e.symm_apply_apply w).symm
  rw [map_sub, ← hw', hw, sub_self]

/-- FORMALIZATION NOTE: a C¹ inverse family near the identity. -/
lemma exists_contDiffOn_inverse
    {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (B : X → H →L[ℝ] H) {U : Set X} {x₀ : X}
    (hU : IsOpen U) (hB : ContDiffOn ℝ 1 B U) (hx : x₀ ∈ U)
    (h0 : B x₀ = ContinuousLinearMap.id ℝ H) :
    ∃ V : Set X, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ∃ b : X → H →L[ℝ] H, ContDiffOn ℝ 1 b V ∧
        ∀ x ∈ V, (B x).comp (b x) = ContinuousLinearMap.id ℝ H ∧
          (b x).comp (B x) = ContinuousLinearMap.id ℝ H := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  let S : Set (H →L[ℝ] H) := {T | T.IsInvertible}
  have hS_open : IsOpen S := ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hid : (ContinuousLinearMap.id ℝ H).IsInvertible :=
    ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ H)
  have hx₀S : B x₀ ∈ S := by rw [h0]; exact hid
  refine ⟨U ∩ B ⁻¹' S, ?_, ?_, Set.inter_subset_left, ?_⟩
  · exact hB.continuousOn.isOpen_inter_preimage hU hS_open
  · exact ⟨hx, hx₀S⟩
  · refine ⟨fun x => (B x).inverse, ?_, ?_⟩
    · have hinv : ContDiffOn ℝ 1 ContinuousLinearMap.inverse S := by
        intro T hT
        exact (hT.contDiffAt_map_inverse (𝕜 := ℝ) (n := 1)).contDiffWithinAt
      exact hinv.comp_inter hB
    · intro x hxV
      have hxS : (B x).IsInvertible := hxV.2
      exact ⟨hxS.self_comp_inverse, hxS.inverse_comp_self⟩

/-- FORMALIZATION NOTE: a fixed complement and normalized left inverse. -/
lemma exists_normalized_complement
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →L[ℝ] F) :
    ∃ H : Submodule ℝ E, ∃ Q : F →L[ℝ] H,
      Q.comp (A.comp H.subtypeL) = ContinuousLinearMap.id ℝ H ∧
        Module.finrank ℝ H = Module.finrank ℝ (LinearMap.range A.toLinearMap) := by
  obtain ⟨H, hH⟩ := (LinearMap.ker A.toLinearMap).exists_isCompl
  let e := A.toLinearMap.kerComplementEquivRange hH.symm
  let f : H →ₗ[ℝ] F := A.toLinearMap.comp H.subtype
  have hf : Function.Injective f := by
    intro x y h
    apply e.injective
    apply Subtype.ext
    exact h
  obtain ⟨q, hq⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨H, q.toContinuousLinearMap, ?_, e.finrank_eq⟩
  apply ContinuousLinearMap.ext
  intro x
  exact LinearMap.congr_fun hq x

/-- FORMALIZATION NOTE: the classical local kernel-section theorem for a C¹
constant-rank family between finite-dimensional real spaces. Stated in existing
Mathlib types, with no vector bundle definitions. -/
lemma exists_contDiffOn_kernel_section
    {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (C : X → E →L[ℝ] F) {U : Set X} {x₀ : X}
    (hU : IsOpen U) (hC : ContDiffOn ℝ 1 C U) (hx : x₀ ∈ U)
    (hrank : ∀ x ∈ U, Module.finrank ℝ (LinearMap.range (C x).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (C x₀).toLinearMap))
    (u₀ : E) (hu₀ : C x₀ u₀ = 0) :
    ∃ V : Set X, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ∃ u : X → E, ContDiffOn ℝ 1 u V ∧ u x₀ = u₀ ∧
        ∀ x ∈ V, C x (u x) = 0 := by
  obtain ⟨H, Q, hQ, hdim⟩ := exists_normalized_complement (C x₀)
  let B : X → H →L[ℝ] H := fun x => Q.comp ((C x).comp H.subtypeL)
  have hB : ContDiffOn ℝ 1 B U :=
    contDiffOn_const.clm_comp (hC.clm_comp contDiffOn_const)
  obtain ⟨V, hV, hxV, hVU, b, hb, hbinv⟩ :=
    exists_contDiffOn_inverse B hU hB hx hQ
  let u : X → E := fun x => u₀ - H.subtypeL (b x (Q (C x u₀)))
  refine ⟨V, hV, hxV, hVU, u, ?_, ?_, ?_⟩
  · exact contDiffOn_const.sub
      (H.subtypeL.contDiff.comp_contDiffOn
        (hb.clm_apply (Q.contDiff.comp_contDiffOn
          ((hC.mono hVU).clm_apply contDiffOn_const))))
  · simp [u, hu₀]
  · intro x hxV'
    have hright := congrArg ContinuousLinearMap.toLinearMap (hbinv x hxV').1
    have hleft := congrArg ContinuousLinearMap.toLinearMap (hbinv x hxV').2
    let e : H ≃ₗ[ℝ] H := LinearEquiv.ofLinearMap
      (B x).toLinearMap (b x).toLinearMap hright hleft
    exact correction_mem_ker (C x).toLinearMap H.subtype Q.toLinearMap e rfl
      ((hrank x (hVU hxV')).trans hdim.symm) u₀

/-- FORMALIZATION NOTE: the tangent-to-image consequence needed for kernel
deformations. This follows from the classical local kernel-section theorem. -/
lemma deriv_apply_mem_range_of_constant_rank
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (C : ℝ → E →L[ℝ] F) {U : Set ℝ} {t₀ : ℝ}
    (hU : IsOpen U) (hC : ContDiffOn ℝ 1 C U) (ht : t₀ ∈ U)
    (hrank : ∀ t ∈ U, Module.finrank ℝ (LinearMap.range (C t).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (C t₀).toLinearMap))
    (u₀ : E) (hu₀ : C t₀ u₀ = 0) :
    deriv C t₀ u₀ ∈ LinearMap.range (C t₀).toLinearMap := by
  obtain ⟨V, hV, htV, _, u, hu, hu0, huker⟩ :=
    exists_contDiffOn_kernel_section C hU hC ht hrank u₀ hu₀
  have hdC := hC.differentiableOn_one.differentiableAt (hU.mem_nhds ht)
  have hdu := hu.differentiableOn_one.differentiableAt (hV.mem_nhds htV)
  have hzero : (fun t => C t (u t)) =ᶠ[𝓝 t₀] (fun _ => (0 : F)) := by
    filter_upwards [hV.mem_nhds htV] with t ht'
    exact huker t ht'
  have hz : HasDerivAt (fun t => C t (u t)) 0 t₀ :=
    (hasDerivAt_const t₀ (0 : F)).congr_of_eventuallyEq hzero
  have heq := (hdC.hasDerivAt.clm_apply hdu.hasDerivAt).unique hz
  rw [hu0] at heq
  refine ⟨-deriv u t₀, ?_⟩
  change C t₀ (-deriv u t₀) = deriv C t₀ u₀
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_left heq).symm

end ConstantRankKernel

namespace PNTF.ApolarLiftDraft

/-- FORMALIZATION NOTE: the definitional coercion of ideal multiplication. -/
lemma coe_mulJ {d : ℕ} {L : Functional d} {k e : ℕ} (g : Sk k) (u : J L e) :
    (mulJ L g e u : Sk (k + e)) = mulSk g e (u : Sk e) := rfl

/-- FORMALIZATION NOTE: multiplication is adjoint for the complementary-degree pairing. -/
lemma pairAe_mulA {d : ℕ} {L : Functional d} {k e : ℕ} (he : e ≤ 2 * d)
    (hke : k + e ≤ 2 * d) (g : Sk k) (x : A L e) (h : Sk (2 * d - (k + e))) :
    pairAe L (k + e) hke (mulA L g e x) (Submodule.Quotient.mk h) =
      pairAe L e he x (Submodule.Quotient.mk ⟨(g : S) * (h : S), by
        have := mul_mem_Sk g.2 h.2
        rwa [show k + (2 * d - (k + e)) = 2 * d - e by omega] at this⟩) := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    simp only [mulA, Submodule.mapQ_apply, pairAe_mk, pair_apply, mulSk_apply_coe]
    congr 1
    ring

/-- FORMALIZATION NOTE: the algebraic lifting step. -/
lemma exists_degZeroHom_of_annihilates_products
    {d : ℕ} (L μ : Functional d)
    (hμ : ∀ (e : ℕ), e ≤ 2 * d → ∀ (u : J L e) (g : J L (2 * d - e)),
      pair μ e (2 * d - e) (u : Sk e) (g : Sk (2 * d - e)) = 0) :
    ∃ β : DegZeroHom L, ∀ (e : ℕ) (he : e ≤ 2 * d)
      (u : J L e) (g : Sk (2 * d - e)),
      pairAe L e he (β.app e u) (Submodule.Quotient.mk g) =
        -pair μ e (2 * d - e) (u : Sk e) g := by
  let φ : ∀ (e : ℕ) (he : e ≤ 2 * d), J L e →ₗ[ℝ] Module.Dual ℝ (A L (2 * d - e)) :=
    fun e he =>
      { toFun := fun u =>
          (J L (2 * d - e)).liftQ (-(pair μ e (2 * d - e) (u : Sk e))) fun g hg => by
            have h0 : pair μ e (2 * d - e) (u : Sk e) g = 0 := hμ e he u ⟨g, hg⟩
            simp [h0]
        map_add' := by
          intro u v
          ext y
          simp only [Submodule.liftQ_apply, LinearMap.add_apply, LinearMap.neg_apply,
            map_add, Submodule.coe_add, neg_add, LinearMap.comp_apply, Submodule.mkQ_apply]
        map_smul' := by
          intro c u
          ext y
          simp [Submodule.liftQ_apply, map_smul] }
  let E : ∀ (e : ℕ) (he : e ≤ 2 * d), A L e ≃ₗ[ℝ] Module.Dual ℝ (A L (2 * d - e)) :=
    fun e he =>
      LinearEquiv.ofInjectiveOfFinrankEq (pairAe L e he)
        (by
          rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
          intro x hx
          exact pairAe_left_nondegenerate he x fun y => by simp [hx])
        (by rw [Subspace.dual_finrank_eq]; exact finrank_A_eq he)
  let app : ∀ e, J L e →ₗ[ℝ] A L e := fun e =>
    if he : e ≤ 2 * d then (E e he).symm.toLinearMap.comp (φ e he) else 0
  have hprop : ∀ (e : ℕ) (he : e ≤ 2 * d) (u : J L e) (g : Sk (2 * d - e)),
      pairAe L e he (app e u) (Submodule.Quotient.mk g) =
        -pair μ e (2 * d - e) (u : Sk e) g := by
    intro e he u g
    simp only [app, dite_eq_left he, LinearMap.comp_apply]
    change (E e he) ((E e he).symm (φ e he u)) (Submodule.Quotient.mk g) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨{ app := app, app_mul := ?_ }, ?_⟩
  · intro k e g u
    by_cases hke : k + e ≤ 2 * d
    · have he : e ≤ 2 * d := by omega
      rw [← sub_eq_zero]
      apply pairAe_left_nondegenerate hke (app (k + e) (mulJ L g e u) - mulA L g e (app e u))
      intro y
      induction y using Submodule.Quotient.induction_on with
      | H h =>
        simp only [map_sub, LinearMap.sub_apply, sub_eq_zero]
        have hgh : (g : S) * (h : S) ∈ Sk (2 * d - e) := by
          have := mul_mem_Sk g.2 h.2
          rwa [show k + (2 * d - (k + e)) = 2 * d - e by omega] at this
        rw [hprop (k + e) hke (mulJ L g e u) h, pairAe_mulA he hke g (app e u) h,
          hprop e he u ⟨(g : S) * (h : S), hgh⟩]
        simp only [pair_apply, coe_mulJ, mulSk_apply_coe, neg_inj]
        congr 1
        ring
    · exact @Subsingleton.elim (A L (k + e))
        (Submodule.Quotient.subsingleton_iff.mpr (J_eq_top_of_lt (by omega))) _ _
  · exact hprop

/-- FORMALIZATION NOTE: the constant-rank curve step. -/
lemma annihilates_products_of_constant_hilbert
    {d e : ℕ} (he : e ≤ 2 * d)
    (L : ℝ → Functional d) (μ : Functional d) {U : Set ℝ} {t₀ : ℝ}
    (hU : IsOpen U) (ht : t₀ ∈ U)
    (hL : ∀ f : Sk (2 * d), ContDiffOn ℝ 1 (fun t => L t f) U)
    (hμ : ∀ f : Sk (2 * d), HasDerivAt (fun t => L t f) (μ f) t₀)
    (hrank : ∀ t ∈ U, Module.finrank ℝ (A (L t) e) =
      Module.finrank ℝ (A (L t₀) e))
    (u : J (L t₀) e) (g : J (L t₀) (2 * d - e)) :
    pair μ e (2 * d - e) (u : Sk e) (g : Sk (2 * d - e)) = 0 := by
  -- Coordinates on both homogeneous degrees. The source and target are `Fin _ → ℝ`,
  -- so only the standard Pi normed-space instances are needed (no local norms on the
  -- polynomial spaces).
  let m := Module.finrank ℝ (Sk (2 * d - e))
  let bF : Module.Basis (Fin m) ℝ (Sk (2 * d - e)) :=
    Module.finBasisOfFinrankEq ℝ (Sk (2 * d - e)) rfl
  let n := Module.finrank ℝ (Sk e)
  let bE : Module.Basis (Fin n) ℝ (Sk e) :=
    Module.finBasisOfFinrankEq ℝ (Sk e) rfl
  -- The catalecticant family `u ↦ pair (L t) e (2d-e) u`, in coordinates of `bE` and `bF`.
  let C : ℝ → (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) := fun t =>
    LinearMap.toContinuousLinearMap
      ((LinearMap.pi fun i => (pair (L t) e (2 * d - e)).flip (bF i)).comp
        bE.equivFun.symm.toLinearMap)
  -- Vanishing against the basis `bF` is vanishing against all of `Sk (2d-e)`.
  have hcoord (t : ℝ) (x : Fin n → ℝ) :
      C t x = 0 ↔ ∀ i, pair (L t) e (2 * d - e) (bE.equivFun.symm x) (bF i) = 0 := by
    constructor
    · intro h i
      have := congrArg (fun w : Fin m → ℝ => w i) h
      simpa [C] using this
    · intro h
      ext i
      simpa [C] using h i
  have hbasis (t : ℝ) (v : Sk e) :
      (∀ i, pair (L t) e (2 * d - e) v (bF i) = 0) ↔
        ∀ w : Sk (2 * d - e), pair (L t) e (2 * d - e) v w = 0 := by
    constructor
    · intro h w
      rw [← bF.sum_repr w]
      simp only [map_sum, map_smul, h, smul_zero, Finset.sum_const_zero]
    · intro h i
      exact h (bF i)
  have hJ (t : ℝ) (v : Sk e) :
      (∀ w : S, w ∈ Sk (2 * d - e) → (L t).ev ((v : S) * w) = 0) ↔
        ∀ w : Sk (2 * d - e), pair (L t) e (2 * d - e) v w = 0 := by
    constructor
    · intro h w
      simpa [pair_apply] using h (w : S) w.2
    · intro h w hw
      simpa [pair_apply] using h ⟨w, hw⟩
  -- Its kernel is the coordinate image of `J (L t) e`.
  have hker (t : ℝ) : LinearMap.ker (C t).toLinearMap =
      (J (L t) e).map bE.equivFun.toLinearMap := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_map]
    change C t x = 0 ↔ _
    rw [hcoord t x, hbasis t (bE.equivFun.symm x)]
    constructor
    · intro h
      refine ⟨bE.equivFun.symm x, ?_, bE.equivFun.apply_symm_apply x⟩
      simp only [mem_J, he, true_implies]
      exact (hJ t _).mpr h
    · rintro ⟨v, hv, rfl⟩
      simp only [mem_J, he, true_implies] at hv
      simpa using (hJ t v).mp hv
  -- Rank-nullity identifies the range dimension with `dim A (L t) e`.
  have hrank_eq (t : ℝ) : Module.finrank ℝ (LinearMap.range (C t).toLinearMap) =
      Module.finrank ℝ (A (L t) e) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (C t).toLinearMap
    have h2 := Submodule.finrank_quotient_add_finrank (J (L t) e)
    rw [hker t, bE.equivFun.finrank_map_eq (J (L t) e)] at h1
    rw [bE.equivFun.symm.finrank_eq] at h1
    change Module.finrank ℝ (LinearMap.range (C t).toLinearMap) =
      Module.finrank ℝ (Sk e ⧸ J (L t) e)
    omega
  -- Scalarwise C¹ gives C¹ of the operator family, coordinate by coordinate.
  have hC : ContDiffOn ℝ 1 C U := by
    rw [contDiffOn_clm_apply]
    intro x
    rw [contDiffOn_pi]
    intro i
    have heq : (fun t => C t x i) =
        fun t => L t (proj (2 * d) ((bE.equivFun.symm x : S) * (bF i : S))) := by
      funext t
      simp only [C, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply,
        LinearMap.flip_apply, pair_apply, Functional.ev, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
    rw [heq]
    exact hL _
  have hrank' : ∀ t ∈ U, Module.finrank ℝ (LinearMap.range (C t).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (C t₀).toLinearMap) := by
    intro t htU
    rw [hrank_eq t, hrank_eq t₀]
    exact hrank t htU
  have hu0 : C t₀ (bE.equivFun (u : Sk e)) = 0 := by
    change bE.equivFun (u : Sk e) ∈ LinearMap.ker (C t₀).toLinearMap
    rw [hker t₀, Submodule.mem_map]
    exact ⟨(u : Sk e), u.2, rfl⟩
  -- The derivative of the family at `t₀`, applied to `u`, lies in the range at `t₀`.
  have hmem := ConstantRankKernel.deriv_apply_mem_range_of_constant_rank
    C hU hC ht hrank' (bE.equivFun (u : Sk e)) hu0
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hmem
  change C t₀ v = deriv C t₀ (bE.equivFun (u : Sk e)) at hv
  -- Compute that derivative coordinatewise from `hμ`.
  have hdC : DifferentiableAt ℝ C t₀ :=
    hC.differentiableOn_one.differentiableAt (hU.mem_nhds ht)
  have h1 : HasDerivAt (fun t => C t (bE.equivFun (u : Sk e)))
      (deriv C t₀ (bE.equivFun (u : Sk e))) t₀ := by
    simpa using hdC.hasDerivAt.clm_apply (hasDerivAt_const t₀ (bE.equivFun (u : Sk e)))
  have h2 (i : Fin m) :
      HasDerivAt (fun t => C t (bE.equivFun (u : Sk e)) i)
        (pair μ e (2 * d - e) (u : Sk e) (bF i)) t₀ := by
    have heq : (fun t => C t (bE.equivFun (u : Sk e)) i) =
        fun t => L t (proj (2 * d) ((u : S) * (bF i : S))) := by
      funext t
      simp only [C, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply,
        LinearMap.flip_apply, pair_apply, Functional.ev, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    simpa only [heq, pair_apply, Functional.ev, LinearMap.comp_apply] using
      hμ (proj (2 * d) ((u : S) * (bF i : S)))
  have h3 (i : Fin m) :
      deriv C t₀ (bE.equivFun (u : Sk e)) i = pair μ e (2 * d - e) (u : Sk e) (bF i) := by
    exact (hasDerivAt_pi.mp h1 i).unique (h2 i)
  -- Hence `pair μ e (2d-e) u` agrees with `pair (L t₀) e (2d-e) (bE.symm v)` on the basis.
  have hpair : pair μ e (2 * d - e) (u : Sk e) =
      pair (L t₀) e (2 * d - e) (bE.equivFun.symm v) := by
    apply Module.Basis.ext bF
    intro i
    have hi := congrArg (fun w : Fin m → ℝ => w i) hv
    simp only [C, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply,
      LinearMap.flip_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hi
    rw [h3] at hi
    exact hi.symm
  -- And the latter annihilates `g ∈ J (L t₀) (2d-e)` on the right.
  rw [hpair]
  exact pair_eq_zero_of_mem_J_right he (bE.equivFun.symm v) g.2

/-- FORMALIZATION NOTE: scalarwise derivatives assemble into a functional. -/
lemma exists_scalar_derivative
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : ℝ → Module.Dual ℝ E) {t₀ : ℝ}
    (hL : ∀ x : E, DifferentiableAt ℝ (fun t => L t x) t₀) :
    ∃ μ : Module.Dual ℝ E, ∀ x : E,
      HasDerivAt (fun t => L t x) (μ x) t₀ := by
  let μ : Module.Dual ℝ E :=
    { toFun := fun x => deriv (fun t => L t x) t₀
      map_add' := by
        intro x y
        have hfun : (fun t => L t (x + y)) =
            (fun t => L t x) + (fun t => L t y) := by
          funext t
          exact (L t).map_add x y
        rw [hfun]
        exact ((hL x).hasDerivAt.add (hL y).hasDerivAt).deriv
      map_smul' := by
        intro c x
        simpa only [map_smul, smul_eq_mul, RingHom.id_apply] using
          ((hL x).hasDerivAt.const_mul c).deriv }
  exact ⟨μ, fun x => (hL x).hasDerivAt⟩

/-- FORMALIZATION NOTE: product rule using finite-dimensional scalar evaluations. -/
lemma hasDerivAt_dual_apply_of_scalar
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (L : ℝ → Module.Dual ℝ E) (μ : Module.Dual ℝ E)
    (u : ℝ → E) (v : E) {t₀ : ℝ}
    (hL : ∀ x : E, HasDerivAt (fun t => L t x) (μ x) t₀)
    (hu : ∀ ν : Module.Dual ℝ E, HasDerivAt (fun t => ν (u t)) (ν v) t₀) :
    HasDerivAt (fun t => L t (u t)) (μ (u t₀) + L t₀ v) t₀ := by
  classical
  let b := Module.finBasis ℝ E
  have hexpand (ν : Module.Dual ℝ E) (x : E) :
      ν x = ∑ i, b.repr x i * ν (b i) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hu (b.coord i)).mul (hL (b i)))
  simp only [Pi.mul_apply] at hd
  have heq : (fun t => ∑ i, b.coord i (u t) * L t (b i)) =
      (fun t => L t (u t)) := by
    funext t
    exact (hexpand (L t) (u t)).symm
  rw [heq] at hd
  convert hd using 1
  rw [hexpand μ (u t₀), hexpand (L t₀) v, Finset.sum_add_distrib]
  simp only [Module.Basis.coord_apply]
  ring

/-- FORMALIZATION NOTE: perfect duality identifies any prescribed value. -/
lemma app_eq_mk_of_pairing
    {d : ℕ} {L μ : Functional d} (β : DegZeroHom L)
    (hβ : ∀ (e : ℕ) (he : e ≤ 2 * d) (u : J L e) (g : Sk (2 * d - e)),
      pairAe L e he (β.app e u) (Submodule.Quotient.mk g) =
        -pair μ e (2 * d - e) (u : Sk e) g)
    {e : ℕ} (he : e ≤ 2 * d) (u : J L e) (v : Sk e)
    (hv : ∀ g : Sk (2 * d - e),
      pair L e (2 * d - e) v g = -pair μ e (2 * d - e) (u : Sk e) g) :
    β.app e u = Submodule.Quotient.mk v := by
  apply sub_eq_zero.mp
  apply pairAe_left_nondegenerate he
  intro y
  induction y using Submodule.Quotient.induction_on with
  | H g =>
    simp only [map_sub, LinearMap.sub_apply, pairAe_mk, hβ, hv, sub_self]

/-- FORMALIZATION NOTE: uniqueness of the entire lift from its pairing formula. -/
lemma degZeroHom_eq_of_pairing
    {d : ℕ} {L μ : Functional d} (β γ : DegZeroHom L)
    (hβ : ∀ (e : ℕ) (he : e ≤ 2 * d) (u : J L e) (g : Sk (2 * d - e)),
      pairAe L e he (β.app e u) (Submodule.Quotient.mk g) =
        -pair μ e (2 * d - e) (u : Sk e) g)
    (hγ : ∀ (e : ℕ) (he : e ≤ 2 * d) (u : J L e) (g : Sk (2 * d - e)),
      pairAe L e he (γ.app e u) (Submodule.Quotient.mk g) =
        -pair μ e (2 * d - e) (u : Sk e) g) : β = γ := by
  have happ : β.app = γ.app := by
    funext e
    apply LinearMap.ext
    intro u
    by_cases he : e ≤ 2 * d
    · apply sub_eq_zero.mp
      apply pairAe_left_nondegenerate he
      intro y
      induction y using Submodule.Quotient.induction_on with
      | H g => simp only [map_sub, LinearMap.sub_apply, hβ, hγ, sub_self]
    · have : Subsingleton (A L e) :=
        Submodule.Quotient.subsingleton_iff.mpr (J_eq_top_of_lt (by omega))
      exact Subsingleton.elim _ _
  cases β
  cases γ
  cases happ
  rfl

/-- FORMALIZATION NOTE: the differentiated moving-kernel identity. -/
lemma pair_derivative_of_kernel_curve
    {d e : ℕ} (he : e ≤ 2 * d)
    (L : ℝ → Functional d) (μ : Functional d)
    (u : ℝ → Sk e) (v : Sk e) {t₀ : ℝ}
    (hμ : ∀ f : Sk (2 * d), HasDerivAt (fun t => L t f) (μ f) t₀)
    (hu : ∀ ν : Module.Dual ℝ (Sk e),
      HasDerivAt (fun t => ν (u t)) (ν v) t₀)
    (hker : ∀ᶠ t in 𝓝 t₀, u t ∈ J (L t) e)
    (g : Sk (2 * d - e)) :
    pair (L t₀) e (2 * d - e) v g =
      -pair μ e (2 * d - e) (u t₀) g := by
  let ell : ℝ → Module.Dual ℝ (Sk e) :=
    fun t => (pair (L t) e (2 * d - e)).flip g
  let nu : Module.Dual ℝ (Sk e) := (pair μ e (2 * d - e)).flip g
  have hell (x : Sk e) : HasDerivAt (fun t => ell t x) (nu x) t₀ :=
    hμ (proj (2 * d) ((x : S) * g))
  have hd := hasDerivAt_dual_apply_of_scalar ell nu u v hell hu
  have hz : (fun t => ell t (u t)) =ᶠ[𝓝 t₀] (fun _ => (0 : ℝ)) := by
    filter_upwards [hker] with t ht
    exact pair_eq_zero_of_mem_J_left he ht g
  have hzero : HasDerivAt (fun t => ell t (u t)) 0 t₀ :=
    (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hz
  have heq : pair μ e (2 * d - e) (u t₀) g +
      pair (L t₀) e (2 * d - e) v g = 0 := hd.unique hzero
  linarith

/-- FORMALIZATION NOTE: the lift agrees with every moving-kernel derivative class. -/
lemma app_eq_mk_of_kernel_curve
    {d : ℕ} (L : ℝ → Functional d) (μ : Functional d) {t₀ : ℝ}
    (β : DegZeroHom (L t₀))
    (hβ : ∀ (e : ℕ) (he : e ≤ 2 * d) (u : J (L t₀) e) (g : Sk (2 * d - e)),
      pairAe (L t₀) e he (β.app e u) (Submodule.Quotient.mk g) =
        -pair μ e (2 * d - e) (u : Sk e) g)
    (hμ : ∀ f : Sk (2 * d), HasDerivAt (fun t => L t f) (μ f) t₀)
    {e : ℕ} (he : e ≤ 2 * d) (u : ℝ → Sk e) (v : Sk e)
    (hu : ∀ ν : Module.Dual ℝ (Sk e),
      HasDerivAt (fun t => ν (u t)) (ν v) t₀)
    (hker : ∀ᶠ t in 𝓝 t₀, u t ∈ J (L t) e)
    (hu₀ : u t₀ ∈ J (L t₀) e) :
    β.app e ⟨u t₀, hu₀⟩ = Submodule.Quotient.mk v := by
  apply app_eq_mk_of_pairing β hβ he
  exact pair_derivative_of_kernel_curve he L μ u v hμ hu hker

/-- FORMALIZATION NOTE: complete tangent lifting from a constant-Hilbert curve.
The derivative functional is constructed, and the resulting existing DegZeroHom
has the derivative class of every differentiable moving kernel vector as its value. -/
lemma exists_degZeroHom_of_constant_hilbert
    {d : ℕ} (L : ℝ → Functional d) {U : Set ℝ} {t₀ : ℝ}
    (hU : IsOpen U) (ht : t₀ ∈ U)
    (hL : ∀ f : Sk (2 * d), ContDiffOn ℝ 1 (fun t => L t f) U)
    (hrank : ∀ (e : ℕ), e ≤ 2 * d → ∀ t ∈ U,
      Module.finrank ℝ (A (L t) e) = Module.finrank ℝ (A (L t₀) e)) :
    ∃ (μ : Functional d) (β : DegZeroHom (L t₀)),
      (∀ f : Sk (2 * d), HasDerivAt (fun t => L t f) (μ f) t₀) ∧
      (∀ (e : ℕ) (he : e ≤ 2 * d) (u : J (L t₀) e) (g : Sk (2 * d - e)),
        pairAe (L t₀) e he (β.app e u) (Submodule.Quotient.mk g) =
          -pair μ e (2 * d - e) (u : Sk e) g) ∧
      (∀ (e : ℕ), e ≤ 2 * d → ∀ (u : ℝ → Sk e) (v : Sk e)
        (hu₀ : u t₀ ∈ J (L t₀) e),
        (∀ ν : Module.Dual ℝ (Sk e), HasDerivAt (fun t => ν (u t)) (ν v) t₀) →
        (∀ᶠ t in 𝓝 t₀, u t ∈ J (L t) e) →
        β.app e ⟨u t₀, hu₀⟩ = Submodule.Quotient.mk v) := by
  obtain ⟨μ, hμ⟩ := exists_scalar_derivative L
    (fun f => (hL f).differentiableOn_one.differentiableAt (hU.mem_nhds ht))
  obtain ⟨β, hβ⟩ := exists_degZeroHom_of_annihilates_products (L t₀) μ
    (fun e he u g => annihilates_products_of_constant_hilbert he L μ
      hU ht hL hμ (hrank e he) u g)
  refine ⟨μ, β, hμ, hβ, ?_⟩
  intro e he u v hu₀ hu hker
  exact app_eq_mk_of_kernel_curve L μ β hβ hμ he u v hu hker hu₀

/-- FORMALIZATION NOTE: specialize tangent lifting to the prescribed degree-d
kernel curves, in the form needed by the BoundaryData.lift field. -/
lemma exists_degZeroHom_of_kernel_curves
    {d : ℕ} (L : ℝ → Functional d) {U : Set ℝ} {t₀ : ℝ}
    (hU : IsOpen U) (ht : t₀ ∈ U)
    (hL : ∀ f : Sk (2 * d), ContDiffOn ℝ 1 (fun t => L t f) U)
    (hrank : ∀ (e : ℕ), e ≤ 2 * d → ∀ t ∈ U,
      Module.finrank ℝ (A (L t) e) = Module.finrank ℝ (A (L t₀) e))
    (h : ℝ → Fin (d + 1) → Sk d) (v : Fin (d + 1) → Sk d)
    (hmem : ∀ t ∈ U, ∀ k, h t k ∈ J (L t) d)
    (hv : ∀ k, ∀ ν : Module.Dual ℝ (Sk d),
      HasDerivAt (fun t => ν (h t k)) (ν (v k)) t₀) :
    ∃ β : DegZeroHom (L t₀), ∀ k,
      β.app d ⟨h t₀ k, hmem t₀ ht k⟩ = Submodule.Quotient.mk (v k) := by
  obtain ⟨_, β, _, _, hvalues⟩ := exists_degZeroHom_of_constant_hilbert L hU ht hL hrank
  refine ⟨β, fun k => hvalues d (by omega) (fun t => h t k) (v k)
    (hmem t₀ ht k) (hv k) ?_⟩
  filter_upwards [hU.mem_nhds ht] with t ht'
  exact hmem t ht' k

end PNTF.ApolarLiftDraft

namespace PNTF.BoundaryLiftDraft

open PNTF.ApolarLiftDraft

/-! ### Concrete differential helpers

Pairing and rank arguments for the surjectivity step. The scalar product rule is the one
proved above.
-/

/-- FORMALIZATION NOTE: the summed differentiated kernel identity in the
existing pairing on W. This is the image-inclusion step of Proposition 2.6. -/
lemma BW_toW_eq_neg_derivative
    {d : ℕ} (L μ : Functional d) (h a : Fin (d + 1) → Sk d)
    (hdiff : ∀ k (c : Sk d), pair μ d d c (h k) + pair L d d c (a k) = 0)
    (c : Fin (d + 1) → Sk d) :
    BW L (toW L c) (toW L a) = -μ.ev (sumMulH h c) := by
  have hterm (k : Fin (d + 1)) : pair L d d (c k) (a k) = -pair μ d d (c k) (h k) := by
    have := hdiff k (c k)
    linarith
  rw [BW_apply]
  simp only [toW_apply, pairA_mk]
  simp_rw [hterm, Finset.sum_neg_distrib]
  congr 1
  simp only [pair_apply, sumMulH_apply, map_sum]

/-- FORMALIZATION NOTE: a differentiated apolar-kernel identity makes the
quotient velocity orthogonal to every syzygy. -/
lemma toW_mem_Nperp_of_differential
    {d : ℕ} (L μ : Functional d) (h a : Fin (d + 1) → Sk d)
    (hdiff : ∀ k (c : Sk d), pair μ d d c (h k) + pair L d d c (a k) = 0) :
    toW L a ∈ Nperp L h := by
  rw [mem_Nperp]
  rintro _ ⟨b, hb, rfl⟩
  rw [BW_toW_eq_neg_derivative L μ h a hdiff b]
  have hb0 : sumMulH h b = 0 := by
    rw [← LinearMap.mem_ker, ker_sumMulH]
    exact hb
  rw [hb0, map_zero, neg_zero]

/-- FORMALIZATION NOTE: a zero quotient velocity has every component in J_d;
the differentiated sum-of-squares identity therefore puts its tangent in UJ. -/
lemma tangent_mem_UJ_of_toW_eq_zero
    {d : ℕ} (B : BoundaryCore d)
    (a : LinearMap.ker B.L →ₗ[ℝ] (Fin (d + 1) → Sk d))
    (hsum : ∀ v : LinearMap.ker B.L,
      ((v : Sk (2 * d)) : S) = (2 : ℝ) • sumMulH B.h (a v))
    (v : LinearMap.ker B.L) (hv : toW B.L (a v) = 0) :
    ((v : Sk (2 * d)) : S) ∈ UJ B.L B.h := by
  rw [hsum v]
  apply Submodule.smul_mem
  rw [← map_sumMulH_ker_toW B.L B.h, Submodule.mem_map]
  exact ⟨a v, hv, rfl⟩

/-- FORMALIZATION NOTE: the actual kernel of the quotient derivative embeds
in UJ, yielding the dimension bound needed for Proposition 2.6. -/
lemma finrank_ker_toW_comp_le
    {d : ℕ} (B : BoundaryCore d)
    (a : LinearMap.ker B.L →ₗ[ℝ] (Fin (d + 1) → Sk d))
    (hsum : ∀ v : LinearMap.ker B.L,
      ((v : Sk (2 * d)) : S) = (2 : ℝ) • sumMulH B.h (a v)) :
    Module.finrank ℝ (LinearMap.ker ((toW B.L).comp a)) ≤
      Module.finrank ℝ (UJ B.L B.h) := by
  let D := (toW B.L).comp a
  have hfin : Module.Finite ℝ (UJ B.L B.h) := by
    rw [← map_sumMulH_ker_toW B.L B.h]
    infer_instance
  have hle : ((LinearMap.ker D).map (LinearMap.ker B.L).subtype).map (Sk (2 * d)).subtype ≤
      UJ B.L B.h := by
    rw [Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap]
    intro v hv
    exact tangent_mem_UJ_of_toW_eq_zero B a hsum v hv
  calc Module.finrank ℝ (LinearMap.ker D)
      = Module.finrank ℝ ((LinearMap.ker D).map (LinearMap.ker B.L).subtype) :=
        (Submodule.finrank_map_subtype_eq (LinearMap.ker B.L) (LinearMap.ker D)).symm
    _ = Module.finrank ℝ
        (((LinearMap.ker D).map (LinearMap.ker B.L).subtype).map (Sk (2 * d)).subtype) :=
        (Submodule.finrank_map_subtype_eq (Sk (2 * d))
          ((LinearMap.ker D).map (LinearMap.ker B.L).subtype)).symm
    _ ≤ Module.finrank ℝ (UJ B.L B.h) := Submodule.finrank_mono hle

set_option linter.style.haveILetI false in
/-- FORMALIZATION NOTE: rank-nullity for the actual quotient derivative.
Image inclusion is supplied independently by the differentiated kernel identity. -/
lemma range_toW_comp_eq_of_image_le
    {d : ℕ} (B : BoundaryCore d)
    (a : LinearMap.ker B.L →ₗ[ℝ] (Fin (d + 1) → Sk d))
    (hsum : ∀ v : LinearMap.ker B.L,
      ((v : Sk (2 * d)) : S) = (2 : ℝ) • sumMulH B.h (a v))
    (himage : LinearMap.range ((toW B.L).comp a) ≤ Nperp B.L B.h) :
    LinearMap.range ((toW B.L).comp a) = Nperp B.L B.h := by
  apply Submodule.eq_of_le_of_finrank_eq himage
  letI : AddCommGroup (LinearMap.ker B.L) := Submodule.addCommGroup (p := LinearMap.ker B.L)
  haveI : Module.Finite ℝ (LinearMap.ker B.L) :=
    FiniteDimensional.of_injective (LinearMap.ker B.L).subtype
      (LinearMap.ker B.L).subtype_injective
  have hrank : Module.finrank ℝ (LinearMap.range ((toW B.L).comp a)) +
      Module.finrank ℝ (LinearMap.ker ((toW B.L).comp a)) =
      Module.finrank ℝ (LinearMap.ker B.L) :=
    LinearMap.finrank_range_add_finrank_ker _
  have hker := finrank_ker_toW_comp_le B a hsum
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero B.L_ne_zero
  have hNp := B.finrank_Nperp
  have hle := Submodule.finrank_mono himage
  omega

/-- FORMALIZATION NOTE: differentiate a moving apolar-kernel vector. This
supplies the orthogonality identity required by the actual differential map. -/
lemma kernel_differential_of_scalar_curve
    {d : ℕ} (L : ℝ → Functional d) (μ : Functional d)
    (h : ℝ → Sk d) (a : Sk d) {t₀ : ℝ}
    (hL : ∀ f : Sk (2 * d), HasDerivAt (fun t => L t f) (μ f) t₀)
    (hh : ∀ ν : Module.Dual ℝ (Sk d), HasDerivAt (fun t => ν (h t)) (ν a) t₀)
    (hker : ∀ᶠ t in 𝓝 t₀, h t ∈ J (L t) d)
    (c : Sk d) :
    pair μ d d c (h t₀) + pair (L t₀) d d c a = 0 := by
  let ell : ℝ → Module.Dual ℝ (Sk d) := fun t => (pair (L t) d d).flip c
  let nu : Module.Dual ℝ (Sk d) := (pair μ d d).flip c
  have hell (x : Sk d) : HasDerivAt (fun t => ell t x) (nu x) t₀ :=
    hL (proj (2 * d) ((x : S) * c))
  have hd := hasDerivAt_dual_apply_of_scalar ell nu h a hell hh
  have hz : (fun t => ell t (h t)) =ᶠ[𝓝 t₀] (fun _ => (0 : ℝ)) := by
    filter_upwards [hker] with t ht
    exact pair_eq_zero_of_mem_J ht c
  have hzero : HasDerivAt (fun t => ell t (h t)) 0 t₀ :=
    (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hz
  have heq : pair μ d d (h t₀) c + pair (L t₀) d d a c = 0 := hd.unique hzero
  simpa only [pair_apply, mul_comm] using heq

/-- FORMALIZATION NOTE: the scalarwise derivative of the sum-of-squares map
is twice the multiplication map already present in Boundary. -/
lemma hasDerivAt_sum_squares_of_scalar
    {d : ℕ} (h : ℝ → Fin (d + 1) → Sk d) (a : Fin (d + 1) → Sk d) {t₀ : ℝ}
    (hh : ∀ k (ν : Module.Dual ℝ (Sk d)),
      HasDerivAt (fun t => ν (h t k)) (ν (a k)) t₀)
    (ν : Functional d) :
    HasDerivAt (fun t => ν.ev (∑ k, (h t k : S) ^ 2))
      (2 * ν.ev (sumMulH (h t₀) a)) t₀ := by
  have hterm (k : Fin (d + 1)) :
      HasDerivAt (fun t => ν.ev ((h t k : S) ^ 2))
        (2 * ν.ev ((a k : S) * h t₀ k)) t₀ := by
    have hd := hasDerivAt_dual_apply_of_scalar
      (fun t => pair ν d d (h t k)) (pair ν d d (a k))
      (fun t => h t k) (a k)
      (fun x => hh k ((pair ν d d).flip x)) (hh k)
    simpa only [pair_apply, pow_two, mul_comm, two_mul] using hd
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hterm k)
  simpa only [map_sum, sumMulH_apply, Finset.mul_sum] using hd

/-- FORMALIZATION NOTE: identify a supplied tangent of a represented curve
with twice sumMulH, by scalar derivative uniqueness and separation by the dual. -/
lemma tangent_eq_two_sumMulH_of_scalar_curve
    {d : ℕ} (h : ℝ → Fin (d + 1) → Sk d) (a : Fin (d + 1) → Sk d)
    (v : Sk (2 * d)) {t₀ : ℝ}
    (hh : ∀ k (ν : Module.Dual ℝ (Sk d)),
      HasDerivAt (fun t => ν (h t k)) (ν (a k)) t₀)
    (hp : ∀ ν : Functional d,
      HasDerivAt (fun t => ν.ev (∑ k, (h t k : S) ^ 2)) (ν v) t₀) :
    (v : S) = (2 : ℝ) • sumMulH (h t₀) a := by
  let p : Sk (2 * d) := ⟨sumMulH (h t₀) a, sumMulH_mem (h t₀) a⟩
  suffices hv : v = (2 : ℝ) • p from congrArg Subtype.val hv
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro ν
  have heq := (hp ν).unique (hasDerivAt_sum_squares_of_scalar h a hh ν)
  have hvalue : Functional.ev ν (sumMulH (h t₀) a) = ν p := Functional.ev_coe ν p
  simpa only [map_sub, map_smul, smul_eq_mul, hvalue, sub_eq_zero] using heq

/-! ### From scalar C¹ normal curves to the actual lift field -/

/-- FORMALIZATION NOTE: a version of the concrete surjectivity theorem that
constructs the normal derivative separately on each curve. Only the tuple
velocity map `a` is required to be linear. These curves remain explicit inputs
to be supplied by the boundary geometry. -/
lemma range_toW_comp_eq_Nperp_of_scalar_curves
    {d : ℕ} (B : BoundaryCore d)
    (a : LinearMap.ker B.L →ₗ[ℝ] (Fin (d + 1) → Sk d))
    (hcurves : ∀ v : LinearMap.ker B.L,
      ∃ (L : ℝ → Functional d) (h : ℝ → Fin (d + 1) → Sk d) (U : Set ℝ),
        IsOpen U ∧ (0 : ℝ) ∈ U ∧ L 0 = B.L ∧ h 0 = B.h ∧
        (∀ f : Sk (2 * d), ContDiffOn ℝ 1 (fun t => L t f) U) ∧
        (∀ k (ν : Module.Dual ℝ (Sk d)),
          HasDerivAt (fun t => ν (h t k)) (ν (a v k)) 0) ∧
        (∀ t ∈ U, ∀ k, h t k ∈ J (L t) d) ∧
        (∀ ν : Functional d,
          HasDerivAt (fun t => ν.ev (∑ k, (h t k : S) ^ 2))
            (ν (v : Sk (2 * d))) 0)) :
    LinearMap.range ((toW B.L).comp a) = Nperp B.L B.h := by
  apply range_toW_comp_eq_of_image_le B a
  · intro v
    obtain ⟨L, h, U, hU, h0, hL0, hh0, hL, hh, hmem, hp⟩ := hcurves v
    simpa only [hh0] using tangent_eq_two_sumMulH_of_scalar_curve h (a v) v hh hp
  · rintro _ ⟨v, rfl⟩
    obtain ⟨L, h, U, hU, h0, hL0, hh0, hL, hh, hmem, hp⟩ := hcurves v
    obtain ⟨μ, hμ⟩ := exists_scalar_derivative L
      (fun f => (hL f).differentiableOn_one.differentiableAt (hU.mem_nhds h0))
    apply toW_mem_Nperp_of_differential B.L μ B.h (a v)
    intro k c
    have hk : ∀ᶠ t in 𝓝 (0 : ℝ), h t k ∈ J (L t) d := by
      filter_upwards [hU.mem_nhds h0] with t ht
      exact hmem t ht k
    simpa only [hL0, hh0] using
      kernel_differential_of_scalar_curve L μ (fun t => h t k) (a v k) hμ (hh k) hk c

/-- FORMALIZATION NOTE: from explicit constant-Hilbert
tangent curves to the proposition `BoundaryData.lift`. It combines
the actual quotient differential with the degree-zero apolar lifting argument;
no separate surjectivity or lifting assumption is made. -/
lemma lift_of_constant_hilbert_tangent_curves
    {d : ℕ} (B : BoundaryCore d)
    (a : LinearMap.ker B.L →ₗ[ℝ] (Fin (d + 1) → Sk d))
    (hcurves : ∀ v : LinearMap.ker B.L,
      ∃ (L : ℝ → Functional d) (h : ℝ → Fin (d + 1) → Sk d) (U : Set ℝ),
        IsOpen U ∧ (0 : ℝ) ∈ U ∧ L 0 = B.L ∧ h 0 = B.h ∧
        (∀ f : Sk (2 * d), ContDiffOn ℝ 1 (fun t => L t f) U) ∧
        (∀ k (ν : Module.Dual ℝ (Sk d)),
          HasDerivAt (fun t => ν (h t k)) (ν (a v k)) 0) ∧
        (∀ t ∈ U, ∀ k, h t k ∈ J (L t) d) ∧
        (∀ ν : Functional d,
          HasDerivAt (fun t => ν.ev (∑ k, (h t k : S) ^ 2))
            (ν (v : Sk (2 * d))) 0) ∧
        (∀ (e : ℕ), e ≤ 2 * d → ∀ t ∈ U,
          Module.finrank ℝ (A (L t) e) = Module.finrank ℝ (A (L 0) e))) :
    ∀ φ ∈ Nperp B.L B.h, ∃ β : DegZeroHom B.L,
      ∀ k, β.app d ⟨B.h k, B.h_mem k⟩ = φ k := by
  have hrange := range_toW_comp_eq_Nperp_of_scalar_curves B a (fun v => by
    obtain ⟨L, h, U, hU, h0, hL0, hh0, hL, hh, hmem, hp, hrank⟩ := hcurves v
    exact ⟨L, h, U, hU, h0, hL0, hh0, hL, hh, hmem, hp⟩)
  intro φ hφ
  rw [← hrange] at hφ
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hφ
  obtain ⟨L, h, U, hU, h0, hL0, hh0, hL, hh, hmem, hp, hrank⟩ := hcurves v
  have hlift : ∃ β : DegZeroHom B.L, ∀ k,
      β.app d ⟨B.h k, B.h_mem k⟩ = Submodule.Quotient.mk (a v k) := by
    have hvalues : ∃ β : DegZeroHom (L 0), ∀ k (hk : h 0 k ∈ J (L 0) d),
        β.app d ⟨h 0 k, hk⟩ = Submodule.Quotient.mk (a v k) := by
      obtain ⟨β, hβ⟩ :=
        exists_degZeroHom_of_kernel_curves L hU h0 hL hrank h (a v) hmem hh
      exact ⟨β, fun k _ => hβ k⟩
    rw [hL0, hh0] at hvalues
    obtain ⟨β, hβ⟩ := hvalues
    exact ⟨β, fun k => hβ k (B.h_mem k)⟩
  obtain ⟨β, hβ⟩ := hlift
  refine ⟨β, fun k => (hβ k).trans ?_⟩
  exact congrFun hv k

/-- FORMALIZATION NOTE: package the proved lift into the boundary
structure `BoundaryData`, with exactly the supplied core. The curve hypotheses are
geometric inputs, not assumed theorems or fields of `BoundaryCore`. -/
lemma exists_boundaryData_extension_of_curves
    {d : ℕ} (B : BoundaryCore d)
    (a : LinearMap.ker B.L →ₗ[ℝ] (Fin (d + 1) → Sk d))
    (hcurves : ∀ v : LinearMap.ker B.L,
      ∃ (L : ℝ → Functional d) (h : ℝ → Fin (d + 1) → Sk d) (U : Set ℝ),
        IsOpen U ∧ (0 : ℝ) ∈ U ∧ L 0 = B.L ∧ h 0 = B.h ∧
        (∀ f : Sk (2 * d), ContDiffOn ℝ 1 (fun t => L t f) U) ∧
        (∀ k (ν : Module.Dual ℝ (Sk d)),
          HasDerivAt (fun t => ν (h t k)) (ν (a v k)) 0) ∧
        (∀ t ∈ U, ∀ k, h t k ∈ J (L t) d) ∧
        (∀ ν : Functional d,
          HasDerivAt (fun t => ν.ev (∑ k, (h t k : S) ^ 2))
            (ν (v : Sk (2 * d))) 0) ∧
        (∀ (e : ℕ), e ≤ 2 * d → ∀ t ∈ U,
          Module.finrank ℝ (A (L t) e) = Module.finrank ℝ (A (L 0) e))) :
    ∃ D : BoundaryData d, D.toBoundaryCore = B := by
  exact ⟨{ B with lift := lift_of_constant_hilbert_tangent_curves B a hcurves }, rfl⟩

end PNTF.BoundaryLiftDraft

namespace PNTF.BoundaryChartDraft

/-! A generic helper on scalar differentiability. -/

/-- FORMALIZATION NOTE: scalar differentiability into a finite-dimensional
algebraic space produces a linear velocity map valid along every coordinate
line. This supplies tuple velocities from smooth local boundary coordinates. -/
lemma exists_linear_velocity_of_scalar_differentiable
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (u : X → E) (x₀ : X)
    (hu : ∀ ν : Module.Dual ℝ E, DifferentiableAt ℝ (fun x => ν (u x)) x₀) :
    ∃ a : X →ₗ[ℝ] E, ∀ (v : X) (ν : Module.Dual ℝ E),
      HasDerivAt (fun t : ℝ => ν (u (x₀ + t • v))) (ν (a v)) 0 := by
  classical
  let b := Module.finBasis ℝ E
  let δ : ∀ i, X →L[ℝ] ℝ := fun i => fderiv ℝ (fun x => b.coord i (u x)) x₀
  let a : X →ₗ[ℝ] E := ∑ i, (δ i).toLinearMap.smulRight (b i)
  have hexpand (ν : Module.Dual ℝ E) (x : E) :
      ν x = ∑ i, b.coord i x * ν (b i) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  refine ⟨a, fun v ν => ?_⟩
  have hline : HasDerivAt (fun t : ℝ => x₀ + t • v) v 0 := by
    simpa only [Pi.add_apply, one_smul, zero_add] using!
      (hasDerivAt_const (0 : ℝ) x₀).add ((hasDerivAt_id' (0 : ℝ)).smul_const v)
  have hcoord (i) :
      HasDerivAt (fun t : ℝ => b.coord i (u (x₀ + t • v))) (δ i v) 0 := by
    simpa only [δ, Function.comp_def] using!
      (hu (b.coord i)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hcoord i).mul_const (ν (b i)))
  have hfun : (fun t : ℝ => ∑ i, b.coord i (u (x₀ + t • v)) * ν (b i)) =
      (fun t : ℝ => ν (u (x₀ + t • v))) := by
    funext t
    exact (hexpand ν _).symm
  rw [hfun] at hd
  simpa only [a, LinearMap.sum_apply, LinearMap.smulRight_apply,
    ContinuousLinearMap.coe_coe, map_sum, map_smul, smul_eq_mul] using hd

/-- FORMALIZATION NOTE: local coordinates supply all the tangent curves needed
for the proved boundary lift. The derivative of the represented point map is
identified with the tangent hyperplane by `τ`; the normal selection has constant
Hilbert function on the coordinate neighborhood. These are explicit geometric
inputs, from which the representation velocities and curves are constructed. -/
lemma exists_boundaryData_extension_of_local_coordinates
    {d : ℕ} (B : BoundaryCore d)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (U : Set X) (hU : IsOpen U) (x₀ : X) (hx₀ : x₀ ∈ U)
    (p : X → Sk (2 * d)) (L : X → Functional d) (h : X → Fin (d + 1) → Sk d)
    (τ : X ≃ₗ[ℝ] LinearMap.ker B.L)
    (hL₀ : L x₀ = B.L) (hh₀ : h x₀ = B.h)
    (hL : ∀ f : Sk (2 * d), ContDiffOn ℝ 1 (fun x => L x f) U)
    (hh : ∀ k (ν : Module.Dual ℝ (Sk d)),
      DifferentiableAt ℝ (fun x => ν (h x k)) x₀)
    (hmem : ∀ x ∈ U, ∀ k, h x k ∈ J (L x) d)
    (hrepr : ∀ x ∈ U, (p x : S) = ∑ k, (h x k : S) ^ 2)
    (hp : ∀ ν : Functional d, HasFDerivAt (fun x => ν (p x))
      (LinearMap.toContinuousLinearMap
        (ν.comp ((LinearMap.ker B.L).subtype.comp τ.toLinearMap))) x₀)
    (hrank : ∀ e, e ≤ 2 * d → ∀ x ∈ U,
      Module.finrank ℝ (A (L x) e) = Module.finrank ℝ (A B.L e)) :
    ∃ D : BoundaryData d, D.toBoundaryCore = B := by
  classical
  have hvel (k : Fin (d + 1)) :=
    exists_linear_velocity_of_scalar_differentiable (fun x => h x k) x₀ (hh k)
  choose ak hak using hvel
  let a : LinearMap.ker B.L →ₗ[ℝ] (Fin (d + 1) → Sk d) :=
    LinearMap.pi (fun k => (ak k).comp τ.symm.toLinearMap)
  apply PNTF.BoundaryLiftDraft.exists_boundaryData_extension_of_curves B a
  intro v
  let line : ℝ → X := fun t => x₀ + t • τ.symm v
  have hline₀ : line 0 = x₀ := by simp [line]
  have hline : ContDiff ℝ 1 line :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hdline : HasDerivAt line (τ.symm v) 0 := by
    simpa only [line, Pi.add_apply, one_smul, zero_add] using!
      (hasDerivAt_const (0 : ℝ) x₀).add
        ((hasDerivAt_id' (0 : ℝ)).smul_const (τ.symm v))
  let V := line ⁻¹' U
  have hV : IsOpen V := hU.preimage hline.continuous
  have hzero : (0 : ℝ) ∈ V := by simpa only [V, Set.mem_preimage, hline₀] using hx₀
  refine ⟨L ∘ line, h ∘ line, V, hV, hzero, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, hline₀] using hL₀
  · simpa only [Function.comp_apply, hline₀] using hh₀
  · intro f
    exact (hL f).comp hline.contDiffOn (fun _ ht => ht)
  · intro k ν
    exact hak k (τ.symm v) ν
  · intro t ht k
    exact hmem (line t) ht k
  · intro ν
    have hdp : HasDerivAt (fun t => ν (p (line t))) (ν (v : Sk (2 * d))) 0 := by
      simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap',
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        Submodule.subtype_apply] using!
        (hp ν).comp_hasDerivAt_of_eq 0 hdline hline₀.symm
    apply hdp.congr_of_eventuallyEq
    filter_upwards [hV.mem_nhds hzero] with t ht
    change ν.ev (∑ k, (h (line t) k : S) ^ 2) = ν (p (line t))
    rw [← hrepr (line t) ht]
    exact Functional.ev_coe ν (p (line t))
  · intro e he t ht
    change Module.finrank ℝ (A (L (line t)) e) = Module.finrank ℝ (A (L (line 0)) e)
    rw [hline₀, hL₀]
    exact hrank e he (line t) ht

end PNTF.BoundaryChartDraft

/-! Continuous-on families: common open constant-rank slices. -/

noncomputable section
open Module Filter Topology

namespace PNTF.HilbertSliceDraft.ConstantRankSnapshot

/-- FORMALIZATION NOTE: a bounded lower-semicontinuous natural-valued function
has a constant nonempty open slice. -/
lemma exists_open_constant_slice
    {X : Type*} [TopologicalSpace X] (r : X → ℕ) (bound : ℕ)
    (hbound : ∀ x, r x ≤ bound)
    (hlower : ∀ x, ∀ᶠ y in 𝓝 x, r x ≤ r y)
    {s : Set X} (hs : IsOpen s) (hne : s.Nonempty) :
    ∃ t : Set X, IsOpen t ∧ t.Nonempty ∧ t ⊆ s ∧
      ∃ k : ℕ, ∀ x ∈ t, r x = k := by
  have hb : BddAbove (r '' s) := by
    refine ⟨bound, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact hbound x
  obtain ⟨k, hk, hmax⟩ := hb.exists_isGreatest_of_nonempty (hne.image r)
  obtain ⟨x, hxs, rfl⟩ := hk
  obtain ⟨u, hu, huOpen, hxu⟩ := mem_nhds_iff.mp (hlower x)
  refine ⟨s ∩ u, hs.inter huOpen, ⟨x, hxs, hxu⟩,
    Set.inter_subset_left, r x, ?_⟩
  intro y hy
  exact le_antisymm (hmax ⟨y, hy.1, rfl⟩) (hu hy.2)

/-- FORMALIZATION NOTE: openness of finite-dimensional rank lower bounds. -/
lemma eventually_rank_le
    {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : X → E →L[ℝ] F) (hA : Continuous A) (x : X) :
    ∀ᶠ y in 𝓝 x,
      finrank ℝ (LinearMap.range (A x).toLinearMap) ≤
        finrank ℝ (LinearMap.range (A y).toLinearMap) := by
  have ho : IsOpen {B : E →L[ℝ] F |
      finrank ℝ (LinearMap.range (A x).toLinearMap) ≤
        finrank ℝ (LinearMap.range B.toLinearMap)} := by
    simpa only [LinearMap.rank, ← finrank_eq_rank, Nat.cast_le] using
      (isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := E) (F := F)
        (finrank ℝ (LinearMap.range (A x).toLinearMap)))
  exact hA.continuousAt.eventually (ho.mem_nhds (by
    simp only [Set.mem_ofPred_eq]
    exact le_rfl))

/-- FORMALIZATION NOTE: finite simultaneous lower-semicontinuous slices. -/
lemma exists_open_simultaneous_constant_slice
    {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (r : ι → X → ℕ) (bound : ι → ℕ)
    (hbound : ∀ i x, r i x ≤ bound i)
    (hlower : ∀ i x, ∀ᶠ y in 𝓝 x, r i x ≤ r i y)
    {s : Set X} (hs : IsOpen s) (hne : s.Nonempty) :
    ∃ t : Set X, IsOpen t ∧ t.Nonempty ∧ t ⊆ s ∧
      ∃ k : ι → ℕ, ∀ i, ∀ x ∈ t, r i x = k i := by
  classical
  have hfinite (I : Finset ι) : ∀ s : Set X, IsOpen s → s.Nonempty →
      ∃ t : Set X, IsOpen t ∧ t.Nonempty ∧ t ⊆ s ∧
        ∀ i ∈ I, ∀ x ∈ t, ∀ y ∈ t, r i x = r i y := by
    induction I using Finset.induction_on with
    | empty =>
      intro s hs hne
      exact ⟨s, hs, hne, Set.Subset.rfl, by simp⟩
    | @insert i I hi ih =>
      intro s hs hne
      obtain ⟨t, ht, htne, hts, hconst⟩ := ih s hs hne
      obtain ⟨v, hv, hvne, hvt, k, hk⟩ :=
        exists_open_constant_slice (r i) (bound i) (hbound i) (hlower i) ht htne
      refine ⟨v, hv, hvne, hvt.trans hts, ?_⟩
      intro j hj x hx y hy
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hk x hx).trans (hk y hy).symm
      · exact hconst j hj x (hvt hx) y (hvt hy)
  obtain ⟨t, ht, htne, hts, hc⟩ := hfinite Finset.univ s hs hne
  obtain ⟨x₀, hx₀⟩ := htne
  exact ⟨t, ht, ⟨x₀, hx₀⟩, hts, fun i => r i x₀,
    fun i x hx => hc i (Finset.mem_univ i) x hx x₀ hx₀⟩

/-- FORMALIZATION NOTE: simultaneous constant rank of continuous finite families. -/
lemma exists_open_simultaneous_constant_rank
    {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    (C : ∀ i, X → E i →L[ℝ] F i) (hC : ∀ i, Continuous (C i))
    {s : Set X} (hs : IsOpen s) (hne : s.Nonempty) :
    ∃ t : Set X, IsOpen t ∧ t.Nonempty ∧ t ⊆ s ∧
      ∃ k : ι → ℕ, ∀ i, ∀ x ∈ t,
        finrank ℝ (LinearMap.range (C i x).toLinearMap) = k i := by
  exact exists_open_simultaneous_constant_slice
    (fun i x => finrank ℝ (LinearMap.range (C i x).toLinearMap))
    (fun i => finrank ℝ (F i))
    (fun i x => (LinearMap.range (C i x).toLinearMap).finrank_le)
    (fun i => eventually_rank_le (C i) (hC i)) hs hne

end PNTF.HilbertSliceDraft.ConstantRankSnapshot

namespace PNTF.HilbertSliceDraft

/-- FORMALIZATION NOTE: a coordinate family need only be continuous on the
given open parameter domain. Restrict to that subtype, take a common slice,
and transport the relatively open slice back to the ambient parameter space. -/
lemma exists_open_simultaneous_constant_rank_on
    {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    (C : ∀ i, X → E i →L[ℝ] F i) {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) (hC : ∀ i, ContinuousOn (C i) U) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∃ k : ι → ℕ, ∀ i, ∀ x ∈ V,
        finrank ℝ (LinearMap.range (C i x).toLinearMap) = k i := by
  have hC' (i : ι) : Continuous (fun x : U => C i x) := (hC i).domRestrict
  have hne' : (Set.univ : Set U).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hx⟩, Set.mem_univ _⟩
  obtain ⟨V, hV, hVne, _, k, hk⟩ :=
    ConstantRankSnapshot.exists_open_simultaneous_constant_rank
      (fun i (x : U) => C i x) hC' isOpen_univ hne'
  refine ⟨Subtype.val '' V, hU.isOpenMap_subtypeVal V hV,
    hVne.image Subtype.val, ?_, k, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · intro i x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hk i y hy

end PNTF.HilbertSliceDraft

/-! Coordinate catalecticants for selecting a common constant-Hilbert open slice. -/

noncomputable section

namespace PNTF.HilbertSliceDraft

/-- FORMALIZATION NOTE: the apolar pairing in finite-dimensional coordinates.
This makes continuity and rank available without norms on homogeneous forms. -/
def catalecticant {d e n m : ℕ}
    (bE : Module.Basis (Fin n) ℝ (Sk e))
    (bF : Module.Basis (Fin m) ℝ (Sk (2 * d - e)))
    (L : Functional d) : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.pi fun i => (pair L e (2 * d - e)).flip (bF i)).comp
      bE.equivFun.symm.toLinearMap)

/-- FORMALIZATION NOTE: the coordinate kernel is exactly the apolar ideal piece. -/
lemma ker_catalecticant {d e n m : ℕ} (he : e ≤ 2 * d)
    (bE : Module.Basis (Fin n) ℝ (Sk e))
    (bF : Module.Basis (Fin m) ℝ (Sk (2 * d - e))) (L : Functional d) :
    LinearMap.ker (catalecticant bE bF L).toLinearMap =
      (J L e).map bE.equivFun.toLinearMap := by
  -- Coordinatewise vanishing is vanishing of every `bF`-coordinate.
  have hcoord (x : Fin n → ℝ) :
      catalecticant bE bF L x = 0 ↔
        ∀ i, pair L e (2 * d - e) (bE.equivFun.symm x) (bF i) = 0 := by
    constructor
    · intro h i
      have := congrArg (fun w : Fin m → ℝ => w i) h
      simpa [catalecticant] using this
    · intro h
      ext i
      simpa [catalecticant] using h i
  -- Vanishing against the basis `bF` is vanishing against all of `Sk (2d-e)`.
  have hbasis (v : Sk e) :
      (∀ i, pair L e (2 * d - e) v (bF i) = 0) ↔
        ∀ w : Sk (2 * d - e), pair L e (2 * d - e) v w = 0 := by
    constructor
    · intro h w
      rw [← bF.sum_repr w]
      simp only [map_sum, map_smul, h, smul_zero, Finset.sum_const_zero]
    · intro h i
      exact h (bF i)
  -- The pairing definition unfolds to the `J`-membership condition.
  have hJ (v : Sk e) :
      (∀ w : S, w ∈ Sk (2 * d - e) → L.ev ((v : S) * w) = 0) ↔
        ∀ w : Sk (2 * d - e), pair L e (2 * d - e) v w = 0 := by
    constructor
    · intro h w
      simpa [pair_apply] using h (w : S) w.2
    · intro h w hw
      simpa [pair_apply] using h ⟨w, hw⟩
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_map]
  change catalecticant bE bF L x = 0 ↔ _
  rw [hcoord x, hbasis (bE.equivFun.symm x)]
  constructor
  · intro h
    refine ⟨bE.equivFun.symm x, ?_, bE.equivFun.apply_symm_apply x⟩
    simp only [mem_J, he, true_implies]
    exact (hJ _).mpr h
  · rintro ⟨v, hv, rfl⟩
    simp only [mem_J, he, true_implies] at hv
    simpa using (hJ v).mp hv

/-- FORMALIZATION NOTE: rank-nullity identifies coordinate rank with Hilbert value. -/
lemma finrank_range_catalecticant {d e n m : ℕ} (he : e ≤ 2 * d)
    (bE : Module.Basis (Fin n) ℝ (Sk e))
    (bF : Module.Basis (Fin m) ℝ (Sk (2 * d - e))) (L : Functional d) :
    Module.finrank ℝ (LinearMap.range (catalecticant bE bF L).toLinearMap) =
      Module.finrank ℝ (A L e) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (catalecticant bE bF L).toLinearMap
  have h2 := Submodule.finrank_quotient_add_finrank (J L e)
  rw [ker_catalecticant he bE bF L, bE.equivFun.finrank_map_eq (J L e)] at h1
  rw [bE.equivFun.symm.finrank_eq] at h1
  change Module.finrank ℝ (LinearMap.range (catalecticant bE bF L).toLinearMap) =
    Module.finrank ℝ (Sk e ⧸ J L e)
  omega

/-- FORMALIZATION NOTE: scalarwise continuity suffices for continuity of the
finite coordinate operator family on an arbitrary parameter set. -/
lemma continuousOn_catalecticant {X : Type*} [TopologicalSpace X]
    {d e n m : ℕ}
    (bE : Module.Basis (Fin n) ℝ (Sk e))
    (bF : Module.Basis (Fin m) ℝ (Sk (2 * d - e)))
    (L : X → Functional d) {U : Set X}
    (hL : ∀ f : Sk (2 * d), ContinuousOn (fun x => L x f) U) :
    ContinuousOn (fun x => catalecticant bE bF (L x)) U := by
  -- Finite-dimensional domain: operator continuity is pointwise continuity.
  rw [continuousOn_clm_apply]
  intro v
  rw [continuousOn_pi]
  intro i
  have heq : (fun x => catalecticant bE bF (L x) v i) =
      fun x => L x (proj (2 * d) ((bE.equivFun.symm v : S) * (bF i : S))) := by
    funext x
    simp only [catalecticant, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply,
      LinearMap.flip_apply, pair_apply, Functional.ev, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
  rw [heq]
  exact hL _

end PNTF.HilbertSliceDraft

/-! A common open slice with constant Hilbert function. -/

noncomputable section

namespace PNTF.HilbertSliceDraft

/-- FORMALIZATION NOTE: scalarwise continuous normal functionals have a
nonempty open slice on which all relevant Hilbert values are constant.
The slice is not required to contain a previously prescribed base point. -/
lemma exists_open_constant_hilbert_slice
    {X : Type*} [TopologicalSpace X] {d : ℕ}
    (L : X → Functional d) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (hL : ∀ f : Sk (2 * d), ContinuousOn (fun x => L x f) U) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ e, e ≤ 2 * d → ∀ x ∈ V, ∀ y ∈ V,
        Module.finrank ℝ (A (L x) e) = Module.finrank ℝ (A (L y) e) := by
  classical
  let b (e : ℕ) := Module.finBasis ℝ (Sk e)
  let C (i : Fin (2 * d + 1)) (x : X) :=
    catalecticant (b i.val) (b (2 * d - i.val)) (L x)
  have hC (i : Fin (2 * d + 1)) : ContinuousOn (C i) U :=
    continuousOn_catalecticant (b i.val) (b (2 * d - i.val)) L hL
  obtain ⟨V, hV, hVne, hVU, k, hk⟩ :=
    exists_open_simultaneous_constant_rank_on C hU hne hC
  refine ⟨V, hV, hVne, hVU, ?_⟩
  intro e he x hx y hy
  let i : Fin (2 * d + 1) := ⟨e, by omega⟩
  have hxy := (hk i x hx).trans (hk i y hy).symm
  simpa only [C, i, finrank_range_catalecticant he] using hxy

end PNTF.HilbertSliceDraft

/-! Reselecting a boundary point on a common Hilbert slice. -/

noncomputable section

namespace PNTF.BoundaryChartDraft

/-- FORMALIZATION NOTE: choose a constant-Hilbert subchart before selecting
the base point, then construct the proved lift. The pointwise core and actual
tangent differential are geometric inputs on the entire good chart. -/
lemma exists_boundaryData_of_good_local_coordinates
    {d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (U : Set X) (hU : IsOpen U) (hne : U.Nonempty)
    (p : X → Sk (2 * d)) (L : X → Functional d) (h : X → Fin (d + 1) → Sk d)
    (hL : ∀ f : Sk (2 * d), ContDiffOn ℝ 1 (fun x => L x f) U)
    (hh : ∀ k (ν : Module.Dual ℝ (Sk d)), ContDiffOn ℝ 1 (fun x => ν (h x k)) U)
    (hrepr : ∀ x ∈ U, (p x : S) = ∑ k, (h x k : S) ^ 2)
    (hcore : ∀ x₀ ∈ U, ∃ (B : BoundaryCore d) (τ : X ≃ₗ[ℝ] LinearMap.ker B.L),
      L x₀ = B.L ∧ h x₀ = B.h ∧
      ∀ ν : Functional d, HasFDerivAt (fun x => ν (p x))
        (LinearMap.toContinuousLinearMap
          (ν.comp ((LinearMap.ker B.L).subtype.comp τ.toLinearMap))) x₀) :
    ∃ x₀ ∈ U, ∃ D : BoundaryData d, D.L = L x₀ ∧ D.h = h x₀ := by
  obtain ⟨V, hV, hVne, hVU, hrank⟩ :=
    PNTF.HilbertSliceDraft.exists_open_constant_hilbert_slice L hU hne
      (fun f => (hL f).continuousOn)
  obtain ⟨x₀, hx₀⟩ := hVne
  obtain ⟨B, τ, hL₀, hh₀, hp⟩ := hcore x₀ (hVU hx₀)
  have hmem : ∀ x ∈ V, ∀ k, h x k ∈ J (L x) d := by
    intro x hx k
    obtain ⟨Bx, _, hLx, hhx, _⟩ := hcore x (hVU hx)
    rw [hLx, hhx]
    exact Bx.h_mem k
  have hhilbert : ∀ e, e ≤ 2 * d → ∀ x ∈ V,
      Module.finrank ℝ (A (L x) e) = Module.finrank ℝ (A B.L e) := by
    intro e he x hx
    rw [← hL₀]
    exact hrank e he x hx x₀ hx₀
  obtain ⟨D, hD⟩ := exists_boundaryData_extension_of_local_coordinates
    B V hV x₀ hx₀ p L h τ hL₀ hh₀ (fun f => (hL f).mono hVU)
    (fun k ν => (hh k ν).differentiableOn_one.differentiableAt (hU.mem_nhds (hVU hx₀)))
    hmem (fun x hx => hrepr x (hVU hx)) hp hhilbert
  refine ⟨x₀, hVU hx₀, D, ?_, ?_⟩
  · exact (congrArg BoundaryCore.L hD).trans hL₀.symm
  · exact (congrArg BoundaryCore.h hD).trans hh₀.symm

end PNTF.BoundaryChartDraft

/-! A smooth good representation chart supplies the complete boundary data and lift. -/

noncomputable section
open Filter Topology Set

namespace PNTF.BoundaryFamilyDraft

open TernarySumSqDraft BoundarySecondOrderDraft BoundaryNearestPointDraft BoundaryNormalDraft
  BoundaryIndexDraft

/-- FORMALIZATION NOTE: construct one coherent oriented normal family from the
chart, retain it in every boundary core, shrink to a common Hilbert slice, and lift.
The remaining inputs are geometric existence of the chart and its smooth representation. -/
lemma exists_boundaryData_of_smooth_good_chart
    {d n : ℕ} {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (b : Module.Basis (Fin n) ℝ (Sk d)) (e : Sk (2 * d) ≃ₗ[ℝ] Y)
    (φ : E → Y) (ψ : Y → E) (U : Set E) (W : Set Y)
    (hU : IsOpen U) (hne : U.Nonempty) (hW : IsOpen W)
    (himage : φ '' U = frontier (interior (squareImage e)) ∩ W)
    (hleft : ∀ z ∈ U, ψ (φ z) = z)
    (hφ : ContDiffOn ℝ 2 φ U) (hψ : ContDiffOn ℝ 2 ψ W)
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ Y)
    (h : E → Fin (d + 1) → Sk d)
    (hh : ∀ k (ν : Module.Dual ℝ (Sk d)), ContDiffOn ℝ 1 (fun x => ν (h x k)) U)
    (hthin : ∀ x ∈ U, φ x ∉ closure (thinPart (squareImage e)))
    (hrep : ∀ x ∈ U, φ x = e (tupleProduct d (d + 1) (h x) (h x)))
    (hp : ∀ x ∈ U, φ x ∈ interior (sosConeCoordinates e))
    (hrank : ∀ x ∈ U, Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun u => coordinateTupleProduct b e (d + 1) u u)
        (fun i => b.equivFun (h x i))).toLinearMap) + 1 = Module.finrank ℝ Y) :
    ∃ x ∈ U, ∃ D : BoundaryData d, D.h = h x := by
  obtain ⟨x₁, hx₁⟩ := hne
  obtain ⟨V, A, F, hV, hxV, hVU, hA, hVA, hFA, hzero, hreg, hside, hΛsmooth⟩ :=
    exists_regular_defining_subchart (squareImage e) (isClosed_squareImage e) φ ψ U W x₁
      hU hx₁ hW himage hleft hφ hψ hdim (hthin x₁ hx₁)
  let p : E → Sk (2 * d) := fun x => e.symm (φ x)
  let L : E → Functional d := fun x =>
    (fderiv ℝ F (φ x)).toLinearMap.comp e.toLinearMap
  have hLsmooth (f : Sk (2 * d)) : ContDiffOn ℝ 1 (fun x => L x f) V :=
    hΛsmooth.clm_apply contDiffOn_const
  have hrepr (x : E) (hx : x ∈ V) : (p x : S) = ∑ k, (h x k : S) ^ 2 := by
    have heq : p x = tupleProduct d (d + 1) (h x) (h x) := by
      simp only [p, hrep x (hVU hx), LinearEquiv.symm_apply_apply]
    rw [heq, tupleProduct_coe]
    simp only [pow_two]
  have hcore (x : E) (hx : x ∈ V) :
      ∃ (B : BoundaryCore d) (τ : E ≃ₗ[ℝ] LinearMap.ker B.L),
        L x = B.L ∧ h x = B.h ∧
        ∀ ν : Functional d, HasFDerivAt (fun z => ν (p z))
          (LinearMap.toContinuousLinearMap
            (ν.comp ((LinearMap.ker B.L).subtype.comp τ.toLinearMap))) x := by
    have hxU := hVU hx
    have hxA := hVA hx
    have hxW : φ x ∈ W := (himage ▸ mem_image_of_mem φ hxU).2
    have hφx := (hφ.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)
    have hψx := (hψ.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by norm_num)
    have hFx : ContDiffAt ℝ 2 F (φ x) := hFA.contDiffAt (hA.mem_nhds hxA)
    have hder := (hFx.differentiableAt (by norm_num)).hasFDerivAt
    have hLne : L x ≠ 0 := by
      intro hz
      apply hreg (φ x) hxA
      ext y
      change (fderiv ℝ F (φ x)) y = 0
      have he := congrArg (fun ℓ : Functional d => ℓ (e.symm y)) hz
      simpa only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        ContinuousLinearMap.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.zero_apply] using he
    have hsidex : ∀ᶠ y in 𝓝 (φ x), y ∈ squareImage e → F y ≤ F (φ x) := by
      filter_upwards [hA.eventually_mem hxA] with y hy hyS
      rw [hzero x hx]
      exact hside y hy hyS
    obtain ⟨B, hBL, hBh⟩ := exists_boundaryCore_of_prescribed_smooth_side b e (L x) hLne
      (h x) (fderiv ℝ F (φ x)) (fun _ => rfl) F
      (hrep x hxU ▸ hFx) (hrep x hxU ▸ hder) (hrep x hxU ▸ hsidex)
      (hrep x hxU ▸ hp x hxU) (hrank x hxU)
    obtain ⟨hinj, hker⟩ := tangent_range_eq_ker_of_vanishing φ ψ x F
      (fderiv ℝ F (φ x)) hφx hψx (eventually_of_mem (hU.mem_nhds hxU) hleft)
      hder (hreg (φ x) hxA) (eventually_of_mem (hV.mem_nhds hx) hzero) hdim
    have hkerB (f : Sk (2 * d)) : B.L f = 0 ↔
        e f ∈ LinearMap.range (fderiv ℝ φ x).toLinearMap := by
      rw [hBL, hker]
      rfl
    obtain ⟨τ, hτ⟩ := exists_tangent_equiv_with_scalar_derivative e B.L φ x hφx hinj hkerB
    exact ⟨B, τ, hBL.symm, hBh.symm, hτ⟩
  obtain ⟨x, hx, D, _, hDh⟩ :=
    BoundaryChartDraft.exists_boundaryData_of_good_local_coordinates V hV ⟨x₁, hxV⟩ p L h
      hLsmooth (fun k ν => (hh k ν).mono hVU) hrepr hcore
  exact ⟨x, hVU hx, D, hDh⟩

end PNTF.BoundaryFamilyDraft
