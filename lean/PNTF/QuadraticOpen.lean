import Mathlib

/-!
# Local surjectivity of quadratic maps (first and second order)

Let `Φ(v) = B(v, v)` for a symmetric continuous bilinear map `B : V × V → Y` between
finite-dimensional real normed spaces. At `h`, the differential of `Φ` is `D = 2 B(h, ·)` and
`Φ(h + v) = Φ(h) + D v + Φ(v)`.

* `mem_interior_range_of_surjective` (first order): if `D` is surjective, `Φ(h)` is an interior point
  of the image of `Φ`.
* `mem_interior_range_of_indefinite` (second order): if the range of `D` is a hyperplane `ker Λ` and
  `a ↦ Λ(Φ(a))` takes both signs on `ker D` (the syzygies), then `Φ(h)` is an interior point of the
  image of `Φ`.

These are the analytic inputs of §4.1 ("`S₇` has interior points", "every point of `M_X` has a
critical representation") and of the second-order condition in F1: at a boundary point `P = Φ(h)` of
`S_{r₀}` with `rank D = 47`, the form `a ↦ Λ(∑ aₖ²)` is semidefinite on the syzygies.

FORMALIZATION NOTE: not statements of the paper. The paper proves the second-order condition by
"two branches through `h + s a^±`" and the intermediate value theorem. Here a blow-up replaces both:
on the line `a₁ + t a₂` in `ker D` the quadratic `q(a) = Λ(Φ(a))` has a simple zero `x₀`
(`q(x₀) = 0`, `Λ(B(x₀, a₂)) ≠ 0`); pick `z₀` with `2 B(h, z₀) + Φ(x₀) = 0` (possible as
`Φ(x₀) ∈ ker Λ = range D`). Since `B(h, x₀) = B(h, a₂) = 0`,
`Φ(h + s(x₀ + t a₂ + s z)) = Φ(h) + s² (2 B(h, z) + Φ(x₀ + t a₂ + s z))`, and the map
`(s, t, z) ↦ (s, 2 B(h, z) + Φ(x₀ + t a₂ + s z))` has a surjective strict derivative at `(0, 0, z₀)`
(the `t`-direction `2 B(x₀, a₂)` is transverse to `ker Λ`). One application of local surjectivity
then reaches every target `Φ(h) + s² κ` with `s` small and `‖κ‖` bounded.
-/

namespace PNTF.QuadraticOpen

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] in
/-- The quadratic map `v ↦ B(v, v)` has strict derivative `2 B(x, ·)` at `x`. -/
lemma qo_aux_hasStrictFDerivAt (B : V →L[ℝ] V →L[ℝ] Y) (hB : ∀ u v, B u v = B v u) (x : V) :
    HasStrictFDerivAt (fun v => B v v) ((2 : ℝ) • B x) x := by
  refine (B.hasStrictFDerivAt_of_bilinear (hasStrictFDerivAt_id x)
    (hasStrictFDerivAt_id x)).congr_fderiv ?_
  ext v
  simp [hB v x, two_smul]

/-- First order: if `v ↦ B(h, v)` is surjective, `B(h, h)` is an interior point of the image of
`v ↦ B(v, v)`. -/
lemma mem_interior_range_of_surjective (B : V →L[ℝ] V →L[ℝ] Y) (hB : ∀ u v, B u v = B v u)
    (h : V) (hsurj : Function.Surjective (B h)) :
    B h h ∈ interior (Set.range fun v => B v v) := by
  have hd := qo_aux_hasStrictFDerivAt B hB h
  have hr : (((2 : ℝ) • B h : V →L[ℝ] Y) : V →ₗ[ℝ] Y).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ?_
    obtain ⟨v, hv⟩ := hsurj y
    exact ⟨(1 / 2 : ℝ) • v, by simp [hv, smul_smul]⟩
  have hmap := hd.map_nhds_eq_of_surj hr
  rw [mem_interior_iff_mem_nhds, ← hmap]
  exact Filter.mem_map.2 (Filter.mem_of_superset Filter.univ_mem fun y _ => ⟨y, rfl⟩)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] in
/-- An indefinite quadratic form restricted to the line `a₁ + t a₂` has a simple zero `t`: there
`Λ(B(a, a)) = 0` and `Λ(B(a, a₂)) ≠ 0` for `a = a₁ + t a₂`. -/
lemma qo_aux_exists_simple_zero (B : V →L[ℝ] V →L[ℝ] Y) (hB : ∀ u v, B u v = B v u)
    (Λ : Y →L[ℝ] ℝ) (a₁ a₂ : V) (hpos : 0 < Λ (B a₁ a₁)) (hneg : Λ (B a₂ a₂) < 0) :
    ∃ t : ℝ, Λ (B (a₁ + t • a₂) (a₁ + t • a₂)) = 0 ∧ Λ (B (a₁ + t • a₂) a₂) ≠ 0 := by
  set q₁ := Λ (B a₁ a₁)
  set q₂ := Λ (B a₂ a₂)
  set β := Λ (B a₁ a₂)
  have e1 : ∀ t : ℝ, Λ (B (a₁ + t • a₂) (a₁ + t • a₂)) = q₁ + 2 * t * β + t ^ 2 * q₂ := by
    intro t
    simp only [map_add, map_smul, add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, hB a₂ a₁, q₁, q₂, β]
    ring
  have e2 : ∀ t : ℝ, Λ (B (a₁ + t • a₂) a₂) = β + t * q₂ := by
    intro t
    simp only [map_add, map_smul, add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, q₂, β]
  have hΔ : 0 < β ^ 2 - q₁ * q₂ := by nlinarith [sq_nonneg β]
  set r := Real.sqrt (β ^ 2 - q₁ * q₂)
  have hr : r ^ 2 = β ^ 2 - q₁ * q₂ := Real.sq_sqrt hΔ.le
  have hr0 : 0 < r := Real.sqrt_pos.2 hΔ
  have hq₂ : q₂ ≠ 0 := hneg.ne
  set t := (-β - r) / q₂
  have ht : t * q₂ = -β - r := by simp only [t]; field_simp
  refine ⟨t, ?_, ?_⟩
  · rw [e1]
    have : q₂ * (q₁ + 2 * t * β + t ^ 2 * q₂) = 0 := by
      linear_combination (t * q₂ + β - r) * ht + hr
    exact (mul_eq_zero.1 this).resolve_left hq₂
  · rw [e2, show β + t * q₂ = -r by linarith]
    exact neg_ne_zero.2 hr0.ne'

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] in
/-- Expansion of `Φ` along `h + s (x + s z)` for a syzygy `x`:
`Φ(h + s (x + s z)) = Φ(h) + s² (2 B(h, z) + Φ(x + s z))`. -/
lemma qo_aux_expand (B : V →L[ℝ] V →L[ℝ] Y) (hB : ∀ u v, B u v = B v u) (h x z : V)
    (hx : B h x = 0) (s : ℝ) :
    B (h + s • (x + s • z)) (h + s • (x + s • z)) =
      B h h + (s ^ 2) • ((2 : ℝ) • B h z + B (x + s • z) (x + s • z)) := by
  simp only [map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply, hB x h, hB z h,
    hB z x, hx]
  module

/-- Blow-up at an isotropic syzygy: if `Λ(B(x₀, b)) ≠ 0` and `2 B(h, z₀) + Φ(x₀) = 0`, the map
`G(s, t, z) = (s, 2 B(h, z) + Φ(x₀ + t b + s z))` is a submersion at `(0, 0, z₀)` with value
`(0, 0)`; hence for all small `s` and `κ` the equation `2 B(h, z) + Φ(x₀ + t b + s z) = κ` has a
solution `(t, z)`. -/
lemma qo_aux_blowup (B : V →L[ℝ] V →L[ℝ] Y) (hB : ∀ u v, B u v = B v u) (h : V) (Λ : Y →L[ℝ] ℝ)
    (hrange : LinearMap.range ((B h : V →L[ℝ] Y) : V →ₗ[ℝ] Y) = LinearMap.ker (Λ : Y →ₗ[ℝ] ℝ))
    (x₀ b z₀ : V) (hb : Λ (B x₀ b) ≠ 0) (hz₀ : (2 : ℝ) • B h z₀ + B x₀ x₀ = 0) :
    ∃ ε > 0, ∀ s : ℝ, ∀ κ : Y, |s| < ε → ‖κ‖ < ε → ∃ t : ℝ, ∃ z : V,
      (2 : ℝ) • B h z + B (x₀ + t • b + s • z) (x₀ + t • b + s • z) = κ := by
  set p₀ : ℝ × ℝ × V := (0, 0, z₀)
  have hf : HasStrictFDerivAt (fun p : ℝ × ℝ × V => x₀ + p.2.1 • b + p.1 • p.2.2) _ p₀ :=
    ((hasStrictFDerivAt_const x₀ p₀).add
      ((hasStrictFDerivAt_snd (𝕜 := ℝ) (p := p₀)).fst.smul_const b)).add
      ((hasStrictFDerivAt_fst (𝕜 := ℝ) (p := p₀)).fun_smul
        (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := p₀)).snd)
  have hq := B.hasStrictFDerivAt_of_bilinear hf hf
  have hl : HasStrictFDerivAt (fun p : ℝ × ℝ × V => (2 : ℝ) • B h p.2.2) _ p₀ :=
    ((B h).hasStrictFDerivAt.comp p₀
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := p₀)).snd).const_smul (2 : ℝ)
  have hG := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := p₀)).prodMk (hl.add hq)
  have hmap := hG.map_nhds_eq_of_surj ?_
  · obtain ⟨ε, hε, hball⟩ :=
      Metric.mem_nhds_iff.1 (hmap ▸ Filter.image_mem_map (Filter.univ_mem (f := nhds p₀)))
    refine ⟨ε, hε, fun s κ hs hκ => ?_⟩
    obtain ⟨⟨s', t, z⟩, -, hp⟩ := hball (show (s, κ) ∈ _ by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simpa [p₀, hz₀, dist_eq_norm] using And.intro hs hκ)
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    exact ⟨t, z, hp⟩
  · refine LinearMap.range_eq_top.2 fun ⟨σ, y⟩ => ?_
    set τ : ℝ := (Λ y - 2 * σ * Λ (B x₀ z₀)) / (2 * Λ (B x₀ b))
    have hker : y - (2 * τ) • B x₀ b - (2 * σ) • B x₀ z₀ ∈
        LinearMap.range ((B h : V →L[ℝ] Y) : V →ₗ[ℝ] Y) := by
      rw [hrange, LinearMap.mem_ker]
      simp only [ContinuousLinearMap.coe_coe, map_sub, map_smul, smul_eq_mul, τ]
      field_simp
      ring
    obtain ⟨ζ, hζ⟩ := hker
    have hζ' : B h ζ = y - (2 * τ) • B x₀ b - (2 * σ) • B x₀ z₀ := hζ
    refine ⟨(σ, τ, (1 / 2 : ℝ) • ζ), ?_⟩
    simp [p₀, hB _ x₀]
    rw [hζ']
    module

/-- Second order: if the range of `v ↦ B(h, v)` is `ker Λ` and `a ↦ Λ(B(a, a))` takes both signs on
`{a | B(h, a) = 0}`, then `B(h, h)` is an interior point of the image of `v ↦ B(v, v)`. -/
lemma mem_interior_range_of_indefinite (B : V →L[ℝ] V →L[ℝ] Y) (hB : ∀ u v, B u v = B v u)
    (h : V) (Λ : Y →L[ℝ] ℝ)
    (hrange : LinearMap.range ((B h : V →L[ℝ] Y) : V →ₗ[ℝ] Y) = LinearMap.ker (Λ : Y →ₗ[ℝ] ℝ))
    (a₁ a₂ : V) (ha₁ : B h a₁ = 0) (ha₂ : B h a₂ = 0) (hpos : 0 < Λ (B a₁ a₁))
    (hneg : Λ (B a₂ a₂) < 0) :
    B h h ∈ interior (Set.range fun v => B v v) := by
  -- an isotropic syzygy `x₀` with `Λ(B(x₀, a₂)) ≠ 0`, and `z₀` with `2 B(h, z₀) + Φ(x₀) = 0`
  obtain ⟨t₀, hq0, hβ⟩ := qo_aux_exists_simple_zero B hB Λ a₁ a₂ hpos hneg
  set x₀ := a₁ + t₀ • a₂
  have hx₀ : B h x₀ = 0 := by simp [x₀, ha₁, ha₂]
  have hmem : B x₀ x₀ ∈ LinearMap.range ((B h : V →L[ℝ] Y) : V →ₗ[ℝ] Y) := by
    rw [hrange, LinearMap.mem_ker]
    exact hq0
  obtain ⟨z₁, hz₁⟩ := hmem
  have hz₁' : B h z₁ = B x₀ x₀ := hz₁
  obtain ⟨ε, hε, hG⟩ := qo_aux_blowup B hB h Λ hrange x₀ a₂ ((-(1 / 2 : ℝ)) • z₁) hβ (by
    rw [map_smul, hz₁']
    module)
  -- a ball of radius `ε³/2` around `Φ(h)` lies in the image
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨ε ^ 3 / 2, by positivity, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  by_cases hη : y - B h h = 0
  · exact ⟨h, (sub_eq_zero.1 hη).symm⟩
  have hηpos : 0 < ‖y - B h h‖ := norm_pos_iff.2 hη
  set s := Real.sqrt (2 * ‖y - B h h‖ / ε)
  have hs2 : s ^ 2 = 2 * ‖y - B h h‖ / ε := Real.sq_sqrt (by positivity)
  have hspos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hsε : |s| < ε := by
    rw [abs_of_pos hspos]
    have : s ^ 2 < ε ^ 2 := by
      rw [hs2, div_lt_iff₀ hε]
      nlinarith
    nlinarith
  have hκ : ‖(s ^ 2)⁻¹ • (y - B h h)‖ < ε := by
    rw [norm_smul, norm_inv, norm_pow, Real.norm_eq_abs, abs_of_pos hspos, hs2]
    field_simp
    linarith
  obtain ⟨t, z, htz⟩ := hG s ((s ^ 2)⁻¹ • (y - B h h)) hsε hκ
  have hx : B h (x₀ + t • a₂) = 0 := by simp [hx₀, ha₂]
  refine ⟨h + s • ((x₀ + t • a₂) + s • z), ?_⟩
  show B _ _ = y
  rw [qo_aux_expand B hB h _ z hx s, htz, smul_smul, mul_inv_cancel₀ (by positivity), one_smul,
    add_sub_cancel]

end PNTF.QuadraticOpen
