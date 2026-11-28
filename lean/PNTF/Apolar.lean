import PNTF.Forms
import PNTF.Signature

/-!
# Apolar (Gorenstein) data attached to a functional `L ∈ S_{2d}^*`

Notation of §1 of the paper. All objects are defined degree by degree, so that we never need the
graded quotient ring `S/J` itself.

* `PNTF.Functional d`: functionals `L ∈ S_{2d}^*`; `L.ev` extends `L` to all of `S` through the
  projection onto `S_{2d}`.
* `PNTF.pair L a b`: the pairing `S_a × S_b → ℝ, (f, g) ↦ L(fg)`.
* `PNTF.QL L`: the quadratic form `Q_L(a) = L(a²)` on `S_d`.
* `PNTF.J L e`: the degree-`e` part `J_e ⊆ S_e` of the Gorenstein ideal `J = I(L)`.
* `PNTF.A L e`: `A_e = S_e / J_e`.
* `PNTF.T`, `PNTF.DT`, `PNTF.D2T`: the Hilbert function `T(i) = dim A_i` (with `T(i) = 0` for
  `i < 0`) and its first and second differences.
* `PNTF.pairA L`, `PNTF.QA L`: the form induced by `Q_L` on `A_d`; its inertia is `(n₊, n₋)`.
* `PNTF.DegZeroHom L`: degree-zero `S`-linear maps `β : J → A`.
-/

noncomputable section

open MvPolynomial

namespace PNTF

variable {d : ℕ}

/-- Projection `S → S_n` onto the homogeneous component of degree `n`. -/
def proj (n : ℕ) : S →ₗ[ℝ] Sk n :=
  (homogeneousComponent n).codRestrict (Sk n) (homogeneousComponent_mem n)

@[simp] lemma proj_apply_coe (n : ℕ) (f : S) : (proj n f : S) = homogeneousComponent n f := rfl

/-- Functionals `L ∈ S_{2d}^*`. -/
abbrev Functional (d : ℕ) : Type := Module.Dual ℝ (Sk (2 * d))

/-- `L ∈ S_{2d}^*` viewed as a functional on all of `S`, by first projecting onto `S_{2d}`. -/
def Functional.ev (L : Functional d) : S →ₗ[ℝ] ℝ := L ∘ₗ proj (2 * d)

/-- The pairing `S_a × S_b → ℝ, (f, g) ↦ L(fg)`. -/
def pair (L : Functional d) (a b : ℕ) : Sk a →ₗ[ℝ] Sk b →ₗ[ℝ] ℝ :=
  ((LinearMap.mul ℝ S).compl₁₂ (Sk a).subtype (Sk b).subtype).compr₂ L.ev

@[simp] lemma pair_apply (L : Functional d) {a b : ℕ} (f : Sk a) (g : Sk b) :
    pair L a b f g = L.ev ((f : S) * g) := rfl

/-- The quadratic form `Q_L(a) = L(a²)` on `S_d` (the paper's `Q_L(a, b) = L(ab)`). -/
def QL (L : Functional d) : QuadraticForm ℝ (Sk d) :=
  LinearMap.BilinMap.toQuadraticMap (pair L d d)

/-- The degree-`e` part of the Gorenstein ideal `J = I(L)`:
`J_e = {f ∈ S_e : L(f S_{2d-e}) = 0}` for `e ≤ 2d`, and `J_e = S_e` for `e > 2d`. -/
def J (L : Functional d) (e : ℕ) : Submodule ℝ (Sk e) where
  carrier := {f | e ≤ 2 * d → ∀ g ∈ Sk (2 * d - e), L.ev ((f : S) * g) = 0}
  add_mem' := by
    intro f₁ f₂ h₁ h₂ he g hg
    simp [add_mul, h₁ he g hg, h₂ he g hg]
  zero_mem' := by
    intro _ g _
    simp
  smul_mem' := by
    intro c f hf he g hg
    simp [hf he g hg]

lemma mem_J {L : Functional d} {e : ℕ} {f : Sk e} :
    f ∈ J L e ↔ (e ≤ 2 * d → ∀ g ∈ Sk (2 * d - e), L.ev ((f : S) * g) = 0) := Iff.rfl

/-- `A_e = S_e / J_e`, the degree-`e` part of `A = S/J`. -/
abbrev A (L : Functional d) (e : ℕ) : Type := Sk e ⧸ J L e

/-- The Hilbert function `T(i) = dim A_i`, with `T(i) = 0` for `i < 0`. -/
def T (L : Functional d) (i : ℤ) : ℤ :=
  if i < 0 then 0 else (Module.finrank ℝ (A L i.toNat) : ℤ)

/-- `DT(i) = T(i) - T(i - 1)`. -/
def DT (L : Functional d) (i : ℤ) : ℤ := T L i - T L (i - 1)

/-- `D²T(i) = T(i) - 2 T(i - 1) + T(i - 2)`. -/
def D2T (L : Functional d) (i : ℤ) : ℤ := T L i - 2 * T L (i - 1) + T L (i - 2)

/-! ### The form induced by `Q_L` on `A_d` -/

lemma pair_eq_zero_of_mem_J {L : Functional d} {f : Sk d} (hf : f ∈ J L d) (g : Sk d) :
    pair L d d f g = 0 := by
  have hg : (g : S) ∈ Sk (2 * d - d) := by
    rw [show 2 * d - d = d by omega]
    exact g.2
  exact hf (by omega) g hg

/-- The pairing `S_d × S_d → ℝ` descended to `A_d × A_d → ℝ`. -/
def pairA (L : Functional d) : A L d →ₗ[ℝ] A L d →ₗ[ℝ] ℝ :=
  let p₁ : A L d →ₗ[ℝ] Sk d →ₗ[ℝ] ℝ :=
    (J L d).liftQ (pair L d d) fun f hf => by
      ext g
      exact pair_eq_zero_of_mem_J hf g
  ((J L d).liftQ p₁.flip fun g hg => by
    ext f
    change pair L d d f g = 0
    rw [pair_apply, mul_comm, ← pair_apply]
    exact pair_eq_zero_of_mem_J hg f).flip

@[simp] lemma pairA_mk (L : Functional d) (f g : Sk d) :
    pairA L (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) = pair L d d f g := rfl

/-- The pairing on `A_d` is symmetric. -/
lemma pairA_comm (L : Functional d) (x y : A L d) : pairA L x y = pairA L y x := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    induction y using Submodule.Quotient.induction_on with
    | H g => simp only [pairA_mk, pair_apply, mul_comm]

/-- The quadratic form induced by `Q_L` on `A_d`. Its inertia is the paper's `(n₊, n₋)`. -/
def QA (L : Functional d) : QuadraticForm ℝ (A L d) :=
  LinearMap.BilinMap.toQuadraticMap (pairA L)

/-- The pairing on `A_d` is nondegenerate (perfect pairing `A_d × A_d → ℝ`). -/
lemma pairA_nondegenerate (L : Functional d) (x : A L d) (hx : ∀ y, pairA L x y = 0) : x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    rw [Submodule.Quotient.mk_eq_zero]
    intro _ g hg
    rw [show 2 * d - d = d by omega] at hg
    simpa using hx (Submodule.Quotient.mk ⟨g, hg⟩)

/-- `Q_L` and the induced form on `A_d` have the same positive index. -/
lemma QL_eq_comp_mkQ (L : Functional d) : QL L = (QA L).comp (J L d).mkQ :=
  QuadraticMap.ext fun _ => rfl

/-- A linear section `s` of `S_d → A_d` gives `QA = Q_L ∘ s`. -/
lemma exists_QA_eq_comp (L : Functional d) : ∃ s : A L d →ₗ[ℝ] Sk d, QA L = (QL L).comp s := by
  obtain ⟨s, hs⟩ := (J L d).mkQ.exists_rightInverse_of_surjective (J L d).range_mkQ
  refine ⟨s, QuadraticMap.ext fun x => ?_⟩
  have hx : (J L d).mkQ (s x) = x := LinearMap.congr_fun hs x
  rw [QL_eq_comp_mkQ, QuadraticMap.comp_apply, QuadraticMap.comp_apply, hx]

lemma sigPos_QA_eq (L : Functional d) : sigPos (QA L) = sigPos (QL L) := by
  obtain ⟨s, hs⟩ := exists_QA_eq_comp L
  apply le_antisymm
  · rw [hs]
    exact sigPos_comp_le _ _
  · rw [QL_eq_comp_mkQ]
    exact sigPos_comp_le _ _

/-- `Q_L` and the induced form on `A_d` have the same negative index. -/
lemma sigNeg_QA_eq (L : Functional d) : sigNeg (QA L) = sigNeg (QL L) := by
  obtain ⟨s, hs⟩ := exists_QA_eq_comp L
  apply le_antisymm
  · rw [hs]
    exact sigNeg_comp_le _ _
  · rw [QL_eq_comp_mkQ]
    exact sigNeg_comp_le _ _

/-! ### Multiplication maps and degree-zero `S`-linear maps `J → A` -/

/-- Multiplication by `g ∈ S_k`, as a linear map `S_e → S_{k+e}`. -/
def mulSk {k : ℕ} (g : Sk k) (e : ℕ) : Sk e →ₗ[ℝ] Sk (k + e) :=
  ((LinearMap.mulLeft ℝ (g : S)) ∘ₗ (Sk e).subtype).codRestrict (Sk (k + e))
    fun f => mul_mem_Sk g.2 f.2

@[simp] lemma mulSk_apply_coe {k : ℕ} (g : Sk k) {e : ℕ} (f : Sk e) :
    (mulSk g e f : S) = g * f := rfl

/-- `J` is an ideal: `S_k J_e ⊆ J_{k+e}`. -/
lemma mulSk_mem_J (L : Functional d) {k e : ℕ} (g : Sk k) {u : Sk e} (hu : u ∈ J L e) :
    mulSk g e u ∈ J L (k + e) := by
  intro he h hh
  have hgh : (g : S) * h ∈ Sk (2 * d - e) := by
    have := mul_mem_Sk g.2 hh
    rwa [show k + (2 * d - (k + e)) = 2 * d - e by omega] at this
  have key := hu (by omega) _ hgh
  rw [mulSk_apply_coe, show (g : S) * u * h = u * (g * h) by ring]
  exact key

/-- Multiplication by `g ∈ S_k` restricted to `J_e → J_{k+e}`. -/
def mulJ (L : Functional d) {k : ℕ} (g : Sk k) (e : ℕ) : J L e →ₗ[ℝ] J L (k + e) :=
  ((mulSk g e).comp (J L e).subtype).codRestrict (J L (k + e)) fun u => mulSk_mem_J L g u.2

/-- Multiplication by `g ∈ S_k` descended to `A_e → A_{k+e}`. -/
def mulA (L : Functional d) {k : ℕ} (g : Sk k) (e : ℕ) : A L e →ₗ[ℝ] A L (k + e) :=
  (J L e).mapQ (J L (k + e)) (mulSk g e) fun _ hu => mulSk_mem_J L g hu

/-- A degree-zero `S`-linear map `β : J → A`, given degree by degree. -/
structure DegZeroHom (L : Functional d) where
  /-- The degree-`e` component `β_e : J_e → A_e`. -/
  app : ∀ e, J L e →ₗ[ℝ] A L e
  /-- `S`-linearity: `β(g u) = g β(u)` for homogeneous `g`. -/
  app_mul : ∀ {k e : ℕ} (g : Sk k) (u : J L e), app (k + e) (mulJ L g e u) = mulA L g e (app e u)

end PNTF
