import PNTF.Pencil
import PNTF.Pfaffian

/-!
# The data of the Buchsbaum–Eisenbud structure theorem

* `PNTF.S1J L e`: `S₁ J_{e-1} = x₁J_{e-1} + x₂J_{e-1} + x₃J_{e-1} ⊆ S_e`; the number of minimal
  generators of `J` in degree `e` is `dim J_e - dim S₁J_{e-1}` (graded Nakayama).
* `PNTF.BEData L`: the data provided by the Buchsbaum–Eisenbud structure theorem for `J = I(L)`
  (see its docstring). Its existence is the Buchsbaum–Eisenbud structure theorem, stated (not
  formalized) as `PNTF.BuchsbaumEisenbudStatement` in `PNTF/Literature/BuchsbaumEisenbud.lean` and
  used as a hypothesis in `PNTF/BuchsbaumEisenbud.lean` for the paper's proof of Proposition 2.3.
-/

noncomputable section

open MvPolynomial Finset

namespace PNTF

variable {d : ℕ}

/-- `S₁ J_{e-1}`: the span of `x_a u` (`a = 1, 2, 3`) for `u ∈ J_{e-1}`, as a subspace of `S_e`
(and `0` for `e = 0`). -/
def S1J (L : Functional d) : (e : ℕ) → Submodule ℝ (Sk e)
  | 0 => ⊥
  | e + 1 => Submodule.span ℝ {f | ∃ (a : Fin 3) (u : J L e), (f : S) = X a * ((u : Sk e) : S)}

/-- `S₁ J_{e-1} ⊆ J_e`. -/
lemma S1J_le_J (L : Functional d) (e : ℕ) : S1J L e ≤ J L e := by
  cases e with
  | zero => exact bot_le
  | succ e =>
    rw [S1J, Submodule.span_le]
    rintro f ⟨a, u, hf⟩
    exact mem_J_of_eq_X_mul a u hf

/-- The data given by the Buchsbaum–Eisenbud structure theorem for `J = I(L)`:

* `n` (odd) minimal homogeneous generators `g i` of `J`, of degrees `q i`: in each degree `e`, the
  `g i` with `q i = e` together with `S₁J_{e-1}` span `J_e`, and their number is
  `dim J_e - dim S₁J_{e-1}`;
* an alternating `n × n` matrix `Ψ` whose `(i, j)` entry is a form of degree `2d + 3 - q i - q j`,
  zero when this degree is `≤ 0` (minimality of the resolution);
* `g i` is, up to a nonzero scalar, the Pfaffian of `Ψ` with row and column `i` deleted;
* the Hilbert function identity `D²T(k) = 1 - #{q_i ≤ k} + #{p_i ≤ k}` for `0 ≤ k ≤ 2d + 2`,
  `p_i = 2d + 3 - q_i`, read off from the minimal free resolution
  `0 → S(-2d-3) → ⊕ S(-p_i) → ⊕ S(-q_i) → S → A → 0`.

FORMALIZATION NOTE: the field `hilbert` is not literally part of the structure theorem; it is the
standard consequence of the shape of the resolution (additivity of Hilbert series), which the paper
derives in one line. It is packaged here because graded free resolutions are not available. -/
structure BEData (L : Functional d) where
  /-- The number of minimal generators. -/
  n : ℕ
  /-- The generator degrees `q_i`. -/
  q : Fin n → ℕ
  /-- The alternating Buchsbaum–Eisenbud matrix. -/
  Ψ : Matrix (Fin n) (Fin n) S
  /-- The minimal generators. -/
  g : Fin n → S
  odd : Odd n
  diag : ∀ i, Ψ i i = 0
  skew : ∀ i j, Ψ j i = -Ψ i j
  hom : ∀ i j, (Ψ i j).IsHomogeneous (2 * d + 3 - (q i + q j))
  eq_zero_of_le : ∀ i j, 2 * d + 3 ≤ q i + q j → Ψ i j = 0
  g_eq : ∀ i, ∃ c : ℝ, c ≠ 0 ∧ g i = c • pfOn Ψ (univ.erase i)
  g_mem : ∀ i, g i ∈ (J L (q i)).map (Sk (q i)).subtype
  span_eq : ∀ e, (J L e).map (Sk e).subtype =
    (S1J L e).map (Sk e).subtype ⊔ Submodule.span ℝ {x | ∃ i, q i = e ∧ x = g i}
  card_eq : ∀ e, ((univ.filter fun i => q i = e).card : ℤ) =
    Module.finrank ℝ (J L e) - Module.finrank ℝ (S1J L e)
  hilbert : ∀ k : ℕ, k ≤ 2 * d + 2 →
    D2T L k = 1 - ((univ.filter fun i => q i ≤ k).card : ℤ) +
      (univ.filter fun i => 2 * d + 3 ≤ k + q i).card

end PNTF
