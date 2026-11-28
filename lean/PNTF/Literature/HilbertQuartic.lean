import PNTF.MainTheorem

/-!
# Hilbert's theorem on ternary quartics: `py(3, 4) ≤ 3`

Every sum of squares of ternary quadratic forms is a sum of three squares (Hilbert 1888). In this
formalization it is not an external input: the boundary argument of the main theorem applies to
every `d ≥ 2`, and this is its case `d = 2`.
-/

noncomputable section

namespace PNTF

/-- **Hilbert's theorem**: every sum of squares of ternary quadrics is a sum of three squares,
i.e. `py(3, 4) ≤ 3`. -/
theorem hilbert_ternary_quartic : ∀ f ∈ sosCone 2, IsSumSqLen 2 3 f :=
  sos_le_succ 2 le_rfl

end PNTF
