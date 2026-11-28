import PNTF.Boundary
import PNTF.HilbertFunction
import PNTF.Literature.ScheidererLowerBound
import PNTF.TernaryGoodChart

/-!
# Theorem 1.1: `py(3, 2d) = d + 1` for every `d ≥ 2`

The proof in §2.6 of the paper, assembled from the ingredients in the other files:

* `PNTF.exists_boundaryData` (`PNTF/TernaryGoodChart.lean`): the boundary framework of [1] together
  with Proposition 2.6 and the lifting step, at a generic boundary point constructed from the
  projection theorem (Tarski–Seidenberg, `PNTF/RealAlgebraic/`);
* `PNTF.index_bound_pt001` (Theorem 2.2 at `c = (0, 0, 1)`) and
  `PNTF.BoundaryCore.sigPos_FW_Nperp` (Proposition 2.5) give `DT(d) ≤ 0`;
* `PNTF.DT_nonneg` and `PNTF.hasCommonComplexZero_of_DT_eq_zero` (Proposition 2.3) then force a
  common zero of `J_d ⊇ U`, contradicting (B1);
* `PNTF.scheiderer_lower_bound` (`PNTF/Literature/ScheidererLowerBound.lean`) gives the lower
  bound.

The boundary argument works for every `d ≥ 2`, so Hilbert's theorem on ternary quartics is not an
input: it is the case `d = 2` (`PNTF/Literature/HilbertQuartic.lean`).
-/

namespace PNTF

namespace BoundaryData

variable {d : ℕ} (B : BoundaryData d)

/-- §2.6, "Applying the index bound": comparing Proposition 2.5 with Theorem 2.2 on `N^⊥` gives
`DT(d) ≤ 0`.

FORMALIZATION NOTE: Theorem 2.2 is applied through its special case `c = (0, 0, 1)`
(`PNTF.index_bound_pt001`, a lemma of the formalization, not of the paper); the required
nonvanishing at `(0, 0, 1)` comes from (B1) via `PNTF.BoundaryCore.exists_nonvanishing_pt001`. -/
theorem DT_nonpos : DT B.L d ≤ 0 := by
  have h22 := (index_bound_pt001 B.L B.L_ne_zero B.hJ B.linIndep B.exists_nonvanishing_pt001
    (Nperp B.L B.h) B.lift).1
  rw [B.sigPos_FW_Nperp] at h22
  have hn : (1 : ℤ) ≤ sigPos (QA B.L) := by exact_mod_cast B.one_le_sigPos
  push_cast at h22
  nlinarith

/-- §2.6, conclusion: boundary data cannot exist. By Proposition 2.3, `DT(d) = 0` forces a common
zero of `J_d ⊇ U`, contradicting (B1). -/
theorem elim (B : BoundaryData d) : False := by
  have hDT : DT B.L d = 0 := le_antisymm B.DT_nonpos (DT_nonneg B.L B.L_ne_zero)
  obtain ⟨z, hz0, hz⟩ := hasCommonComplexZero_of_DT_eq_zero B.L B.L_ne_zero hDT
  refine B.noCommonZero ⟨z, hz0, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact hz _ ⟨B.hJ k, rfl⟩

end BoundaryData

/-- Upper bound: for `d ≥ 2`, every element of `Σ_{2d}` is a sum of `d + 1` squares. -/
theorem sos_le_succ (d : ℕ) (hd : 2 ≤ d) : ∀ f ∈ sosCone d, IsSumSqLen d (d + 1) f := by
  by_contra hbad
  push Not at hbad
  obtain ⟨B⟩ := exists_boundaryData d hd hbad
  exact B.elim

/-- **Theorem 1.1** (Blekherman–Dunbar–Sinn conjecture): `py(3, 2d) = d + 1` for every `d ≥ 2`. -/
theorem py_eq (d : ℕ) (hd : 2 ≤ d) : py d = d + 1 :=
  py_eq_succ (sos_le_succ d hd) (scheiderer_lower_bound d hd)

end PNTF
