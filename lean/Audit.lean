import PNTF

/-!
# Audit of the main theorems

Run with `lake env lean Audit.lean` (after `lake build`). This file is not part of the library.

It checks that

1. `PNTF.py_eq` (Theorem 1.1, the Blekherman–Dunbar–Sinn conjecture) is fully proved: it depends on
   no axioms other than `propext`, `Classical.choice`, `Quot.sound` (in particular not on
   `sorryAx`), and no declaration of the project on which it depends uses `sorry`. The same is
   checked for the upper bound `PNTF.sos_le_succ`, Hilbert's theorem on ternary quartics, the lower
   bound, the Sturm–Tarski theorem, the projection theorem (Tarski–Seidenberg) and the dimension
   formulas for unions and closures;
2. `PNTF.Fourfold.model_fourfold` (Theorem 1.2) is fully proved in the same sense, and so are two of
   the textbook theorems of semialgebraic geometry it uses: semialgebraic maps do not increase
   dimension, and semialgebraic Sard (it also uses the projection theorem and the dimension of
   unions, which are checked under 1);
3. the other textbook theorems of semialgebraic geometry (`dim (closure S \ S) < dim S`,
   semialgebraic choice, smooth charts) are fully proved, and so is the paper's route to
   Proposition 2.3 under its two hypotheses from the literature;
4. no declaration of the project uses `sorry`, and the project declares no axiom.

"The project" means every declaration from a module `PNTF…` or from this file, including private
declarations and those outside the `PNTF` namespace.

It fails with an error otherwise.
-/

open Lean Elab Command

/-- Whether `c` is declared in this project: in a module whose name starts with `PNTF`, or in the
current file. Deciding by module (not by name) also covers private declarations (`_private.…`) and
declarations outside the `PNTF` namespace (e.g. the root `ConstantRankKernel`). -/
def inProject (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx => (`PNTF).isPrefixOf (env.header.moduleNames[idx.toNat]!)
  | none => true

/-- The project declarations reachable from `root` whose own value uses `sorryAx`. -/
def sorryLeaves (env : Environment) (root : Name) : Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut leaves : Array Name := #[]
  while !stack.isEmpty do
    let n := stack.head!
    stack := stack.tail!
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | continue
    let consts := ci.getUsedConstantsAsSet
    if consts.contains ``sorryAx then leaves := leaves.push n
    for c in consts.toList do
      if inProject env c && !visited.contains c then stack := c :: stack
  return leaves.qsort (·.toString < ·.toString)

/-- Check the trust base of `root` against the expected list of external results. -/
elab "#audit_trust_base " root:ident " expecting " "[" ext:ident,* "]" : command => do
  let env ← getEnv
  let leaves := sorryLeaves env root.getId
  let expected := (ext.getElems.map (·.getId)).qsort (·.toString < ·.toString)
  if leaves == expected then
    logInfo m!"OK: {root.getId} depends on sorry only through {expected}"
  else
    throwError m!"Trust base mismatch for {root.getId}:\n  found    {leaves}\n  expected {expected}"

/-- Check that `root` uses no axioms beyond the standard ones and `sorryAx`. -/
elab "#audit_axioms " root:ident : command => do
  let axs ← liftCoreM <| collectAxioms root.getId
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound, ``sorryAx]
  let bad := axs.filter (fun a => !allowed.contains a)
  if bad.isEmpty then
    logInfo m!"OK: axioms of {root.getId}: {axs}"
  else
    throwError m!"Unexpected axioms in {root.getId}: {bad}"

/-- Check that `root` is fully proved: no axioms beyond `propext`, `Classical.choice`,
`Quot.sound` (so no `sorryAx`). -/
elab "#audit_proved " root:ident : command => do
  let axs ← liftCoreM <| collectAxioms root.getId
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let bad := axs.filter (fun a => !allowed.contains a)
  if bad.isEmpty then
    logInfo m!"OK: {root.getId} is proved; axioms: {axs}"
  else
    throwError m!"{root.getId} is not fully proved; unexpected axioms: {bad}"

/-- Check that no declaration of the project uses `sorryAx` and that none is an axiom. -/
elab "#audit_project_clean" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if inProject env n then
      if ci.getUsedConstantsAsSet.contains ``sorryAx then bad := bad.push n
      match ci with
      | .axiomInfo _ => bad := bad.push n
      | _ => pure ()
  if bad.isEmpty then
    logInfo m!"OK: no declaration of the project uses sorry, and the project declares no axiom"
  else
    throwError m!"Project declarations using sorry or declared as axioms: {bad.qsort (·.toString < ·.toString)}"

/-! ### The whole project -/

#audit_project_clean

/-! ### Theorem 1.1 -/

#audit_proved PNTF.py_eq

#audit_trust_base PNTF.py_eq expecting []

#audit_proved PNTF.sos_le_succ

#audit_proved PNTF.hilbert_ternary_quartic

#audit_proved PNTF.scheiderer_lower_bound

#audit_proved PNTF.DT_nonneg

#audit_proved PNTF.hasCommonComplexZero_of_DT_eq_zero

#audit_proved PNTF.exists_boundaryData

#audit_proved PNTF.exists_boundaryData_of_dimension_count

#audit_proved PNTF.DT_nonneg_via_BE

#audit_proved PNTF.hasCommonComplexZero_via_BE

/-! ### Real algebraic geometry -/

#audit_proved PNTF.SturmTarski.taq_eq_signVariations

#audit_proved PNTF.Semialgebraic.isSemialgebraic_image_fst

#audit_proved PNTF.Semialgebraic.dim_union

#audit_proved PNTF.Semialgebraic.dim_closure

#audit_proved PNTF.Semialgebraic.exists_good_chart

#audit_proved PNTF.Semialgebraic.dim_closure_diff_lt

#audit_proved PNTF.Semialgebraic.exists_isSemialgebraicOn_section

#audit_proved PNTF.Semialgebraic.exists_smooth_chart_with_section

/-! ### Theorem 1.2 -/

#audit_proved PNTF.Semialgebraic.dim_image_le

#audit_proved PNTF.Semialgebraic.dim_image_finrank_range_le

#audit_proved PNTF.Fourfold.model_fourfold

#audit_trust_base PNTF.Fourfold.model_fourfold expecting []
