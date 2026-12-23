import Lean.CoreM
import Lean.Replay

/-!
# Check from the axioms

`lake env lean --run FreshCheck.lean KHoles KHoles.c3_eq KHoles.card_line_holes`

The first argument is a module, the others are names of theorems in this module.

This program collects all declarations on which the given theorems depend, including those of
Mathlib and of Lean itself, and passes them one by one to the Lean kernel, starting from an empty
environment. So it does not rely on the downloaded precompiled files being correct.
-/

open Lean

/-- The declarations to which a declaration refers directly. -/
def directDeps (ci : ConstantInfo) : List Name :=
  ci.getUsedConstantsAsSet.toList ++ match ci with
    | .inductInfo v => v.all ++ v.ctors
    | .ctorInfo v => [v.induct]
    | .recInfo v => v.all ++ v.rules.map (·.ctor)
    | .quotInfo _ => [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]
    | _ => []

/-- All declarations on which the names in the list depend. -/
partial def allDeps (env : Environment) :
    List Name → Std.HashMap Name ConstantInfo → Except Name (Std.HashMap Name ConstantInfo)
  | [], acc => .ok acc
  | n :: todo, acc =>
    if acc.contains n then allDeps env todo acc
    else match env.find? n with
      | some ci => allDeps env (directDeps ci ++ todo) (acc.insert n ci)
      | none => .error n

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let modName :: names := args.map String.toName |
    IO.println "usage: FreshCheck.lean MODULE THEOREM ..."
    return 1
  withImportModules #[{module := modName}] {} fun env => do
    match allDeps env names {} with
    | .error n =>
      IO.println s!"unknown declaration: {n}"
      return 1
    | .ok cs =>
      let count (p : ConstantInfo → Bool) : Nat := cs.fold (fun k _ c => if p c then k + 1 else k) 0
      IO.println s!"{names} depend on {cs.size} declarations, among them \
        {count (· matches .thmInfo ..)} theorems"
      let axs := cs.fold (fun l n c => if c matches .axiomInfo .. then n :: l else l) []
      IO.println s!"axioms: {axs}"
      (← IO.getStdout).flush
      let kenv ← (← mkEmptyEnvironment).toKernelEnv.replay cs
      for n in names do
        unless (kenv.find? n).isSome do
          IO.println s!"missing after the check: {n}"
          return 1
      IO.println "the kernel accepts all of them"
      return 0
