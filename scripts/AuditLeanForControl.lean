import LeanForControl.Stability.Continuous.Linearization
import LeanForControl.Stability.Continuous.LaSalle

/-! Audit axiomatique de la fermeture LeanForControl importée (Linearization, LaSalle).
Usage : `lake env lean scripts/AuditLeanForControl.lean`. -/
open Lean Elab Command
elab "#audit_lfc" : command => do
  let env ← getEnv
  let mut all : NameSet := {}
  let mut n := 0
  let mut bad : Array Name := #[]
  for (nm, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? nm | continue
    unless (`LeanForControl).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    unless ci matches .thmInfo _ do continue
    if nm.isInternal then continue
    n := n + 1
    let axs ← liftCoreM <| collectAxioms nm
    for a in axs do all := all.insert a
    if axs.contains ``sorryAx then bad := bad.push nm
  logInfo m!"{n} théorèmes LeanForControl (fermeture importée) ; axiomes : {all.toList} ; sorryAx : {bad}"
#audit_lfc
#check @hurwitz_linearization_locally_exponentially_stable
#check @unstable_of_exists_complex_eigenvalue_re_pos
