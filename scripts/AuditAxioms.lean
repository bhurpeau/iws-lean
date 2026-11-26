import IWS

/-! Audit axiomatique de tous les théorèmes des modules `IWS.*`.
Usage : `lake env lean scripts/AuditAxioms.lean`. Autorisés : propext, Classical.choice, Quot.sound. -/
open Lean Elab Command

elab "#audit_iws" : command => do
  let env ← getEnv
  let mut all : NameSet := {}
  let mut nDecl := 0
  let mut bad : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`IWS).isPrefixOf mod do continue
    unless ci matches .thmInfo _ do continue
    if n.isInternal then continue
    nDecl := nDecl + 1
    let axs ← liftCoreM <| collectAxioms n
    for a in axs do all := all.insert a
    if axs.contains ``sorryAx then bad := bad.push n
  logInfo m!"{nDecl} théorèmes IWS audités; axiomes utilisés: {all.toList}; avec sorryAx: {bad}"

#audit_iws
#print axioms IWS.exists_unique_caratheodoryExecution
