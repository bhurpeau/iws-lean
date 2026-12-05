import IWS

/-! Audit ciblé de L3 (annexe L) : inventaire et axiomes des déclarations des modules
`IWS.AnnexL.Invariance` et `IWS.AnnexL.Toy`.
Usage : `lake env lean scripts/AuditL3.lean`. Autorisés : propext, Classical.choice, Quot.sound. -/
open Lean Elab Command

elab "#audit_l3" : command => do
  let env ← getEnv
  let mods := [`IWS.AnnexL.Invariance, `IWS.AnnexL.Toy]
  let mut rows : Array String := #[]
  let mut nThm := 0
  let mut nDef := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless mods.contains mod do continue
    if n.isInternal then continue
    let kind := match ci with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "def"
      | _ => "autre"
    if kind == "theorem" then nThm := nThm + 1
    if kind == "def" then nDef := nDef + 1
    let axs ← liftCoreM <| collectAxioms n
    let axs := axs.qsort (fun a b => a.toString < b.toString)
    rows := rows.push s!"{mod} | {kind} | {n} | {axs.toList}"
  rows := rows.qsort (· < ·)
  for r in rows do logInfo r
  logInfo s!"L3 : {rows.size} constantes, dont {nThm} théorèmes et {nDef} définitions"

#audit_l3
