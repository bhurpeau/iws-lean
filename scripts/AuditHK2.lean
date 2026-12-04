import IWS

/-! Audit ciblé de HK2 : inventaire et axiomes des déclarations des modules
`IWS.AnnexI.Framework`, `IWS.AnnexI.Nesting`, `IWS.AnnexI.Switches`,
`IWS.AnnexI.Activity` et `IWS.AnnexI.Toy`.
Usage : `lake env lean scripts/AuditHK2.lean`. Autorisés : propext, Classical.choice, Quot.sound. -/
open Lean Elab Command

elab "#audit_hk2" : command => do
  let env ← getEnv
  let mods := [`IWS.AnnexI.Framework, `IWS.AnnexI.Nesting,
    `IWS.AnnexI.Switches, `IWS.AnnexI.Activity, `IWS.AnnexI.Toy]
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
  logInfo s!"HK2 : {rows.size} constantes, dont {nThm} théorèmes et {nDef} définitions"

#audit_hk2
