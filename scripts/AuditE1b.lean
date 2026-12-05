import IWS

/-! Audit ciblé de E1b (annexe E) : inventaire et axiomes des déclarations des modules
`IWS.AnnexE.R1Coupled` et `IWS.Analysis.BlockTriangular`.
Usage : `lake env lean scripts/AuditE1b.lean`. Autorisés : propext, Classical.choice, Quot.sound. -/
open Lean Elab Command

elab "#audit_e1b" : command => do
  let env ← getEnv
  let mods := [`IWS.AnnexE.R1Coupled, `IWS.Analysis.BlockTriangular]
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
  logInfo s!"E1b : {rows.size} constantes, dont {nThm} théorèmes et {nDef} définitions"

#audit_e1b
