import IWS

/-! Audit ciblé de B1 (annexe B) : inventaire et axiomes des déclarations des modules
`IWS.AnnexB.Constants` et `IWS.AnnexB.Functionals`.
Usage : `lake env lean scripts/AuditB1.lean`. Autorisés : propext, Classical.choice, Quot.sound. -/
open Lean Elab Command

elab "#audit_b1" : command => do
  let env ← getEnv
  let mods := [`IWS.AnnexB.Constants, `IWS.AnnexB.Functionals]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut rows : Array String := #[]
  let mut nThm := 0
  let mut nDef := 0
  let mut nOther := 0
  let mut bad : Array String := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless mods.contains mod do continue
    if n.isInternal then continue
    let kind := match ci with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "def"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "ctor"
      | _ => "autre"
    if kind == "theorem" then nThm := nThm + 1
    else if kind == "def" then nDef := nDef + 1
    else nOther := nOther + 1
    let axs ← liftCoreM <| collectAxioms n
    for a in axs do
      unless allowed.contains a do bad := bad.push s!"{n} : {a}"
    let axs := axs.qsort (fun a b => a.toString < b.toString)
    rows := rows.push s!"{mod} | {kind} | {n} | {axs.toList}"
  rows := rows.qsort (· < ·)
  for r in rows do logInfo r
  logInfo s!"B1 : {rows.size} constantes non internes, dont {nThm} théorèmes, {nDef} définitions, {nOther} autres"
  logInfo s!"B1 : axiomes hors liste autorisée : {bad.toList}"

#audit_b1
