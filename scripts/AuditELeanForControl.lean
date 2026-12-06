import IWS

/-! Audit complémentaire de LeanForControl pour le programme E (E4).
Usage : `lake env lean scripts/AuditELeanForControl.lean`.

Script **nouveau**, en lecture seule. Il **ne remplace ni ne modifie**
`scripts/AuditLeanForControl.lean` ni son archive (515 théorèmes de la fermeture importée par
`Stability.Continuous.Linearization` et `Stability.Continuous.LaSalle`). Épinglage inchangé :
LeanForControl `21cb162`.

Périmètre : les constantes de LeanForControl **effectivement mobilisées** par les modules du
programme E, c'est-à-dire la fermeture, **restreinte à LeanForControl**, de la relation « apparaît
dans le type ou la valeur de » à partir des constantes des neuf modules E.

1. **Modules** : modules LeanForControl de la fermeture d'imports des modules E qui ne sont pas
   dans la fermeture historique (Linearization, LaSalle) : nouveau périmètre d'**importation**.
2. **Constantes mobilisées** : pour chacune, module, nature, présence dans la fermeture historique,
   usage direct par un module E, axiomes (`collectAxioms`).
3. **Décomptes** et **contrôles négatifs** (`axiom`, axiomes hors de
   `{propext, Classical.choice, Quot.sound}`, `sorryAx`).

Limites : seules les constantes atteintes depuis E sont auditées ; le reste de la théorie
discrète de LeanForControl (Lyapunov discret, `LyapunovLTI`, réciproques non utilisées) n'est
pas couvert, sinon par le contrôle global des axiomes de ses modules importés (section 4). -/
open Lean Elab Command Meta

def eModules : List Name :=
  [`IWS.AnnexE.Permeability, `IWS.AnnexE.R1Coupled, `IWS.Analysis.BlockTriangular,
   `IWS.AnnexE.EventInterface, `IWS.AnnexE.Cycle, `IWS.AnnexE.CycleExistence,
   `IWS.Analysis.LinearImpulsive, `IWS.Analysis.Schur2, `IWS.AnnexE.Monodromy]

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def modOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  return env.header.moduleNames[idx.toNat]!

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

partial def impClosure (env : Environment) (starts : List Name) : Array Name := Id.run do
  let mut seen : Array Name := #[]
  let mut todo := starts
  while !todo.isEmpty do
    let m := todo.head!; todo := todo.tail!
    if seen.contains m then continue
    seen := seen.push m
    if let some i := env.header.moduleNames.idxOf? m then
      for imp in env.header.moduleData[i]!.imports do todo := imp.module :: todo
  return seen

def isLFC (m : Name) : Bool := (`LeanForControl).isPrefixOf m

def usedOf (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]

elab "#audit_e_lfc" : command => do
  let env ← getEnv
  let hist := impClosure env [`LeanForControl.Stability.Continuous.Linearization,
    `LeanForControl.Stability.Continuous.LaSalle]
  let eClos := impClosure env eModules
  let newMods := ((eClos.filter isLFC).filter (!hist.contains ·)).qsort (·.toString < ·.toString)
  logInfo m!"MODS | modules LeanForControl importés par E hors fermeture historique : {newMods.size} | {newMods}"
  -- constantes LFC utilisées directement par E
  let mut direct : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let some m := modOf env n | continue
    unless eModules.contains m do continue
    for c in usedOf ci do
      if let some mc := modOf env c then
        if isLFC mc && !direct.contains c then direct := direct.push c
  -- fermeture dans LFC
  let mut seen : Array Name := #[]
  let mut todo := direct.toList
  while !todo.isEmpty do
    let c := todo.head!; todo := todo.tail!
    if seen.contains c then continue
    seen := seen.push c
    let some ci := env.find? c | continue
    for d in usedOf ci do
      if let some md := modOf env d then
        if isLFC md && !seen.contains d then todo := d :: todo
  seen := seen.qsort (·.toString < ·.toString)
  let mut nThm := 0
  let mut nHist := 0
  let mut bad : Array Name := #[]
  let mut sorries : Array Name := #[]
  let mut axDecls : Array Name := #[]
  for c in seen do
    let some ci := env.find? c | continue
    let m := (modOf env c).getD `inconnu
    let axs ← liftCoreM <| collectAxioms c
    let axs := axs.qsort (fun a b => a.toString < b.toString)
    if ci matches .thmInfo _ then nThm := nThm + 1
    if ci matches .axiomInfo _ then axDecls := axDecls.push c
    if hist.contains m then nHist := nHist + 1
    if axs.any (fun a => !allowedAxioms.contains a) then bad := bad.push c
    if axs.contains ``sorryAx then sorries := sorries.push c
    let tags := (if direct.contains c then " [direct]" else "") ++
      (if hist.contains m then " [fermeture historique]" else " [nouveau périmètre]") ++
      (if c.isInternal then " [interne]" else "")
    logInfo m!"LFC | {m} | {kindOf ci} | {c}{tags} | {axs.toList}"
  logInfo m!"TOTAL | {seen.size} constantes LeanForControl mobilisées ({direct.size} directes) ; objets theorem {nThm} ; dans des modules de la fermeture historique {nHist} ; dans le nouveau périmètre {seen.size - nHist}"
  logInfo m!"NEG | déclarations axiom : {axDecls} ; axiomes non autorisés : {bad} ; sorryAx : {sorries}"
  -- 4. contrôle global des modules du nouveau périmètre
  let mut nT := 0
  let mut allAx : Array Name := #[]
  let mut bad2 : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let some m := modOf env n | continue
    unless newMods.contains m do continue
    unless ci matches .thmInfo _ do continue
    if n.isInternal then continue
    nT := nT + 1
    let axs ← liftCoreM <| collectAxioms n
    for a in axs do
      if !allAx.contains a then allAx := allAx.push a
    if axs.any (fun a => !allowedAxioms.contains a) then bad2 := bad2.push n
  logInfo m!"MODS-AX | {nT} théorèmes (non internes) des {newMods.size} modules du nouveau périmètre ; axiomes : {allAx.qsort (·.toString < ·.toString)} ; hors autorisés : {bad2}"

#audit_e_lfc
