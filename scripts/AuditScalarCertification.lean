import IWS

/-! Audit de certification de l'instanciation scalaire de l'Annexe G (G11b).
Usage : `lake env lean scripts/AuditScalarCertification.lean`.

Script **nouveau**. Il ne remplace ni ne modifie `scripts/AuditScalarInstance.lean` (G10a),
`scripts/AuditAnnexG.lean` (G11a), `scripts/AuditAxioms.lean` ni `scripts/AuditLeanForControl.lean`.

1. **Inventaire exhaustif.** Pour toutes les constantes des douze modules de G10a, privées et
   engendrées comprises, imprime le module, la nature, le caractère écrit ou engendré et les axiomes
   (`collectAxioms`). Le critère « engendré » est celui de `scripts/AuditAnnexG.lean`, complété
   de deux règles : les descripteurs de syntaxe (`ParserDescr`) produits par une `notation`
   locale, et les éliminateurs de constructeurs (`ctorElim`, `ctorElimType`) produits pour un
   `inductive`, sont engendrés.
2. **Décomptes** par module (écrites, dont privées ; engendrées), profils axiomatiques des
   déclarations écrites, liste des déclarations écrites dépendant de `Classical.choice`.
3. **Contrôles négatifs** : déclarations `axiom`, axiomes hors de
   `{propext, Classical.choice, Quot.sound}`, `sorryAx`.
4. **Non-circularité** : aucun module `IWS.*` extérieur aux douze modules (hors point d'entrée
   `IWS`) n'importe directement l'un d'eux.
5. **Réutilisation de D** : constantes `IWS.AnnexD.*` directement utilisées (type ou valeur) par
   les déclarations écrites. -/
open Lean Elab Command Meta

def scalarModules : List Name :=
  [`IWS.Analysis.ODEExistence, `IWS.AnnexG.ScalarInstance.Existence,
   `IWS.AnnexG.ScalarInstance.Transitions, `IWS.AnnexG.ScalarInstance.ExecutionModel,
   `IWS.AnnexG.ScalarInstance.Exposure, `IWS.Analysis.ODEGlobal,
   `IWS.AnnexG.ScalarInstance.GlobalFlow, `IWS.AnnexG.ScalarInstance.Cocycle,
   `IWS.Analysis.OmegaLimitCurve, `IWS.AnnexG.ScalarInstance.Basin,
   `IWS.Analysis.OmegaLimitTendsto, `IWS.AnnexG.ScalarInstance.Rest]

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def modOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  return env.header.moduleNames[idx.toNat]!

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

/-- Critère de `scripts/AuditAnnexG.lean`, plus `ctorElim(Type)` et les descripteurs de `notation`. -/
def isGenerated (env : Environment) (n0 : Name) (ci : ConstantInfo) : Bool :=
  let n := (privateToUserName? n0).getD n0
  let last := (n.components.getLast?.map (·.toString)).getD ""
  ci matches .ctorInfo _ || ci matches .recInfo _ || isAuxRecursor env n0 || isNoConfusion env n0
    || (env.isProjectionFn n0) || n.isInternalDetail
    || ["ext_iff", "injEq", "inj", "sizeOf_spec", "ctorIdx", "noConfusionType", "congr_simp"].contains last
    || ["ctorElimType", "ctorElim"].contains last
    || last.startsWith "_"
    || (last == "ext" && isStructure env n.getPrefix)
    || ci.type.isConstOf ``Lean.ParserDescr || ci.type.isConstOf ``Lean.TrailingParserDescr

elab "#audit_scalar_certification" : command => do
  let env ← getEnv
  let mut rows : Array (Name × Name × String × Bool × Array Name) := #[]
  for (n, ci) in env.constants.toList do
    let some m := modOf env n | continue
    unless scalarModules.contains m do continue
    let axs ← liftCoreM <| collectAxioms n
    rows := rows.push (m, n, kindOf ci, isGenerated env n ci, axs)
  rows := rows.qsort (fun a b => a.1.toString < b.1.toString ||
    (a.1 == b.1 && a.2.1.toString < b.2.1.toString))
  -- 1. Inventaire
  let mut bad : Array Name := #[]
  let mut axiomDecls : Array Name := #[]
  let mut sorries : Array Name := #[]
  let mut choiceWritten : Array Name := #[]
  let mut profiles : Array (String × Nat) := #[]
  let mut nThm := 0
  for (m, n, k, g, axs) in rows do
    if k == "theorem" then nThm := nThm + 1
    if k == "AXIOM" then axiomDecls := axiomDecls.push n
    if axs.contains ``sorryAx then sorries := sorries.push n
    if axs.any (fun a => !allowedAxioms.contains a) then bad := bad.push n
    let sorted := axs.qsort (fun a b => a.toString < b.toString)
    unless g do
      let key := toString sorted.toList
      profiles := match profiles.findIdx? (·.1 == key) with
        | some i => profiles.modify i (fun kv => (kv.1, kv.2 + 1))
        | none => profiles.push (key, 1)
      if axs.contains ``Classical.choice then choiceWritten := choiceWritten.push n
    let user := (privateToUserName? n).getD n
    let priv := if isPrivateName n then " [private]" else ""
    let gen := if g then " [engendrée]" else " [écrite]"
    logInfo m!"INV | {m} | {k} | {user}{priv}{gen} | {sorted.toList}"
  -- 2. Décomptes par module
  let mut totW := 0
  let mut totP := 0
  let mut totG := 0
  for m in scalarModules do
    let rs := rows.filter (·.1 == m)
    let w := (rs.filter (fun r => !r.2.2.2.1)).size
    let p := (rs.filter (fun r => !r.2.2.2.1 && isPrivateName r.2.1)).size
    let g := (rs.filter (·.2.2.2.1)).size
    totW := totW + w; totP := totP + p; totG := totG + g
    logInfo m!"MOD | {m} | écrites {w} (dont privées {p}) | engendrées {g} | total {rs.size}"
  logInfo m!"TOTAL | constantes {rows.size} = {totW} écrites (dont {totP} privées) + {totG} engendrées ; objets theorem : {nThm}"
  for (k, v) in profiles do
    logInfo m!"PROFIL (écrites) | {k} | {v}"
  logInfo m!"CHOICE (écrites) | {choiceWritten.size} | {choiceWritten.toList.map (fun n => (privateToUserName? n).getD n)}"
  -- 3. Contrôles négatifs
  logInfo m!"NEG | déclarations axiom : {axiomDecls} ; axiomes non autorisés : {bad} ; sorryAx : {sorries}"
  -- 4. Non-circularité
  let mut importers : Array (Name × Name) := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless (`IWS).isPrefixOf m do continue
    if m == `IWS || scalarModules.contains m then continue
    for imp in env.header.moduleData[i]!.imports do
      if scalarModules.contains imp.module then importers := importers.push (m, imp.module)
  logInfo m!"CIRC | modules IWS extérieurs important un module scalaire : {importers}"
  -- 5. Réutilisation de D
  let mut dUsed : NameSet := {}
  for (_, n, _, g, _) in rows do
    if g then continue
    let some ci := env.find? n | continue
    for c in ci.getUsedConstantsAsSet.toList do
      if let some mc := modOf env c then
        if (`IWS.AnnexD).isPrefixOf mc then dUsed := dUsed.insert c
  let dList := dUsed.toList.toArray.qsort (fun a b => a.toString < b.toString)
  logInfo m!"D | {dList.size} constantes de D directement utilisées : {dList.toList}"

#audit_scalar_certification
