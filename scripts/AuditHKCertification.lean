import IWS

/-! Audit de certification commune du programme H–K (HK5).
Usage : `lake env lean scripts/AuditHKCertification.lean`.

Script **nouveau**. Il ne remplace ni ne modifie les audits ciblés `scripts/AuditHK1a.lean` à
`scripts/AuditHK4.lean`, ni `scripts/AuditAxioms.lean`, `scripts/AuditAnnexG.lean`,
`scripts/AuditScalarCertification.lean`, `scripts/AuditScalarInstance.lean` ou
`scripts/AuditLeanForControl.lean`.

1. **Inventaire exhaustif.** Pour toutes les constantes des 21 modules H–K, privées et engendrées
   comprises : jalon, module, nature, caractère écrit ou engendré, privé, axiomes
   (`collectAxioms`). Le critère « engendré » est celui de `scripts/AuditScalarCertification.lean`
   (G11b), complété d'**une** règle : le séparateur de filtrage `f.match_n.splitter`, produit par
   la compilation d'un `match` (absent des modules de G), est engendré. Les lemmes d'équation (`eq_n`) et les auxiliaires de filtrage
   (`match_n`) sont engendrés (`Name.isInternalDetail`) et **restent dans l'inventaire**.
2. **Décomptes par module et par jalon**, selon quatre critères :
   - *écrites* (dont privées) et *engendrées* ;
   - *critère ciblé* : constantes non `isInternal`, critère des scripts `AuditHK*.lean` ;
   - *critère global* : objets `theorem` non `isInternal`, critère de `scripts/AuditAxioms.lean`.
3. **Profils axiomatiques** des déclarations écrites.
4. **Contrôles négatifs** : déclarations `axiom`, axiomes hors de
   `{propext, Classical.choice, Quot.sound}`, `sorryAx`.
5. **Non-circularité** : aucun module `IWS.*` antérieur au programme (hors point d'entrée `IWS`)
   n'importe un module H–K ; liste des imports entre modules H–K. -/
open Lean Elab Command Meta

/-- Modules H–K et jalon d'appartenance. -/
def hkModules : List (Name × String) :=
  [(`IWS.Analysis.SwitchLocalization, "HK1a"), (`IWS.Analysis.RelativeFrontier, "HK1a"),
   (`IWS.Analysis.FactorThroughProj, "HK1a"),
   (`IWS.AnnexH.Framework, "HK1b"), (`IWS.AnnexH.SurvivingContent, "HK1b"),
   (`IWS.AnnexH.Threshold, "HK1b"), (`IWS.AnnexH.Toy, "HK1b"),
   (`IWS.AnnexI.Framework, "HK2"), (`IWS.AnnexI.Nesting, "HK2"), (`IWS.AnnexI.Switches, "HK2"),
   (`IWS.AnnexI.Activity, "HK2"), (`IWS.AnnexI.Toy, "HK2"),
   (`IWS.AnnexJ.Cells, "HK3a"), (`IWS.AnnexJ.Relative, "HK3a"), (`IWS.AnnexJ.Toy, "HK3a"),
   (`IWS.AnnexJ.Fold, "HK3b"), (`IWS.AnnexJ.Transitions, "HK3b"), (`IWS.AnnexJ.Examples, "HK3b"),
   (`IWS.AnnexHIJK.Trace, "HK4"), (`IWS.AnnexK.Presentations, "HK4"), (`IWS.AnnexK.Toy, "HK4")]

def milestones : List String := ["HK1a", "HK1b", "HK2", "HK3a", "HK3b", "HK4"]

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def modOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  return env.header.moduleNames[idx.toNat]!

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

/-- Critère de `scripts/AuditScalarCertification.lean` (G11b), plus `match_n.splitter`. -/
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
    || (last == "splitter" &&
        ((n.getPrefix.components.getLast?.map (·.toString.startsWith "match_")).getD false))

structure Row where
  ms : String
  m : Name
  n : Name
  k : String
  gen : Bool
  priv : Bool
  targeted : Bool
  global : Bool
  axs : Array Name

elab "#audit_hk_certification" : command => do
  let env ← getEnv
  let hkNames := hkModules.map (·.1)
  let mut rows : Array Row := #[]
  for (n, ci) in env.constants.toList do
    let some m := modOf env n | continue
    let some (_, ms) := hkModules.find? (·.1 == m) | continue
    let axs ← liftCoreM <| collectAxioms n
    let axs := axs.qsort (fun a b => a.toString < b.toString)
    let row : Row := ⟨ms, m, n, kindOf ci, isGenerated env n ci, isPrivateName n, !n.isInternal,
      (ci matches .thmInfo _) && !n.isInternal, axs⟩
    rows := rows.push row
  rows := rows.qsort (fun a b => a.m.toString < b.m.toString ||
    (a.m == b.m && a.n.toString < b.n.toString))
  -- 1. Inventaire
  for r in rows do
    let user := (privateToUserName? r.n).getD r.n
    let priv := if r.priv then " [private]" else ""
    let gen := if r.gen then " [engendrée]" else " [écrite]"
    let crit := (if r.targeted then " [ciblé]" else "") ++ (if r.global then " [global]" else "")
    logInfo m!"INV | {r.ms} | {r.m} | {r.k} | {user}{priv}{gen}{crit} | {r.axs.toList}"
  -- 2. Décomptes par module et par jalon
  let count (rs : Array Row) : String :=
    let w := (rs.filter (!·.gen)).size
    let p := (rs.filter (fun r => !r.gen && r.priv)).size
    let g := (rs.filter (·.gen)).size
    let wt := (rs.filter (fun r => !r.gen && r.k == "theorem")).size
    let t := (rs.filter (·.targeted)).size
    let gl := (rs.filter (·.global)).size
    s!"écrites {w} (dont privées {p} ; theorem écrits {wt}) | engendrées {g} | total {rs.size} | critère ciblé {t} | critère global {gl}"
  for (m, ms) in hkModules do
    logInfo m!"MOD | {ms} | {m} | {count (rows.filter (·.m == m))}"
  for ms in milestones do
    logInfo m!"JALON | {ms} | {count (rows.filter (·.ms == ms))}"
  logInfo m!"TOTAL | {count rows}"
  -- 3. Profils axiomatiques (écrites)
  let mut profiles : Array (String × Nat) := #[]
  for r in rows do
    if r.gen then continue
    let key := toString r.axs.toList
    profiles := match profiles.findIdx? (·.1 == key) with
      | some i => profiles.modify i (fun kv => (kv.1, kv.2 + 1))
      | none => profiles.push (key, 1)
  for (k, v) in profiles do
    logInfo m!"PROFIL (écrites) | {k} | {v}"
  -- 4. Contrôles négatifs
  let axiomDecls := (rows.filter (·.k == "AXIOM")).map (·.n)
  let bad := (rows.filter (fun r => r.axs.any (fun a => !allowedAxioms.contains a))).map (·.n)
  let sorries := (rows.filter (·.axs.contains ``sorryAx)).map (·.n)
  logInfo m!"NEG | déclarations axiom : {axiomDecls} ; axiomes non autorisés : {bad} ; sorryAx : {sorries}"
  -- 5. Non-circularité
  let mut outside : Array (Name × Name) := #[]
  let mut inside : Array (Name × Name) := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless (`IWS).isPrefixOf m do continue
    if m == `IWS then continue
    for imp in env.header.moduleData[i]!.imports do
      if hkNames.contains imp.module then
        if hkNames.contains m then inside := inside.push (m, imp.module)
        else outside := outside.push (m, imp.module)
  logInfo m!"CIRC | modules IWS extérieurs au programme important un module H–K : {outside}"
  logInfo m!"CIRC | imports entre modules H–K : {inside}"

#audit_hk_certification
