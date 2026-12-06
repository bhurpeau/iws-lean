import IWS

/-! Audit de certification de l'annexe E (E4).
Usage : `lake env lean scripts/AuditECertification.lean`.

Script **nouveau**, en lecture seule. Il reprend la méthodologie de
`scripts/AuditBCertification.lean` (B4), `scripts/AuditLCertification.lean` (L4) et
`scripts/AuditHKCertification.lean` (HK5), qu'il ne remplace ni ne modifie, pas plus que les
audits ciblés `scripts/AuditE1.lean` à `scripts/AuditE3b.lean` ou les autres scripts historiques.

1. **Inventaire exhaustif.** Pour toutes les constantes des neuf modules du programme E (six
   modules `IWS.AnnexE.*` et trois modules génériques `IWS.Analysis.*`), privées, engendrées et
   internes comprises : jalon, module, nature, caractère écrit ou engendré, privé, interne,
   axiomes (`collectAxioms`). Critère « engendré » : celui de B4, recopié **à l'identique**.
2. **Décomptes par module et par jalon** : écrites (dont privées), engendrées (dont internes),
   critère ciblé (constantes non `isInternal`, critère de `AuditE*.lean`), critère global
   (objets `theorem` non `isInternal`, critère de `scripts/AuditAxioms.lean`).
3. **Profils axiomatiques** des déclarations écrites.
4. **Contrôles négatifs** : déclarations `axiom`, axiomes hors de
   `{propext, Classical.choice, Quot.sound}`, `sorryAx`.
5. **Non-circularité et imports** : modules `IWS.*` extérieurs à E (hors point d'entrée `IWS`)
   important un module E ; imports entre modules E ; imports des modules E vers l'extérieur.
6. **Attribution** : `parentDecl` de B4, à l'identique ; seule différence, elle est appliquée au
   nom complet (privé compris) et non au nom utilisateur, pour que les déclarations **privées**
   (absentes de B) soient rattachées à leur propre module au lieu d'une provenance « inconnue ».
7. **Dépendance autorisée `LinearImpulsive → ODEExistence`** (E3a.1, § 11.2) : fermeture
   transitive des imports `IWS.*` de chaque module E, modules de l'instanciation scalaire G10a
   qu'elle contient, dépendance inverse (module G10a dépendant transitivement d'un module E),
   constantes `IWS.*` extérieures à E utilisées par les modules E, dont `IWS.AnnexG.*`. -/
open Lean Elab Command Meta

/-- Modules du programme E et jalon d'appartenance. -/
def lModules : List (Name × String) :=
  [(`IWS.AnnexE.Permeability, "E1"), (`IWS.AnnexE.R1Coupled, "E1b"),
   (`IWS.Analysis.BlockTriangular, "E1b"), (`IWS.AnnexE.EventInterface, "E2a"),
   (`IWS.AnnexE.Cycle, "E2b"), (`IWS.AnnexE.CycleExistence, "E2c"),
   (`IWS.Analysis.LinearImpulsive, "E3a1"), (`IWS.Analysis.Schur2, "E3a2"),
   (`IWS.AnnexE.Monodromy, "E3b")]

def milestones : List String := ["E1", "E1b", "E2a", "E2b", "E2c", "E3a1", "E3a2", "E3b"]

/-- Les douze modules de G10a (liste de `scripts/AuditScalarCertification.lean`). -/
def scalarModules : List Name :=
  [`IWS.Analysis.ODEExistence, `IWS.AnnexG.ScalarInstance.Existence,
   `IWS.AnnexG.ScalarInstance.Transitions, `IWS.AnnexG.ScalarInstance.ExecutionModel,
   `IWS.AnnexG.ScalarInstance.Exposure, `IWS.Analysis.ODEGlobal,
   `IWS.AnnexG.ScalarInstance.GlobalFlow, `IWS.AnnexG.ScalarInstance.Cocycle,
   `IWS.Analysis.OmegaLimitCurve, `IWS.AnnexG.ScalarInstance.Basin,
   `IWS.Analysis.OmegaLimitTendsto, `IWS.AnnexG.ScalarInstance.Rest]

partial def impClosure (env : Environment) (start : Name) : Array Name := Id.run do
  let mut seen : Array Name := #[]
  let mut todo := [start]
  while !todo.isEmpty do
    let m := todo.head!; todo := todo.tail!
    if seen.contains m then continue
    seen := seen.push m
    if let some i := env.header.moduleNames.idxOf? m then
      for imp in env.header.moduleData[i]!.imports do todo := imp.module :: todo
  return seen

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def modOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  return env.header.moduleNames[idx.toNat]!

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

/-- Critère de `scripts/AuditHKCertification.lean` (G11b plus `match_n.splitter`), à l'identique. -/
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

/-- Déclaration mère d'une constante matérialisée (méthode de `AuditHKAttribution.lean`). -/
partial def parentDecl (n : Name) : Name :=
  match n with
  | .str p s =>
    let eqn := s == "eq_def" || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit)
    let mtc := s.startsWith "match_" && (s.drop 6).all Char.isDigit
    if eqn || mtc || s == "splitter" || s == "congr_simp" || s.startsWith "_" then parentDecl p else n
  | _ => n

structure Row where
  internal : Bool
  ms : String
  m : Name
  n : Name
  k : String
  gen : Bool
  priv : Bool
  targeted : Bool
  global : Bool
  axs : Array Name

elab "#audit_e_certification" : command => do
  let env ← getEnv
  let lNames := lModules.map (·.1)
  let mut rows : Array Row := #[]
  for (n, ci) in env.constants.toList do
    let some m := modOf env n | continue
    let some (_, ms) := lModules.find? (·.1 == m) | continue
    let axs ← liftCoreM <| collectAxioms n
    let axs := axs.qsort (fun a b => a.toString < b.toString)
    let row : Row := ⟨n.isInternal, ms, m, n, kindOf ci, isGenerated env n ci, isPrivateName n, !n.isInternal,
      (ci matches .thmInfo _) && !n.isInternal, axs⟩
    rows := rows.push row
  rows := rows.qsort (fun a b => a.m.toString < b.m.toString ||
    (a.m == b.m && a.n.toString < b.n.toString))
  -- 1. Inventaire
  for r in rows do
    let user := (privateToUserName? r.n).getD r.n
    let priv := if r.priv then " [private]" else ""
    let gen := if r.gen then " [engendrée]" else " [écrite]"
    let crit := (if r.internal then " [interne]" else "") ++ (if r.targeted then " [ciblé]" else "") ++ (if r.global then " [global]" else "")
    logInfo m!"INV | {r.ms} | {r.m} | {r.k} | {user}{priv}{gen}{crit} | {r.axs.toList}"
  -- 2. Décomptes
  let count (rs : Array Row) : String :=
    let w := (rs.filter (!·.gen)).size
    let p := (rs.filter (fun r => !r.gen && r.priv)).size
    let g := (rs.filter (·.gen)).size
    let gi := (rs.filter (fun r => r.gen && r.internal)).size
    let wt := (rs.filter (fun r => !r.gen && r.k == "theorem")).size
    let t := (rs.filter (·.targeted)).size
    let gl := (rs.filter (·.global)).size
    s!"écrites {w} (dont privées {p} ; theorem écrits {wt}) | engendrées {g} (dont internes {gi}) | total {rs.size} | critère ciblé {t} | critère global {gl}"
  for (m, ms) in lModules do
    logInfo m!"MOD | {ms} | {m} | {count (rows.filter (·.m == m))}"
  for ms in milestones do
    logInfo m!"JALON | {ms} | {count (rows.filter (·.ms == ms))}"
  logInfo m!"TOTAL | {count rows}"
  -- nature des écrites
  let mut kinds : Array (String × Nat) := #[]
  for r in rows do
    if r.gen then continue
    kinds := match kinds.findIdx? (·.1 == r.k) with
      | some i => kinds.modify i (fun kv => (kv.1, kv.2 + 1))
      | none => kinds.push (r.k, 1)
  logInfo m!"NATURE (écrites) | {kinds.toList}"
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
  -- 5. Imports et non-circularité
  let isG (m : Name) := (`IWS.AnnexG).isPrefixOf m
  let isHK (m : Name) := [`IWS.AnnexH, `IWS.AnnexI, `IWS.AnnexJ, `IWS.AnnexK, `IWS.AnnexHIJK].any
    (·.isPrefixOf m) || [`IWS.Analysis.SwitchLocalization, `IWS.Analysis.RelativeFrontier,
    `IWS.Analysis.FactorThroughProj].contains m
  let mut outside : Array (Name × Name) := #[]
  let mut inside : Array (Name × Name) := #[]
  let mut out : Array (Name × Name) := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless (`IWS).isPrefixOf m do continue
    if m == `IWS then continue
    for imp in env.header.moduleData[i]!.imports do
      if lNames.contains imp.module then
        if lNames.contains m then inside := inside.push (m, imp.module)
        else outside := outside.push (m, imp.module)
      else if lNames.contains m then out := out.push (m, imp.module)
  logInfo m!"CIRC | modules IWS extérieurs à E important un module E : {outside}"
  logInfo m!"CIRC | dont modules de G : {outside.filter (isG ·.1)} ; dont modules H–K : {outside.filter (isHK ·.1)} ; dont modules de L : {outside.filter (fun p => (`IWS.AnnexL).isPrefixOf p.1)} ; dont modules de B : {outside.filter (fun p => (`IWS.AnnexB).isPrefixOf p.1)}"
  logInfo m!"CIRC | imports entre modules E : {inside}"
  logInfo m!"CIRC | imports des modules E vers l'extérieur : {out}"
  -- 6. Attribution
  let mut holders : Std.HashMap Name (Array Name) := {}
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless (`IWS).isPrefixOf m do continue
    for c in env.header.moduleData[i]!.constNames do
      holders := holders.insert c ((holders.getD c #[]).push m)
  let mut attr : Array String := #[]
  for r in rows do
    let p := parentDecl r.n
    let pm := (modOf env p).getD `inconnu
    let hs := holders.getD r.n #[]
    if pm != r.m || hs.size > 1 then
      attr := attr.push s!"ATTR | {r.n} | attribution {r.m} | provenance {pm} | présente dans {hs.toList}"
  attr := attr.qsort (· < ·)
  for a in attr do logInfo a
  logInfo s!"ATTR | {attr.size} constantes E dont l'attribution diffère de la provenance ou qui figurent dans plusieurs modules"
  -- 7. Constantes dont la mère est dans B mais attribuées hors de B
  let mut away : Array String := #[]
  for (n, _) in env.constants.toList do
    let some m := modOf env n | continue
    if lNames.contains m then continue
    let p := parentDecl n
    if p == n then continue
    let some pm := modOf env p | continue
    if lNames.contains pm then
      away := away.push s!"ATTR-EXT | {n} | attribution {m} | provenance {pm}"
  away := away.qsort (· < ·)
  for a in away do logInfo a
  logInfo s!"ATTR-EXT | {away.size} constantes de provenance E attribuées hors de E"
  -- 8. Dépendance autorisée LinearImpulsive → ODEExistence
  for (m, _) in lModules do
    let cl := (impClosure env m).filter (fun x => (`IWS).isPrefixOf x && x != m)
    let sc := cl.filter scalarModules.contains
    unless sc.isEmpty do
      logInfo m!"DEP | {m} | modules G10a dans la fermeture transitive : {sc} | fermeture IWS : {cl.qsort (·.toString < ·.toString)}"
  let mut rev : Array (Name × Name) := #[]
  for s in scalarModules do
    for (m, _) in lModules do
      if (impClosure env s).contains m then rev := rev.push (s, m)
  logInfo m!"DEP | modules G10a dépendant transitivement d'un module E : {rev}"
  let mut used : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let some m := modOf env n | continue
    unless lNames.contains m do continue
    for c in (ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]) do
      let some mc := modOf env c | continue
      if scalarModules.contains mc && !used.contains c then used := used.push c
  logInfo m!"DEP | constantes des modules G10a utilisées par les modules E : {used.qsort (·.toString < ·.toString)}"
  logInfo m!"DEP | dont constantes IWS.AnnexG.* : {used.filter (fun c => (`IWS.AnnexG).isPrefixOf c)}"

#audit_e_certification
