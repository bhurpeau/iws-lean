import IWS

/-! Audit exhaustif de l'Annexe G (certification abstraite G11a).
Usage : `lake env lean scripts/AuditAnnexG.lean`.

1. Pour **toutes** les constantes des modules `IWS.AnnexG.*`, y compris privées et engendrées
   automatiquement (constructeurs, récurseurs, projections, `ext`…), imprime le nom, la nature,
   le caractère engendré et les axiomes (`collectAxioms`). Signale tout axiome hors de
   `{propext, Classical.choice, Quot.sound}` et toute déclaration `axiom` dans ces modules.
2. **Indépendance logique de la couche réponse** : pour chaque constante des modules
   `Equivalence`, `Monotonicity`, `InverseSystem`, `SeparationDepth`, `Summaries`, calcule la
   clôture transitive des constantes `IWS.AnnexG` utilisées (type et valeur) et signale toute
   constante de la couche dynamique (`Executions`, `Readouts` hors `Refines`, `PrefixTransport`,
   `Nerode`, `histMap`, `contClass`). -/
open Lean Elab Command Meta

def annexGModules : List Name :=
  [`IWS.AnnexG.Histories, `IWS.AnnexG.Executions, `IWS.AnnexG.Readouts,
   `IWS.AnnexG.Equivalence, `IWS.AnnexG.PrefixTransport, `IWS.AnnexG.Nerode,
   `IWS.AnnexG.Monotonicity, `IWS.AnnexG.InverseSystem, `IWS.AnnexG.SeparationDepth,
   `IWS.AnnexG.Summaries]

def responseModules : List Name :=
  [`IWS.AnnexG.Equivalence, `IWS.AnnexG.Monotonicity, `IWS.AnnexG.InverseSystem,
   `IWS.AnnexG.SeparationDepth, `IWS.AnnexG.Summaries]

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def modOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  return env.header.moduleNames[idx.toNat]!

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

/-- Constante engendrée automatiquement (constructeurs, récurseurs, `noConfusion`, projections,
`ctorIdx`, `congr_simp`, `ext_iff`, `injEq`, `sizeOf`, et `S.ext` produit par `@[ext]` sur une
structure `S`). Les déclarations privées écrites dans la source ne sont **pas** engendrées. -/
def isGenerated (env : Environment) (n0 : Name) (ci : ConstantInfo) : Bool :=
  let n := (privateToUserName? n0).getD n0
  let last := (n.components.getLast?.map (·.toString)).getD ""
  ci matches .ctorInfo _ || ci matches .recInfo _ || isAuxRecursor env n0 || isNoConfusion env n0
    || (env.isProjectionFn n0) || n.isInternalDetail
    || ["ext_iff", "injEq", "inj", "sizeOf_spec", "ctorIdx", "noConfusionType", "congr_simp"].contains last
    || last.startsWith "_"
    || (last == "ext" && isStructure env n.getPrefix)

/-- Constantes `IWS.AnnexG` directement utilisées par `n` (type et valeur). -/
def directDeps (env : Environment) (n : Name) : NameSet := Id.run do
  let some ci := env.find? n | return {}
  let mut s : NameSet := {}
  for c in ci.getUsedConstantsAsSet.toList do
    if let some m := modOf env c then
      if annexGModules.contains m then s := s.insert c
  return s

partial def annexGClosure (env : Environment) (n : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : List Name := [n]
  while !todo.isEmpty do
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      for d in (directDeps env c).toList do
        unless seen.contains d do
          seen := seen.insert d
          todo := d :: todo
  return seen

def isDynamic (env : Environment) (c : Name) : Bool :=
  match modOf env c with
  | some m =>
    if m == `IWS.AnnexG.Readouts then
      !(c == `IWS.AnnexG.Refines || c == `IWS.AnnexG.Refines.refl
        || c == `IWS.AnnexG.Refines.trans)
    else if m == `IWS.AnnexG.Histories then
      (`IWS.AnnexG.histMap).isPrefixOf c || (`IWS.AnnexG.contClass).isPrefixOf c
    else
      m == `IWS.AnnexG.Executions || m == `IWS.AnnexG.PrefixTransport
        || m == `IWS.AnnexG.Nerode
  | none => false

elab "#audit_annexG" : command => do
  let env ← getEnv
  let mut rows : Array (Name × Name × String × Bool × Array Name) := #[]
  for (n, ci) in env.constants.toList do
    let some m := modOf env n | continue
    unless annexGModules.contains m do continue
    let axs ← liftCoreM <| collectAxioms n
    rows := rows.push (m, n, kindOf ci, isGenerated env n ci, axs)
  rows := rows.qsort (fun a b => a.1.toString < b.1.toString ||
    (a.1 == b.1 && a.2.1.toString < b.2.1.toString))
  let mut nGen : Nat := 0
  let mut nSrc : Nat := 0
  let mut bad : Array Name := #[]
  let mut axiomDecls : Array Name := #[]
  for (m, n, k, g, axs) in rows do
    if g then nGen := nGen + 1 else nSrc := nSrc + 1
    if k == "AXIOM" then axiomDecls := axiomDecls.push n
    if axs.any (fun a => !allowedAxioms.contains a) then bad := bad.push n
    let user := (privateToUserName? n).getD n
    let priv := if isPrivateName n then " [private]" else ""
    let gen := if g then " [engendrée]" else ""
    logInfo m!"{m} | {k} | {user}{priv}{gen} | {axs.toList}"
  logInfo m!"TOTAL constantes AnnexG : {rows.size} ; non engendrées : {nSrc} ; engendrées : {nGen}"
  logInfo m!"Déclarations `axiom` dans AnnexG : {axiomDecls} ; axiomes non autorisés : {bad}"
  -- Indépendance logique de la couche réponse
  let mut violations : Array (Name × Name) := #[]
  let mut nChecked : Nat := 0
  for (m, n, _, _, _) in rows do
    unless responseModules.contains m do continue
    nChecked := nChecked + 1
    for c in (annexGClosure env n).toList do
      if isDynamic env c then violations := violations.push (n, c)
  logInfo m!"Couche réponse : {nChecked} constantes vérifiées ; dépendances dynamiques : {violations}"

#audit_annexG
