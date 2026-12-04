import IWS

/-! Audit de l'instanciation scalaire de l'Annexe G (G10a), distinct de l'audit abstrait
`scripts/AuditAnnexG.lean`, qui reste inchangé.
Usage : `lake env lean scripts/AuditScalarInstance.lean`.

Pour **toutes** les constantes des modules listés (lemmes analytiques génériques nouveaux et
modules d'instance), y compris privées et engendrées, imprime le nom, la nature et les axiomes
(`collectAxioms`). Signale tout axiome hors de `{propext, Classical.choice, Quot.sound}`, toute
déclaration `axiom` et toute dépendance à `sorryAx`. La liste des modules est complétée à chaque
jalon (P1a, P1b, palier 2). -/
open Lean Elab Command Meta

def scalarModules : List Name :=
  [`IWS.Analysis.ODEExistence, `IWS.AnnexG.ScalarInstance.Existence,
   `IWS.AnnexG.ScalarInstance.Transitions, `IWS.AnnexG.ScalarInstance.ExecutionModel,
   `IWS.AnnexG.ScalarInstance.Exposure, `IWS.Analysis.ODEGlobal,
   `IWS.AnnexG.ScalarInstance.GlobalFlow, `IWS.AnnexG.ScalarInstance.Cocycle,
   `IWS.Analysis.OmegaLimitCurve, `IWS.AnnexG.ScalarInstance.Basin,
   `IWS.Analysis.OmegaLimitTendsto, `IWS.AnnexG.ScalarInstance.Rest]

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

elab "#audit_scalar_instance" : command => do
  let env ← getEnv
  let mut rows : Array (Name × Name × String × Array Name) := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless scalarModules.contains m do continue
    let axs ← liftCoreM <| collectAxioms n
    rows := rows.push (m, n, kindOf ci, axs)
  rows := rows.qsort (fun a b => a.1.toString < b.1.toString ||
    (a.1 == b.1 && a.2.1.toString < b.2.1.toString))
  let mut bad : Array Name := #[]
  let mut axiomDecls : Array Name := #[]
  let mut sorries : Array Name := #[]
  let mut nThm : Nat := 0
  for (m, n, k, axs) in rows do
    if k == "theorem" then nThm := nThm + 1
    if k == "AXIOM" then axiomDecls := axiomDecls.push n
    if axs.contains ``sorryAx then sorries := sorries.push n
    if axs.any (fun a => !allowedAxioms.contains a) then bad := bad.push n
    let user := (privateToUserName? n).getD n
    let priv := if isPrivateName n then " [private]" else ""
    logInfo m!"{m} | {k} | {user}{priv} | {axs.toList}"
  logInfo m!"TOTAL constantes : {rows.size} ; théorèmes : {nThm}"
  logInfo m!"Déclarations `axiom` : {axiomDecls} ; axiomes non autorisés : {bad} ; sorryAx : {sorries}"

#audit_scalar_instance
