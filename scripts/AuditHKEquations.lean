import IWS
open Lean Elab Command Meta
/-! Contrôle des lemmes d'équation déplacés du programme H–K (HK5).
Usage : `lake env lean scripts/AuditHKEquations.lean`, depuis l'état à contrôler (dépôt ou arbre de
travail historique ; voir `docs/HIJK/HK5_certification.md`, § 5).

Script **nouveau**, en lecture seule ; il ne modifie aucun script validé. Pour
`IWS.AnnexJ.sigOpen.eq_1`, `IWS.AnnexJ.respFront.eq_1` et `IWS.AnnexHIJK.traceModel.eq_1`, imprime :
le hachage structurel de l'énoncé (`Expr.hash`), les paramètres d'univers, les axiomes
(`collectAxioms`), le module d'attribution (`getModuleIdxFor?`), les modules dont les données
contiennent la constante (`ModuleData.constNames`) et l'énoncé imprimé. Une constante absente de
l'environnement est signalée. -/
elab "#audit_hk_equations" : command => do
  let env ← getEnv
  for n in [`IWS.AnnexJ.sigOpen.eq_1, `IWS.AnnexJ.respFront.eq_1, `IWS.AnnexHIJK.traceModel.eq_1] do
    match env.find? n with
    | none => logInfo m!"EQ | {n} | absente de l'environnement"
    | some ci =>
      let axs ← liftCoreM <| collectAxioms n
      let axs := axs.qsort (fun a b => a.toString < b.toString)
      let mut hs : Array Name := #[]
      for i in [0:env.header.moduleNames.size] do
        if env.header.moduleData[i]!.constNames.contains n then hs := hs.push env.header.moduleNames[i]!
      let att := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!)
      let ty ← liftTermElabM <| ppExpr ci.type
      logInfo m!"EQ | {n} | hachage {ci.type.hash} | niveaux {ci.levelParams} | axiomes {axs.toList} | attribution {att} | présente dans {hs.toList}\n  énoncé : {ty}"
#audit_hk_equations
