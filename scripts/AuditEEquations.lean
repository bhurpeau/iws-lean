import IWS
open Lean Elab Command Meta
/-! Contrôle des constantes engendrées à attribution technique du programme E (E4).
Usage : `lake env lean scripts/AuditEEquations.lean`, depuis l'état à contrôler (dépôt ou arbre de
travail historique ; voir `docs/AnnexE/E4_certification.md`, § 4).

Script **nouveau**, en lecture seule ; il reprend `scripts/AuditBEquations.lean` (B4), qu'il ne
modifie pas. Pour chacune des constantes engendrées à attribution technique (section 6 de
`scripts/AuditECertification.lean`, hors déclarations privées et auxiliaires de notation), ainsi
que pour le lemme engendré `fundamental.congr_simp`, de même famille, imprime : le hachage structurel de
l'énoncé (`Expr.hash`), les paramètres d'univers, les axiomes (`collectAxioms`), le module
d'attribution (`getModuleIdxFor?`), les modules dont les données contiennent la constante
(`ModuleData.constNames`), le module de la déclaration mère et l'énoncé imprimé. Une constante
absente de l'environnement est signalée. -/
def eEquations : List (Name × Name) :=
  [(`IWS.AnnexE.R1Params.gEffInf.eq_1, `IWS.AnnexE.R1Params.gEffInf),
   (`IWS.Analysis.LinearImpulsive.fundamental.congr_simp, `IWS.Analysis.LinearImpulsive.fundamental),
   (`IWS.Analysis.LinearImpulsive.monodromy.congr_simp, `IWS.Analysis.LinearImpulsive.monodromy),
   (`IWS.Analysis.LinearImpulsive.segment.congr_simp, `IWS.Analysis.LinearImpulsive.segment)]

elab "#audit_e_equations" : command => do
  let env ← getEnv
  let modName (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!)
  for (n, p) in eEquations do
    match env.find? n with
    | none =>
      logInfo m!"EQ | {n} | absente de l'environnement | mère {p} déclarée dans {modName p}"
    | some ci =>
      let axs ← liftCoreM <| collectAxioms n
      let axs := axs.qsort (fun a b => a.toString < b.toString)
      let mut hs : Array Name := #[]
      for i in [0:env.header.moduleNames.size] do
        if env.header.moduleData[i]!.constNames.contains n then hs := hs.push env.header.moduleNames[i]!
      let ty ← liftTermElabM <| ppExpr ci.type
      logInfo m!"EQ | {n} | hachage {ci.type.hash} | niveaux {ci.levelParams} | axiomes {axs.toList} | attribution {modName n} | présente dans {hs.toList} | mère {p} déclarée dans {modName p}\n  énoncé : {ty}"
#audit_e_equations
