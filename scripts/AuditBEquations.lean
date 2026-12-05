import IWS
open Lean Elab Command Meta
/-! Contrôle des constantes engendrées à attribution technique de l'annexe B (B4).
Usage : `lake env lean scripts/AuditBEquations.lean`, depuis l'état à contrôler (dépôt ou arbre de
travail historique ; voir `docs/AnnexB/B4_certification.md`, § 4).

Script **nouveau**, en lecture seule ; il reprend `scripts/AuditHKEquations.lean` (HK5), qu'il ne
modifie pas. Pour chacune des dix-huit constantes à attribution technique (section 6 de
`scripts/AuditBCertification.lean`), imprime : le hachage structurel de
l'énoncé (`Expr.hash`), les paramètres d'univers, les axiomes (`collectAxioms`), le module
d'attribution (`getModuleIdxFor?`), les modules dont les données contiennent la constante
(`ModuleData.constNames`), le module de la déclaration mère et l'énoncé imprimé. Une constante
absente de l'environnement est signalée. -/
def bEquations : List (Name × Name) :=
  [(`IWS.F_A_H.eq_1, `IWS.F_A_H), (`IWS.jumpNode.congr_simp, `IWS.jumpNode),
   (`IWS.Mmat_apply.eq_1, `IWS.Mmat_apply),
   (`IWS.AnnexB.EnergyParams.B.eq_1, `IWS.AnnexB.EnergyParams.B),
   (`IWS.AnnexB.EnergyParams.EpsAdm.eq_1, `IWS.AnnexB.EnergyParams.EpsAdm),
   (`IWS.AnnexB.EnergyParams.Gbar.eq_1, `IWS.AnnexB.EnergyParams.Gbar),
   (`IWS.AnnexB.EnergyParams.Rinf.eq_1, `IWS.AnnexB.EnergyParams.Rinf),
   (`IWS.AnnexB.EnergyParams.b.eq_1, `IWS.AnnexB.EnergyParams.b),
   (`IWS.AnnexB.EnergyParams.m0.eq_1, `IWS.AnnexB.EnergyParams.m0),
   (`IWS.AnnexB.EnergyParams.mu.eq_1, `IWS.AnnexB.EnergyParams.mu),
   (`IWS.L_M.eq_1, `IWS.L_M),
   (`IWS.fullJumpStep.eq_1, `IWS.fullJumpStep), (`IWS.Mmat.eq_1, `IWS.Mmat),
   (`IWS.DMmat.eq_1, `IWS.DMmat),
   (`IWS.AnnexB.DMvec.eq_1, `IWS.AnnexB.DMvec), (`IWS.AnnexB.cross.eq_1, `IWS.AnnexB.cross),
   (`IWS.AnnexB.energyE.eq_1, `IWS.AnnexB.energyE), (`IWS.AnnexB.lyapL.eq_1, `IWS.AnnexB.lyapL)]

elab "#audit_b_equations" : command => do
  let env ← getEnv
  let modName (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!)
  for (n, p) in bEquations do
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
#audit_b_equations
