import IWS

/-! Audit d'attribution des constantes du programme H–K (HK5).
Usage : `lake env lean scripts/AuditHKAttribution.lean`.

Script **nouveau**, en lecture seule ; il ne modifie aucun script validé.

Lean matérialise certaines constantes **à la demande** (lemmes d'équation `f.eq_n`, `f.eq_def`,
auxiliaires) dans le module qui les utilise en premier, et non dans le module qui déclare `f`.
Lorsque plusieurs modules importés matérialisent la même constante, l'environnement n'en retient
qu'un exemplaire, et `Environment.getModuleIdxFor?` l'attribue à l'un d'eux. Les scripts d'audit
ciblés comptent les constantes par module d'attribution ; l'attribution peut donc changer quand de
nouveaux modules sont importés, sans que l'énoncé change.

Pour chaque constante dont le module d'attribution est un module H–K, le script imprime :
- **ATTR** : la constante, son module d'attribution, la **provenance définitionnelle** (module
  qui déclare la constante mère, pour un nom `f.eq_n`, `f.eq_def`, `f.match_n…`) et la liste de
  tous les modules dont les données contiennent la constante (`ModuleData.constNames`) ;
- seulement si l'attribution diffère de la provenance, ou si la constante figure dans plusieurs
  modules. Le décompte final indique le nombre de constantes concernées. -/
open Lean Elab Command Meta

def hkModuleNames : List Name :=
  [`IWS.Analysis.SwitchLocalization, `IWS.Analysis.RelativeFrontier,
   `IWS.Analysis.FactorThroughProj, `IWS.AnnexH.Framework, `IWS.AnnexH.SurvivingContent,
   `IWS.AnnexH.Threshold, `IWS.AnnexH.Toy, `IWS.AnnexI.Framework, `IWS.AnnexI.Nesting,
   `IWS.AnnexI.Switches, `IWS.AnnexI.Activity, `IWS.AnnexI.Toy, `IWS.AnnexJ.Cells,
   `IWS.AnnexJ.Relative, `IWS.AnnexJ.Toy, `IWS.AnnexJ.Fold, `IWS.AnnexJ.Transitions,
   `IWS.AnnexJ.Examples, `IWS.AnnexHIJK.Trace, `IWS.AnnexK.Presentations, `IWS.AnnexK.Toy]

/-- Nom de la déclaration mère d'une constante matérialisée (`f.eq_1 ↦ f`, `f.match_1.eq_2 ↦ f`). -/
partial def parentDecl (n : Name) : Name :=
  match n with
  | .str p s =>
    let eqn := s == "eq_def" || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit)
    let mtc := s.startsWith "match_" && (s.drop 6).all Char.isDigit
    if eqn || mtc || s == "splitter" || s.startsWith "_" then
      parentDecl p
    else n
  | _ => n

elab "#audit_hk_attribution" : command => do
  let env ← getEnv
  -- table constante ↦ modules dont les données la contiennent
  let mut holders : Std.HashMap Name (Array Name) := {}
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless (`IWS).isPrefixOf m do continue
    for c in env.header.moduleData[i]!.constNames do
      holders := holders.insert c ((holders.getD c #[]).push m)
  let mut rows : Array String := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless hkModuleNames.contains m do continue
    let p := parentDecl ((privateToUserName? n).getD n)
    let pm := match env.getModuleIdxFor? p with
      | some j => env.header.moduleNames[j.toNat]!
      | none => `inconnu
    let hs := holders.getD n #[]
    if pm != m || hs.size > 1 then
      rows := rows.push s!"ATTR | {n} | attribution {m} | provenance {pm} | présente dans {hs.toList}"
  rows := rows.qsort (· < ·)
  for r in rows do logInfo r
  logInfo s!"ATTR | {rows.size} constantes H–K dont l'attribution diffère de la provenance ou qui figurent dans plusieurs modules"

#audit_hk_attribution
