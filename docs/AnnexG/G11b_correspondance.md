# Annexe G — G11b : correspondance des obligations de G10a avec les déclarations Lean

Statut : **validé** (message « Validation G11b et certification concrète définitive »). Les huit statuts sont conservés. Aucun manuscrit n'est modifié.

## 0. Avertissement sur les identifiants

Les identifiants **O1 à O13** de ce document sont ceux du **tableau des obligations** du dossier
de faisabilité `G10a_faisabilite.md` (§ 4), avec ses sous-identifiants (O5a–O5d, O9a–O9d,
O10a–O10c). Ils sont **distincts** des conditions observationnelles **(O1) à (O4)** et **(O2′)**
du manuscrit (`IWS_ANNEXE_G.tex`), notées ici entre parenthèses. Ainsi, l'obligation O10 du
tableau porte sur la condition (O2′) du manuscrit, et l'obligation O2 du tableau (alphabet) n'a
aucun rapport avec la condition (O2).

Toutes les déclarations citées sont dans l'espace de noms `IWS.AnnexG.ScalarInstance`, sauf les
lemmes génériques (`IWS.Analysis`) et les résultats de D (`IWS.AnnexD`), signalés comme tels.
L'hypothèse `0 ≤ p.lam` (notée `hlam`) est présente dans presque tous les énoncés ; seules les
hypothèses supplémentaires sont indiquées.

## 1. Statuts

| Code | Statut |
|---|---|
| **DÉM** | résultat effectivement démontré dans G10a |
| **D** | résultat réutilisé depuis l'Annexe D (ou C, ou un module antérieur d'`Analysis`), sans modification |
| **AN** | résultat nouveau d'analyse (générique ou propre au champ scalaire) |
| **RAC** | raccord entre interfaces (G abstrait, D, Mathlib) |
| **HS** | hypothèse ancienne désormais satisfaite |
| **AFF** | affaiblissement d'hypothèse par rapport au dossier ou à D |
| **EX** | exemple concret ou contre-exemple |
| **HP** | obligation hors périmètre |

Un même item peut porter plusieurs statuts.

## 2. Table des obligations

| # | Obligation (dossier) | Statut | Déclarations Lean | Hypothèses exactes | Limites |
|---|---|---|---|---|---|
| O1 | Domaine des réalisations | D | `IWS.AnnexC.ScalarParams`, `IWS.AnnexC.field` (définis en C, utilisés par D) ; notation locale `ℝ³` | `0 ≤ p.lam` dans les théorèmes | Paramètres `p`, `w` fixés |
| O2 | Alphabet actifs et délais | DÉM | `Episode` (`act g T`, `delay T`), `Episode.dur`, `dur_act`, `dur_delay`, `act_ne_delay`, `of_ne_one`, `epParams`, `epParams_lam`, `epParams_delay` | aucune | Alphabet à deux familles ; pas de protocole temporel arbitraire |
| O3 | Amplitudes et durées | DÉM | `Phi_act_zero_dur`, `Phi_delay_zero`, `Phi_of_dur_eq_zero`, `histMap_of_dur_eq_zero`, `Phi_act_zero`, `epParams_act_zero`, `solves_act_zero_iff` | `g : ℝ` quelconque ; `T : ℝ≥0` | `act 0 T` et `delay T` ont la même transition, mais des exécutions distinctes (O7) |
| O4 | Transformations élémentaires | DÉM | `Solves`, `exists_solves`, `sol`, `sol_solves`, `Phi`, `Phi_eq` | `hlam` | `Phi e z` = état au temps `e.dur` de l'unique solution |
| O5a | Unicité sur `Icc a b` | D + RAC | `IWS.Analysis.eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz` (module antérieur `ODEUniqueness`), `IWS.AnnexD.locallyLipschitz_field` ; `Solves.eqOn`, `existsUnique_isIntegralCurveOn_field` | `hlam`, même valeur initiale | — |
| O5b | Existence locale | DÉM (subsumée) | aucune déclaration propre : O5c la contient | — | Non formalisée séparément, conformément au dossier |
| O5c | Existence sur tout intervalle fini | AN + DÉM | génériques : `IWS.Analysis.exists_isIntegralCurveOn_Icc_of_lipschitzWith`, `exists_lipschitzWith_comp_of_locallyLipschitz`, `norm_le_of_hasDerivWithinAt_Icc`, `coordClamp` et ses lemmes, `gronwallBound_mono`, `gronwallBound_nonneg` ; scalaires : `thetaBound`, `aprioriBound`, `norm_le_aprioriBound_field`, `exists_isIntegralCurveOn_field`, `exists_isIntegralCurveOn_field_Icc_zero`, `existsUnique_isIntegralCurveOn_field` | `hlam` ; aucune hypothèse de signe sur `γ₀, γ₁, α, β, ζ` | Borne a priori sur horizon fini seulement ; aucune borne uniforme en temps |
| O5d | Existence globale sur `Ici a` | AN + DÉM | génériques : `IWS.Analysis.exists_isIntegralCurveOn_Ici_of_forall_Icc`, `eqOn_Icc_min_of_isIntegralCurveOn`, `eqOn_Ici_of_isIntegralCurveOn_of_locallyLipschitz`, `IsIntegralCurveOn.comp_add_const_of_mapsTo` ; scalaires : `exists_isIntegralCurveOn_field_Ici`, `eqOn_Ici_field`, `existsUnique_isIntegralCurveOn_field_Ici`, `globalSol`, `globalSol_zero`, `isIntegralCurveOn_globalSol` | `hlam` | Ni bornitude globale, ni dissipation, ni continuité en l'état initial |
| O6 | Redémarrage, cocycle | DÉM | `isIntegralCurveOn_comp_add_Ici`, `isIntegralCurveOn_comp_add_Icc`, `flow`, `flow_zero`, `flow_eq_of_Ici`, `flow_eq_of_Icc`, `flow_add`, `flow_add_apply`, `Phi_eq_flow`, `canonicalPath_eq_flow`, `Phi_act_add`, `Phi_delay_add`, `histMap_act_add`, `histMap_delay_add` | `hlam` | Semi-flot **algébrique** ; pas de continuité conjointe ; inversibilité non étudiée |
| O7 | Représentation des exécutions | DÉM + EX | `Segment`, `Run`, `canonicalSegment`, `segments`, `segments_append`, `canonicalPath` et ses lemmes, `IsChain`, `RunValid` et leurs lemmes ; exemples : `exists_compat_not_runValid`, `exec_of_ne_exec_one`, `zero_dur_same_transition_distinct_exec`, `exec_act_zero_ne_exec_delay`, `of_mul_of_ne_of`, `exec_act_split_ne`, `exec_delay_split_ne` | `hlam` | Exécutions **segmentées** ; `exec_act_split_ne` ne concerne pas les trajectoires physiques |
| O8 | `exec_compat`, `exec_mul` | DÉM + RAC | `execModel : ExecModel (Phi p w hlam) Run`, `execModel_exec_start`, `execModel_exec_segs`, `execModel_exec_stop`, `execModel_compat_iff`, `runValid_exec` | aucune au-delà de `hlam` (définition de `Phi`) | `Compat` est la seule égalité des extrémités ; la validité dynamique est `RunValid`, distincte |
| O9a | Lectures terminales d'état | RAC | `IWS.AnnexG.terminalResponse (Phi p w hlam) τ` (interface G, non modifiée) | `hlam` | — |
| O9b | Lecture du bassin, référence `A` fixée | DÉM + HS | `basin`, `basin_iff`, `existsUnique_hasAutonomousOmega`, `HasAutonomousOmega.unique`, `not_forall_hasAutonomousOmega` ; existence : `exists_autonomousTrajectory` | `hlam` | Relative à `A` déclaré ; vacuité éliminée ; **non-vacuité de `A` non établie en général** ; `A` n'est pas qualifié d'attracteur |
| O9c | Lecture à valeur ω-limite | RAC | `omegaLimit_eq_of_isIntegralCurveOn`, `hasAutonomousOmega_iff_omegaLimit` ; génériques `IWS.Analysis.mem_omegaLimit_curve_iff`, `omegaLimit_curve_congr`, `omegaLimit_curve_congr_of_eqOn_Ici`, `omegaLimit_curve_comp_add` | `hlam` | Correspondance seulement : aucune seconde interface à valeur ω-limite n'est introduite (décision de P2b) |
| O9d | Lectures de chemin (Kairos, calendrier) | HP | aucune | — | Le modèle scalaire de D n'a pas de sonde de Kairos |
| O10a | (O2′) pour la lecture du bassin, sur `ℝ³` | DÉM | `basin_flow`, `basin_Phi_delay`, `basin_Phi_act_zero`, `terminalResponse_basin_mul_delay` | `hlam` | Pour tout état et toute référence `A` ; par cocycle, translation et invariance de ω, sans lemme de recollement |
| O10b | (O2′) pour une lecture d'état, régime des équilibres | DÉM | `Phi_delay_of_field_eq_zero`, `readout_Phi_delay_of_equilibrium`, `terminalResponse_mul_delay_of_equilibrium` | `hlam`, `field {p with u := 0} z = 0` | Régime **suffisant**, ni nécessaire ni maximal |
| O10c | Échec de (O2′) pour une lecture d'état générale | EX | `Phi_delay_one_rest`, `not_forall_readout_delay_eq` | `hlam`, `p.β ≠ 0` | Contre-exemple pour la lecture `z ↦ z 2` |
| O11 | Raccord avec l'exposition D | RAC | `protocolField_abrupt`, `isExposure_iff_exists_solves`, `isExposure_Phi`, `isExposure_iff_eq_Phi`, `exists_isExposure`, `isExposure_Phi_delay` | `hlam` ; `0 ≤ T` | Expositions **abruptes** seulement |
| O12 | Raccord avec l'appropriation D | RAC + HS | `isAppropriated_abrupt_iff`, `isAppropriated_abrupt_iff_terminalResponse`, `isAppropriated_abrupt_iff_omegaLimit` ; `not_hasAutonomousOmega_of_ne` (via `IWS.AnnexD.not_appropriated_of_transient`) | `hlam` ; `(g, T)`, `z`, `A₀` fixés | Condition sur le bassin initial et `A₀` conservées ; **aucun verdict effectif** d'appropriation |
| O13 | Variété de repos, flot explicite | DÉM + AFF + EX | `restManifold`, `mem_restManifold_iff`, `rest_mem_restManifold`, `field_rest`, `exists_restTrace_solution`, `hasDerivAt_rest_of_trace`, `Phi_mem_restManifold`, `Phi_mapsTo_restManifold`, `histMap_mapsTo_restManifold`, `epParams_β`, `Phi_rest` | invariance : `hlam` seul ; flot explicite : `p.β ≠ 0` | Voir § 3 |

## 3. Complément P3 (au-delà de O13)

| Résultat | Statut | Déclarations | Hypothèses | Limites |
|---|---|---|---|---|
| Convergence autonome vers l'origine | D + RAC | `autSystem`, `tendsto_globalSol_rest` (via `IWS.AnnexD.tendsto_rest`) | `hlam`, `0 < p.β`, état de repos | Sur la variété de repos seulement |
| ω-limite = `{0}` | AN + DÉM | `IWS.Analysis.omegaLimit_curve_eq_singleton_of_tendsto` (`T2Space`, `NeBot`), `hasAutonomousOmega_rest` | idem | L'origine n'est **pas** qualifiée d'attracteur |
| Bassin de l'origine | DÉM | `basin_rest` | idem | Aucun bassin hors du repos |
| Illustration de G3 | DÉM + EX | `terminalResponse_basin_rest`, `obsEquiv_basin_rest` | idem ; toute classe `𝔅` | **Inclusion** de la variété de repos dans une classe d'équivalence, à résolution fixée ; pas de **caractérisation** de la classe |
| Garde-fou | EX | `not_obsEquiv_trace_rest` | `hlam`, `X 2 ≠ Y 2` | Ne requiert **pas** l'appartenance au repos ; exclut l'indiscernabilité pour toutes les lectures |

## 4. Hypothèses anciennes désormais satisfaites (HS)

| Hypothèse | Où | Satisfaite par | Portée |
|---|---|---|---|
| `hex` : existence d'une trajectoire autonome globale issue de `z₁` | `IWS.AnnexD.not_appropriated_of_transient` | `exists_autonomousTrajectory` (sous `hlam`, pour tout `z`) ; raccord `not_hasAutonomousOmega_of_ne` | Tout état de `ℝ³` |
| Non-vacuité de la lecture du bassin, « conditionnelle à O5d » | Dossier, O9b | `not_forall_hasAutonomousOmega`, `existsUnique_hasAutonomousOmega` | Élimination de la **vérité par vacuité** ; non la non-vacuité de l'ensemble ω-limite |

## 5. Affaiblissements d'hypothèses (AFF)

| Énoncé | Hypothèse du dossier ou de D | Hypothèse formalisée | Nature |
|---|---|---|---|
| Invariance de la variété de repos sous les transitions `Phi e` et sous `histMap` | `p.β ≠ 0` (dossier O13 ; `IWS.AnnexD.isForwardInvariant_rest`) | aucune hypothèse sur `β` (`Phi_mem_restManifold`, `histMap_mapsTo_restManifold`) | Dans D, `β ≠ 0` est liée à l'usage de la formule `restTrace` ; elle n'est pas nécessaire à l'invariance |

Vérification documentaire (`G11b_propositions.md`, § B6) : au tag `iws-notations-v1.0`,
`prop:D-repos-invariant` est énoncée pour toute intensité `g` **sans condition sur `β`** ; la
division par `β` n'intervient que dans la formule de la trace qui précède. L'affaiblissement porte
donc sur la **formalisation historique** de D (`β ≠ 0`), dont il étend la portée de démonstration ;
il ne renforce pas l'énoncé du manuscrit.

Précision : l'énoncé de D (`isForwardInvariant_rest`) porte sur les trajectoires d'un
`ContinuousSystem` quelconque de champ `field p`. Les énoncés de P3 portent sur les transitions
`Phi e` (durées finies, forçage constant) et leurs composées. D n'est pas modifié, et aucune
version sans `β ≠ 0` de `isForwardInvariant_rest` n'est revendiquée.

## 6. Hors périmètre (HP)

- O9d : lectures de chemin liées aux Kairos et au calendrier.
- G10b et l'instanciation hybride complète ; protocoles temporels arbitraires (seuls les
  protocoles abrupts `abruptProtocol g` sont raccordés).
- Caractérisation générale des attracteurs et des bassins ; bassins hors de la variété de repos.
- Verdicts effectifs d'appropriation.
- Continuité en l'état initial, continuité conjointe, inversibilité du flot, dissipation,
  convergence générale.
- Réserves de recherche géométrique.
