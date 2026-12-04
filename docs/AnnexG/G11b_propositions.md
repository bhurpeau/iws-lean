# Annexe G — G11b : propositions scientifiques et rédactionnelles issues de G10a

Statut : **propositions**, soumises à l'auteur ; validées dans leur principe avec G11b (message « Validation G11b et certification concrète définitive »), B6 après vérification documentaire (§ B6).
**Aucun manuscrit n'est modifié**, ni aucune copie `tex/`. Le tag `iws-notations-v1.0` (dépôt IWS,
`6ec4905`) est préservé.

Ce dossier est **distinct** de `G11a_propositions_manuscrit.md`, qui reste inchangé et fait
toujours foi pour le cadre abstrait. Sont préservés en l'état :
- la correction **S1** (`S1_proposition_correction.md`, révision 2) et les propositions N1 à N5 ;
- les enrichissements E1 à E6 et les précisions C1 à C8 et D1 à D4 de G11a ;
- les **quatre signalements documentaires ouverts** : COL-RESP-03, R-G0-23, COL-EQ-01, R-G0-17.
  G10a n'en résout aucun.

Les identifiants O1 à O13 renvoient au tableau des obligations de `G10a_faisabilite.md` ; ils ne
sont pas les conditions (O1) à (O4) du manuscrit (voir `G11b_correspondance.md`, § 0).

## Catégories

| Catégorie | Sens | Adoption |
|---|---|---|
| **A. Correction nécessaire** | Sans elle, le manuscrit contient un énoncé faux | Requise |
| **B. Enrichissement analytique** | Résultat nouveau, certifié, non énoncé par le manuscrit | Au choix de l'auteur |
| **C. Précision rédactionnelle** | Clarifie la portée d'un énoncé juste, sans contenu nouveau | Recommandée |

## A. Corrections nécessaires

**Aucune.** G10a n'a mis en évidence aucun énoncé faux du manuscrit. En particulier :
- l'absence de démonstration de l'exécutabilité concrète (existence des transitions sous forçage
  constant) est une **insuffisance de démonstration**, comblée sans hypothèse supplémentaire, et
  non une erreur ;
- l'échec de (O2′) pour une lecture d'état générale (`not_forall_readout_delay_eq`) ne contredit
  pas le manuscrit, qui conditionne (O2′) à l'atteinte d'un **régime terminal déclaré** (l. 278–279).

## B. Enrichissements analytiques (au choix de l'auteur)

| # | Lieu proposé | Contenu | Lean | Limites à conserver |
|---|---|---|---|---|
| B1 | Annexe D, système réduit forcé | Existence et unicité des solutions sous forçage constant sur **tout intervalle fini**, depuis tout état, pour `0 ≤ λ`, sans hypothèse de signe sur les autres paramètres | `exists_isIntegralCurveOn_field`, `existsUnique_isIntegralCurveOn_field` | Borne a priori à horizon fini ; pas de borne uniforme |
| B2 | idem | Existence et unicité **globales** sur `[a, +∞)` | `existsUnique_isIntegralCurveOn_field_Ici`, `globalSol` | Pas de bornitude, de dissipation ni de convergence générale |
| B3 | idem | Semi-flot **algébrique** et cocycle des épisodes | `flow_add`, `Phi_act_add`, `Phi_delay_add` | Pas de continuité en l'état initial ni conjointe ; inversibilité non étudiée |
| B4 | Annexe D, `def:D-appropriation` | Toute exposition abrupte de durée `T ≥ 0` existe, est unique et aboutit à la transition `Phi (act g T)` | `isExposure_iff_eq_Phi`, `exists_isExposure` | Expositions abruptes seulement |
| B5 | idem | La définition de l'appropriation n'est pas vide de sens : `HasAutonomousOmega p z A` détermine `A` de façon unique, et l'hypothèse d'existence `hex` de `not_appropriated_of_transient` est satisfaite pour tout état | `existsUnique_hasAutonomousOmega`, `not_forall_hasAutonomousOmega`, `not_hasAutonomousOmega_of_ne` | Non-vacuité de `A` non établie ; `A` non qualifié d'attracteur |
| B6 | Formalisation Lean de D (`RestInvariance.lean`), **non** le manuscrit | Invariance de la variété de repos sous les transitions et les histoires finies, **pour tout `β`**. Affaiblissement d'hypothèse de la formalisation historique (`β ≠ 0`) et extension de la portée de la démonstration ; l'énoncé du manuscrit, déjà général, n'est pas renforcé | `Phi_mem_restManifold`, `histMap_mapsTo_restManifold` | Porte sur les transitions `Phi e` ; `isForwardInvariant_rest` de D reste inchangé, sous `β ≠ 0`. Voir § B6 |
| B7 | Annexe G, `annexe-histoires-observation` | Exemple calculable de lecture du bassin : sur la variété de repos, `β > 0`, l'ensemble ω-limite est `{0}` et deux états de repos sont équivalents pour cette lecture, sur toute classe d'histoires | `hasAutonomousOmega_rest`, `obsEquiv_basin_rest`, `not_obsEquiv_trace_rest` | Inclusion dans une classe, non caractérisation ; résolution fixée ; l'origine n'est pas qualifiée d'attracteur |

### § B6 — Vérification documentaire

Source : `Volume_I/Annexes/IWS_ANNEXE_D.tex` du dépôt IWS au tag `iws-notations-v1.0` (`6ec4905`),
section `annexe-resistance-repos-invariant` (l. 122–202).

1. **Portée de l'énoncé du manuscrit.** `prop:D-repos-invariant` énonce l'invariance de
   `{x = 0, v = 0}` « pour toute intensité `g` », **sans condition sur `β`**. Aucune hypothèse
   globale sur le signe ou la non-nullité de `β` n'est posée dans les sections qui précèdent
   (objet, système forcé réduit). L'hypothèse `θ > 0` du § « Système forcé réduit » ne porte que sur
   le voisinage de la branche étudiée et n'intervient pas ici.
2. **Argument du manuscrit.** L'invariance y est obtenue par `ẋ = 0`, `v̇ = 0` sur l'ensemble et
   par unicité, sans usage de `β`. La division par `β` n'intervient **qu'ensuite**, dans la
   formule explicite de la trace et sa limite `gw/β`, qui précèdent l'encadré de la proposition.
   Ces deux passages sont ceux qui requièrent `β ≠ 0`, puis `β > 0` pour la limite.
3. **Démonstration historique dans Lean.** `IWS.AnnexD.isForwardInvariant_rest` suppose
   `β ≠ 0`, parce qu'elle passe par `eq_restState_of_isTrajectoryOn`, c'est-à-dire par la formule
   `restTrace`. Cette hypothèse est donc propre au chemin de démonstration formalisé, et non à
   l'énoncé du manuscrit.
4. **Démonstration de P3.** `Phi_mem_restManifold` et `histMap_mapsTo_restManifold` établissent
   l'invariance sous les transitions et les histoires finies **pour tout `β`**, en résolvant
   `θ̇ = u − βθ` selon que `β = 0` (droite `θ₀ + ut`) ou `β ≠ 0` (`restTrace`).

**Qualification.** B6 est un **affaiblissement d'hypothèse de la formalisation historique** et une
**extension de la portée de la démonstration** formalisée. Ce n'est **pas** un renforcement de
l'énoncé du manuscrit, dont la portée déclarée est déjà générale en `β`. Aucune modification du
manuscrit n'est proposée à ce titre. D n'est pas modifié.

Note : la copie historique `tex/IWS_ANNEXE_D.tex` (instantané antérieur à l'harmonisation, en
anglais) contient la même proposition, également sans condition sur `β`.

## C. Précisions rédactionnelles (recommandées)

| # | Passage | Proposition | Appui |
|---|---|---|---|
| C9 | (O2′), l. 278–279 | Préciser, pour chaque lecture terminale, le **régime terminal déclaré** `𝒯` : `𝒯 = ℝ³` convient pour la lecture du bassin ; pour une lecture d'état, les équilibres autonomes forment un régime **suffisant**, ni nécessaire ni maximal | `basin_Phi_delay`, `readout_Phi_delay_of_equilibrium`, `not_forall_readout_delay_eq` |
| C10 | Lecture binaire « repos ou appropriation », l. 293–296 | Indiquer que la lecture est une fonction de l'**état terminal** atteint en temps fini, dont la **valeur** est asymptotique, et qu'elle est **relative** à l'ensemble de référence déclaré | `basin`, `terminalResponse_basin_mul_delay` |
| C11 | idem, et annexe D | Distinguer quatre propriétés : existence d'une trajectoire globale ; élimination de la vérité par vacuité de la lecture du bassin ; non-vacuité de l'ensemble ω-limite ; qualification de cet ensemble comme attracteur. Seules les deux premières sont établies en général | `exists_autonomousTrajectory`, `not_forall_hasAutonomousOmega` |
| C12 | Verdict d'appropriation | Conserver explicitement la condition sur le bassin initial et la référence `A₀` ; le raccord établi ne fournit **aucun verdict effectif** | `isAppropriated_abrupt_iff` |
| C13 | Alphabet des épisodes | Un épisode actif d'intensité nulle est admis comme lettre distincte du délai, de même transition et d'exécution distincte (décision D-06 du dossier de faisabilité) | `Phi_act_zero`, `exec_act_zero_ne_exec_delay` |
| C14 | Exécutions concrètes | Distinguer la représentation **segmentée** d'une exécution de la trajectoire physique : deux exécutions segmentées distinctes peuvent avoir le même état terminal | `exec_act_split_ne`, `histMap_act_add` |

C13 et C14 reprennent des décisions déjà validées en G10a ; elles sont consignées ici pour que le
manuscrit puisse les refléter.

## Ce qui n'est pas proposé

- Aucune caractérisation des attracteurs ni des bassins hors de la variété de repos.
- Aucun verdict effectif d'appropriation.
- Aucune lecture de chemin liée aux Kairos (O9d hors périmètre).
- Rien au titre de G10b, de l'instanciation hybride complète ou des protocoles temporels
  arbitraires.
- Aucune modification fondée sur les réserves de recherche, géométriques ou de G11a.
- Aucune résolution des quatre signalements documentaires ouverts.
