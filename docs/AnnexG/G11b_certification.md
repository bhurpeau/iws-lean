# Annexe G — G11b : dossier de certification de l'instanciation scalaire

Date : 4 décembre 2026. Statut : **validé** (message « Validation G11b et certification concrète
définitive »). La fusion dans `main` et le tag suivent la procédure du § 11 ; le résultat est
consigné dans le rapport de clôture `G11b_cloture.md`.

Documents associés :
- `G11b_correspondance.md` : table exhaustive des obligations O1 à O13 et des déclarations Lean ;
- `G11b_propositions.md` : propositions scientifiques et rédactionnelles issues de G10a ;
- `audits/AuditScalarCertification-lean-4.36.0.txt` : inventaire exhaustif des 308 constantes ;
- `audits/CompareAbstractAudit-G11b-lean-4.36.0.txt` : comparaison des inventaires abstraits.

## 1. Objet et état certifié

| Élément | Valeur |
|---|---|
| Branche | `annexe-g/g11b-certification`, créée depuis `annexe-g/g10a-palier3` = `bd13b96` |
| État audité | commit `bd13b96` (P3, clôture de G10a), plus les fichiers G11b de ce dossier |
| Base | `main` = `origin/main` = `15587e3`, ancêtre direct : la fusion sera une **avance rapide** |
| Périmètre | P1a, P1b, P2a, P2b, P3 (§ 9) |
| Manuscrit | dépôt IWS, tag `iws-notations-v1.0` = `6ec4905` (inchangé) |
| Toolchain | `leanprover/lean4:v4.36.0` ; Mathlib `v4.36.0` ; `lake-manifest.json` inchangé |

Commits de G10a, un par jalon validé, tous au-dessus de `15587e3` :

| Commit | Jalon | Commit | Jalon |
|---|---|---|---|
| `00c5fa9` | étude de faisabilité | `6bfc516` | P2a, existence globale, cocycle |
| `715a0ba` | P1a, existence à horizon fini | `e7fbd0a` | P2b, bassin, (O2′), appropriation |
| `b83b627` | P1b, modèle d'exécution | `bd13b96` | P3, variété de repos, illustration de G3 |

## 2. Build intégral reproductible

- **Procédure** : suppression complète de `.lake/build`, puis `lake build`. Les paquets
  `.lake/packages` restent épinglés par le manifeste.
- **Résultat** : succès, **6694 tâches**, 2 min 06 s (horloge murale). 6670 tâches en G11a ; les
  24 tâches supplémentaires proviennent des 12 modules nouveaux.
- **Avertissements** : dans les douze modules de G10a, seuls ceux du « module system » de Lake
  (`ODEExistence` et `OmegaLimitCurve` : imports Mathlib), communs au projet.
- **Options** : aucun `set_option` (`maxHeartbeats`, `maxRecDepth` ou autre) dans ces modules.

## 3. Audit exhaustif des douze modules

**Outil.** `scripts/AuditScalarCertification.lean` (**nouveau**). Il reprend le critère « engendré »
de `scripts/AuditAnnexG.lean`, complété de deux règles documentées dans son en-tête :
- les descripteurs de syntaxe produits par la notation locale `ℝ³` (`termℝ³`, auxiliaires
  `_aux_…`) ;
- les éliminateurs `ctorElim` et `ctorElimType` produits pour l'inductif `Episode`.

Aucun script historique, abstrait ou de G10a n'est modifié.

**Justification des deux règles.**
- **Descripteurs de notation.** `local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)`, répétée dans
  chaque module scalaire, produit trois constantes privées par module : le descripteur
  `«termℝ³»`, de type `Lean.ParserDescr`, et deux auxiliaires `_aux_…` (règle de macro et
  désexpanseur). Les auxiliaires étaient déjà engendrés selon le critère de G11a (préfixe `_`). Le
  descripteur ne l'était pas, faute de notation locale dans le cadre abstrait. Ces constantes ne
  portent aucun contenu mathématique et n'ont aucun axiome.
- **Éliminateurs de constructeurs.** Lean v4.36.0 produit, pour tout `inductive` à plusieurs
  constructeurs, les constantes `ctorElim` et `ctorElimType`. Le cadre abstrait ne contient que des
  structures, d'où l'absence de cette règle en G11a. Pour `Episode`, elles sont engendrées au même
  titre que `rec` ou `noConfusion`.
  En pratique, `Episode.ctorElim` était déjà engendrée selon le critère de G11a ; la règle ne
  change que le classement de `Episode.ctorElimType`, et couvre `ctorElim` par robustesse.
- Sans ces règles, le décompte donnerait 187 déclarations « écrites » : +1 pour
  `Episode.ctorElimType` et +8 pour les descripteurs `«termℝ³»`, un par module d'instance. Avec
  elles, il coïncide exactement avec le recensement par déclaration source des rapports.

**Décompte exact par module.**

| Jalon | Module | Écrites (privées) | Engendrées | Total | Rapporté |
|---|---|---|---|---|---|
| P1a | `Analysis.ODEExistence` | 18 | 1 | 19 | 18 |
| P1a | `ScalarInstance.Existence` | 16 (2) | 4 | 20 | 16 |
| P1b | `ScalarInstance.Transitions` | 34 | 34 | 68 | 34 |
| P1b | `ScalarInstance.ExecutionModel` | 29 | 64 | 93 | 29 |
| P1b | `ScalarInstance.Exposure` | 6 | 3 | 9 | 6 |
| P2a | `Analysis.ODEGlobal` | 4 | 0 | 4 | 4 |
| P2a | `ScalarInstance.GlobalFlow` | 14 | 6 | 20 | 14 |
| P2a | `ScalarInstance.Cocycle` | 10 | 4 | 14 | 10 |
| P2b | `Analysis.OmegaLimitCurve` | 5 (1) | 5 | 10 | 5 |
| P2b | `ScalarInstance.Basin` | 23 | 4 | 27 | 23 |
| P3 | `Analysis.OmegaLimitTendsto` | 1 | 0 | 1 | 1 |
| P3 | `ScalarInstance.Rest` | 18 | 5 | 23 | 18 |
| | **Total** | **178 (3)** | **130** | **308** | **178** |

Le décompte automatique coïncide **module par module** avec les rapports de validation : aucun
écart à réconcilier.

**Composition.** 178 écrites = 155 théorèmes + 20 définitions + 3 inductifs (`Episode`,
`Segment`, `Run`). 130 engendrées = 74 définitions, 49 théorèmes, 4 constructeurs, 3 récurseurs.

**Profils axiomatiques.**
- Déclarations écrites : **177** avec `[propext, Classical.choice, Quot.sound]` ; **1** sans
  axiome (`unit_curve_nonempty_iff`, privée).
- Constantes engendrées : 101 avec les trois axiomes, 25 sans axiome, 4 avec `[propext]`.

**`Classical.choice` : 177 des 178 déclarations écrites.** Deux origines sont à distinguer.
- **Dépendance héritée de Mathlib** (cause commune, structurelle) : la construction des réels
  (complétion de Cauchy), l'ordre et les normes de `EuclideanSpace ℝ (Fin 3)`, `Real.tanh`, les
  dérivées, `IsIntegralCurveOn`, Picard-Lindelöf, Grönwall et les ensembles ω-limites dépendent
  tous de `Classical.choice`. Toute déclaration qui mentionne un réel en hérite, y compris les
  définitions ; seule `unit_curve_nonempty_iff`, sans réel, y échappe.
- **Utilisations explicites dans le code de G10a** :
  - `Classical.choose` dans les définitions `sol` (`Transitions`) et `globalSol` (`GlobalFlow`), qui
    choisissent une solution ; l'unicité (`Solves.eqOn`, `eqOn_Ici_field`) rend le choix
    indifférent pour toutes les valeurs utilisées ;
  - la tactique `choose` dans `exists_isIntegralCurveOn_Ici_of_forall_Icc` (`ODEGlobal`), pour la
    famille de solutions sur les horizons `[a, a + n]` ;
  - le raisonnement par cas `by_cases hβ : q.β = 0` (`Rest`, `exists_restTrace_solution`), sur une
    égalité réelle non décidable ;
  - le raisonnement par l'absurde `by_contra` (`OmegaLimitTendsto`), dans un lemme générique.

Ces utilisations explicites ne changent pas le profil axiomatique, déjà imposé par la dépendance
héritée. L'indispensabilité logique du choix n'est pas affirmée. La liste intégrale figure dans la
sortie de l'audit.

**Contrôles négatifs.**
- Aucune déclaration `axiom` ; aucun axiome hors de `{propext, Classical.choice, Quot.sound}` ;
  aucun `sorryAx`.
- La recherche textuelle de `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`,
  `extern`, `unsafe`, `partial` et `opaque` (mots entiers) dans les douze fichiers ne renvoie rien.

**Non-circularité.** Aucun module `IWS.*` extérieur aux douze modules n'importe l'un d'eux, à
l'exception du point d'entrée `IWS.lean`. En particulier, ni D ni le cadre abstrait de G ne
dépendent de l'instanciation.

**Réutilisation de C et de D.** Le champ `field` et les paramètres `ScalarParams` proviennent de
l'annexe C (`IWS.AnnexC`, `ScalarSystem.lean`). Les résultats réutilisés de D sont identifiés
séparément : les déclarations écrites utilisent directement 14 constantes de D :
`HasAutonomousOmega`,
`IsAppropriated`, `IsExposure`, `abruptProtocol`, `protocolField`, `locallyLipschitz_field`,
`not_appropriated_of_transient`, `restTrace`, `restTrace_start`, `restState` (et son auxiliaire
`_proof_1`), `hasDerivAt_restTrace`, `hasDerivAt_restState`, `tendsto_rest`. La liste exacte est en
fin de sortie de l'audit. `field` et `ScalarParams` ne sont pas comptés parmi ces 14.

## 4. Audit abstrait : comparaison des inventaires normalisés

**Procédure.** `scripts/AuditAnnexG.lean` (non modifié) est rejoué sur l'état certifié. Sa sortie
brute est comparée à l'inventaire archivé `audits/AuditAnnexG-lean-4.36.0.txt` (G11a) par
`scripts/compare_abstract_audit.py` (**nouveau**). Les deux sources sont ramenées à un ensemble de
quintuplets (module, nature, nom, engendrée, axiomes triés), comparés **constante par constante**,
et non par les seuls totaux.

**Résultat.**
- 353 constantes de part et d'autre, soit 242 écrites et 111 engendrées.
- **Différences de contenu : aucune.** La couche réponse compte 141 constantes, sans dépendance
  dynamique.
- **Différences de format : 4**, qui ne tiennent qu'à deux conventions éditoriales de l'archive :
  - (F1) l'archive étiquette `structure` ce que le script imprime `inductive` (`ExecModel`,
    `SplitExec`, `ObsLevel`) ;
  - (F2) l'archive omet la marque `[private]` de la constante engendrée `exResp.eq_1`.
  Le comparateur ne neutralise que ces deux conventions et les liste à part.

## 5. Audits historiques et LeanForControl

| Contrôle | Résultat |
|---|---|
| 25 lignes d'audit ciblé de `audits/AuditAxioms-lean-4.36.0.txt` (A, C, D) | Rejouées par `#print axioms` : **identiques** |
| `scripts/AuditLeanForControl.lean` | **Identique** à l'archive : 515 théorèmes, deux signatures inchangées |
| `scripts/AuditScalarInstance.lean` (G10a) | Sortie brute **identique** à l'archive (308 constantes, 204 théorèmes) |
| `scripts/AuditAxioms.lean` (global) | 1320 théorèmes, axiomes `{propext, Classical.choice, Quot.sound}`, aucun `sorryAx` |

## 6. Intégrité des certifications antérieures

| Contrôle | Résultat |
|---|---|
| Diff `main..bd13b96` | 21 fichiers : 20 **ajoutés**, 1 modifié (`IWS.lean`, **12 imports ajoutés**, aucun supprimé) |
| Modules A, C, D, `Core`, `Interop`, `Vendor`, cadre abstrait `IWS/AnnexG/*.lean`, autres modules `Analysis` | inchangés |
| `lean-toolchain`, `lake-manifest.json`, `lakefile.toml`, copies `tex/` | inchangés |
| Scripts et sorties d'audit historiques et abstraits | scripts inchangés ; `AuditAxioms-lean-4.36.0.txt` : section G11b **ajoutée** (contenu antérieur intact) |
| Modules de G10a modifiés après leur commit de validation | aucun : chaque fichier n'est touché que par son propre commit |
| `main` = `origin/main` | `15587e3` |
| Tags `annex-a-certified-v4.33.1`, `annex-c-certified-v4.36.0`, `annex-d-certified-v4.36.0`, `annex-g-abstract-certified-v4.36.0` | inchangés (`e1dcb10`, `a9b7fc1`, `e9fb1a6`, `874fbc1`) |
| Tag `annex-a-certified-v4.33.1` sur le dépôt distant | toujours **non publié**, comme constaté en G11a ; non poussé |
| Tag `iws-notations-v1.0` (dépôt IWS) | inchangé (`6ec4905`) |

## 7. Réconciliation des décomptes

Les unités de comptage sont distinctes et ne s'additionnent pas entre elles.

| Unité | Valeur | Source |
|---|---|---|
| Déclarations écrites de G10a | **178** | `AuditScalarCertification` ; = 34 (P1a) + 69 (P1b) + 28 (P2a) + 28 (P2b) + 19 (P3) |
| Constantes auditées de G10a (écrites et engendrées) | **308** = 178 + 130 | `AuditScalarCertification`, `AuditScalarInstance` |
| Objets `theorem` de G10a | **204** = 155 écrits + 49 engendrés | idem |
| Théorèmes de G10a, critère global | **189** = 204 − 15 internes (3 théorèmes écrits privés, 12 auxiliaires `_proof_n`, `_simp_n`) | `AuditAxioms` |
| Théorèmes de l'audit global | **1320** = 905 (hors G) + 226 (G abstrait) + 189 (G10a) | `AuditAxioms` |
| Déclarations écrites du cadre abstrait G1–G9 | **242** | `AuditAnnexG` (G11a) |
| Déclarations écrites cumulées G1–G9 et G10a | **420** = 242 + 178 | — |
| Constantes de G (abstrait et instance) | 661 = 353 + 308 | — |

## 8. Contributions nouvelles à l'analyse du système de D

Ces résultats portent sur le système réduit forcé de D (champ `field`, paramètres `ScalarParams`,
définis en C). Ils sont établis
dans les modules de G10a, sans modification de D. Hypothèse commune : `0 ≤ λ`.

| Contribution | Déclarations | Portée exacte |
|---|---|---|
| Existence et unicité sur tout horizon fini | `exists_isIntegralCurveOn_field`, `existsUnique_isIntegralCurveOn_field` (P1a) | Forçage constant, intervalle `[a, b]` quelconque, tout état initial ; aucune hypothèse de signe sur les autres paramètres |
| Existence et unicité globales | `existsUnique_isIntegralCurveOn_field_Ici`, `globalSol` (P2a) | Sur `[a, +∞)` |
| Semi-flot algébrique et cocycle | `flow`, `flow_add`, `Phi_eq_flow`, `Phi_act_add`, `Phi_delay_add` (P2a) | Identités algébriques seulement |
| Raccord avec les expositions abruptes | `isExposure_iff_eq_Phi`, `exists_isExposure` (P1b) | Protocoles abrupts `abruptProtocol g`, durée `T ≥ 0` |
| Élimination de la vacuité de `HasAutonomousOmega` | `existsUnique_hasAutonomousOmega`, `not_forall_hasAutonomousOmega` (P2b) | L'ensemble `A` est unique ; sa non-vacuité n'est pas établie |
| Hypothèse `hex` de `not_appropriated_of_transient` satisfaite | `exists_autonomousTrajectory`, `not_hasAutonomousOmega_of_ne` (P2b) | Pour tout état de `ℝ³` |
| Invariance de la variété de repos pour tout `β` | `Phi_mem_restManifold`, `histMap_mapsTo_restManifold` (P3) | Sous les transitions et les histoires finies ; l'énoncé `isForwardInvariant_rest` de D (`β ≠ 0`) est inchangé |

**Propriétés non attribuées.** Aucun de ces résultats n'établit :
- la continuité en l'état initial, ni la continuité conjointe en `(t, z)` ;
- l'inversibilité du flot ;
- une dissipation ou une bornitude uniforme en temps ;
- une convergence générale, hors de la variété de repos avec `β > 0` ;
- la non-vacuité générale des ensembles ω-limites, ou leur caractère d'attracteur.

## 9. Périmètre de la certification

**Couvert** : P1a, P1b, P2a, P2b et P3, soit les douze modules du § 3 et leurs énoncés, avec les
hypothèses exactes de `G11b_correspondance.md`.

**Exclusions explicites.**
- G10b et l'instanciation hybride complète.
- Les protocoles temporels arbitraires : seuls les protocoles abrupts sont raccordés.
- Les lectures de chemin liées aux Kairos (O9d).
- La caractérisation générale des attracteurs et des bassins, y compris hors de la variété de repos.
- Les verdicts effectifs d'appropriation.
- Les réserves de recherche géométrique, ainsi que celles de G11a.

## 10. Fichiers créés ou modifiés par G11b

| Fichier | Nature |
|---|---|
| `scripts/AuditScalarCertification.lean` | Nouveau : audit exhaustif, décomptes, non-circularité, usage de D |
| `scripts/compare_abstract_audit.py` | Nouveau : comparaison des inventaires abstraits, contenu et format séparés |
| `audits/AuditScalarCertification-lean-4.36.0.txt` | Nouveau : sortie de l'audit, avec les 308 constantes |
| `audits/CompareAbstractAudit-G11b-lean-4.36.0.txt` | Nouveau : sortie de la comparaison |
| `audits/AuditAxioms-lean-4.36.0.txt` | Section « instanciation scalaire (G11b) » **ajoutée** ; contenu antérieur intact |
| `README.md` | Introduction mise à jour ; section « Instanciation scalaire de l'Annexe G ↔ Lean » ; addendum daté aux dépendances logiques |
| `docs/AnnexG/G11b_certification.md` | Ce dossier |
| `docs/AnnexG/G11b_correspondance.md` | Table des obligations |
| `docs/AnnexG/G11b_propositions.md` | Propositions issues de G10a |

Aucun fichier `.lean` de `IWS/` n'est modifié par G11b, ni aucun manuscrit ou copie `tex/`.

## 11. Proposition de tag et procédure de fusion

**Tag proposé** : `annex-g-scalar-instance-certified-v4.36.0`, **annoté**, placé sur le commit
G11b intégré à `main`. Message proposé :

> Annexe G, instanciation scalaire (G10a : P1a, P1b, P2a, P2b, P3) certifiée : 178 déclarations
> écrites (308 constantes), axiomes {propext, Classical.choice, Quot.sound}, Lean/Mathlib
> v4.36.0. Couvre l'existence et l'unicité à horizon fini et globale, le semi-flot algébrique, le
> modèle d'exécution, la lecture du bassin et (O2′), le raccord avec l'exposition et
> l'appropriation abruptes de D, et la variété de repos. Exclut G10b, les protocoles arbitraires,
> les lectures de Kairos, la caractérisation des attracteurs et des bassins, et tout verdict
> effectif d'appropriation.

**Procédure proposée.** Elle ne sera exécutée qu'après validation explicite.
1. Commit des fichiers G11b sur `annexe-g/g11b-certification`, puis push de cette branche.
2. `git fetch --prune --tags` ; vérifier que `main` = `origin/main` = `15587e3` et que `15587e3` est
   ancêtre de la branche (`git merge-base --is-ancestor`).
3. Fusion par avance rapide seulement : `git checkout main`, puis
   `git merge --ff-only annexe-g/g11b-certification`. En cas de refus, s'arrêter et signaler,
   sans rebase ni commit de fusion.
4. Contrôles sur `main`, avant tout tag :
   - suppression de `.lake/build`, puis `lake build` complet ;
   - `scripts/AuditScalarCertification.lean`, `scripts/AuditScalarInstance.lean`,
     `scripts/AuditAnnexG.lean` (avec `compare_abstract_audit.py`), `scripts/AuditAxioms.lean`,
     `scripts/AuditLeanForControl.lean` et les 25 audits ciblés ;
   - comparaison des sorties avec `audits/` ;
   - contrôle des jetons interdits et des tags existants.
5. Seulement si tout est conforme : créer le tag annoté sur `main`, puis pousser `main` et ce seul
   tag (`git push origin main refs/tags/annex-g-scalar-instance-certified-v4.36.0`).
6. Conserver les branches `annexe-g/g10a-*` et `annexe-g/g11b-certification`.
7. Ne déplacer aucun tag existant. Ne pas publier ni modifier `annex-a-certified-v4.33.1`. Ne pas
   toucher au tag `iws-notations-v1.0` du dépôt IWS.
8. Consigner le résultat dans un rapport de clôture commité au-dessus du commit certifié, comme
   pour G11a.

## 12. Anomalies et difficultés

- **Mathématiques** : aucune anomalie.
- **Techniques**, sans effet sur le contenu :
  - le critère « engendré » de G11a ne couvrait ni `ctorElim(Type)`, propres aux inductifs
    (absents du cadre abstrait), ni les descripteurs de notation. Les deux règles ajoutées le sont
    dans un script **nouveau** ;
  - les quatre différences de format de l'archive G11a (§ 4).
- **Documentaire** : l'introduction du README indiquait encore la certification abstraite comme
  « soumise à validation ». Elle est mise à jour (§ 10).

## 13. Précisions de validation

- **Validé** : ce dossier, `G11b_correspondance.md`, `G11b_propositions.md`, les scripts
  `AuditScalarCertification.lean` et `compare_abstract_audit.py`, les mises à jour du README et de
  l'audit archivé global ; les deux règles de classification (§ 3), avec leur justification.
- **Décomptes définitifs**, en unités distinctes (§ 7) : 178 déclarations écrites, dont 3 privées ;
  130 constantes engendrées ; 308 constantes auditées ; 204 objets `theorem`, dont 155 écrits et
  49 engendrés ; 189 théorèmes selon le critère de l'audit global ; 1320 théorèmes dans l'audit
  global ; 420 déclarations écrites cumulées pour G1–G9 et G10a.
- **Comparaison abstraite** : validée constante par constante. Les quatre écarts de format sont
  propres à l'archive G11a, qui **n'est pas réécrite**.
- **`Classical.choice`** : les 177 dépendances sont validées dans leur contexte analytique, avec la
  distinction du § 3 entre dépendance héritée et utilisations explicites.
- **B6** : vérifié au tag `iws-notations-v1.0` (`G11b_propositions.md`, § B6). C'est un
  affaiblissement d'hypothèse de la formalisation historique de D et une extension de la portée de
  sa démonstration, et non un renforcement de l'énoncé du manuscrit.
- **Préservé** : les huit statuts de la table, la correction S1, les quatre signalements
  documentaires ouverts, toutes les exclusions du § 9, les certifications historiques et abstraite.
  Aucun nouveau programme mathématique n'est engagé.
