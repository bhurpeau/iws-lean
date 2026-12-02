# Annexe G — G11a : dossier de certification abstraite

Statut : **validé** (message « Validation G11a et certification abstraite définitive »).
La fusion dans `main` et le tag suivent la procédure du § 8 ; le résultat est consigné dans le
rapport de clôture. G10a n'est pas engagé.

Numérotation du programme :
- G1 à G9 : formalisation abstraite ;
- **G11a** : certification abstraite indépendante (ce dossier) ;
- G10a : étude de faisabilité, puis instanciation scalaire conditionnelle ;
- G11b : certification concrète éventuelle ;
- G10b : reporté à un programme indépendant.

## 1. Objet et état certifié

| Élément | Valeur |
|---|---|
| Branche | `annexe-g/formalisation` |
| État audité | commit `02db546` (G9), plus les fichiers G11a de ce dossier |
| Base | `main` = `ed3c5bd`, ancêtre direct de la branche : la fusion sera une **avance rapide** |
| Manuscrit | `Volume_I/Annexes/IWS_ANNEXE_G.tex`, dépôt IWS, tag `iws-notations-v1.0` = `6ec4905` (inchangé) |
| Toolchain | `leanprover/lean4:v4.36.0` (Lean commit `611c117`) |
| Mathlib | `v4.36.0` = `fc4f59e` (manifeste inchangé depuis `28b40a3`) |
| Autres dépendances | LeanForControl `21cb162`, doc-gen4 `v4.36.0`, checkdecls `3d42585` (inchangées) |

Commits de la formalisation, un par étape validée :

| Commit | Étape | Commit | Étape |
|---|---|---|---|
| `383f0eb` | G0, conception | `559a738` | G5, Nerode |
| `c5bba81` | G1, histoires | `1ad9987` | G6, monotonie |
| `6ac8939` | G2, exécutions, lectures | `76b19d8` | G7, système inverse |
| `d691737` | G3, équivalence | `065392e` | G8, profondeur |
| `bd74d6b` | G4, transport | `02db546` | G9, résumés |

## 2. Build intégral reproductible

- **Procédure.**
  - Suppression complète de `.lake/build` (artefacts du projet IWS). Les paquets `.lake/packages`
    restent épinglés par le manifeste.
  - Puis `lake build`.
- **Résultat.** Succès : **6670 tâches** en 2 min 03 s (horloge murale). Tous les modules
  `IWS.*` ont été recompilés depuis la source.
- **Avertissements.**
  - Aucun avertissement propre aux modules `IWS.AnnexG.*`.
  - Les seuls avertissements de ces modules sont ceux du « module system » de Lake (« consider
    adding `module` »), communs à tous les fichiers du projet et antérieurs à G.
  - Les autres avertissements concernent LeanForControl et des modules antérieurs, hors G.
- **Options.** Aucun `set_option` (`maxHeartbeats`, `maxRecDepth` ou autre) dans `IWS/AnnexG/`.

## 3. Audit exhaustif des déclarations et des axiomes

**Outil.** `scripts/AuditAnnexG.lean` (nouveau). Il parcourt **toutes** les constantes des dix
modules `IWS.AnnexG.*` et les classe en deux groupes :
- **déclarations source**, écrites à la main, privées comprises ;
- **constantes engendrées** : constructeurs, récurseurs, `noConfusion`, projections, `ctorIdx`,
  `congr_simp`, `ext_iff`, `injEq`, `sizeOf`, lemmes d'équation `eq_n`, auxiliaires internes,
  `ext` produit par `@[ext]` sur une structure.

Pour chacune, il imprime `collectAxioms`. Sortie complète : `audits/AuditAnnexG-lean-4.36.0.txt`.

**Décompte exact.**

| Étape | Module | Déclarations source | Rapporté en validation |
|---|---|---|---|
| G1 | `Histories` | 57 | 57 |
| G2 | `Executions`, `Readouts` | 12 + 22 = 34 | 34 |
| G3 | `Equivalence` | 25 | 25 |
| G4 | `PrefixTransport` | 21 | 21 |
| G5 | `Nerode` | 29 | 29 |
| G6 | `Monotonicity` | 7 | 7 |
| G7 | `InverseSystem` | **24** | 20 |
| G8 | `SeparationDepth` | **26** | 22 |
| G9 | `Summaries` | 19 | 19 |
| | **Total** | **242** | **234** |

**Réconciliation 242 / 234.** L'écart de 8 est entièrement documentaire. Aucun énoncé n'est
modifié.
- **G7 (+4).** `ObsLevel` (structure), l'instance `Preorder (ObsLevel 𝔅 R)`, `LevelQuotient` et
  `ObsLimit` figurent dans les tableaux du rapport G7, mais n'étaient pas comptés dans les « 20
  déclarations » auditées. Leurs axiomes sont désormais audités : `[]` pour la structure, et
  `[propext, Quot.sound]` ou moins pour les trois autres.
- **G8 (+4).** Les quatre auxiliaires **privés** des exemples (`exResp`, `exResp_one`,
  `exResp_of`, `exResp_sep`) étaient annoncés au § 1 du rapport G8, mais exclus du décompte des
  22 déclarations publiques.

**Composition des 242.** 192 théorèmes, 47 définitions (dont `abbrev` et instance), 3 structures
(`ExecModel`, `SplitExec`, `ObsLevel`) ; 4 déclarations privées. S'y ajoutent **111** constantes
engendrées, soit **353** constantes au total.

**Profils axiomatiques (déclarations source).**

| Axiomes | Nombre |
|---|---|
| aucun | 49 |
| `[propext]` | 8 |
| `[Quot.sound]` | 8 |
| `[propext, Quot.sound]` | 155 |
| `[propext, Classical.choice, Quot.sound]` | 22 |

Les constantes engendrées ont les mêmes profils, dont 2 avec `Classical.choice` (`sepDepth.eq_1`,
`summaryFactor.eq_1`).

**Contrôles négatifs.**
- Aucune déclaration `axiom` dans `IWS.AnnexG`.
- Aucun axiome hors de `{propext, Classical.choice, Quot.sound}`, et aucun `sorryAx`.
- La recherche textuelle de `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`,
  `extern`, `unsafe`, `partial` et `opaque` (mots entiers) dans `IWS/AnnexG/` ne renvoie rien.

**`Classical.choice` : 22 déclarations source, toutes déjà validées.**

| Étape | Déclarations | Provenance dans l'implémentation actuelle |
|---|---|---|
| G3 | `obsQuotientEquivRange` | `Setoid.quotientKerEquivRange` (choix d'un antécédent) |
| G8 | `sepDepth` et les 15 énoncés qui en dépendent ; `sepSet_eq_empty_iff`, `sepSet_empty` | treillis complet `ℝ≥0∞` (construit sur `ℝ`) ; élimination de la double négation sans égalité décidable sur `𝒴` |
| G9 | `summaryFactor`, `summaryFactor_spec`, `isSufficientSummary_iff_exists_factor` | `Setoid.quotientKerEquivRange` |

Leur indispensabilité logique n'est pas affirmée.

**Audit global du projet.** Le rejeu de `scripts/AuditAxioms.lean` donne **1131** théorèmes
audités, avec les mêmes axiomes et aucun `sorryAx`.
- Il y en a **905** hors `IWS.AnnexG`, nombre **inchangé**, vérifié séparément.
- Il y en a 226 dans `IWS.AnnexG`, selon le critère de ce script : constantes `theorem` non
  internes, lemmes engendrés `eq_n`, `injEq` et autres compris, privées exclues.
- Ce critère diffère du décompte par déclaration source ; les deux décomptes sont consignés.

## 4. Dépendances de modules et indépendance logique de la couche réponse

**Graphe d'imports (interne à G).**

```
Histories ← Executions ← Readouts ← PrefixTransport ← Nerode
Histories ← Equivalence ← PrefixTransport
Equivalence, Readouts ← Monotonicity ← InverseSystem, SeparationDepth, Summaries
```

Il n'y a pas de cycle. Le module `IWS.lean` importe les dix modules. Aucun module G n'importe un
module hors de G et de Mathlib.

**Indépendance logique.**
- **Ce qui est vérifié.** Pour chacune des 141 constantes des modules `Equivalence`,
  `Monotonicity`, `InverseSystem`, `SeparationDepth` et `Summaries`, le script calcule la
  **clôture transitive** des constantes `IWS.AnnexG` utilisées, dans le type et dans la valeur.
- **Constantes interdites dans cette clôture :**
  - toute constante d'`Executions`, de `PrefixTransport` ou de `Nerode` ;
  - toute constante de `Readouts`, sauf `Refines`, `Refines.refl` et `Refines.trans` ;
  - `histMap` et `contClass`, avec leurs lemmes.
- **Résultat : aucune.**
- **Conclusion.** La dépendance de **modules** (`Monotonicity` → `Readouts` → `Executions`) est
  purement technique. Aucun résultat de la couche réponse ne dépend **logiquement** de la couche
  dynamique.

**Tableau de portée.** Hors de `Histories`, seuls `PrefixTransport` (G4) et `Nerode` (G5)
mentionnent `contClass` ou `IsContinuationClosed`. Cela confirme que seule la congruence (et son
transport) utilise la stabilité par continuation.

## 5. Intégrité des certifications antérieures

| Contrôle | Résultat |
|---|---|
| Fichiers modifiés depuis `main` hors `IWS/AnnexG/`, `docs/AnnexG/` et fichiers G11a | `IWS.lean` seulement : **10 lignes d'import ajoutées**, aucune supprimée |
| Modules des annexes A, C, D, `Core`, `Analysis`, `Interop`, `Vendor` | inchangés |
| `lean-toolchain`, `lake-manifest.json`, `lakefile.toml` | inchangés |
| Copies `tex/` | inchangées |
| Tags `annex-a-certified-v4.33.1`, `annex-c-certified-v4.36.0`, `annex-d-certified-v4.36.0` | inchangés (`e1dcb10`, `a9b7fc1`, `e9fb1a6`) |
| Tag `iws-notations-v1.0` (dépôt IWS) | inchangé (`6ec4905`) |
| Audit ciblé historique (25 lignes de `audits/AuditAxioms-lean-4.36.0.txt`) | **rejoué à l'identique** |
| Audit LeanForControl (`scripts/AuditLeanForControl.lean`) | **rejoué à l'identique** (515 théorèmes) |
| Théorèmes hors `IWS.AnnexG` | 905, inchangé |
| Modules G modifiés après leur commit de validation | aucun : chaque module G n'est touché que par son propre commit |

**Anomalies.**
- Aucune anomalie mathématique ni technique, et aucun module validé n'est modifié.
- Seule anomalie : l'écart **documentaire** de décompte (§ 3), corrigé par ce dossier ; les
  rapports G7 et G8 ne sont pas réécrits.

## 6. Fichiers créés ou modifiés par G11a

| Fichier | Nature |
|---|---|
| `scripts/AuditAnnexG.lean` | Nouveau : audit exhaustif et contrôle de la couche réponse |
| `audits/AuditAnnexG-lean-4.36.0.txt` | Nouveau : sortie de l'audit (inventaire des 353 constantes) |
| `audits/AuditAxioms-lean-4.36.0.txt` | Section « Annexe G » **ajoutée** ; contenu antérieur intact |
| `README.md` | Introduction, section « Correspondance Annexe G ↔ Lean », addendum daté à la section des dépendances logiques |
| `docs/AnnexG/G11a_certification.md` | Ce dossier |
| `docs/AnnexG/G11a_correspondance.md` | Table exhaustive manuscrit ↔ Lean |
| `docs/AnnexG/G11a_propositions_manuscrit.md` | Propositions consolidées pour le manuscrit |

Aucun fichier `.lean` de `IWS/` n'est modifié par G11a.

## 7. Correspondance avec le manuscrit

La table exhaustive est `G11a_correspondance.md`. Elle compte neuf statuts :
- H, certifié conformément au manuscrit ;
- S1, certifié après correction S1 ;
- E, enrichissement ;
- PD, précision définitionnelle ;
- PR, précision rédactionnelle ;
- I, passage interprétatif non formalisé ;
- O, obligation d'instanciation ;
- R, réserve de recherche ;
- NC, non certifié.

Elle recense CE1 et CE2 avec leurs rôles logiques, distingue O1, O2, O2′, O3 et O4, et maintient
ouverts les quatre signalements documentaires.

**Point capital.** L'énoncé historique de `prop:G-congruence-nerode` pour une lecture de chemin
avec l'équivalence ordinaire est classé **NC** (réfuté par `CE2.not_congruence`). Il n'est
présenté comme certifié nulle part.

## 8. Proposition de tag et procédure de fusion

**Tag proposé.** `annex-g-abstract-certified-v4.36.0`. C'est le nom prévu au dossier G0, § 8.
- Il serait **annoté** et placé sur le commit de fusion dans `main`, c'est-à-dire sur le commit
  G11a de la branche, puisque la fusion est une avance rapide.
- Message proposé : « Annexe G, cadre abstrait (G1–G9) certifié : 242 déclarations, axiomes
  {propext, Classical.choice, Quot.sound}, écart S1 consigné (Nerode de chemin ordinaire non
  certifié), Lean/Mathlib v4.36.0 ».

**Procédure proposée.** Elle ne sera exécutée qu'après validation explicite.
1. Commit des fichiers G11a sur `annexe-g/formalisation`, puis push.
2. Vérifier que `main` n'a pas bougé : `git rev-parse main` = `ed3c5bd`.
3. Fusion par avance rapide seulement : `git checkout main`, puis
   `git merge --ff-only annexe-g/formalisation`. Aucun commit de fusion, aucune réécriture
   d'historique.
4. Contrôle post-fusion sur `main` :
   - `lake build` complet ;
   - `lake env lean scripts/AuditAnnexG.lean` et `scripts/AuditAxioms.lean` ;
   - comparaison des sorties avec `audits/`.
5. Créer le tag annoté `annex-g-abstract-certified-v4.36.0` sur `main`, puis pousser `main` et le
   tag.
6. Conserver la branche `annexe-g/formalisation`, pour la traçabilité des commits d'étape.
7. Ne pas toucher aux tags historiques ni au tag `iws-notations-v1.0` du dépôt IWS.

## 9. Ce qui reste hors de G11a

- **G10a** n'est pas engagé, ni son étude de faisabilité scalaire.
- Les réserves de recherche ne sont pas formalisées.
- Aucun nouveau résultat scientifique n'est ajouté pour compléter la certification.
- Aucun manuscrit n'est modifié : les propositions sont consolidées dans
  `G11a_propositions_manuscrit.md`.

## 10. Précisions de validation

- **Validé.** Les résultats de ce dossier, de `G11a_correspondance.md`,
  `G11a_propositions_manuscrit.md` et `audits/AuditAnnexG-lean-4.36.0.txt`, ainsi que le script
  `scripts/AuditAnnexG.lean` et son périmètre, et les mises à jour du README et de l'audit global.
- **Décompte définitif.** 242 déclarations écrites et 111 constantes engendrées, soit
  **353 constantes auditées** dans l'Annexe G.
  - Réconciliation avec le cumul historique de 234 : voir § 3. Les +4 de G7 sont les
    déclarations de type ; les +4 de G8 sont les auxiliaires privés.
  - Ce décompte est **distinct** du recensement global de `scripts/AuditAxioms.lean`, qui compte
    1131 théorèmes, dont 905 hors G et 226 dans G. Ce critère retient les théorèmes non internes,
    lemmes engendrés compris, et exclut les déclarations privées et les définitions.
- **Préservé.**
  - La correction S1, et le caractère réfuté, dans sa généralité, de l'énoncé historique de
    Nerode pour les lectures ordinaires de chemin.
  - La distinction logique entre CE1 et CE2.
  - Les enrichissements, les passages interprétatifs non certifiés et les obligations
    d'instanciation.
  - Les quatre signalements documentaires ouverts et les réserves de recherche.
  - Les 22 dépendances documentées à `Classical.choice`.
- **Aucune refactorisation** supplémentaire, et aucun module mathématique modifié.
