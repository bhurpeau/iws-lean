# Annexe L — L4 : dossier de certification de la couche abstraite

- **Date** : 5 décembre 2026.
- **Branche** : `annexe-l/l4`, issue de L3 (`5fd4798`, poussé sur `annexe-l/l3`).
- **Statut** : **validé** (message « Annexe L — Validation définitive de L4 et publication ») :
  dossier, décomptes définitifs, contrôles d'intégrité et de non-régression, écarts de format
  G11a et G11b, écart de contexte `CIRC` de HK5. O-L-can est requalifié en **PR-L-can**. Fusion et
  tag selon le § 11 ; résultat consigné dans `L4_cloture.md`.
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_L.tex` du dépôt IWS au tag `iws-notations-v1.0`
  (`6ec4905`).

**Décomptes définitifs (validés)** :

| Objet | Nombre |
|---|---|
| Déclarations écrites (aucune privée) | 157 : 127 théorèmes, 29 définitions, 1 inductif (`Gauge`) |
| Constantes engendrées | 65, dont 33 internes |
| Constantes exhaustivement auditées | 222 |
| Critère ciblé | 189 |
| Critère global (théorèmes) | 150 |
| Audit global IWS | 1770 |

Documents associés :
- `L4_correspondance.md` : table exhaustive manuscrit ↔ Lean, avec statuts ;
- `L4_propositions.md` : dossier consolidé des corrections, précisions et enrichissements ;
- `audits/AuditLCertification-lean-4.36.0.txt` : inventaire exhaustif des 222 constantes, avec
  décomptes, profils, contrôles négatifs, imports et attribution ;
- `audits/CompareL4-lean-4.36.0.txt` : comparaisons normalisées de tous les audits rejoués.

## 1. Objet et état certifié

| Élément | Valeur |
|---|---|
| Branche | `annexe-l/l4`, créée depuis `annexe-l/l3` = `5fd4798` (L3 validé) |
| État audité | `5fd4798` plus les fichiers L4 de ce dossier ; aucun fichier `.lean` de `IWS/` modifié par L4 |
| Base | `main` = `origin/main` = `55da2d3`, ancêtre de `5fd4798` : la fusion sera une **avance rapide** |
| Périmètre | L1, L2, L3 : 4 modules (`IWS.AnnexL.Depth`, `Geometry`, `Invariance`, `Toy`) |
| Manuscrit | dépôt IWS, tag `iws-notations-v1.0` = `6ec4905`. Le `HEAD` du dépôt IWS (`a129eb6`) a `IWS_ANNEXE_L.tex` et `IWS_ANNEXE_G.tex` identiques au tag. Arbre de travail propre |
| Toolchain | `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`. `lean-toolchain` et `lake-manifest.json` identiques à `main` |

Commits du programme, un par jalon validé, linéaires au-dessus de `55da2d3` :

| Commit | Jalon |
|---|---|
| `c9f3b75` | L0, conception, propositions et prototype |
| `c81a86c` | L1, profondeur et filtration |
| `0c15cd9` | L2, géométrie ultramétrique |
| `5fd4798` | L3, invariance, monotonie, regraduation et modèles jouets |

`git diff main..5fd4798` ne touche que :
- `IWS/AnnexL/*.lean` (4 fichiers nouveaux) ;
- `IWS.lean` (+4 imports, sans autre ligne modifiée) ;
- `docs/AnnexL/` ;
- `scripts/AuditL1.lean` à `AuditL3.lean` et leurs archives `audits/AuditL1` à `AuditL3`.

Chaque module n'est touché que par le commit de son jalon. `IWS.lean` reçoit les imports de
chaque jalon dans le commit de ce jalon (`c81a86c`, `0c15cd9`, `5fd4798`).

## 2. Build intégral reproductible

- **Procédure** : suppression complète de `.lake/build`, puis `lake build`. Les paquets
  `.lake/packages` restent épinglés par le manifeste.
- **Résultat** : succès, **6750 tâches**, 131 s (horloge murale). Il y en avait 6740 en HK5 ; les
  10 tâches supplémentaires sont liées aux 4 modules L.
- **Avertissements** dans les modules L : seulement ceux du « module system » de Lake, pour les
  imports Mathlib de `Depth` et `Geometry`, communs au projet. `Invariance` et `Toy` n'en ont
  aucun.
- **Options** : aucun `set_option` dans les modules L. Un seul attribut de linter, local :
  `@[nolint unusedArguments]` sur le synonyme `SepSpace` (paramètres fantômes voulus).
- **Jetons interdits** (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`,
  `unsafe`, `opaque`) : aucun dans `IWS/AnnexL/`.

## 3. Audit exhaustif des 4 modules

**Script nouveau** : `scripts/AuditLCertification.lean`, en lecture seule. Il reprend la
méthodologie de `scripts/AuditHKCertification.lean`, qui n'est pas modifié. Sortie archivée :
`audits/AuditLCertification-lean-4.36.0.txt`.

### 3.1 Catégories distinguées

- **Écrites** : déclarations du source, `instance` comprises. Les instances `IsUltrametricDist`
  sont des objets `theorem` (classe à valeurs dans `Prop`) ; l'instance `PseudoMetricSpace` est
  une `def`.
- **Privées** : aucune.
- **Engendrées** : critère de G11b plus la règle `match_n.splitter` de HK5, recopié **à
  l'identique**. Aucun `splitter` n'apparaît dans L. Sont engendrés :
  - les lemmes d'équation `eq_1` ;
  - les constantes de la structure `Gauge` : constructeur, récurseur, projections `toFun`,
    `strictAnti`, `map_top`, `injEq`, `noConfusion`, etc. ;
  - les auxiliaires `_proof_n`, `_simp_n` et `_sizeOf`.
- **Internes** (`Name.isInternal`) : 33 engendrées (`_proof_n`, `_simp_1_n`, `_sizeOf_*`,
  `_flat_ctor`). Elles sont exclues des critères ciblé et global, mais **restent dans
  l'inventaire**.
- **Objets `theorem`** : 127 écrits et 23 engendrés non internes, soit les 150 du critère global.
- **Critère ciblé** : constantes non `isInternal`, critère des scripts `AuditL1` à `AuditL3`.
- **Critère global** : objets `theorem` non `isInternal`, critère de `scripts/AuditAxioms.lean`.

### 3.2 Décomptes par module

| Jalon | Module | Écrites (thm / def / ind) | Engendrées (dont internes) | Total | Ciblé | Global |
|---|---|---|---|---|---|---|
| L1 | `Depth` | 31 (28 / 3 / 0) | 3 (1) | 34 | 33 | 30 |
| L2 | `Geometry` | 50 (40 / 9 / 1) | 40 (22) | 90 | 68 | 49 |
| L3 | `Invariance` | 37 (31 / 6 / 0) | 3 (2) | 40 | 38 | 32 |
| L3 | `Toy` | 39 (28 / 11 / 0) | 19 (8) | 58 | 50 | 39 |
| | **Total** | **157 (127 / 29 / 1)** | **65 (33)** | **222** | **189** | **150** |

### 3.3 Réconciliation par jalon

| Jalon | Écrites | Ciblé = écrites + engendrées non internes | Global = théorèmes écrits + théorèmes engendrés non internes |
|---|---|---|---|
| L1 | 31 | 33 = 31 + 2 (`Witness.cInv.eq_1`, `Witness.Rid.eq_1`) | 30 = 28 + 2 |
| L2 | 50 | 68 = 50 + 18 | 49 = 40 + 9 |
| L3 | 76 | 88 = 76 + 12 (`critDepth.eq_1` et 11 `eq_1` de `Toy`) | 71 = 59 + 12 |
| **L** | **157** | **189** | **150** |

Les 18 engendrées non internes de L2 se répartissent ainsi :
- 3 lemmes d'équation : `Gauge.expNeg.eq_1`, `Gauge.jump.eq_1`, `sepDist.eq_1` ;
- 15 constantes de la structure `Gauge` :
  - 2 projections-théorèmes, `strictAnti` et `map_top` ;
  - la projection `toFun` ;
  - `mk`, `rec`, `recOn`, `casesOn`, `ctorIdx` ;
  - `noConfusion`, `noConfusionType`, `mk.noConfusion` ;
  - `mk.inj`, `mk.injEq`, `mk.congr_simp`, `mk.sizeOf_spec`.

Les 9 théorèmes globaux engendrés de L2 sont les 3 `eq_1`, `strictAnti`, `map_top`, `mk.inj`,
`mk.injEq`, `mk.congr_simp` et `mk.sizeOf_spec`.

Les décomptes provisoires retenus à la validation de L3 sont **confirmés à l'identique** :

| Jalon | Écrites | Ciblé |
|---|---|---|
| L1 | 31 | 33 |
| L2 | 50 | 68 |
| L3 | 76 | 88 |
| Cumul | 157 | 189 |

Critère global : 150. Audit global : 1770.

### 3.4 Profils axiomatiques (déclarations écrites)

| Ensemble d'axiomes | Déclarations | Remarque |
|---|---|---|
| `[Classical.choice, Quot.sound, propext]` | 140 | Ordre et infimum de `ℝ≥0∞`, `ℝ`, Mathlib métrique |
| `[Quot.sound, propext]` | 5 | `Witness.sepSet_eq_univ`, `sepSet_congr_left`, `sepSet_congr_right`, `sepSet_map_eq`, `preservesResponse_of_correspond` |
| `[propext]` | 3 | `Toy.R3`, `Toy.length_hist`, `Toy.tol` |
| `[]` | 9 | `Witness.Rid`, `sepSet_nonempty_of_attained`, `PreservesResponse`, `critSepSet`, `Toy.hist`, `Toy.Rpair`, `Toy.Rtol`, `Toy.B₁`, `Toy.B₂` |

### 3.5 Contrôles négatifs

Sur les 222 constantes : aucune déclaration `axiom`, aucun axiome hors de
`{propext, Classical.choice, Quot.sound}`, aucun `sorryAx`.

### 3.6 Imports et non-circularité

| Contrôle | Résultat |
|---|---|
| Modules `IWS.*` extérieurs à L (hors point d'entrée `IWS`) important un module L | **aucun** |
| … dont modules de G | aucun |
| … dont modules H–K | aucun |
| Imports entre modules L | `Geometry → Depth`, `Invariance → Geometry`, `Toy → Invariance` (chaîne linéaire) |
| Imports de L vers l'extérieur | `Depth → IWS.AnnexG.SeparationDepth`, `Mathlib.Order.WellFoundedSet` ; `Geometry → Mathlib.Topology.MetricSpace.Ultra.Basic`, `Mathlib.Analysis.SpecialFunctions.Exp` ; `Invariance → IWS.AnnexK.Presentations` ; `Init` (implicite, listé deux fois par l'en-tête de module) |

Deux propriétés distinctes sont établies :
- **Absence de dépendance circulaire.** Aucun module importé par L n'importe L, et la relation
  d'import entre modules L est une chaîne. Le graphe d'import est acyclique par construction
  (Lean refuse les cycles), et le contrôle le confirme.
- **Absence d'import de L hors de L.** Aucun module de G, de H–K ou des annexes antérieures
  n'importe L. Seul le point d'entrée `IWS.lean` le fait, par ses 4 lignes. L est donc une
  **feuille** du graphe des modules certifiés.

Il faut distinguer ce second point de la ligne `CIRC` de l'audit H–K (§ 5.3). Cette ligne recense
les modules **hors H–K qui importent H–K**. Elle contient désormais
`(IWS.AnnexL.Invariance, IWS.AnnexK.Presentations)` : c'est L qui importe K, ce qui n'est pas une
circularité.

## 4. Attribution des lemmes d'équation

L'attribution est contrôlée par la section 6 de `AuditLCertification.lean` (méthode de
`AuditHKAttribution.lean`).

| Contrôle | Résultat |
|---|---|
| Constantes attribuées à un module L dont la déclaration mère est déclarée dans un autre module, ou présentes dans les données de plusieurs modules | **0** |
| Constantes dont la mère est déclarée dans L mais attribuées à un module hors de L (`ATTR-EXT`) | **0** |
| `AuditL1`, `AuditL2`, `AuditL3` rejoués après L3 et sur l'état certifié | identiques aux archives, sans écart d'attribution |
| `AuditHKAttribution` rejoué | identique (9 constantes H–K, inchangées) |
| `AuditHKEquations` rejoué | identique |

Aucun **glissement d'attribution** n'est constaté : chaque `eq_1` de L est matérialisé dans le
module qui déclare sa définition. L'ajout de L ne modifie pas l'attribution des constantes H–K
ou G.

Aucune reconstitution d'état historique n'est donc justifiée. Celles de HK5 (`c2f2ea1`,
`73bb25b`, `a4e581f`) restent la référence pour H–K. Les états L1 et L2 sont couverts par leurs
archives, rejouées à l'identique sur l'état courant.

## 5. Comparaison normalisée des audits

Outils inchangés :
- `scripts/compare_audit_inventory.py`, comparaison multi-ensemble normalisée, constante par
  constante ;
- `scripts/compare_abstract_audit.py`, propre au format G11a.

Les sorties sont archivées dans `audits/CompareL4-lean-4.36.0.txt`.

### 5.1 Classement des écarts

| Classe | Définition |
|---|---|
| **Contenu** | constante absente ou ajoutée, nature ou axiomes différents |
| **Format** | mise en forme de l'archive (préfixes, repli de listes, conventions éditoriales), même contenu |
| **Attribution** | même constante, même nature, mêmes axiomes, module d'attribution différent |
| **Contexte** | ligne de contrôle portant sur l'**état du dépôt** (imports d'autres modules), et non sur les constantes auditées |

### 5.2 Résultats

| Archive | Script rejoué | Contenu | Format | Attribution | Contexte |
|---|---|---|---|---|---|
| `AuditAnnexG` (G11a) | `AuditAnnexG.lean` + `compare_abstract_audit.py` | identique (353 = 242 + 111 ; couche réponse 141) | 4 écarts connus F1, F2 (`structure`/`inductive` ×3, marque `[private]` de `exResp.eq_1`) | 0 | — |
| `AuditScalarCertification` (G11b) | idem | identique (308 constantes) | ligne `CHOICE` connue : listes de 177 noms égales | 0 | — |
| `AuditScalarInstance` | idem | identique (308 lignes) | 0 | 0 | — |
| `AuditHKCertification` (HK5) | idem | **identique : 497 lignes `INV` égales** (comparaison triée) | 0 | 0 | **1, attendu** (§ 5.3) |
| `AuditHKAttribution` | idem | identique | 0 | 0 | — |
| `AuditHKEquations` | idem | identique | 0 | 0 | — |
| `AuditHK1a` à `AuditHK4` | idem | identiques (6 archives) | 0 | 0 | — |
| `AuditLeanForControl` | idem | identique (515 théorèmes) | 0 | 0 | — |
| `AuditL1`, `AuditL2`, `AuditL3` | idem | identiques (33, 68, 88) | 0 | 0 | — |
| 25 lignes historiques de `AuditAxioms` (A, C, D) | `#print axioms` sur les 25 noms | identiques | 0 | 0 | — |
| `AuditAxioms` (global) | `AuditAxioms.lean` | **1770** = 1620 + 150 | — | — | — |

Les constantes des 25 lignes historiques sont **comparées individuellement** avec les méthodes
normalisées, et non par totaux.

### 5.3 Arbitrage H–K : la ligne `CIRC`

| | Contenu de la ligne `CIRC` (« modules IWS extérieurs au programme important un module H–K ») |
|---|---|
| Archive HK5 | `[]` |
| Rejeu L4 | `[(IWS.AnnexL.Invariance, IWS.AnnexK.Presentations)]` |

Cet écart est classé **de contexte attendu**, conformément à la validation de L3.

- **Origine** : l'import de `IWS.AnnexK.Presentations` par `IWS.AnnexL.Invariance`, prévu par
  A-L6, pour le seul corollaire conditionnel K (PR-L-K).
- **Les 497 constantes H–K sont identiques** : les lignes `INV` de l'archive et du rejeu, triées,
  sont égales octet pour octet, et toutes les autres lignes de données (`MOD`, `JALON`, `TOTAL`,
  `PROFIL`, `NEG` et la seconde ligne `CIRC`) sont identiques.
- **Intégrité des modules certifiés** : aucun des 21 modules H–K, ni aucun module de G ou des
  annexes A, C, D, n'est modifié (`git diff main..HEAD` limité à L, § 1).
- **Aucun module H–K ni G n'importe L** (§ 3.6).
- **Aucun cycle** (§ 3.6).
- **Nature de la ligne.** Elle certifiait, à HK5, qu'aucun module **antérieur** au programme
  n'importait H–K. Cette propriété reste vraie : `IWS.AnnexL.Invariance` est **postérieur** au
  programme. La ligne ne distingue pas antérieur et postérieur ; elle reflète donc désormais
  l'existence d'un module client de K.
- **Absence de circularité et absence d'import par des modules extérieurs** sont deux
  propriétés différentes. La première est préservée. La seconde ne valait qu'à l'état du dépôt de
  HK5, et elle a cessé de valoir par la seule existence de L.

`scripts/AuditHKCertification.lean` et `audits/AuditHKCertification-lean-4.36.0.txt` **ne sont
pas modifiés**.

## 6. Intégrité

| Élément | Contrôle | Résultat |
|---|---|---|
| `main`, `origin/main` | `git rev-parse` après `git fetch` | `55da2d3`, égaux |
| Avance rapide | `git merge-base --is-ancestor main HEAD` | vrai |
| `lean-toolchain`, `lake-manifest.json` | `git diff main..HEAD` | inchangés |
| `tex/` (12 copies, dont `IWS_ANNEXE_L.tex`) | `git diff main..HEAD -- tex` | inchangé |
| Manuscrit (dépôt IWS) | `HEAD` = `a129eb6`, `git diff iws-notations-v1.0 HEAD` sur L et G ; `git status` | L et G identiques au tag ; arbre propre |
| Modules certifiés (A, C, D, G, scalaire, H–K) | `git diff main..HEAD` | inchangés |
| Scripts et archives historiques | `git diff main..HEAD`, `git status` | inchangés. Seuls ajouts L4 : `scripts/AuditLCertification.lean`, `audits/AuditLCertification-…`, `audits/CompareL4-…` |
| `lakefile.toml` | empreinte SHA-1 du diff local | `6c154e3…`, identique à l'empreinte relevée avant L0 ; non indexé |
| Tags locaux | `git tag -l` | 6 tags, objets et cibles inchangés |
| Tags distants | `git ls-remote --tags` | 5 tags publiés, inchangés ; `annex-a-certified-v4.33.1` **non publié** |
| Branches | — | `annexe-l/l0-conception` à `annexe-l/l3` poussées ; `annexe-l/l4` locale |

## 7. Bilan scientifique

**L1 à L3 certifient la couche abstraite de L** sur les interfaces de G (G3, G4/O3, G7, G8) et de
K (HK4), qui sont réutilisées sans modification. Les points suivants sont démontrés, ou délimités
par témoin.

1. **Inégalité forte sans atteinte de l'infimum** (`min_sepDepth_le`). Elle vaut pour toute
   complexité `c` à valeurs dans `ℝ≥0`, budget quelconque, sans structure sur les histoires ni sur
   les sorties.
   - Le témoin `Witness` (`c = 1/(n+1)`) a une profondeur nulle sans séparateur de complexité
     nulle (`depth_zero`, `not_attained`).
   - L'infimum est atteint dans le cas discret (`ℕ`, bien fondé, fini), sous non-vacuité des
     séparateurs.
2. **Hiérarchie par budgets stricts** :
   - `X ≡_b Y ⇔ b ≤ ℓ(X,Y)` (`obsEquiv_budgetLT_iff`), sans infimum atteint ;
   - seuil de séparation (`sepThreshold`) ;
   - filtration décroissante, `⋂_b ≡_b = ∼`, cas `b = 0` et `b = ⊤`.

   Le **seuil** est distinct de l'**histoire séparatrice minimale** (CN-L-arbre).
3. **Pseudo-ultramétrique et quotient métrique** :
   - `sepDist φ = φ ∘ ℓ` est une pseudo-ultramétrique pour toute jauge `φ` (`Gauge`) ;
   - les instances `PseudoMetricSpace` et `IsUltrametricDist` sont portées par le synonyme
     `SepSpace`, sans instance sur `𝔛` ;
   - le quotient métrique est `SeparationQuotient (SepSpace …)`, ultramétrique ;
   - `quotientEquiv` est une **équivalence de types** avec `ObsQuotient` de G3 ; aucune métrique
     n'est transportée sur `ObsQuotient`.
4. **Filtration, distance et topologie sont trois niveaux distincts.**
   - Toute jauge préserve les comparaisons de profondeur (`sepDist_le_sepDist_iff_gauge`) et les
     classes de la filtration, qui sont les boules fermées de rayon `φ(b)`.
   - Elle ne préserve **pas nécessairement** la topologie.
   - La dichotomie des boules (emboîtées ou disjointes) est certifiée. Aucun type d'arbre ni de
     dendrogramme n'est construit.
5. **Portée exacte du témoin de jauge à saut** (`discreteTopology_jump`).
   - La jauge `jump` (`1 + e^{-r}` sur les valeurs finies, `0` en `⊤`) rend le quotient
     **discret**, quel que soit `(c, R, 𝔅)`.
   - Cela vaut **pour cette jauge seulement**, ou plus généralement sous un écart uniforme
     (`discreteTopology_of_gap`).
   - Aucune affirmation de discrétion ni de non-discrétion n'est faite pour `expNeg`.
6. **Invariance par présentation, conditionnelle.**
   - Sous conservation des réponses sur un domaine `D` (`PreservesResponse`), sans injectivité de
     `f` : séparateurs, profondeur, équivalence et distance sont conservés sur `D`.
   - L'application induite sur les classes des points de `D` est une **injection isométrique**.
   - La surjectivité n'est **pas** établie.
   - La forme K est **conditionnelle** à `ExecCorrespond` (conclusion de K3, OI-K1) et à
     `ObsByExec` ((P5)), sur `D`.
7. **Dépendance de la hiérarchie envers le coût** (`Toy.cAlt`, `noncanonical`).
   - Sur le même triplet, deux coûts donnent les **mêmes paires séparées**.
   - Les **ordres de profondeur** diffèrent : `ℓ(a,b) = 2 > ℓ(a,c) = 1` d'un côté,
     `ℓ'(a,b) = 1 < ℓ'(b,c) = 3` de l'autre.
   - `cAlt` est un témoin de la dépendance de la hiérarchie observationnelle envers la complexité
     déclarée ; ce n'est pas un modèle.
8. **Conditions de regraduation.** Quatre opérations sont distinctes :
   - **changement de jauge** (L2) : il préserve les comparaisons et la filtration ;
   - **regraduation exacte** `c' = g ∘ c`, `ℓ_{c'} = g ∘ ℓ_c`. Elle demande `g` croissante,
     `g(⊤) = ⊤` et `ContinuousAt g (ℓ_c)` (`sepDepth_comp_of_continuousAt`). Deux cas ne demandent
     pas de continuité :
     - l'infimum atteint, sans condition en `⊤` (`sepDepth_comp_of_attained`) ;
     - l'absence de séparateur, avec la seule condition `g(⊤) = ⊤` (`sepDepth_comp_of_obsEquiv`) ;

     la monotonie seule ne suffit pas (`Toy.regrade_fails`, `not_continuousAt_gJump`) ;
   - **changement quelconque de coût** : seule la comparaison ponctuelle sur `𝔅` donne la
     monotonie des profondeurs (`sepDepth_mono_cost`, `sepDist_anti_cost`) ;
   - **changement de capacité observationnelle** (budget, lecture) : monotonie
     (`sepDist_mono_budget`, `sepDist_mono_refines`, `sepDist_mono`). Deux budgets non emboîtés
     ne se comparent pas (`Toy.nonnested`) ; un cadre englobant minore les deux profondeurs
     (`Toy.union_le`).
9. **Rôle de la transitivité de l'indiscernabilité.**
   - L'inégalité forte vaut pour tout critère de non-séparation qui est une **équivalence
     déclarée** (`min_critDepth_le`). Elle se ramène alors au quotient des réponses
     (`critDepth_setoid`).
   - **Un** critère de tolérance non transitif la viole (`Toy.tol_violates`). Il n'est pas
     affirmé que toute non-transitivité produise un tel échec.
   - Aucune théorie probabiliste n'est introduite.
10. **Canonicité relative de la géométrie observationnelle** (PR-L-can). Trois niveaux :
    - le quotient observationnel est déterminé par le budget et la lecture `(𝔅, 𝔯)` ;
    - la profondeur et la filtration dépendent également du coût `c` ;
    - la structure ultramétrique dépend également de la jauge `φ` (distance et, possiblement,
      topologie).

    La géométrie est canonique **relativement aux données déclarées** ; aucune géométrie
    intrinsèque indépendante de ces choix n'est revendiquée, et aucune notion formelle de
    canonicité n'est introduite (`L4_propositions.md`, § 5).

**Non revendiqué** :
- complétude, compacité, dimension, stratification, modération (*tameness*) ;
- toute compatibilité avec les topologies déclarées en I et J ;
- l'identification du quotient d'observation complet à un quotient de Nerode (S1, N5 préservés) ;
- une minimalité dimensionnelle du résumé minimal ;
- une surjectivité générale entre quotients.

## 8. Périmètre de la certification

- **Certifié** : la couche abstraite de L, sous les hypothèses déclarées. Ce n'est pas une
  vérification du modèle canonique.
- **Conditionnel** : le corollaire K (`*_of_correspond`), sous `ExecCorrespond` et `ObsByExec`.
  K3, OI-K1, OI-K2 et R-G0-17 restent **ouverts**.
- **Reconstitution** : le triplet de `annexe-L-exemple` est un témoin reconstitué (PD-L-ex),
  non le triplet du manuscrit.
- **Exclus** :
  - G10b, l'instanciation hybride canonique, le volume II et la profondeur événementielle ;
  - les réserves de recherche ;
  - les arbres reconstruits numériquement ;
  - toute théorie générale des jauges ou des infimums.

## 9. Fichiers créés ou modifiés par L4

| Fichier | Nature |
|---|---|
| `scripts/AuditLCertification.lean` | **nouveau** : audit exhaustif, imports, attribution |
| `audits/AuditLCertification-lean-4.36.0.txt` | **nouvelle** archive (en-tête descriptif ; listes repliées recollées) |
| `audits/CompareL4-lean-4.36.0.txt` | **nouvelle** archive de comparaison |
| `docs/AnnexL/L4_certification.md` | ce dossier |
| `docs/AnnexL/L4_correspondance.md` | **nouveau** |
| `docs/AnnexL/L4_propositions.md` | **nouveau** |
| `README.md`, `audits/AuditAxioms-lean-4.36.0.txt` | **ajouts** du § 10, validés et appliqués (section ajoutée en fin d'archive, sans modification des lignes antérieures) |

Aucun module `.lean` de `IWS/`, aucun script ou inventaire historique, aucun manuscrit, aucune
copie `tex/`, ni `lakefile.toml` n'est modifié.

## 10. Ajouts validés (appliqués dans le commit L4)

### 10.1 `README.md`

**Après** le paragraphe « Le programme H–K … » de l'introduction :

> L'**Annexe L** (séparabilité ultramétrique ; couche abstraite) : formalisée et validée jalon par
> jalon (L1 à L3) ; certification L4 validée, tag `annex-l-abstract-certified-v4.36.0` (posé
> après les contrôles sur `main`) ; voir la section « Annexe L ↔ Lean ».

**Nouvelle section**, après « Programme H–K ↔ Lean » :

> ## Annexe L ↔ Lean
>
> Statut : L1 à L3 validés ; certification L4 validée (tag `annex-l-abstract-certified-v4.36.0`).
> Dossier : `docs/AnnexL/L4_certification.md` ; correspondance exhaustive :
> `docs/AnnexL/L4_correspondance.md` ; propositions consolidées : `docs/AnnexL/L4_propositions.md` ;
> conception : `docs/AnnexL/L0_conception.md` ; rapports d'étape `L1_rapport.md` à `L3_rapport.md`.
>
> | Jalon | Fichier | Objet |
> |---|---|---|
> | L1 | `AnnexL/Depth.lean` | Inégalité forte sans infimum atteint, budgets stricts, seuil de séparation, filtration, cas discret (CN-L-arbre) |
> | L2 | `AnnexL/Geometry.lean` | Jauges, pseudo-ultramétrique `φ ∘ ℓ`, quotient métrique ultramétrique, boules = classes, dichotomie des boules, témoin de jauge à saut |
> | L3 | `AnnexL/Invariance.lean`, `AnnexL/Toy.lean` | Invariance par conservation des réponses (injection isométrique), corollaire K **conditionnel**, résumés, monotonie, regraduation, critères déclarés ; témoins |
>
> **Portée.** Couche abstraite, sous hypothèses déclarées. Le corollaire K est conditionnel à
> `ExecCorrespond` et `ObsByExec` ; K3, OI-K1, OI-K2 et R-G0-17 restent ouverts. La géométrie
> dépend de `(𝔅, 𝔯)`, de `c` et de `φ`. Le triplet de l'exemple est reconstitué (PD-L-ex). Ne sont
> revendiqués ni complétude, ni compacité, ni dimension, ni stratification, ni modération, ni
> compatibilité avec les topologies de I et J, ni identification à un quotient de Nerode (S1, N5).
> Exclus : G10b, l'instanciation hybride canonique, le volume II, la profondeur événementielle,
> les arbres numériques, les réserves de recherche.
>
> **Audit (L4).** `scripts/AuditLCertification.lean`, sortie dans
> `audits/AuditLCertification-lean-4.36.0.txt` : 157 déclarations écrites (aucune privée) et
> 65 constantes engendrées, soit 222 constantes ; 189 selon le critère des audits ciblés ; 150
> théorèmes selon le critère de l'audit global. Axiomes `{propext, Classical.choice, Quot.sound}`
> seulement, aucun `sorryAx`, aucune déclaration `axiom`. Aucun module de G, de H–K ou des annexes
> antérieures n'importe L.

**Dans** « Dépendances logiques du théorème final », après la note H–K :

> *Annexe L (5 décembre 2026, certification L4)* : après build intégral propre (6750 tâches), le
> même script audite 1770 théorèmes : les 1620 précédents, inchangés, et 150 dans les quatre
> modules de L (L1 30, L2 49, L3 71). Axiomes inchangés, aucun `sorryAx`.

### 10.2 `audits/AuditAxioms-lean-4.36.0.txt` (section ajoutée en fin de fichier)

```
-- Annexe L (dossier de certification L4, 5 décembre 2026 ; branche annexe-l/l4, contenu 5fd4798 ; section validée)
-- Rejeu de scripts/AuditAxioms.lean après build intégral propre (suppression de .lake/build, 6750 tâches) :
1770 théorèmes IWS audités; axiomes utilisés: [Quot.sound, Classical.choice, propext]; avec sorryAx: []
--   dont 1620 hors annexe L (inchangé : 905 historiques, 226 cadre abstrait G, 189 instanciation scalaire, 300 H–K)
--   et 150 dans les 4 modules de L (critère du script ; L1 30, L2 49, L3 71).
--   Les 25 lignes d'audit ciblé ci-dessus ont été rejouées à l'identique ; scripts/AuditLeanForControl.lean : identique (515 théorèmes) ;
--   AuditScalarInstance, AuditHK1a à AuditHK4, AuditHKAttribution, AuditHKEquations identiques ; AuditScalarCertification et
--   AuditAnnexG identiques en contenu (écarts de format connus) ; AuditHKCertification : 497 constantes identiques, un écart de
--   contexte attendu sur la ligne CIRC (import de IWS.AnnexK.Presentations par IWS.AnnexL.Invariance), voir audits/CompareL4-lean-4.36.0.txt.
-- Audit exhaustif L : scripts/AuditLCertification.lean, sortie dans audits/AuditLCertification-lean-4.36.0.txt :
--   222 constantes = 157 déclarations écrites (aucune privée) + 65 engendrées ; 189 selon le critère des audits ciblés ;
--   aucune déclaration `axiom` ; aucun axiome hors {propext, Classical.choice, Quot.sound} ; aucun sorryAx ;
--   aucun module IWS hors de L n'importe un module L (hors point d'entrée IWS) ; aucun glissement d'attribution.
```

Le texte appliqué au `README.md` ajoute en outre, dans la « Portée », la canonicité relative aux
données déclarées (PR-L-can).

## 11. Proposition de tag et procédure de fusion

**Tag** : `annex-l-abstract-certified-v4.36.0`, **annoté**, placé sur le commit L4 intégré
à `main`. Message :

> Annexe L (séparabilité ultramétrique), couche abstraite certifiée : 157 déclarations écrites
> (222 constantes ; 150 théorèmes au critère global), axiomes {propext, Classical.choice,
> Quot.sound}, Lean/Mathlib v4.36.0. Couvre l'inégalité forte sans infimum atteint, la
> hiérarchie par budgets stricts, la pseudo-ultramétrique pour toute jauge et le quotient métrique,
> l'invariance par conservation des réponses (injection isométrique), la monotonie, la
> regraduation et les critères déclarés, avec la correction CN-L-arbre ; la géométrie est canonique relativement aux données déclarées
> (classe d'histoires, lecture, complexité, jauge), non intrinsèque. Le corollaire K est
> conditionnel (K3, OI-K1, OI-K2 et R-G0-17 ouverts). Exclut toute vérification du modèle
> hybride canonique, G10b, le volume II, la profondeur événementielle, les arbres numériques, et toute
> revendication de complétude, compacité, dimension, stratification ou compatibilité avec les
> topologies de I et J.

**Procédure validée.**
1. Appliquer les ajouts du § 10, puis committer les fichiers L4 sur `annexe-l/l4`, sans
   `lakefile.toml`. Pousser cette branche.
2. `git fetch --prune --tags`. Vérifier que `main` = `origin/main` = `55da2d3` et que `55da2d3`
   est ancêtre de la branche (`git merge-base --is-ancestor`).
3. Fusionner par **avance rapide seulement** : `git checkout main`, puis
   `git merge --ff-only annexe-l/l4`.
   - En cas de refus, s'arrêter et signaler, sans rebase ni commit de fusion.
   - La modification locale de `lakefile.toml` reste dans l'arbre de travail, non commitée. Si
     elle empêche le changement de branche, s'arrêter et signaler.
4. Contrôles sur `main`, avant tout tag :
   - suppression de `.lake/build`, puis `lake build` complet ;
   - rejeu de `AuditLCertification` et de `AuditL1` à `AuditL3` ;
   - rejeu de `AuditHKCertification`, `AuditHKAttribution`, `AuditHKEquations` et `AuditHK1a` à
     `AuditHK4` ;
   - rejeu de `AuditAnnexG` (avec `compare_abstract_audit.py`), `AuditScalarCertification` et
     `AuditScalarInstance` ;
   - rejeu de `AuditAxioms`, `AuditLeanForControl` et des 25 audits ciblés ;
   - comparaison des sorties avec `audits/` par `compare_audit_inventory.py` ; le seul écart admis
     hors format est l'écart de contexte `CIRC` du § 5.3 ;
   - contrôle des jetons interdits et des tags existants.
5. Seulement si tout est conforme : créer le tag annoté sur `main`. Pousser `main` et ce seul tag
   (`git push origin main refs/tags/annex-l-abstract-certified-v4.36.0`).
6. Conserver les branches `annexe-l/*`.
7. Ne déplacer aucun tag existant. Ne pas publier ni modifier `annex-a-certified-v4.33.1`. Ne pas
   toucher au tag `iws-notations-v1.0` du dépôt IWS.
8. Consigner le résultat dans un rapport de clôture `L4_cloture.md`, commité au-dessus du commit
   certifié.

## 12. Anomalies et difficultés

- **Mathématiques** : aucune anomalie nouvelle. Le point de vocabulaire « géométrie canonique »
  est arbitré en précision de portée **PR-L-can** (`L4_propositions.md` § 5).
- **Techniques**, sans effet sur le contenu :
  - la ligne `CIRC` de l'audit H–K est un écart de contexte (§ 5.3) ;
  - l'en-tête de module liste `Init` deux fois pour chaque module L. C'est un artefact de
    l'en-tête, sans effet ;
  - les archives `AuditL1` à `AuditL3` n'ont pas d'en-tête descriptif (sortie brute). Les
    nouvelles archives en portent un, que le comparateur ignore.
