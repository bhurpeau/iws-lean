# Annexe L — L3 : invariance, monotonie, regraduation et modèles jouets

- **Date** : 5 décembre 2026.
- **Branche** : `annexe-l/l3`, issue de L2 (`0c15cd9`, poussé sur `annexe-l/l2`).
- **Statut** : **validé** (message « Annexe L — Validation de L3 et ouverture de L4 »).
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_L.tex` au tag `iws-notations-v1.0` (`6ec4905`).
- **Cibles** : `annexe-L-invariance`, `cor:L-invariance-rebapteme`, `annexe-L-resumes`,
  `annexe-L-monotonie`, `annexe-L-exemple`, `annexe-L-limites`.

## 1. Fichiers

| Fichier | Nature |
|---|---|
| `IWS/AnnexL/Invariance.lean` | **nouveau** (imports : `IWS.AnnexL.Geometry`, `IWS.AnnexK.Presentations`) |
| `IWS/AnnexL/Toy.lean` | **nouveau** (import : `IWS.AnnexL.Invariance`) |
| `IWS.lean` | **+2 lignes** : imports `IWS.AnnexL.Invariance` et `IWS.AnnexL.Toy` |
| `scripts/AuditL3.lean` | **nouveau** script d'audit ciblé (les deux modules) |
| `audits/AuditL3-lean-4.36.0.txt` | **nouvelle** archive |
| `docs/AnnexL/L3_rapport.md` | ce rapport |

Aucun module validé, script historique, manuscrit, copie `tex/` ni `lakefile.toml` n'est modifié.

## 2. Résultats réutilisés (inchangés)

| Origine | Résultats |
|---|---|
| G3 | `ObsQuotient`, `ObsQuotient.ind`, `obsMk_eq_iff`, `obsSetoid_r_iff` |
| G7 | `IsSufficientSummary` |
| G8 | `sepSet`, `sepDepth`, `sepDepth_le`, `le_sepDepth`, `sepDepth_eq_top_iff`, `sepDepth_anti_budget`, `sepDepth_anti_refines`, `sepDepth_anti` |
| O3 | `Refines` |
| K (HK4) | `ExecCorrespond`, `ObsByExec`, `pathResponse`, `response_eq_of_correspond` |
| L1 | `min_sepDepth_le`, `obsEquiv_budgetLT_iff`, `Witness.cInv`, `Witness.Rid`, `Witness.depth_zero` |
| L2 | `Gauge`, `Gauge.le_iff`, `Gauge.expNeg_coe`, `sepDist`, `sepDist_eq_zero_iff`, `toSep`, `dist_toSep`, `sepMk`, `sepMk_eq_iff`, `dist_sepMk` |
| Mathlib | `Monotone.map_iInf_of_continuousAt`, `iInf_subtype'`, `iInf₂_eq_top`, `iInf₂_le`, `Isometry.of_dist_eq`, `Isometry.injective`, `Subtype.dist_eq`, `Quotient.lift₂`, `Quotient.eq` |

## 3. `Invariance.lean` : signatures et hypothèses

Variables : `{E 𝔛 𝔛' 𝒴 𝒴₁ 𝒴₂ : Type*}`. Les hypothèses propres à chaque énoncé sont indiquées.
Toutes les comparaisons de distances se font **à jauge `φ` fixée**, la même des deux côtés.

### 3.1 Indépendance du représentant

| Nom | Hypothèses | Conclusion |
|---|---|---|
| `sepSet_congr_left` | `ObsEquiv R 𝔅 X X'` | `sepSet R 𝔅 X Y = sepSet R 𝔅 X' Y` |
| `sepSet_congr_right` | `ObsEquiv R 𝔅 Y Y'` | `sepSet R 𝔅 X Y = sepSet R 𝔅 X Y'` |
| `sepDepth_congr` | les deux | `sepDepth c R 𝔅 X Y = sepDepth c R 𝔅 X' Y'` |
| `sepDist_congr` | les deux, `φ` | `sepDist φ c R 𝔅 X Y = sepDist φ c R 𝔅 X' Y'` |
| `obsDepth` (def) | — | `ObsQuotient R 𝔅 → ObsQuotient R 𝔅 → ℝ≥0∞`, par `Quotient.lift₂` |
| `obsDepth_obsMk` | — | `obsDepth c R 𝔅 (obsMk R 𝔅 X) (obsMk R 𝔅 Y) = sepDepth c R 𝔅 X Y` |
| `obsDepth_eq_top_iff` | — | `obsDepth c R 𝔅 q q' = ⊤ ↔ q = q'` |

`obsDepth` est une **fonction** sur `ObsQuotient`. Elle n'en fait pas un espace métrique, et
`ObsQuotient` reste sans structure métrique.

### 3.2 Conservation des cartes de réponse

`PreservesResponse R R' f D 𝔅 := ∀ X ∈ D, ∀ H ∈ 𝔅, R' (f X) H = R X H` (def), pour
`R : 𝔛 → FreeMonoid E → 𝒴`, `R' : 𝔛' → FreeMonoid E → 𝒴`, `f : 𝔛 → 𝔛'` et `D : Set 𝔛`.
**Aucune injectivité de `f`** n'est supposée.

| Nom | Hypothèses | Conclusion |
|---|---|---|
| `sepSet_map_eq` | `hf`, `X ∈ D`, `Y ∈ D` | `sepSet R' 𝔅 (f X) (f Y) = sepSet R 𝔅 X Y` |
| `sepDepth_map_eq` | idem | `sepDepth c R' 𝔅 (f X) (f Y) = sepDepth c R 𝔅 X Y` |
| `obsEquiv_map_iff` | idem | `ObsEquiv R' 𝔅 (f X) (f Y) ↔ ObsEquiv R 𝔅 X Y` |
| `sepDist_map_eq` | idem, `φ` | `sepDist φ c R' 𝔅 (f X) (f Y) = sepDist φ c R 𝔅 X Y` |
| `dist_toSep_map` | idem, `φ` | préservation de la pseudo-distance sur `D` dans `SepSpace` |
| `classesOf` (def) | — | `sepMk φ c R 𝔅 '' D` |
| `inducedMap` (def) | `φ`, `c`, `hf` | `classesOf φ c R 𝔅 D → SeparationQuotient (SepSpace φ c R' 𝔅)` |
| `inducedMap_apply` | `hf`, `X ∈ D`, `↑q = sepMk … X` | `inducedMap φ c hf q = sepMk φ c R' 𝔅 (f X)` |
| `isometry_inducedMap` | `hf` | `Isometry (inducedMap φ c hf)` |
| `inducedMap_injective` | `hf` | `Function.Injective (inducedMap φ c hf)` |

Il faut distinguer trois énoncés :
- la **préservation de la pseudo-distance sur `D`** (`dist_toSep_map`), au niveau des points ;
- l'**injection isométrique induite** sur les classes des points de `D` (`isometry_inducedMap`) ;
- la **surjectivité**, qui n'est pas établie. Aucune surjectivité entre quotients complets n'est
  affirmée.

### 3.3 Corollaire conditionnel de K (PR-L-K)

Les hypothèses explicites sont `hK3 : ExecCorrespond Mp Mf ι jp jf D 𝔅` (conclusion de K3,
OI-K1) et `hP5 : ObsByExec jp jf ωp ωf` ((P5)). `ι : 𝔛p → 𝔛f` n'est **pas** supposée injective.

| Nom | Conclusion |
|---|---|
| `preservesResponse_of_correspond` | `PreservesResponse (pathResponse Mp ωp) (pathResponse Mf ωf) ι D 𝔅` |
| `sepDepth_eq_of_correspond` | `X ∈ D → Y ∈ D → sepDepth c (pathResponse Mf ωf) 𝔅 (ι X) (ι Y) = sepDepth c (pathResponse Mp ωp) 𝔅 X Y` |
| `sepDist_eq_of_correspond` | idem pour `sepDist φ`, à jauge fixée |
| `isometry_inducedMap_of_correspond` | `Isometry (inducedMap φ c (preservesResponse_of_correspond hK3 hP5))` |

K3, OI-K1, OI-K2 et R-G0-17 restent **ouverts**.

### 3.4 Résumés suffisants

| Nom | Hypothèses | Conclusion |
|---|---|---|
| `sepDepth_eq_top_of_summary` | `IsSufficientSummary Z R 𝔅`, `Z X = Z Y` | `sepDepth c R 𝔅 X Y = ⊤` |
| `sepDist_eq_zero_of_summary` | idem, `φ` | `sepDist φ c R 𝔅 X Y = 0` |

Restent hors du périmètre de ces énoncés :
- l'identification du quotient d'observation à un quotient de Nerode (S1, N5 préservés) ;
- toute minimalité dimensionnelle. La minimalité au sens de la factorisation reste celle de G7.

### 3.5 Monotonie (PR-L-mon)

| Nom | Hypothèses | Conclusion |
|---|---|---|
| `sepDist_mono_budget` | `φ`, `𝔅₁ ⊆ 𝔅₂` | `sepDist φ c R 𝔅₁ X Y ≤ sepDist φ c R 𝔅₂ X Y` |
| `sepDist_mono_refines` | `φ`, `Refines R₁ R₂` | `sepDist φ c R₁ 𝔅 X Y ≤ sepDist φ c R₂ 𝔅 X Y` |
| `sepDist_mono` | `φ`, `𝔅₁ ⊆ 𝔅₂`, `Refines R₁ R₂` | `sepDist φ c R₁ 𝔅₁ X Y ≤ sepDist φ c R₂ 𝔅₂ X Y` |
| `sepDepth_mono_cost` | `∀ H ∈ 𝔅, c H ≤ c' H` | `sepDepth c R 𝔅 X Y ≤ sepDepth c' R 𝔅 X Y` |
| `sepDist_anti_cost` | idem, `φ` | `sepDist φ c' R 𝔅 X Y ≤ sepDist φ c R 𝔅 X Y` |

Pour les profondeurs, la monotonie par budget et par raffinement est celle de G8
(`sepDepth_anti_*`), réutilisée sans être redémontrée. La comparaison des coûts n'est requise que
sur `𝔅`.

### 3.6 Regraduation (PR-L-c)

Les trois niveaux sont distincts :
- la **comparaison ponctuelle des coûts** : `sepDepth_mono_cost` ;
- la **monotonie des profondeurs** : elle découle de la précédente ;
- la **regraduation exacte de l'infimum** : les énoncés ci-dessous.

| Nom | Hypothèses | Conclusion |
|---|---|---|
| `sepDepth_comp_of_continuousAt` | `Monotone g`, `g ⊤ = ⊤`, `∀ H, (c' H : ℝ≥0∞) = g (c H)`, `ContinuousAt g (sepDepth c R 𝔅 X Y)` | `sepDepth c' R 𝔅 X Y = g (sepDepth c R 𝔅 X Y)` |
| `sepDepth_comp_of_attained` | `Monotone g`, `c' = g ∘ c`, `H₀ ∈ sepSet R 𝔅 X Y`, `sepDepth c R 𝔅 X Y = c H₀` | idem, **sans continuité ni condition en `⊤`** |
| `sepDepth_comp_of_obsEquiv` | `g ⊤ = ⊤`, `ObsEquiv R 𝔅 X Y` | idem (absence de séparateur) |

La continuité n'est requise qu'**au point de profondeur**, sous la forme `ContinuousAt`.

### 3.7 Critères déclarés (PR-L-stoch)

| Nom | Énoncé |
|---|---|
| `critSepSet` (def) | `{H \| H ∈ 𝔅 ∧ ¬ s (R X H) (R Y H)}`, `s : 𝒴 → 𝒴 → Prop` quelconque |
| `critDepth` (def) | `⨅ H ∈ critSepSet s R 𝔅 X Y, (c H : ℝ≥0∞)` |
| `critDepth_eq_eq` | pour `s = (· = ·)`, `critDepth = sepDepth` |
| `critDepth_setoid` | pour `S : Setoid 𝒴`, `critDepth c S.r R 𝔅 X Y = sepDepth c (fun X H => Quotient.mk S (R X H)) 𝔅 X Y` |
| `min_critDepth_le` | inégalité forte pour toute équivalence déclarée |

Pour une équivalence déclarée, le traitement passe par le **quotient des réponses**. Aucune
théorie probabiliste n'est introduite.

**Totaux `Invariance.lean`** : 37 déclarations écrites, soit 31 théorèmes et 6 définitions
(`obsDepth`, `PreservesResponse`, `classesOf`, `inducedMap`, `critSepSet`, `critDepth`).

## 4. `Toy.lean` : modèles jouets

L'alphabet est `Unit`. On note `len H` le nombre d'épisodes et `hist n` l'histoire de `n`
épisodes.

| Nom | Énoncé |
|---|---|
| `len`, `hist`, `R3` (defs) ; `length_hist` | outils et **triplet reconstitué** (PD-L-ex) : `c` répond dès un épisode, `b` dès deux, `a` jamais |
| `depth_ab`, `depth_ac`, `depth_bc` | `ℓ(a,b) = 2`, `ℓ(a,c) = 1`, `ℓ(b,c) = 1` |
| `classes_le_one` | `b ≤ 1` : les trois systèmes sont équivalents au budget strict `b` |
| `classes_one_two` | `1 < b ≤ 2` : `a ≡_b b`, `c` est séparé des deux |
| `classes_gt_two` | `b > 2` : séparation deux à deux |
| `dist_triplet` | `d(a,b) = e^{-2}`, `d(a,c) = d(b,c) = e^{-1}`, `e^{-2} < e^{-1}` |
| `cAlt` (def) ; `alt_ab`, `alt_ac`, `alt_bc` | autre coût : `ℓ'(a,b) = 1`, `ℓ'(a,c) = 1`, `ℓ'(b,c) = 3` |
| `noncanonical` | mêmes paires séparées, ordre des profondeurs différent (complexité non canonique) |
| `gJump` (def) ; `gJump_monotone`, `gJump_top` | `g(0) = 0`, `g(r) = r + 1` sinon : croissante, `g(⊤) = ⊤` |
| `cJump` (def) ; `cJump_eq` | `c' = g ∘ cInv` (témoin de L1 réutilisé) |
| `regrade_fails` | `ℓ_{c'} ≠ g(ℓ_{cInv})` : la monotonie seule ne regradue pas |
| `not_continuousAt_gJump` | `¬ ContinuousAt gJump 0`, par contraposée de `sepDepth_comp_of_continuousAt` |
| `tol`, `Rtol` (defs) ; `not_transitive_tol` | tolérance `\|u − v\| ≤ 1` sur `ℤ` : `tol 0 1`, `tol 1 2`, `¬ tol 0 2` |
| `critDepth_tol_01`, `critDepth_tol_12`, `critDepth_tol_02` | profondeurs `⊤`, `⊤`, `0` |
| `tol_violates` | violation de l'inégalité forte **sur cette instance** |
| `Rpair`, `B₁`, `B₂` (defs) ; `depth_B₁_X`, `depth_B₂_X`, `depth_B₁_Z`, `depth_B₂_Z` | budgets non emboîtés `{h₁}` et `{h₂}` |
| `nonnested` | aucune comparaison monotone des profondeurs, dans un sens ou dans l'autre |
| `union_le` | le cadre englobant `B₁ ∪ B₂` minore les deux profondeurs |

Le témoin d'infimum non atteint (`Witness`, L1) est réutilisé et n'est pas dupliqué. Le triplet
est une **reconstitution**, non le triplet du manuscrit. Aucun type d'arbre n'est construit.

**Totaux `Toy.lean`** : 39 déclarations écrites, soit 28 théorèmes et 11 définitions.

## 5. Écarts par rapport à L0

- **Ajouts** :
  - `obsDepth` et `obsDepth_eq_top_iff`, pour l'indépendance du représentant au niveau du
    quotient ;
  - `PreservesResponse`, nommé pour la lisibilité ;
  - `classesOf`, `inducedMap`, `isometry_inducedMap`, `inducedMap_injective`, pour l'injection
    isométrique ;
  - `sepDist_mono*` et `sepDepth_mono_cost`, `sepDist_anti_cost` ;
  - `sepDepth_comp_of_obsEquiv` ;
  - `critSepSet`, `critDepth` et leurs lemmes ;
  - le second coût `cAlt` (complexité non canonique) et `not_continuousAt_gJump`.
- **Choix du témoin de saut** : `g(0) = 0`, `g(r) = r + 1` sinon, composé avec le témoin de
  profondeur nulle de L1. L0 évoquait « un saut en `1` avec des complexités décroissant vers
  `1` ». La forme retenue est équivalente sur le fond et réutilise un témoin certifié.
- **Renommage** : la regraduation du prototype (`sepDepth_comp_monotone`) devient
  `sepDepth_comp_of_continuousAt`. L'énoncé est inchangé (forme `ContinuousAt`).
- **Imports** : `Invariance.lean` importe `IWS.AnnexK.Presentations`, conformément à A-L6. Seul
  ce module dépend de K. `Depth.lean` et `Geometry.lean` restent sans K.

Aucun nouvel écart avec le manuscrit. CN-L-arbre et les précisions de `L0_propositions.md` sont
préservées. Leurs appuis sont désormais certifiés en L1, L2 et L3, à la validation près.

## 6. Obligations ouvertes

- **K3 (OI-K1)**, **OI-K2**, **R-G0-17** : ouverts. Le corollaire K reste conditionnel.
- **S1 / N5** : préservés. Aucune identification au quotient de Nerode n'est faite.
- La **surjectivité** de l'application induite n'est pas établie en général.

## 7. Compilation

- `lake env lean` sur les deux modules : aucun message.
- `lake build` : succès, **6750 tâches**. Seuls les avertissements « module system » de Mathlib
  apparaissent.
- Jetons interdits dans `IWS/AnnexL/` : aucun.

## 8. Audits

**Audit ciblé** `scripts/AuditL3.lean`, archivé : **88 constantes** (71 théorèmes,
17 définitions).
- **Par module** : `Invariance` 38, `Toy` 50.
- **Composition** : 76 déclarations écrites et 12 lemmes d'équation engendrés (`critDepth.eq_1`
  et 11 dans `Toy`).
- **Axiomes**, tous dans `{propext, Classical.choice, Quot.sound}`, sans `sorryAx` :

  | Ensemble d'axiomes | Constantes |
  |---|---|
  | `[Classical.choice, Quot.sound, propext]` | 67 |
  | `[Quot.sound, propext]` | 4 |
  | `[propext]` | 5 |
  | `[]` | 12 |

**Audit global** : **1770** théorèmes, soit 1699 + 71. Axiomes
`[Quot.sound, Classical.choice, propext]` ; aucun `sorryAx`.

**Non-régression** (comparaison normalisée avec les archives) :
- `AuditL1`, `AuditL2`, `AuditHKAttribution`, `AuditHKEquations`, `AuditAnnexG` : identiques en
  contenu, sans écart d'attribution.
- `AuditScalarCertification` : seul l'écart de format connu de la ligne `CHOICE`.
- `AuditHKCertification` : un seul écart, **attendu**, sur la ligne de contrôle `CIRC`.

  | | Contenu de la ligne `CIRC` |
  |---|---|
  | Archive HK5 | `modules IWS extérieurs au programme important un module H–K : []` |
  | Rejeu | `[(IWS.AnnexL.Invariance, IWS.AnnexK.Presentations)]` |

  Ce n'est **pas** une circularité. Aucun module H–K n'importe L, et les 497 constantes H–K sont
  identiques. La ligne décrivait l'état du dépôt à HK5. Elle reflète désormais l'import de K par
  L3, prévu par A-L6.

  L'archive HK5 et le script ne sont pas modifiés. À traiter en L4 : documenter cet écart dans la
  comparaison de certification. Je propose de le classer comme écart **de contexte**, ni de
  contenu ni d'attribution.

## 9. Bilan

- **Démontrés** :
  - conservation des séparateurs, de la profondeur, de l'équivalence et de la distance sous
    conservation des réponses ;
  - indépendance du représentant ;
  - injection isométrique induite sur les classes de `D` ;
  - corollaire K conditionnel ;
  - résumés suffisants ;
  - monotonie (budget, lecture, coûts) ;
  - regraduation sous continuité au point, ou sous atteinte ;
  - inégalité forte pour toute équivalence déclarée ;
  - témoins : triplet et ses classes, complexité non canonique, regraduation discontinue,
    tolérance non transitive, budgets non emboîtés.
- **Hypothèses et énoncés** : aucun changement des interfaces G, K, L1 ou L2.
- **Difficultés mathématiques** : aucune.
- **Difficultés techniques**, résolues :
  - dépendance de type dans l'application induite, traitée par un lemme `inducedMap_apply` à
    représentant explicite ;
  - un argument de coût explicite pour `inducedMap`.
- **Prochain objectif** : L4, la certification, après validation. Rien n'est engagé.

Précisions validées :
- le second coût `cAlt` est recensé comme témoin de la dépendance de la hiérarchie
  observationnelle envers la complexité déclarée ;
- quatre opérations sont distinctes : changement de jauge (L2), regraduation exacte des coûts,
  changement quelconque de coût, modification de la capacité observationnelle (budget, lecture) ;
- l'écart `CIRC` de l'audit H–K est un **écart de contexte** attendu, documenté en L4.
