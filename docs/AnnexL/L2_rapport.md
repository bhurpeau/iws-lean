# Annexe L — L2 : géométrie ultramétrique de séparabilité

Date : 5 décembre 2026.
- Branche : `annexe-l/l2`, issue de L1 (`c81a86c`, poussé sur `annexe-l/l1`).
- Statut : **validé** (message « Annexe L — Validation de L2 et ouverture de L3 »).
- Source : `Volume_I/Annexes/IWS_ANNEXE_L.tex` au tag `iws-notations-v1.0` (`6ec4905`).
- Cibles : `annexe-L-distance`, `cor:L-geometrie-ultrametrique`, `cor:L-boules-budgets`,
  `annexe-L-arbre`.

## 1. Fichiers

| Fichier | Nature |
|---|---|
| `IWS/AnnexL/Geometry.lean` | **nouveau** module (namespace `IWS.AnnexL`) |
| `IWS.lean` | **+1 ligne** : `import IWS.AnnexL.Geometry`, après `IWS.AnnexL.Depth` |
| `scripts/AuditL2.lean` | **nouveau** script d'audit ciblé, sur le modèle de `AuditL1.lean` |
| `audits/AuditL2-lean-4.36.0.txt` | **nouvelle** archive |
| `docs/AnnexL/L2_rapport.md` | ce rapport |

Imports : `IWS.AnnexL.Depth`, `Mathlib.Topology.MetricSpace.Ultra.Basic`,
`Mathlib.Analysis.SpecialFunctions.Exp`. Le module n'a **aucune dépendance envers K**. Il ne
modifie aucun module validé, script historique, manuscrit, copie `tex/`, ni `lakefile.toml`.

## 2. Résultats réutilisés

**IWS (inchangés)**
- L1 : `min_sepDepth_le`, `obsEquiv_budgetLT_iff`, `obsEquiv_budgetLT_zero`,
  `obsEquiv_budgetLT_top`.
- G8 : `sepDepth`, `sepDepth_comm`, `sepDepth_eq_top_iff`.
- G3 : `ObsQuotient`, `obsMk`, `obsMk_eq_iff`, `obsSetoid_r_iff`.

**Mathlib**
- `IsUltrametricDist`, `IsUltrametricDist.closedBall_eq_or_disjoint`,
  `IsUltrametricDist.closedBall_subset_trichotomy` ;
- `Metric.inseparable_iff`, `Metric.closedBall_zero` ;
- `SeparationQuotient`, `SeparationQuotient.instMetricSpace`, `SeparationQuotient.dist_mk`
  (définitionnel), `SeparationQuotient.mk_eq_mk`, `SeparationQuotient.lift`,
  `SeparationQuotient.surjective_mk` ;
- `DiscreteTopology.of_forall_le_dist` ;
- `Real.exp_lt_exp`, `Real.exp_pos`, `ENNReal.toReal_lt_toReal`, `max_le_add_of_nonneg`.

## 3. Déclarations et signatures

Variables : `{E 𝔛 𝒴 : Type*} (φ : Gauge) {c : FreeMonoid E → ℝ≥0}
{R : 𝔛 → FreeMonoid E → 𝒴} {𝔅 : Set (FreeMonoid E)}`. Aucune continuité de jauge n'est
supposée.

### 3.1 Jauges

| Nom | Énoncé |
|---|---|
| `Gauge` (structure) | `toFun : ℝ≥0∞ → ℝ`, `strictAnti : StrictAnti toFun`, `map_top : toFun ⊤ = 0` |
| `Gauge.nonneg` | `0 ≤ φ.toFun r` |
| `Gauge.injective` | `Function.Injective φ.toFun` |
| `Gauge.eq_zero_iff` | `φ.toFun r = 0 ↔ r = ⊤` |
| `Gauge.pos_iff` | `0 < φ.toFun r ↔ r ≠ ⊤` |
| `Gauge.le_iff` | `φ.toFun r ≤ φ.toFun s ↔ s ≤ r` |
| `Gauge.lt_iff` | `φ.toFun r < φ.toFun s ↔ s < r` |
| `Gauge.expNeg` (def) | `r ↦ if r = ⊤ then 0 else exp(−r.toReal)` |
| `Gauge.expNeg_coe` | `expNeg.toFun r = Real.exp (−r)`, `r : ℝ≥0` |
| `Gauge.expNeg_zero` | `expNeg.toFun 0 = 1` |
| `Gauge.jump` (def) | `r ↦ if r = ⊤ then 0 else 1 + exp(−r.toReal)` (saut en `+∞`) |
| `Gauge.one_le_jump` | `r ≠ ⊤ → 1 ≤ jump.toFun r` |

### 3.2 Distance

| Nom | Énoncé |
|---|---|
| `sepDist` (def) | `sepDist φ c R 𝔅 X Y = φ.toFun (sepDepth c R 𝔅 X Y)` |
| `sepDist_nonneg`, `sepDist_comm`, `sepDist_self` | positivité, symétrie, `d(X,X) = 0` |
| `sepDist_le_max` | `sepDist φ c R 𝔅 X Z ≤ max (sepDist φ c R 𝔅 X Y) (sepDist φ c R 𝔅 Y Z)` |
| `sepDist_eq_zero_iff` | `sepDist φ c R 𝔅 X Y = 0 ↔ ObsEquiv R 𝔅 X Y` |
| `sepDist_le_sepDist_iff` | `d(X,Y) ≤ d(X',Y') ↔ ℓ(X',Y') ≤ ℓ(X,Y)` |
| `sepDist_le_sepDist_iff_gauge` | `(ψ : Gauge)` : mêmes comparaisons de distances pour `φ` et `ψ` |

### 3.3 Pseudo-espace `SepSpace`

| Nom | Énoncé |
|---|---|
| `SepSpace` (def) | `SepSpace φ c R 𝔅 := 𝔛` (synonyme de type) |
| `toSep`, `ofSep` (defs) | passages identiques `𝔛 → SepSpace φ c R 𝔅` et inverse |
| `ofSep_toSep`, `toSep_ofSep` | identités (`@[simp]`) |
| instance `PseudoMetricSpace (SepSpace φ c R 𝔅)` | `dist X Y := sepDist φ c R 𝔅 (ofSep φ X) (ofSep φ Y)` |
| instance `IsUltrametricDist (SepSpace φ c R 𝔅)` | par `sepDist_le_max` |
| `dist_toSep` | `dist (toSep φ c R 𝔅 X) (toSep φ c R 𝔅 Y) = sepDist φ c R 𝔅 X Y` |
| `inseparable_toSep_iff` | `Inseparable (toSep … X) (toSep … Y) ↔ ObsEquiv R 𝔅 X Y` |

### 3.4 Quotient métrique

| Nom | Énoncé |
|---|---|
| `sepMk` (def) | `𝔛 → SeparationQuotient (SepSpace φ c R 𝔅)`, `X ↦ mk (toSep … X)` |
| `sepMk_surjective` | surjectivité |
| `dist_sepMk` | `dist (sepMk … X) (sepMk … Y) = sepDist φ c R 𝔅 X Y` |
| `sepMk_eq_iff` | `sepMk … X = sepMk … Y ↔ ObsEquiv R 𝔅 X Y` |
| instance `IsUltrametricDist (SeparationQuotient (SepSpace φ c R 𝔅))` | le quotient est ultramétrique (`MetricSpace` fourni par Mathlib) |
| `quotientEquiv` (def) | `SeparationQuotient (SepSpace φ c R 𝔅) ≃ ObsQuotient R 𝔅` |
| `quotientEquiv_sepMk` | `quotientEquiv φ (sepMk … X) = obsMk R 𝔅 X` |
| `quotientEquiv_symm_obsMk` | `(quotientEquiv φ).symm (obsMk R 𝔅 X) = sepMk … X` |

### 3.5 Boules et budgets

| Nom | Énoncé |
|---|---|
| `sepDist_le_gauge_iff` | `sepDist φ c R 𝔅 X Y ≤ φ.toFun b ↔ ObsEquiv R (budgetLT c 𝔅 b) X Y`, `b : ℝ≥0∞` |
| `toSep_preimage_closedBall` | `toSep … ⁻¹' closedBall (toSep … X) (φ.toFun b) = {Y \| ObsEquiv R (budgetLT c 𝔅 b) X Y}` |
| `sepMk_preimage_closedBall` | même identification dans le quotient |
| `sepDist_expNeg_le_iff` | `sepDist expNeg c R 𝔅 X Y ≤ exp (−b) ↔ ObsEquiv R (budgetLT c 𝔅 b) X Y`, `b : ℝ≥0` |
| `toSep_preimage_closedBall_expNeg` | boule de rayon `e^{-b}` = classe de `≡_b` |
| `closedBall_gauge_zero` | budget `0` : `closedBall X (φ.toFun 0) = univ` |
| `toSep_preimage_closedBall_zero` | budget `+∞`, **pseudo-espace** : la boule de rayon `0` est la classe `{Y \| ObsEquiv R 𝔅 X Y}` |
| `closedBall_sepMk_zero` | budget `+∞`, **quotient** : `closedBall (sepMk … X) 0 = {sepMk … X}` |

### 3.6 Dichotomie des boules

| Nom | Énoncé |
|---|---|
| `closedBall_gauge_eq_or_disjoint` | même rayon `φ(b)` : égales ou disjointes |
| `closedBall_gauge_trichotomy` | rayons `φ(b₁)`, `φ(b₂)` : emboîtées ou disjointes |
| `closedBall_sepMk_trichotomy` | même énoncé dans le quotient |

Aucun type d'arbre ou de dendrogramme n'est construit.

### 3.7 Portée topologique

| Nom | Énoncé |
|---|---|
| `discreteTopology_of_gap` | `0 < δ → (∀ r ≠ ⊤, δ ≤ φ.toFun r) → DiscreteTopology (SeparationQuotient (SepSpace φ c R 𝔅))` |
| `discreteTopology_jump` | pour `Gauge.jump`, le quotient est discret, pour tous `c`, `R`, `𝔅` |

### 3.8 Totaux écrits

**50 déclarations écrites** :
- 40 théorèmes, dont les 2 instances `IsUltrametricDist`, qui sont des propositions ;
- 9 définitions, dont l'instance `PseudoMetricSpace` ;
- 1 structure (`Gauge`).

## 4. Précautions relatives aux instances

- **Aucune instance sur `𝔛`.** Toutes les instances portent sur `SepSpace φ c R 𝔅`, ou sur son
  `SeparationQuotient`. Les quatre paramètres `φ`, `c`, `R` et `𝔅` figurent dans le type, si bien
  que des géométries distinctes coexistent sur un même domaine sans conflit d'instances.
- **`ObsQuotient` inchangé**, sans structure métrique. Il faut distinguer :
  - `quotientEquiv`, simple équivalence de types (`≃`) ;
  - la structure métrique, portée uniquement par `SeparationQuotient (SepSpace …)`.

  Aucun transport de métrique vers `ObsQuotient` n'est défini.
- Les passages `toSep` et `ofSep` sont des identités explicites. Les énoncés ne reposent pas sur
  une coercition implicite entre `𝔛` et `SepSpace`.

## 5. Portée topologique

- Les résultats ultramétriques (§ 3.2 à 3.6) ne demandent **aucune continuité** de la jauge.
- Quatre notions sont distinctes :
  - l'**ordre des profondeurs**, avec `sepDist_le_sepDist_iff` (inversion par la jauge) ;
  - la **filtration par budgets** (L1), avec l'identification des classes aux boules de rayon
    `φ(b)` ;
  - les **valeurs numériques** des distances, qui dépendent de `φ` ;
  - la **topologie induite**, qui peut dépendre de `φ`. Avec `Gauge.jump`, le quotient est discret
    quels que soient les coûts ; pour `expNeg`, aucune affirmation de discrétion n'est faite.

  Deux jauges ont les mêmes comparaisons (`sepDist_le_sepDist_iff_gauge`) et la même filtration.
- Il n'y a ni théorie de l'équivalence topologique des jauges, ni compatibilité présupposée avec
  les topologies de I et J.

## 6. Écarts par rapport à L0

- **Ajouts** non listés en L0 :
  - `Gauge.injective`, `Gauge.pos_iff`, `Gauge.lt_iff`, `Gauge.expNeg_zero` ;
  - `sepDist_le_sepDist_iff`, `sepDist_le_sepDist_iff_gauge` ;
  - `toSep`/`ofSep`, `sepMk` et leurs lemmes ;
  - les cas de budget `0` et `+∞` ;
  - la trichotomie dans le quotient ;
  - `Gauge.jump`, `discreteTopology_of_gap` et `discreteTopology_jump`.

  Ces trois derniers documentent formellement le cas de la jauge à saut prévu par l'arbitrage
  (§ 7 du message) : un témoin ponctuel, sans théorie générale.
- **Changements de forme par rapport au prototype** :
  - la déclaration `inseparable_iff` devient `inseparable_toSep_iff`, formulée sur `toSep` ;
  - `quotientEquiv` est désormais défini via `sepMk`.

  Les énoncés mathématiques sont inchangés.
- La boule de rayon `e^{-b}` est obtenue comme **spécialisation** de la jauge générale, comme
  demandé.
- L'invariance, les résumés, la regraduation et les autres témoins restent reportés à L3.

Aucun nouvel écart avec le manuscrit. Les résultats confirment l'exactitude de
`cor:L-geometrie-ultrametrique` et de `cor:L-boules-budgets` pour toute jauge.

## 7. Compilation

- `lake env lean IWS/AnnexL/Geometry.lean` : aucun message.
- `lake build` (incrémental) : succès, **6746 tâches**. Seuls les avertissements « module
  system » de Mathlib apparaissent, comme pour les modules antérieurs.
- Jetons interdits dans `IWS/AnnexL/` (`sorry`, `admit`, `axiom`, `native_decide`,
  `set_option`, `unsafe`, `implemented_by`) : aucun.

## 8. Audits

**Audit ciblé** `scripts/AuditL2.lean`, archivé : **68 constantes** (49 théorèmes,
16 définitions, 3 « autres »), toutes `[Classical.choice, Quot.sound, propext]`, sans `sorryAx`.
Elles se décomposent ainsi :
- **50 écrites** ;
- **18 engendrées** :
  - projections `Gauge.toFun`, `Gauge.strictAnti`, `Gauge.map_top` ;
  - auxiliaires de structure `Gauge.mk`, `rec`, `recOn`, `casesOn`, `ctorIdx`, `noConfusion`,
    `noConfusionType`, `mk.noConfusion`, `mk.inj`, `mk.injEq`, `mk.sizeOf_spec`,
    `mk.congr_simp` ;
  - lemmes d'équation `expNeg.eq_1`, `jump.eq_1`, `sepDist.eq_1`.

**Audit global** `scripts/AuditAxioms.lean` : **1699** théorèmes, soit 1650 + 49 ; axiomes
`[Quot.sound, Classical.choice, propext]` ; aucun `sorryAx`.

**Non-régression** (comparaison normalisée avec les archives) :
- `AuditL1`, `AuditHKCertification`, `AuditHKAttribution`, `AuditHKEquations`, `AuditAnnexG` :
  identiques en contenu, sans écart d'attribution ;
- `AuditScalarCertification` : seul l'écart de format connu de la ligne `CHOICE`.

## 9. Bilan

- **Démontrés** :
  - la pseudo-ultramétrique pour toute jauge strictement décroissante, sans continuité ;
  - la distance nulle ⇔ `∼` et `Inseparable` ⇔ `∼` ;
  - le quotient métrique ultramétrique et son équivalence canonique avec `ObsQuotient` ;
  - les boules ⇔ budgets, pour la jauge générale puis exponentielle, budgets `0` et `+∞` compris,
    en distinguant pseudo-espace et quotient ;
  - la dichotomie des boules ;
  - l'indépendance des comparaisons vis-à-vis de la jauge ;
  - le quotient discret pour une jauge à saut.
- **Hypothèses et énoncés** : aucun changement des interfaces G, K ou L1.
- **Difficultés mathématiques** : aucune.
- **Difficultés techniques** : non-calculabilité de `sepMk`, application explicite des lemmes
  ultramétriques de Mathlib (résolues).
- **Prochain objectif**, après validation et commit : L3, `Invariance.lean` et `Toy.lean`.

Précision validée : `discreteTopology_jump` établit la discrétude **pour la jauge considérée**.
Il ne démontre pas à lui seul une différence effective avec la topologie exponentielle sur un même
domaine. Avec `sepDist_le_sepDist_iff_gauge`, il sera recensé au bilan scientifique, en
distinguant équivalence observationnelle, filtration par budgets, ordre des distances, valeurs
numériques des distances et topologie induite.
