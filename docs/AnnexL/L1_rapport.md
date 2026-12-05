# Annexe L — L1 : profondeur de séparabilité et filtration

Date : 5 décembre 2026. Branche : `annexe-l/l1`, issue de L0 (`c9f3b75`, poussé sur
`annexe-l/l0-conception`). Statut : **validé** (message « Annexe L — Validation de L1 et ouverture de L2 »). Source :
`Volume_I/Annexes/IWS_ANNEXE_L.tex` au tag `iws-notations-v1.0` (`6ec4905`).

## 1. Fichiers

| Fichier | Nature |
|---|---|
| `IWS/AnnexL/Depth.lean` | **nouveau** module (namespace `IWS.AnnexL`) |
| `IWS.lean` | **+1 ligne** : `import IWS.AnnexL.Depth`, après `IWS.AnnexK.Toy` |
| `scripts/AuditL1.lean` | **nouveau** script d'audit ciblé, sur le modèle de `AuditHK1a.lean` |
| `audits/AuditL1-lean-4.36.0.txt` | **nouvelle** archive de l'audit ciblé |
| `docs/AnnexL/L1_rapport.md` | ce rapport |

Imports de `Depth.lean` : `IWS.AnnexG.SeparationDepth` et `Mathlib.Order.WellFoundedSet`. Le
module n'introduit ni jauge, ni structure métrique, ni dépendance envers K. Il ne modifie aucun
module certifié, script historique, manuscrit, copie `tex/`, ni `lakefile.toml`.

## 2. Résultats réutilisés (G, inchangés)

- `sepSet`, `sepDepth`, `sepDepth_le`, `le_sepDepth`, `sepDepth_eq_top_iff` (G8) ;
- `ObsEquiv`, `obsSetoid`, `obsEquiv_empty`, `obsEquiv_iUnion` (G3) ;
- `obsEquiv_mono_budget`, `obsSetoid_mono_budget` (G4).

`sepDepth` n'est **pas** redéfinie.

## 3. Déclarations et signatures

Variables : `{E 𝔛 𝒴 : Type*} {c : FreeMonoid E → ℝ≥0} {R : 𝔛 → FreeMonoid E → 𝒴}
{𝔅 : Set (FreeMonoid E)} {X Y Z : 𝔛}`. Aucune hypothèse sur `E`, `𝔛`, `𝒴`, `c` ou `𝔅`, sauf
mention contraire.

### 3.1 Non-séparation et inégalité forte (`prop:L-inegalite-ultrametrique`)

| Nom | Énoncé |
|---|---|
| `eq_of_lt_sepDepth` | `H ∈ 𝔅 → (c H : ℝ≥0∞) < sepDepth c R 𝔅 X Y → R X H = R Y H` |
| `min_sepDepth_le` | `min (sepDepth c R 𝔅 X Y) (sepDepth c R 𝔅 Y Z) ≤ sepDepth c R 𝔅 X Z` |

### 3.2 Budgets stricts

| Nom | Énoncé |
|---|---|
| `budgetLT` (def) | `budgetLT c 𝔅 b = {H \| H ∈ 𝔅 ∧ (c H : ℝ≥0∞) < b}`, `b : ℝ≥0∞` |
| `mem_budgetLT` | appartenance |
| `budgetLT_subset` | `budgetLT c 𝔅 b ⊆ 𝔅` |
| `budgetLT_mono` | `b₁ ≤ b₂ → budgetLT c 𝔅 b₁ ⊆ budgetLT c 𝔅 b₂` |
| `budgetLT_zero` | `budgetLT c 𝔅 0 = ∅` |
| `budgetLT_top` | `budgetLT c 𝔅 ⊤ = 𝔅` |
| `iUnion_budgetLT` | `⋃ b : ℝ≥0, budgetLT c 𝔅 b = 𝔅` |

### 3.3 Caractérisation et seuil de séparation (`cor:L-boules-budgets`, CN-L-arbre)

| Nom | Énoncé |
|---|---|
| `obsEquiv_budgetLT_iff` | `ObsEquiv R (budgetLT c 𝔅 b) X Y ↔ b ≤ sepDepth c R 𝔅 X Y` |
| `not_obsEquiv_budgetLT_iff` | `¬ ObsEquiv R (budgetLT c 𝔅 b) X Y ↔ sepDepth c R 𝔅 X Y < b` |
| `sepThreshold` | `sepDepth c R 𝔅 X Y = a → (∀ b ≤ a, ObsEquiv R (budgetLT c 𝔅 b) X Y) ∧ (∀ b, a < b → ¬ ObsEquiv R (budgetLT c 𝔅 b) X Y)` |

Aucun de ces énoncés ne suppose l'infimum atteint. `sepThreshold` vaut pour tout `a ∈ [0, +∞]`,
donc a fortiori pour une profondeur finie.

### 3.4 Filtration

| Nom | Énoncé |
|---|---|
| `obsEquiv_budgetLT_anti` | `b₁ ≤ b₂ → ObsEquiv R (budgetLT c 𝔅 b₂) X Y → ObsEquiv R (budgetLT c 𝔅 b₁) X Y` |
| `obsSetoid_budgetLT_anti` | `b₁ ≤ b₂ → obsSetoid R (budgetLT c 𝔅 b₂) ≤ obsSetoid R (budgetLT c 𝔅 b₁)` |
| `obsEquiv_budgetLT_zero` | niveau `0` : relation totale |
| `obsEquiv_budgetLT_top` | niveau `⊤` : `↔ ObsEquiv R 𝔅 X Y` |
| `obsEquiv_iff_forall_budgetLT` | `ObsEquiv R 𝔅 X Y ↔ ∀ b : ℝ≥0, ObsEquiv R (budgetLT c 𝔅 b) X Y` |

### 3.5 Cas limites

| Nom | Énoncé |
|---|---|
| `sepDepth_eq_top_iff_forall_budgetLT` | profondeur infinie ⇔ équivalence à tout budget strict fini |
| `sepDepth_eq_zero_iff_forall_budgetLT` | `sepDepth = 0 ↔ ∀ b, 0 < b → ¬ ObsEquiv R (budgetLT c 𝔅 b) X Y` |
| `sepDepth_eq_zero_of_cost` | `H ∈ 𝔅 → R X H ≠ R Y H → c H = 0 → sepDepth c R 𝔅 X Y = 0` (coût nul) |
| `obsEquiv_budgetLT_empty` | budget vide : `ObsEquiv R (budgetLT c ∅ b) X Y` |

### 3.6 Cas discret : atteinte de l'infimum

| Nom | Hypothèses | Conclusion |
|---|---|---|
| `sepSet_nonempty_of_attained` | `H ∈ sepSet R 𝔅 X Y` | `(sepSet R 𝔅 X Y).Nonempty` |
| `exists_sepDepth_eq_of_isWF` | `(sepSet R 𝔅 X Y).Nonempty`, `(c '' sepSet R 𝔅 X Y).IsWF` | `∃ H ∈ sepSet R 𝔅 X Y, sepDepth c R 𝔅 X Y = c H` |
| `exists_sepDepth_eq_of_finite` | `𝔅.Finite`, non-vacuité | idem |
| `exists_sepDepth_eq_of_nat` | `∀ H, ∃ n : ℕ, c H = n`, non-vacuité | idem |

La non-vacuité de l'ensemble séparateur est une **hypothèse explicite** dans chaque cas.

### 3.7 Témoin (`IWS.AnnexL.Witness`)

Alphabet `Unit`, coût `cInv H = 1/(n+1)` pour une histoire de `n` épisodes, réponse
`Rid X _ = X` sur `Bool`.

| Nom | Énoncé |
|---|---|
| `cInv`, `Rid` (defs) | coût et réponse du témoin |
| `sepSet_eq_univ` | toute histoire sépare `true` et `false` |
| `depth_zero` | `sepDepth cInv Rid univ true false = 0` |
| `not_attained` | `¬ ∃ H ∈ sepSet Rid univ true false, sepDepth cInv Rid univ true false = cInv H` |
| `threshold` | équivalence au niveau `0`, séparation à tout niveau `b > 0` |

**Totaux écrits : 31 déclarations** = 28 théorèmes + 3 définitions (`budgetLT`, `cInv`, `Rid`).

## 4. Écarts par rapport à L0

- **Témoin d'infimum non atteint placé dans `Depth.lean`**, sous `IWS.AnnexL.Witness`, et non
  dans `Toy.lean` (prévu en L3). Raison : le cas limite « infimum non atteint » est demandé en L1,
  et `Depth.lean` reste sans jauge, sans métrique et sans K. Les autres témoins (trois systèmes,
  saut, tolérance) restent prévus en L3.
- **Ajouts** non listés en L0 : `budgetLT_zero`, `budgetLT_top`, `iUnion_budgetLT`,
  `not_obsEquiv_budgetLT_iff`, `sepThreshold`, `obsSetoid_budgetLT_anti`,
  `sepDepth_eq_zero_iff_forall_budgetLT`, `sepDepth_eq_zero_of_cost`, ainsi que les trois formes
  du cas discret (bien fondé, fini, entier).
- La preuve de l'intersection passe désormais par `iUnion_budgetLT` et `obsEquiv_iUnion` (G3), et
  non plus par l'argument direct du prototype. L'énoncé est inchangé.
- Aucune hypothèse ajoutée ni affaiblie par rapport au prototype.

Aucun nouvel écart mathématique avec le manuscrit. L1 fournit l'appui positif de **CN-L-arbre**
(seuil exact sans atteinte, et atteinte sous non-vacuité dans le cas discret).

## 5. Compilation

- `lake env lean IWS/AnnexL/Depth.lean` : aucun message.
- `lake build` (incrémental) : succès, **6742 tâches**. Le seul avertissement pour
  `IWS.AnnexL.Depth` est l'avertissement « module system » de Mathlib, déjà présent pour les
  modules H–K.
- Jetons interdits (`sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `unsafe`,
  `implemented_by`) dans `IWS/AnnexL/` : aucun.

## 6. Audits

**Audit ciblé** `scripts/AuditL1.lean`, archivé dans `audits/AuditL1-lean-4.36.0.txt` :
**33 constantes** (30 théorèmes, 3 définitions). Elles se décomposent en 31 déclarations écrites
et 2 lemmes d'équation engendrés (`Witness.cInv.eq_1`, `Witness.Rid.eq_1`). Axiomes par
constante :
- `[Classical.choice, Quot.sound, propext]` : 29 ;
- `[Quot.sound, propext]` : 1 (`Witness.sepSet_eq_univ`) ;
- `[]` : 3 (`Witness.Rid`, `Witness.Rid.eq_1`, `sepSet_nonempty_of_attained`).

Aucun autre axiome, aucun `sorryAx`.

**Audit global** `scripts/AuditAxioms.lean` : **1650** théorèmes, soit 1620 + 30, axiomes
`[Quot.sound, Classical.choice, propext]`, aucun `sorryAx`.

**Non-régression** (comparaison normalisée avec les archives) :
- `AuditHKCertification`, `AuditHKAttribution`, `AuditHKEquations` : identiques en contenu, sans
  écart d'attribution ;
- `AuditAnnexG` (G11a) : identique en contenu ;
- `AuditScalarCertification` (G11b) : seul l'écart de format connu de la ligne `CHOICE`, avec des
  listes de 177 noms égales, comme en HK5.

## 7. Bilan

- **Démontrés** :
  - l'inégalité ultramétrique de séparabilité ;
  - la caractérisation `≡_b ⇔ ℓ ≥ b` et le seuil de séparation, sans atteinte de l'infimum ;
  - la filtration décroissante et son intersection ;
  - les cas limites ;
  - l'atteinte de l'infimum dans le cas discret sous non-vacuité ;
  - le témoin de profondeur nulle non atteinte.
- **Hypothèses et énoncés** : aucun changement des interfaces G ou K.
- **Difficultés mathématiques** : aucune nouvelle.
- **Difficultés techniques** : uniquement des noms Mathlib (résolues).
- **Prochain objectif**, après validation et commit de L1 : L2, `Geometry.lean`.

Validation : la finitude du budget, les coûts entiers et la bonne fondation sont des conditions
**suffisantes**, non nécessaires, d'atteinte de l'infimum ; l'existence d'un séparateur y reste
explicite.
