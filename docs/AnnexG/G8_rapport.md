# Annexe G — Rapport G8 : complexité et profondeur de séparabilité (`IWS/AnnexG/SeparationDepth.lean`)

Statut : **validé** (G8 commité sur `annexe-g/formalisation`). Voir § 12 pour les précisions
de validation et § 13 pour une réserve de recherche.

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (`6ec4905`),
section `annexe-histoires-c-independance` (l. 578–636) : `prop:G-c-independance-quotient`,
`eq:annexe-G-longueur-separation`, convention `ℓ = +∞`. Dossier : `G0_conception.md`, § 5 (G8),
§ 7 (P5).

## 1. Fichiers

| Fichier | Nature |
|---|---|
| `IWS/AnnexG/SeparationDepth.lean` | Nouveau : 22 déclarations publiques, 4 auxiliaires privées pour les exemples |
| `IWS.lean` | Ajout d'un import |
| `docs/AnnexG/G8_rapport.md` | Ce rapport |

**Imports.** Le module importe `Monotonicity` (G6, pour `Refines` et la couche réponse) et
`Mathlib.Basic.ENNReal.Basic`. `budget` (G1) est disponible par transitivité. Il n'importe ni
le transport (G4), ni Nerode (G5), ni le système inverse (G7).

**Couche réponse.** Aucun énoncé n'utilise `Φ`, `Exec` ni une lecture : seules interviennent
`R : 𝔛 → 𝔐 → 𝒴`, des classes et `c`. La dépendance technique indirecte vers `Executions` reste
la même qu'en G6.

## 2. Définitions

```lean
def sepSet (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) (X Y : 𝔛) : Set (FreeMonoid E) :=
  {H | H ∈ 𝔅 ∧ R X H ≠ R Y H}
noncomputable def sepDepth (c : FreeMonoid E → ℝ≥0) (R) (𝔅) (X Y) : ℝ≥0∞ :=
  ⨅ H ∈ sepSet R 𝔅 X Y, (c H : ℝ≥0∞)
```

- `c` est à valeurs **finies non négatives** (`ℝ≥0`), et `sepDepth` est à valeurs dans `ℝ≥0∞`.
- La convention `ℓ = +∞` du manuscrit est exactement l'infimum vide dans `ℝ≥0∞`. Ce n'est pas
  une clause ajoutée.
- `sepSet` ne dépend pas de `c` : la remarque « même si l'ensemble des histoires séparatrices
  reste identique » est donc définitionnelle.

## 3. Signatures et hypothèses

| Déclaration | Énoncé | Hypothèses |
|---|---|---|
| `mem_sepSet` | `H ∈ sepSet R 𝔅 X Y ↔ H ∈ 𝔅 ∧ R X H ≠ R Y H` | aucune |
| `sepSet_eq_empty_iff` | `sepSet R 𝔅 X Y = ∅ ↔ ObsEquiv R 𝔅 X Y` | aucune |
| `sepSet_empty` | `sepSet R ∅ X Y = ∅` | aucune |
| `sepDepth_le` | `H ∈ 𝔅 → R X H ≠ R Y H → sepDepth c R 𝔅 X Y ≤ c H` | aucune |
| `le_sepDepth` | `(∀ H ∈ 𝔅, R X H ≠ R Y H → r ≤ c H) → r ≤ sepDepth c R 𝔅 X Y` | aucune |
| `sepDepth_eq_top_iff` | `sepDepth c R 𝔅 X Y = ⊤ ↔ ObsEquiv R 𝔅 X Y` | aucune (vaut pour toute `c`) |
| `sepDepth_lt_top_iff` | `sepDepth c R 𝔅 X Y < ⊤ ↔ ¬ ObsEquiv R 𝔅 X Y` | aucune |
| `sepDepth_eq_top_iff_indep` | `sepDepth c R 𝔅 X Y = ⊤ ↔ sepDepth c' R 𝔅 X Y = ⊤` | aucune |
| `sepDepth_empty` | `sepDepth c R ∅ X Y = ⊤` | aucune |
| `sepDepth_self`, `sepDepth_comm` | `ℓ(X,X) = ⊤`, `ℓ(X,Y) = ℓ(Y,X)` | aucune |
| `sepSet_mono_budget` | `sepSet R 𝔅₁ X Y ⊆ sepSet R 𝔅₂ X Y` | `𝔅₁ ⊆ 𝔅₂` |
| `sepSet_mono_refines` | `sepSet R₁ 𝔅 X Y ⊆ sepSet R₂ 𝔅 X Y` | `Refines R₁ R₂` |
| `sepDepth_anti_of_sepSet_subset` | `sepDepth c R₂ 𝔅₂ X Y ≤ sepDepth c R₁ 𝔅₁ X Y` | `sepSet R₁ 𝔅₁ X Y ⊆ sepSet R₂ 𝔅₂ X Y` |
| `sepDepth_anti_budget` | `sepDepth c R 𝔅₂ X Y ≤ sepDepth c R 𝔅₁ X Y` | `𝔅₁ ⊆ 𝔅₂` |
| `sepDepth_anti_refines` | `sepDepth c R₂ 𝔅 X Y ≤ sepDepth c R₁ 𝔅 X Y` | `Refines R₁ R₂` |
| `sepDepth_anti` | `sepDepth c R₂ 𝔅₂ X Y ≤ sepDepth c R₁ 𝔅₁ X Y` | `𝔅₁ ⊆ 𝔅₂`, `Refines R₁ R₂` |
| `exists_sepDepth_ne` | `∃ c c' R 𝔅 X Y, sepDepth c R 𝔅 X Y ≠ sepDepth c' R 𝔅 X Y` | exemple |
| `exists_sepDepth_eq_zero` | `∃ c R 𝔅 X Y, ¬ ObsEquiv R 𝔅 X Y ∧ sepDepth c R 𝔅 X Y = 0` | exemple |
| `exists_budget_quotient_depends` | `∃ c c' b R X Y, ObsEquiv R (budget c b) X Y ∧ ¬ ObsEquiv R (budget c' b) X Y` | exemple |

**Hypothèses non requises.**
- `c` n'est supposée ni additive, ni croissante par préfixe, ni strictement positive.
- Le budget peut être vide, et l'ensemble séparateur aussi.
- Aucune hypothèse sur `𝔛`, `E` ni `𝒴`. Les codomaines de `R₁` et `R₂` sont distincts.
- `Refines` ne demande que l'existence d'une projection de lecture, ni injective ni surjective.

**Sens de l'antitonie.** L'enrichissement observationnel augmente l'ensemble séparateur, donc
**diminue** l'infimum : une paire est séparée « plus tôt » (ou aussi tôt) à un niveau plus riche.
Elle est non stricte, et aucune compensation entre budget et résolution n'est affirmée.

## 4. Exemples

Les trois exemples ont le même cadre : `E = Unit`, `𝔛 = Bool`, et la réponse
`exResp X H = X || H.toList.isEmpty`. L'histoire vide ne sépare rien, et toute histoire non vide
lit l'état.

| Exemple | Construction | Contenu |
|---|---|---|
| `exists_sepDepth_ne` | `𝔅 = 𝔐`, `c ≡ 0`, `c' ≡ 1` | Profondeurs `0` et `1` avec le **même** ensemble séparateur |
| `exists_sepDepth_eq_zero` | `𝔅 = 𝔐`, `c ≡ 0` | Paire **non équivalente** de profondeur nulle : aucune positivité stricte |
| `exists_budget_quotient_depends` | `c = longueur`, `c' ≡ 0`, `b = 0` | `𝔅_0^c = {ε}` ne sépare pas, et `𝔅_0^{c'} = 𝔐` sépare |

Dans le troisième exemple, le changement de `c` modifie la **classe** `budget c b` (G1), et non
la définition de `∼`.

## 5. Correspondance avec `prop:G-c-independance-quotient`

| Élément du manuscrit | Déclaration | Statut |
|---|---|---|
| « `∼_{𝔅,𝔯}` ne dépend d'aucune fonction de complexité `c` » | **Métathéorique** : `ObsEquiv R 𝔅` n'a pas `c` pour argument. Ombre formelle : `sepDepth_eq_top_iff` (pour toute `c`) et `sepDepth_eq_top_iff_indep` | Conforme ; précision P5 du dossier |
| « la profondeur […] dépend de `c` » | `exists_sepDepth_ne` | Exemple certifié (existentiel) |
| `𝔅_b^c = {H : c(H) ≤ b}` ; « changer `c` peut changer […] le quotient » | `budget` (G1), `exists_budget_quotient_depends` | Exemple certifié |
| « ce changement passe par la classe admissible » | l'exemple modifie `budget c b`, pas `ObsEquiv` | Conforme |
| `eq:annexe-G-longueur-separation` | `sepDepth` | **Historique, exact** |
| « Cette valeur change lorsque `c` change, même si l'ensemble des histoires séparatrices reste identique » | `sepSet` indépendant de `c` ; `exists_sepDepth_ne` | Conforme |
| Convention `ℓ = +∞` si aucune histoire ne sépare | `sepDepth_eq_top_iff` | **Historique, exact** (infimum vide) |
| « relative au quadruplet `(X,Y,𝔅,𝔯)`, puis à `c` » ; « deux budgets peuvent donner des valeurs différentes de `ℓ` » (l. 800–802) | signature de `sepDepth` ; `sepDepth_anti_*` | Conforme |
| Monotonie de `ℓ` sous enrichissement | `sepDepth_anti_budget`, `sepDepth_anti_refines`, `sepDepth_anti` | **Enrichissement** (dossier § 5), non énoncé explicitement par le manuscrit |
| Tableau de portée : « classe minimale » | aucune hypothèse sur `𝔅` | Conforme |

**Domaine de `ℓ`.** Le manuscrit définit `ℓ` « pour une paire non équivalente », puis l'étend à
`+∞` par convention. `sepDepth` est total et réalise les deux clauses à la fois.

## 6. Écarts avec le dossier de conception

1. **Forme de l'infimum.** Le dossier écrivait `⨅ H ∈ {H | H ∈ 𝔅 ∧ R X H ≠ R Y H}`. Cet ensemble
   est nommé `sepSet`, sans changer la définition.
2. **Ajouts.**
   - Sur l'ensemble séparateur : `sepSet`, `mem_sepSet`, `sepSet_eq_empty_iff`, `sepSet_empty`.
   - Sur la profondeur : `le_sepDepth`, `sepDepth_lt_top_iff`, `sepDepth_empty`,
     `sepDepth_self`, `sepDepth_comm`.
   - Antitonie : les cas particuliers, `sepSet_mono_*` et `sepDepth_anti_of_sepSet_subset`.
   - `exists_sepDepth_eq_zero`, qui rend formelle la remarque du dossier « rien n'empêche
     `c ε = 0` avec `ε` séparante ».
3. **Exemples.** Les deux exemples du dossier (`exists_sepDepth_ne`,
   `exists_budget_quotient_depends`) sont repris avec la signature prévue.

## 7. Ce qui n'est pas affirmé

- L'infimum n'est pas supposé atteint. Aucun énoncé ne fournit une histoire séparatrice de
  complexité minimale.
- Aucune positivité stricte pour les paires non équivalentes (`exists_sepDepth_eq_zero`).
- Aucune structure métrique ou ultramétrique, et pas de distance `d_{c,𝔅,𝔯}` : l'annexe L est
  hors périmètre.
- **Distinction avec le volume II.** `sepDepth` est un infimum de **complexité**, et la
  docstring le rappelle. Ce n'est pas la profondeur événementielle du volume II (`≡_k^𝓗`,
  comptée en nombre de Kairos).
- Aucune extension aux équivalences ancrées ni au système inverse.

## 8. Compilation

- `lake env lean IWS/AnnexG/SeparationDepth.lean` : 0 erreur, 0 avertissement. L'import
  obsolète `Mathlib.Data.ENNReal.Basic` a été remplacé par `Mathlib.Basic.ENNReal.Basic`.
- `lake build` complet : succès, 6668 tâches.
- Aucun `sorry`, `admit` ni `axiom` dans `IWS/AnnexG/`.

## 9. Audit des axiomes (`#print axioms`, 22 déclarations publiques)

| Dépendances | Nombre | Déclarations |
|---|---|---|
| aucune | 4 | `sepSet`, `mem_sepSet`, `sepSet_mono_budget`, `sepSet_mono_refines` |
| `[propext, Classical.choice, Quot.sound]` | 18 | toutes les autres |

Aucune dépendance à `sorryAx`. `Classical.choice` est autorisée par les consignes. Dans
l'implémentation actuelle, elle a deux provenances :

1. **`ℝ≥0∞`.** Le treillis complet `ℝ≥0∞` est construit sur `ℝ` dans Mathlib, avec des
   instances classiques. Les énoncés portant sur `sepDepth` en héritent.
2. **`sepSet_eq_empty_iff`.** Le sens « vide ⇒ équivalence » passe de « pas de `H` avec
   `R X H ≠ R Y H` » à `R X H = R Y H`. C'est une élimination de la double négation : elle est
   non constructive en l'absence d'égalité décidable sur `𝒴`, qui n'est pas supposée.

Aucune indispensabilité logique de `Classical.choice` n'est affirmée pour toute formalisation
possible. Elle n'a pas été éliminée artificiellement, par exemple en ajoutant une hypothèse
`DecidableEq 𝒴` ou en changeant le codomaine.

## 10. Difficultés

- **Mathématiques.** Aucune. La première partie de la proposition est métathéorique. Elle est
  rendue par l'absence de `c` dans `ObsEquiv` et par son ombre formelle, conformément à P5.
- **Techniques.** `zero_le` est désormais un terme et non une fonction. `Mathlib.Data.ENNReal`
  est déplacé dans `Mathlib.Basic.ENNReal`.

## 11. Prochain objectif

Après validation : commit de G8, puis G9 (`Summaries.lean`) :
- résumés suffisants, `IsSufficientSummary` ;
- monotonie dans le sens grossier ;
- factorisation par l'image `Set.range Z`.

## 12. Précisions de validation

- **Validé.** Les 22 déclarations, la formalisation de `prop:G-c-independance-quotient`, et les
  résultats de compilation et d'audit. L'antitonie reste un **enrichissement** distinct du
  manuscrit historique.
- **Effet de `c`.** Un changement de complexité **peut** modifier la profondeur
  (`exists_sepDepth_ne`), mais ne la modifie **pas nécessairement**. Par exemple, si l'ensemble
  séparateur est vide, la profondeur vaut `⊤` pour toute `c`.
- **Deux dépendances distinctes.**
  - *Directe.* À classe fixée, `∼_{𝔅,𝔯}` est indépendante de `c`.
  - *Indirecte.* Lorsque `c` définit le budget, le quotient change via la classe
    (`exists_budget_quotient_depends`).
- **Ni atteinte ni positivité.** L'atteinte de l'infimum et la positivité stricte de la
  profondeur des paires séparées ne sont pas supposées.
- **Volume II.** `sepDepth` reste distincte de la profondeur événementielle du volume II.
- **`Classical.choice`.** Validée dans l'implémentation actuelle, avec la provenance documentée
  au § 9. Son indispensabilité logique n'est pas affirmée.

## 13. Réserve de recherche (hors certification)

À budget `𝔅`, résolution `𝔯` et complexité `c` fixés, l'inclusion des ensembles séparateurs
`sepSet R 𝔅 X Z ⊆ sepSet R 𝔅 X Y ∪ sepSet R 𝔅 Y Z` est vraie. En effet, si
`R X H = R Y H` et `R Y H = R Z H`, alors `R X H = R Z H`. Elle entraîne

`ℓ(X,Z) ≥ min(ℓ(X,Y), ℓ(Y,Z))`.

Cette observation est consignée **sans formalisation**. Aucun module Lean n'est ouvert pour
elle, et aucune structure métrique ou ultramétrique n'est introduite.
