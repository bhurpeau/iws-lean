# Annexe G — Rapport G1 : histoires (`IWS/AnnexG/Histories.lean`)

Statut : **validé** (message « Validation de G1 et ouverture de G2 »), après les précisions du
§ 11 sur les complexités et la portée de `histMap_eq_of_ne`.

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (`6ec4905`).
Dossier de conception : `G0_conception.md`, § 2 (G1).

## 1. Fichiers

| Fichier | Nature |
|---|---|
| `IWS/AnnexG/Histories.lean` | Nouveau module, qui n'importe que Mathlib |
| `IWS.lean` | Ajout de `import IWS.AnnexG.Histories` |
| `docs/AnnexG/G1_rapport.md` | Ce rapport |

Aucun autre fichier Lean n'est modifié. Les certifications historiques (A, C, D) sont intactes, et
leurs énoncés et preuves sont inchangés.

## 2. Définitions et signatures implémentées (espace de noms `IWS.AnnexG`)

```lean
variable {E 𝔛 : Type*}

def histMap (Φ : E → 𝔛 → 𝔛) (H : FreeMonoid E) (X : 𝔛) : 𝔛 :=
  H.toList.foldl (fun x e => Φ e x) X
def IsPrefixClosed (𝔅 : Set (FreeMonoid E)) : Prop := ∀ H₁ H₂, H₁ * H₂ ∈ 𝔅 → H₁ ∈ 𝔅
def IsContinuationClosed (𝔅 : Set (FreeMonoid E)) : Prop := ∀ H₀ ∈ 𝔅, ∀ H ∈ 𝔅, H₀ * H ∈ 𝔅
def contClass (H₀ : FreeMonoid E) (𝔅 : Set (FreeMonoid E)) : Set (FreeMonoid E) :=
  {H | H₀ * H ∈ 𝔅}
def budget [Preorder V] (c : FreeMonoid E → V) (b : V) : Set (FreeMonoid E) := {H | c H ≤ b}
def IsPrefixMonotone [Preorder V] (c : FreeMonoid E → V) : Prop := ∀ H₁ H₂, c H₁ ≤ c (H₁ * H₂)
def cumulative [AddCommMonoid V] (w : E → V) (H : FreeMonoid E) : V := (H.toList.map w).sum
```

Ces définitions sont identiques à celles du dossier, sauf `cumulative`, qui est ajoutée (voir § 5).

- **Histoires et histoire vide.** `𝔐 = FreeMonoid E`, `ε = 1`, et la concaténation est `*`. Aucune
  définition nouvelle n'est nécessaire.
- **Classe minimale.** C'est un simple `Set (FreeMonoid E)`, sans prédicat ni hypothèse.

## 3. Théorèmes démontrés (57 déclarations, dont 7 définitions)

**Action chronologique à droite.**
- `histMap_one`, `histMap_one_apply` : `Φ_ε = id`.
- `histMap_of` : `Φ_{(e)} = Φ_e`.
- `histMap_mul`, `histMap_mul_apply` : `eq:annexe-G-composition`.
- `histMap_of_mul`, `histMap_mul_of`, `histMap_mul_mul_apply` : formes dérivées.
- `histMap_eq_of_ne` : **possibilité** de non-injectivité de `𝓗 ↦ Φ_𝓗`. Le lemme exhibe une action
  (toutes les transitions égales à l'identité) pour laquelle deux histoires distinctes ont la même
  transformation. Ce n'est pas une propriété de toutes les actions.

**Niveaux de fermeture.**
- `one_mem_of_isPrefixClosed` : une classe préfixe-fermée et non vide contient `ε`. C'est une
  conséquence, et non une hypothèse.
- Préfixe-fermeture : `isPrefixClosed_univ`, `isPrefixClosed_empty`, `IsPrefixClosed.inter`,
  `isPrefixClosed_iInter`.
- Stabilité par continuation : `isContinuationClosed_univ` (stabilité automatique sur `𝔐`),
  `isContinuationClosed_empty`, `IsContinuationClosed.inter`.

**Continuations après un préfixe (`contClass`).**
- `mem_contClass`, `contClass_one` (`ε⁻¹𝔅 = 𝔅`), `contClass_mul` (`(𝓗₀𝓗₁)⁻¹𝔅 = 𝓗₁⁻¹(𝓗₀⁻¹𝔅)`).
- Opérations ensemblistes : `contClass_univ`, `contClass_empty`, `contClass_mono`,
  `contClass_inter`, `contClass_iInter`.
- `one_mem_contClass` : `ε ∈ 𝓗₀⁻¹𝔅 ↔ 𝓗₀ ∈ 𝔅`.
- `IsPrefixClosed.contClass` : la préfixe-fermeture passe à `𝓗₀⁻¹𝔅`.
- `mem_of_contClass_nonempty` : si `𝔅` est préfixe-fermée et `𝓗₀⁻¹𝔅 ≠ ∅`, alors `𝓗₀ ∈ 𝔅`.
- `subset_contClass` et `isContinuationClosed_iff_subset_contClass` : `𝔅` est stable par
  continuation si et seulement si `𝔅 ⊆ 𝓗₀⁻¹𝔅` pour tout `𝓗₀ ∈ 𝔅`.

**Budgets.**
- `mem_budget`, `budget_mono` : le budget est croissant en sa borne.
- `isPrefixClosed_budget` : un budget défini par une complexité croissante par préfixe est
  préfixe-fermé (`annexe-histoires-fermetures`).
- Budgets vectoriels, avec l'ordre produit :
  - `budget_pi`, `budget_prod` : un budget vectoriel est l'intersection des budgets de ses
    composantes, donc sans compensation entre elles ;
  - `isPrefixMonotone_pi_iff`, `IsPrefixMonotone.prod` : une complexité vectorielle est croissante
    par préfixe si ses composantes le sont.
- Complexités cumulatives : `cumulative_one`, `cumulative_of`, `cumulative_mul`,
  `isPrefixMonotone_cumulative`, `isPrefixClosed_budget_cumulative`, `cumulative_one_eq_length`
  (nombre d'épisodes).

**Les deux niveaux de fermeture sont distincts** (pour tout alphabet non vide).
- `not_isContinuationClosed_budget_length_le_one` : le budget « au plus un épisode » est
  préfixe-fermé mais pas stable par continuation.
- `isContinuationClosed_nonempty` et `not_isPrefixClosed_nonempty` : les histoires non vides
  forment une classe stable par continuation mais non préfixe-fermée.

## 4. Hypothèses utilisées

- **`𝔛` et `E`.** Ce sont des types quelconques, sans aucune structure. `Φ` est une fonction
  quelconque `E → 𝔛 → 𝔛` : elle n'est supposée ni injective, ni surjective, ni inversible, ni à
  valeurs distinctes.
- **Budgets.** `[Preorder V]` suffit. Aucune antisymétrie ni aucun ordre total n'est supposé.
  Pour les budgets vectoriels, l'ordre est le produit (`Pi` ou `Prod`).
- **Complexités cumulatives.** `[AddCommMonoid V]` suffit pour la définition et l'additivité. Pour
  la croissance, il faut en plus `[PartialOrder V] [CanonicallyOrderedAdd V]` ; c'est le cas de
  `ℕ` et de `ℝ≥0`. C'est le cadre ordonné minimal qui garantit `a ≤ a + b`.
- **Exemples de distinction.** Ils prennent seulement un élément `e : E`.
- **Aucune hypothèse** n'impose `ε ∈ 𝔅`, aucune fermeture n'est imposée aux classes, et aucune
  identification d'histoires n'est faite par leur effet.

## 5. Écarts avec le dossier de conception

Aucun écart sur les signatures prévues au § 2 du dossier. Il y a seulement des compléments, sans
extension scientifique.

1. **`cumulative` est ajoutée.** Le manuscrit affirme que les « contraintes cumulatives usuelles
   (nombre d'épisodes, durée totale, dose) » sont préfixe-fermées. `cumulative` et
   `isPrefixClosed_budget_cumulative` certifient cette affirmation. Elle n'était pas formalisée
   dans le dossier.
2. **Budgets vectoriels.** Le dossier ne prévoyait que `[Preorder V]`. Les lemmes `budget_pi` et
   `budget_prod` rendent explicite l'absence de compensation, comme le dit le manuscrit (« évite
   d'imposer trop tôt une compensation arbitraire »).
3. **Lemmes de distinction.** Ils certifient que fermeture par préfixes et stabilité par
   continuation ne s'impliquent pas, conformément au manuscrit (« Les deux dernières propriétés
   sont distinctes »).
4. **Les égalités de `histMap` sont énoncées sous deux formes**, entre fonctions (`= id`, `∘`) et
   ponctuelle (`_apply`), pour faciliter l'usage en G2 à G5.
5. **Aucune décomposition `𝓔 = 𝓔_act ∪ 𝒟`**, comme prévu. Délais et regraines restent des lettres
   de `E` ; c'est documenté dans la docstring du module.

## 6. Compilation

- `lake env lean IWS/AnnexG/Histories.lean` : 0 erreur, 0 avertissement.
- `lake build IWS.AnnexG.Histories` : succès.
- `lake build` complet : succès, 6652 tâches. Les avertissements affichés sont tous antérieurs et
  hors de G :
  - dépréciations dans `IWS/Core` ;
  - remarques de Lake sur le « module system » de Mathlib, émises pour tous les fichiers du dépôt,
    par exemple 366 fois pour `IWS.AnnexD.Appropriation`.
- Aucun `sorry`, `admit` ni `axiom` dans le module.

## 7. Audit des axiomes (`#print axioms`, 57 déclarations)

| Dépendances | Nombre | Déclarations |
|---|---|---|
| aucune | 6 | `histMap`, `histMap_of`, `budget`, `mem_budget`, `budget_mono`, `cumulative` |
| `[propext]` | 1 | `cumulative_of` |
| `[propext, Quot.sound]` | 50 | toutes les autres |

Aucune dépendance à `Classical.choice`, aucun `sorryAx`, et aucun axiome hors de la liste
autorisée. Le script d'audit est un fichier `#print axioms` jetable, hors dépôt. La section
« Annexe G » de `audits/AuditAxioms-lean-4.36.0.txt` sera ajoutée en fin de cadre abstrait, comme
prévu au § 8 du dossier.

## 8. Correspondance avec l'annexe G harmonisée

| Passage (label) | Déclarations |
|---|---|
| `annexe-histoires-monoide` : `𝔐 = 𝓔*`, `ε`, `·` | `FreeMonoid E`, `1`, `*` (Mathlib) |
| idem, `Φ_𝓗 = Φ_{eₙ} ∘ ⋯ ∘ Φ_{e₁}`, `Φ_ε = Id` | `histMap`, `histMap_one`, `histMap_of` |
| `eq:annexe-G-composition` | `histMap_mul`, `histMap_mul_apply` |
| D-06, A-H1 (délais et regraines dans l'alphabet) | docstring du module, sans objet dédié |
| `annexe-histoires-admissibilite` : classe déclarée `𝔅 ⊆ 𝔐` | `Set (FreeMonoid E)` |
| `annexe-histoires-fermetures`, classe minimale | `Set (FreeMonoid E)`, sans hypothèse |
| idem, classe préfixe-fermée | `IsPrefixClosed`, `one_mem_of_isPrefixClosed` |
| idem, « budgets […] automatiquement préfixe-fermés » | `isPrefixClosed_budget`, `isPrefixClosed_budget_cumulative` |
| idem, stabilité par continuation, automatique sur `𝔐` | `IsContinuationClosed`, `isContinuationClosed_univ` |
| idem, « les deux dernières propriétés sont distinctes » | `not_isContinuationClosed_budget_length_le_one`, `isContinuationClosed_nonempty`, `not_isPrefixClosed_nonempty` |
| `eq:annexe-G-quotient-gauche` | `contClass` et ses lemmes |
| `annexe-histoires-budgets`, `eq:annexe-G-complexite-vectorielle`, `eq:annexe-G-budget-vectoriel` | `budget`, `budget_pi`, `budget_prod`, `isPrefixMonotone_pi_iff` |
| idem, graduations `|𝓗|_ep`, durée, dose | `cumulative`, `cumulative_one_eq_length` |

**Non formalisé en G1, et hors du périmètre de G1.**
- La fonction scalaire `c : 𝔐 → ℝ₊` qui ordonne les histoires séparatrices relève de G8.
- `budget` accepte une telle fonction, mais la profondeur de séparation n'est pas abordée ici.

## 9. Difficultés

- **Mathématiques.** Aucune.
- **Techniques.** Elles étaient mineures et sont résolues :
  - `FreeMonoid.length` est déprécié, d'où l'usage de `toList.length` ;
  - l'import `Mathlib.Data.Set.Lattice` est déprécié, remplacé par `.Indexed` ;
  - l'égalité `H = 1` passe par `FreeMonoid.ext`.

## 10. Prochain objectif

Après validation : commit de G1 sur `annexe-g/formalisation`, puis G2 (`Executions.lean` et
`Readouts.lean`) selon le dossier.

## 11. Précisions demandées à la validation (complexités, portée)

**Portée de `histMap_eq_of_ne`.** La docstring du lemme et celle du module le présentent comme
un exemple d'action, qui montre la *possibilité* de non-injectivité. Ce n'est pas une propriété de
toutes les actions. L'identité des histoires (égalité de mots) reste distincte de l'égalité des
transformations qu'elles induisent.

**Hypothèses algébriques de `cumulative`.**
- La définition et l'additivité (`cumulative_mul`) ne demandent que `[AddCommMonoid V]`.
- **L'additivité seule n'entraîne pas la croissance par préfixe.** Le lemme
  `not_isPrefixMonotone_cumulative_neg` le certifie : avec `w = -1` dans `ℤ`, la complexité est
  additive mais pas croissante.
- La croissance exige la non-négativité des contributions, assurée de l'une des deux façons
  suivantes :
  - **par le type** : `isPrefixMonotone_cumulative` et `isPrefixClosed_budget_cumulative`, sous
    `[PartialOrder V] [CanonicallyOrderedAdd V]`, avec `a ≤ a + b` dans `ℕ` ou `ℝ≥0` ;
  - **par hypothèse explicite** : `isPrefixMonotone_cumulative_of_nonneg` et
    `isPrefixClosed_budget_cumulative_of_nonneg`, sous `[PartialOrder V] [IsOrderedAddMonoid V]`
    et `hw : ∀ e, 0 ≤ w e`, par exemple dans `ℝ` (lemme auxiliaire `cumulative_nonneg`).
- Pour la durée et la dose, la condition `w(e) ≥ 0` (durée `≥ 0`, contribution `g T ≥ 0`) est
  donc soit portée par le type, soit une hypothèse de ces deux lemmes. Elle n'est jamais omise.

**Portée de `budget_pi` et `budget_prod`.** La décomposition en intersection de budgets
élémentaires vaut pour les seuls budgets `budget c b`. Ce sont des budgets définis par une borne
`b` pour l'ordre produit, donc par des bornes composante par composante. Les docstrings précisent
que la décomposition ne s'étend pas aux ensembles inférieurs quelconques d'un espace produit.
Aucun énoncé ne porte sur eux.

**Effet.** 4 déclarations sont ajoutées (`cumulative_nonneg`,
`isPrefixMonotone_cumulative_of_nonneg`, `isPrefixClosed_budget_cumulative_of_nonneg`,
`not_isPrefixMonotone_cumulative_neg`), et un import Mathlib
(`Mathlib.Algebra.Order.BigOperators.Group.List`). Les docstrings sont précisées. Aucun énoncé
existant n'est modifié. Après ces ajouts :
- 57 déclarations ;
- 0 erreur et 0 avertissement ;
- dépendances axiomatiques : 6 aucune, 1 `[propext]`, 50 `[propext, Quot.sound]`.
