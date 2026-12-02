# Annexe G — Rapport G7 : système inverse des quotients d'observation (`IWS/AnnexG/InverseSystem.lean`)

Statut : **validé** (G7 commité sur `annexe-g/formalisation`). Voir § 12 pour les précisions
de validation.

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (`6ec4905`),
section `annexe-histoires-systeme-inverse`. Dossier : `G0_conception.md`, § 5 (G7).

## 1. Fichiers

| Fichier | Nature |
|---|---|
| `IWS/AnnexG/InverseSystem.lean` | Nouveau (20 déclarations). Importe uniquement `Monotonicity` (G6) |
| `IWS.lean` | Ajout d'un import |
| `docs/AnnexG/G7_rapport.md` | Ce rapport |

G1 à G6 ne sont pas modifiés, et aucun manuscrit n'est modifié. Le module n'importe ni le
transport (G4) ni Nerode (G5) et n'utilise ni `Φ`, ni `Exec`, ni lecture. La dépendance
technique indirecte vers `Executions` (via `Readouts`, pour `Refines`) est la même qu'en G6.

## 2. Projections entre quotients (couple fixé)

`R₁ : 𝔛 → 𝔐 → 𝒴₁`, `R₂ : 𝔛 → 𝔐 → 𝒴₂` (et `R₃`) ont des codomaines distincts. Le domaine des
réalisations `𝔛` est commun à tous les quotients.

| Déclaration | Énoncé | Hypothèses |
|---|---|---|
| `quotProj h` | `ObsQuotient R₂ 𝔅₂ → ObsQuotient R₁ 𝔅₁` (`q₂₁`, via `Quot.factor`) | `h : obsSetoid R₂ 𝔅₂ ≤ obsSetoid R₁ 𝔅₁` |
| `quotProj_mk` | `quotProj h (obsMk R₂ 𝔅₂ X) = obsMk R₁ 𝔅₁ X` (définitionnel) | `h` |
| `quotProj_wellDefined` | `obsMk R₂ 𝔅₂ X = obsMk R₂ 𝔅₂ Y → obsMk R₁ 𝔅₁ X = obsMk R₁ 𝔅₁ Y` | `h` |
| `quotProj_surjective` | `Surjective (quotProj h)` | `h` |
| `quotProj_refl` | `quotProj (le_refl (obsSetoid R 𝔅)) = id` | aucune |
| `quotProj_comp` | `quotProj h₂₁ ∘ quotProj h₃₂ = quotProj (h₃₂.trans h₂₁)` | `h₂₁`, `h₃₂` |
| `quotProj_injective_iff` | `Injective (quotProj h) ↔ obsSetoid R₁ 𝔅₁ ≤ obsSetoid R₂ 𝔅₂` | `h` |

**Aucune projection de lecture n'est choisie.**
- `q₂₁` est construite à partir de la seule inclusion des setoïdes, et non d'une `π₂₁`.
- (O4) n'est donc pas utilisée. La composition `q₃₁ = q₂₁ ∘ q₃₂` est automatique, comme le
  remarque le manuscrit (« la définition même de `q_{ji}([X]) = [X]` »).
- L'inclusion des setoïdes peut provenir de G6 (`obsSetoid_mono`) ou de toute autre source.

**Injectivité.** Elle n'est pas supposée. `quotProj_injective_iff` la caractérise : `q₂₁` est
injective si et seulement si l'enrichissement ne scinde aucune classe. G3 (`obsEquiv_relative`)
montre qu'une scission est possible.

## 3. Niveaux déclarés et préordre

```lean
variable {E 𝔛 κ ι : Type*} {𝒴 : ι → Type*}
@[ext] structure ObsLevel (𝔅 : κ → Set (FreeMonoid E)) (R : ∀ i, 𝔛 → FreeMonoid E → 𝒴 i) where
  budget : κ
  res : ι
instance : Preorder (ObsLevel 𝔅 R)   -- a ≤ b ↔ 𝔅 a.budget ⊆ 𝔅 b.budget ∧ Refines (R a.res) (R b.res)
```

| Déclaration | Énoncé |
|---|---|
| `ObsLevel.le_def` | `a ≤ b ↔ 𝔅 a.budget ⊆ 𝔅 b.budget ∧ Refines (R a.res) (R b.res)` (`eq:annexe-G-ordre-produit`) |
| `LevelQuotient a` | `ObsQuotient (R a.res) (𝔅 a.budget)` (abréviation) |
| `levelProj h` | `LevelQuotient b → LevelQuotient a` pour `h : a ≤ b`, soit `quotProj (obsSetoid_mono h.1 h.2)` |
| `levelProj_mk` | `levelProj h (obsMk … X) = obsMk … X` |
| `levelProj_surjective` | surjectivité |
| `levelProj_refl` | `levelProj (le_refl a) = id` |
| `levelProj_comp` | `levelProj hab ∘ levelProj hbc = levelProj (hab.trans hbc)` |

**Ce qui n'est pas imposé.**
- Ni antisymétrie (deux niveaux distincts peuvent être mutuellement comparables, voir
  `not_antisymm_refines` en G2).
- Ni structure dirigée, ni bornes supérieures communes, ni niveau maximal, ni treillis.
- Ni non-vacuité de `κ` ou de `ι`. Si l'un est vide, la limite est réduite à un point et
  `toLimit` identifie tout, ce qui est cohérent avec la caractérisation du noyau.

Le système ainsi construit est un **système inverse indexé par un préordre**. Ce n'est pas un
système projectif *dirigé* au sens restrictif de certaines conventions.

## 4. Limite projective et application canonique

| Déclaration | Énoncé |
|---|---|
| `ObsLimit 𝔅 R` | `{C : ∀ a, LevelQuotient a // ∀ a b (h : a ≤ b), levelProj h (C b) = C a}` |
| `ObsLimit.ext` | extensionnalité par niveaux |
| `toLimit 𝔅 R X` | `⟨fun a => obsMk … X, _⟩` (cohérence définitionnelle) |
| `toLimit_apply` | `(toLimit 𝔅 R X).1 a = obsMk (R a.res) (𝔅 a.budget) X` |
| `toLimit_eq_iff` | `toLimit 𝔅 R X = toLimit 𝔅 R Y ↔ ∀ a, ObsEquiv (R a.res) (𝔅 a.budget) X Y` |
| `ker_toLimit` | `Setoid.ker (toLimit 𝔅 R) = ⨅ a, obsSetoid (R a.res) (𝔅 a.budget)` |
| `toLimit_eq_iff_iUnion` | `… ↔ ∀ i, ObsEquiv (R i) (⋃ k, 𝔅 k) X Y` |
| `toLimit_eq_iff_of_iUnion_eq_univ` | sous `⋃ k, 𝔅 k = univ` : `… ↔ ∀ i, ObsEquiv (R i) univ X Y` |

**Ce qui n'est pas affirmé.**
- Ni l'injectivité ni la surjectivité de `toLimit`.
- La surjectivité de `toLimit` n'est pas déduite de celle des `levelProj`. La **cohérence**
  d'une famille (`C : ObsLimit 𝔅 R`) est distincte de sa **réalisation** par un élément de `𝔛`
  (`C ∈ Set.range (toLimit 𝔅 R)`). Aucun programme sur la réalisabilité n'est engagé.
- **Pas d'identification au quotient complet.** La limite n'est pas identifiée au quotient
  comportemental complet.
  - `toLimit_eq_iff_of_iUnion_eq_univ` ne compare que des **noyaux**, sous une hypothèse
    explicite de recouvrement.
  - Même sous cette hypothèse, le noyau est `∀ i, ∼_{𝔐,𝔯ᵢ}`, l'intersection sur toutes les
    résolutions déclarées, et non une équivalence à une résolution unique.
- Aucune topologie, métrique, compacité ni complétude, et aucune extension aux quotients ancrés.

## 5. Correspondance avec la section `annexe-histoires-systeme-inverse`

| Élément du manuscrit | Déclaration | Statut |
|---|---|---|
| `eq:annexe-G-ordre-produit` | `instance : Preorder (ObsLevel 𝔅 R)`, `ObsLevel.le_def` | Conforme, sur une famille **déclarée** (voir § 6) |
| `eq:annexe-G-projection-quotients`, `q₂₁([X]₂) = [X]₁` | `quotProj`, `levelProj`, `*_mk` | **Historique, exact** |
| « bien définie grâce à `eq:annexe-G-monotonie` » | `levelProj := quotProj (obsSetoid_mono …)`, `quotProj_wellDefined` | Conforme |
| `q₃₁ = q₂₁ ∘ q₃₂` | `quotProj_comp`, `levelProj_comp` | **Historique, exact** |
| « (O4) assure en amont… » | non utilisée | Voir § 7, point 1 |
| Famille cohérente de classes, limite projective | `ObsLimit` | **Historique, exact** |
| « ne suppose pas que la filtration se stabilise » | aucune hypothèse de stabilisation ni de niveau maximal | Conforme |
| Quotient comportemental complet comme « limite idéale » | non formalisé ; seul `toLimit_eq_iff_of_iUnion_eq_univ` compare des noyaux | Lecture interprétative, non certifiée |
| — | `quotProj_surjective`, `quotProj_refl`, `quotProj_injective_iff`, `toLimit`, `toLimit_eq_iff`, `ker_toLimit`, `toLimit_eq_iff_iUnion` | **Enrichissements** (dossier § 5, sauf `quotProj_injective_iff` et `ker_toLimit`) |

## 6. Écarts avec le dossier de conception

1. **Projection générique.** `quotProj` prend en argument l'inclusion de setoïdes, et non
   `a ≤ b`. La version indexée est `levelProj`. Cela sépare la construction de `q₂₁`
   (inclusion seule) de l'indexation.
2. **Codomaines dépendants.** `𝒴 : ι → Type*`, comme prévu par le dossier.
3. **Type synonyme paramétré.** `ObsLevel` est paramétré par `𝔅` et `R`, ce qui permet de porter
   le préordre comme instance sans le choisir globalement sur `κ × ι`.
4. **Ajouts.**
   - `quotProj_wellDefined` et `quotProj_surjective`, demandés par la consigne.
   - `quotProj_injective_iff` et `ker_toLimit`.
   - `toLimit_eq_iff_of_iUnion_eq_univ`, qui rend la clause conditionnelle du dossier
     (« ne coïncide avec `∼_{𝔐,𝔯ᵢ}` que si `⋃ₖ 𝔅ₖ = 𝔐` ») sous forme prouvée.
5. **Familles déclarées et ensemble de tous les couples.** Le manuscrit considère « l'ensemble
   ordonné des couples `(𝔅, 𝔯)` ». La formalisation indexe des familles déclarées `(𝔅ₖ)` et
   `(𝔯ᵢ)` et prend **tous** les couples `(k, i)`. On retrouve le manuscrit en prenant pour `κ`
   les classes elles-mêmes et pour `ι` un ensemble de résolutions. Ce n'est pas une restriction
   mathématique.

## 7. Points signalés

1. **Rôle de (O4).** Le manuscrit écrit que (O4) « assure, en amont » la cohérence des `π_{ji}`
   et en conclut que « les quotients forment donc un système inverse ».
   - La formalisation montre que la structure de système inverse des **quotients** ne requiert
     pas (O4). `q₃₁ = q₂₁ ∘ q₃₂` découle de la seule inclusion des setoïdes, comme le dit
     d'ailleurs la phrase précédente du manuscrit.
   - (O4) reste pertinente pour la cohérence des projections **de lecture** elles-mêmes, qui ne
     sont pas formalisées comme données.
   - Ce n'est pas une erreur du manuscrit, seulement une précision : (O4) n'est pas une
     hypothèse du système inverse des quotients.
2. **« Limite idéale ».** L'encadré « Lecture effective » est interprétatif et n'est pas
   formalisé. Aucune identification entre `ObsLimit` et `𝔛/∼_{𝔐,𝔯}` n'est prouvée ni supposée.

## 8. Compilation

- `lake env lean IWS/AnnexG/InverseSystem.lean` : 0 erreur, 0 avertissement.
- `lake build` complet : succès, 6666 tâches.
- Aucun `sorry`, `admit` ni `axiom` dans `IWS/AnnexG/`.

## 9. Audit des axiomes (`#print axioms`, 20 déclarations)

| Dépendances | Nombre | Déclarations |
|---|---|---|
| aucune | 1 | `ObsLevel.le_def` |
| `[Quot.sound]` | 4 | `quotProj`, `quotProj_mk`, `quotProj_wellDefined`, `quotProj_surjective` |
| `[propext, Quot.sound]` | 15 | toutes les autres |

Aucune dépendance à `Classical.choice` ni à `sorryAx`.

## 10. Difficultés

- **Mathématiques.** Aucune. Voir § 7 pour les deux précisions de lecture.
- **Techniques.** Une première version du préordre utilisait `subset_rfl` et
  `Set.Subset.trans`. Ces lemmes génériques passent par l'instance d'ordre de `Set`, construite
  avec `Classical.choice`, ce qui propageait cet axiome à tout le module. Ils ont été remplacés
  par des preuves élémentaires (`fun _ hH => hH`, puis composition). Le module est désormais
  exempt de `Classical.choice`.

## 11. Prochain objectif

Après validation : commit de G7, puis G8 (`SeparationDepth.lean`) :
- profondeur de séparabilité `ℓ` à valeurs dans `ℝ≥0∞` ;
- caractérisation `ℓ = ⊤ ↔ ∼` ;
- antitonie ;
- ombre formelle de la `c`-indépendance du quotient (`prop:G-c-independance-quotient`).

## 12. Précisions de validation

- **Validé.** Les 20 déclarations, la généralité de la famille déclarée de niveaux (aucune
  structure supplémentaire), les résultats de compilation et d'audit, et les preuves élémentaires
  évitant `Classical.choice`.
- **Injectivité et stabilisation.** L'injectivité de `q₂₁` entre deux niveaux signifie que les
  deux relations coïncident (`quotProj_injective_iff`). Elle ne garantit **aucune stabilisation
  définitive** du système inverse : un niveau ultérieur peut encore scinder des classes.
- **Cohérence et réalisation.** Les familles cohérentes (`ObsLimit`) restent distinctes des
  familles réalisées (`Set.range toLimit`). Aucune surjectivité générale de `toLimit` n'est
  déduite.
- **Pour mémoire (aucun nouveau théorème).** La factorisation de G3 (`Setoid.quotientKerEquivRange`)
  et `ker_toLimit` relient le quotient de `𝔛` par l'intersection `⨅ₐ ∼ₐ` à l'**image** de
  `toLimit`. Cette image reste distincte de la limite projective entière.
- **(O4).** La précision du § 7 est validée : la cohérence des projections entre quotients découle
  de l'inclusion des setoïdes, indépendamment de la cohérence des projections de lecture.
- **Encadré « Lecture effective ».** Il n'est pas présenté comme un résultat certifié.
- **Précision rédactionnelle consignée (manuscrit non modifié).** Pour une révision ultérieure
  éventuelle, quatre objets sont à distinguer :
  1. le quotient de `𝔛` par l'intersection des équivalences des niveaux déclarés ;
  2. l'image de `toLimit` (en bijection avec 1) ;
  3. la limite projective `ObsLimit` (qui contient 2, sans égalité établie) ;
  4. le quotient comportemental complet `𝔛/∼_{𝔐,𝔯}` (relié à 1 par le noyau seulement, sous
     `⋃ₖ 𝔅ₖ = 𝔐` et pour une résolution unique déclarée).
