# Annexe G — Rapport G3 : équivalence et quotient d'observation (`IWS/AnnexG/Equivalence.lean`)

Statut : **validé** (message « Validation de G3 et ouverture de G4 »), avec les précisions du
§ 12 sur la factorisation.

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (`6ec4905`),
section `annexe-histoires-equivalence`, `eq:annexe-G-equivalence`. Dossier de conception :
`G0_conception.md`, § 2 (G3).

## 1. Fichiers

| Fichier | Nature |
|---|---|
| `IWS/AnnexG/Equivalence.lean` | Nouveau. Importe `IWS.AnnexG.Histories` et `Mathlib.Order.Setoid.Basic` seulement |
| `IWS.lean` | Ajout d'un import |
| `docs/AnnexG/G3_rapport.md` | Ce rapport |

**Indépendance de la couche réponse.** Le module n'importe ni `Executions` ni `Readouts`, et
n'utilise ni `Φ`, ni `histMap`, ni `Exec`. Il ne prend de G1 que le type `FreeMonoid E` et
`Set (FreeMonoid E)`. G1 et G2 ne sont pas modifiés.

## 2. Signatures implémentées (espace de noms `IWS.AnnexG`)

```lean
def globalResponse (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) : 𝔛 → (𝔅 → 𝒴) :=
  fun X H => R X H
def ObsEquiv (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) (X Y : 𝔛) : Prop :=
  ∀ H ∈ 𝔅, R X H = R Y H
def obsSetoid (R) (𝔅) : Setoid 𝔛 := Setoid.ker (globalResponse R 𝔅)
abbrev ObsQuotient (R) (𝔅) : Type _ := Quotient (obsSetoid R 𝔅)
def obsMk (R) (𝔅) (X : 𝔛) : ObsQuotient R 𝔅 := Quotient.mk (obsSetoid R 𝔅) X
def ObsQuotient.response (R) (𝔅) : ObsQuotient R 𝔅 → (𝔅 → 𝒴) :=
  Quotient.lift (globalResponse R 𝔅) (fun _ _ h => h)
noncomputable def obsQuotientEquivRange (R) (𝔅) :
    ObsQuotient R 𝔅 ≃ Set.range (globalResponse R 𝔅) :=
  Setoid.quotientKerEquivRange (globalResponse R 𝔅)
```

`globalResponse`, `ObsEquiv`, `obsSetoid` et `ObsQuotient` sont identiques au dossier. Les autres
déclarations sont des compléments, détaillés au § 6.

## 3. Théorèmes démontrés (25 déclarations, dont 7 définitions)

**Équivalence.**
- `globalResponse_apply`.
- `obsEquiv_iff_globalResponse_eq` : `X ∼_{𝔅,𝔯} Y ⇔ 𝓡^{𝔅,𝔯}(X) = 𝓡^{𝔅,𝔯}(Y)`.
- `ObsEquiv.refl`, `ObsEquiv.symm`, `ObsEquiv.trans` et `obsEquiv_equivalence`.

**Setoïde et quotient.**
- `obsSetoid_r_iff` : la relation du noyau est `∼_{𝔅,𝔯}`.
- **Projection canonique.**
  - `obsMk_surjective` : elle est surjective.
  - `obsMk_eq_iff` : `[X] = [Y] ⇔ X ∼ Y`.
  - `ObsQuotient.ind` : récurrence sur le quotient.
- **Factorisation.**
  - `ObsQuotient.response_obsMk` et `ObsQuotient.response_comp_obsMk` : `𝓡^{𝔅,𝔯}` se factorise
    par la projection.
  - `ObsQuotient.response_injective` : la factorisation est injective.
  - `obsQuotientEquivRange` : bijection du quotient sur l'image de `𝓡^{𝔅,𝔯}`.

**Dépendance en la classe et en les réponses.**
- `obsEquiv_congr` : l'équivalence ne dépend que des réponses sur `𝔅`.
- `obsEquiv_empty` et `obsQuotient_subsingleton_empty` : **budget vide**. Toutes les réalisations
  sont équivalentes, et le quotient a au plus un élément.
- `obsEquiv_iUnion` : `∼_{⋃ 𝔅ₖ} = ⋂ ∼_{𝔅ₖ}`.
- `obsEquiv_relative` : **caractère relatif au couple `(𝔅, 𝔯)`**. Une même paire est confondue
  par une lecture et séparée par une autre sur `𝔐`, et confondue sur la classe vide.

## 4. Hypothèses utilisées

- **`𝔛`, `E` et `𝒴`** sont des types quelconques. `R` est quelconque et `𝔅` est quelconque : ni
  fermeture par préfixes, ni stabilité par continuation, ni non-vacuité ne sont requises.
- **Aucune structure** topologique, métrique ou algébrique n'est posée sur `𝒴`, sur `𝔅 → 𝒴` ni
  sur le quotient. Seule l'égalité est utilisée.
- **`obsEquiv_relative`** instancie `𝔛 = Bool`, sans hypothèse.

## 5. Le couple `(𝔅, 𝔯)` et les choix de représentation

- **La résolution `𝔯`** est représentée par la famille de réponses `R`, qui intègre la dynamique
  et la lecture. L'équivalence et le quotient sont indexés par `(R, 𝔅)`, et non par `𝔛` seul.
- **Réponse totale sur `𝔐`.** C'est le choix technique T2 du dossier. Ses valeurs hors de `𝔅` ne
  sont jamais lues (`obsEquiv_congr`), et rien n'est affirmé sur l'exécutabilité hors de `𝔅`.
- **Classe commune.** `𝔅` est une classe commune à toutes les réalisations. Aucune clause
  d'égalité de domaines individuels n'est introduite (COL-EQ-01, non résolu).
- **Vocabulaire.** Le terme « quotient de Nerode » n'est pas employé : `ObsQuotient` est le
  *quotient d'observation*, à budget quelconque.

## 6. Écarts avec le dossier de conception

Aucun écart sur les signatures prévues. Il y a seulement des compléments élémentaires,
explicitement demandés pour la projection canonique et le budget vide.

1. **`obsMk`** nomme la projection canonique `X ↦ [X]_{𝔅,𝔯}`. Les lemmes `obsMk_surjective`,
   `obsMk_eq_iff` et `ObsQuotient.ind` en donnent les propriétés élémentaires.
2. **Factorisation** : `ObsQuotient.response`, son injectivité, et `obsQuotientEquivRange`. Le
   dossier mentionnait `Setoid.quotientKerEquivRange` parmi les outils (T5).
3. **`obsEquiv_empty` et `obsQuotient_subsingleton_empty`** : cas du budget vide.
4. **`obsEquiv_relative`** : témoin du caractère relatif au couple `(𝔅, 𝔯)`.
5. **`obsEquiv_iUnion`** est conservé, comme prévu au dossier pour G3. C'est une simple propriété
   de l'équivalence d'une réunion. Il n'anticipe ni le système inverse ni la monotonie : aucune
   projection entre quotients n'est construite.
6. **Non anticipé.**
   - La monotonie en `𝔅` ou en `𝔯` relève de G6 (`prop:G-monotonie-observabilite`).
   - Le système inverse relève de G7.
   - Le transport et les équivalences ancrées relèvent de G4, et Nerode de G5.

## 7. Compilation

- `lake env lean IWS/AnnexG/Equivalence.lean` : 0 erreur, 0 avertissement. L'import déprécié
  `Mathlib.Data.Setoid.Basic` a été remplacé par `Mathlib.Order.Setoid.Basic`.
- `lake build` complet : succès, 6658 tâches. Les avertissements affichés sont tous antérieurs et
  hors de G.
- Aucun `sorry`, `admit` ni `axiom` dans `IWS/AnnexG/`.

## 8. Audit des axiomes (`#print axioms`, 25 déclarations)

| Dépendances | Nombre | Déclarations |
|---|---|---|
| aucune | 17 | `globalResponse`, `ObsEquiv`, `globalResponse_apply`, `ObsEquiv.refl`, `.symm`, `.trans`, `obsEquiv_equivalence`, `obsSetoid`, `ObsQuotient`, `obsMk`, `obsMk_surjective`, `ObsQuotient.ind`, `ObsQuotient.response`, `response_obsMk`, `response_comp_obsMk`, `obsEquiv_empty`, `obsEquiv_iUnion` |
| `[Quot.sound]` | 2 | `obsEquiv_iff_globalResponse_eq`, `ObsQuotient.response_injective` |
| `[propext, Quot.sound]` | 5 | `obsSetoid_r_iff`, `obsMk_eq_iff`, `obsEquiv_congr`, `obsQuotient_subsingleton_empty`, `obsEquiv_relative` |
| `[propext, Classical.choice, Quot.sound]` | 1 | `obsQuotientEquivRange` |

**À signaler.** `obsQuotientEquivRange` dépend de `Classical.choice`, qui est autorisé. Cette
dépendance vient de `Setoid.quotientKerEquivRange` de Mathlib : la bijection réciproque choisit un
antécédent dans l'image. C'est la première dépendance à `Classical.choice` dans `IWS/AnnexG/`.
Aucun autre résultat n'en dépend, et les propriétés de la projection (surjectivité, injectivité de
la factorisation) ne l'utilisent pas. Aucun `sorryAx`, et aucun axiome hors de la liste
autorisée.

## 9. Correspondance avec l'annexe G harmonisée

| Passage (`annexe-histoires-equivalence`) | Déclarations |
|---|---|
| « application globale de réponse » `𝓡^{𝔅,𝔯} : 𝔛 → (𝒴_𝔯)^𝔅`, « sans structure supplémentaire » | `globalResponse` |
| `eq:annexe-G-equivalence` | `ObsEquiv` |
| « `X ∼ Y` si et seulement si `𝓡^{𝔅,𝔯}(X) = 𝓡^{𝔅,𝔯}(Y)` » | `obsEquiv_iff_globalResponse_eq` |
| « réflexive, symétrique et transitive » | `ObsEquiv.refl`, `.symm`, `.trans`, `obsEquiv_equivalence` |
| quotient d'observation `𝔛/∼_{𝔅,𝔯}` | `obsSetoid`, `ObsQuotient` |
| classe `[X]_{𝔅,𝔯}` | `obsMk`, `obsMk_eq_iff` |
| « une même paire peut être confondue à une résolution et séparée à une autre » | `obsEquiv_relative` |
| `annexe-histoires-admissibilite` : seule hypothèse requise, aucune fermeture | absence d'hypothèse sur `𝔅`, `obsEquiv_empty` |
| Encadré « Vocabulaire » | « quotient d'observation » seulement ; Nerode non employé (G5) |

## 10. Difficultés

- **Mathématiques.** Aucune.
- **Techniques.** Seulement un import déprécié, remplacé. La dépendance de `obsQuotientEquivRange`
  à `Classical.choice` est signalée au § 8.

## 11. Prochain objectif

Après validation : commit de G3 sur `annexe-g/formalisation`, puis G4 (`PrefixTransport.lean` :
identité de transport, lemme de transport par préfixe avec l'ancrage, `AnchoredEquiv`,
`AnchoredEquivAll`, contre-exemples CE1 et CE2).

## 12. Précisions sur la factorisation (validation)

Seules les docstrings sont précisées : aucune signature ni aucune preuve n'est modifiée, et le
compte reste de 25 déclarations.

- **Bijection ensembliste.** `obsQuotientEquivRange` est une équivalence de types
  (`ObsQuotient R 𝔅 ≃ Set.range (globalResponse R 𝔅)`), qui envoie `[X]` sur `𝓡^{𝔅,𝔯}(X)`.
  Aucune structure n'est conférée au quotient ou à l'image.
- **Image et codomaine.** La bijection porte sur l'**image** de `𝓡^{𝔅,𝔯}`, et non sur
  `𝔅 → 𝒴`. Aucune propriété de réalisation de toutes les réponses possibles n'est déduite.
- **`Classical.choice`.** Sa provenance est `Setoid.quotientKerEquivRange` de Mathlib, qui choisit
  un antécédent pour la réciproque. Son périmètre se limite à cette seule déclaration : `obsMk`,
  `obsMk_surjective` et `ObsQuotient.response_injective` n'en dépendent pas. L'axiome est autorisé
  et il est conservé.
