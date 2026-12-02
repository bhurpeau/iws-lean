# Note de recherche — l'équivalence ancrée comme opérateur sur les relations

Statut : **note de recherche**, hors du programme de certification. Cet opérateur n'est pas
formalisé à ce stade. Aucune notation n'est proposée pour le manuscrit, et le symbole `𝒯` est
local à cette note.

## Construction

Soit `𝔛` muni de l'action à droite `𝓗 ↦ Φ_𝓗` du monoïde libre `𝔐`. Pour une relation `r` sur `𝔛`,
on pose

```
𝒯(r)(X, Y)  :⇔  ∀ 𝓗 ∈ 𝔐,  r(Φ_𝓗 X, Φ_𝓗 Y).
```

`𝒯(r)` est l'intersection des préimages de `r` par les applications `X ↦ Φ_𝓗 X` (diagonales).

**Lien avec la formalisation (prouvé).** Pour une lecture de chemin compatible au suffixe,
`anchoredEquivAll_univ_iff` (prototype G0) établit

```
AnchoredEquivAll M ωfin univ  =  𝒯(∼_{𝔐,𝔯}).
```

L'équivalence ancrée complète est donc l'intersection des préimages de l'équivalence ordinaire
par les transformations associées aux histoires. Pour une lecture terminale,
`𝒯(∼_{𝔐,𝔯}) = ∼_{𝔐,𝔯}`, puisque `∼_{𝔐,𝔯}` y est déjà une congruence.

## Propriétés (esquisses de preuve, non formalisées)

1. **Contractant.** `𝒯(r) ⊆ r`, en prenant `𝓗 = ε` et `Φ_ε = id`.
2. **Monotone.** `r ⊆ r' ⇒ 𝒯(r) ⊆ 𝒯(r')`, immédiat.
3. **Idempotent.** `𝒯(𝒯(r)) = 𝒯(r)`.
   - L'inclusion `⊆` découle de la contraction.
   - Pour `⊇` : si `𝒯(r)(X, Y)`, alors pour tous `𝓗`, `𝓗'`, on a
     `r(Φ_{𝓗'}Φ_𝓗 X, Φ_{𝓗'}Φ_𝓗 Y) = r(Φ_{𝓗𝓗'}X, Φ_{𝓗𝓗'}Y)`, qui est vrai. C'est
     `eq:annexe-G-composition`.
4. **Points fixes.** `𝒯(r) = r` si et seulement si `r` est compatible avec l'action
   (`r(X, Y) ⇒ r(Φ_𝓗 X, Φ_𝓗 Y)`). Les points fixes sont donc exactement les congruences, au sens
   des relations compatibles avec l'action des histoires.
5. **Plus grande congruence contenue.** `𝒯(r)` est une congruence par 3 et 4. Toute congruence
   `s ⊆ r` vérifie `s = 𝒯(s) ⊆ 𝒯(r)`.
   - `𝒯` est donc un opérateur d'intérieur (dual d'une fermeture) sur le treillis des relations.
   - Pour `r = ∼_{𝔐,𝔯}`, c'est le résultat prouvé `le_anchoredEquivAll_of_congruence`.
   - `𝒯(r)` est le raffinement le moins discriminant de `r` qui soit une congruence.
6. **Préservation.**
   - `𝒯` préserve les relations d'équivalence (réflexivité, symétrie et transitivité passent aux
     préimages).
   - `𝒯` préserve les intersections quelconques : `𝒯(⋂ rᵢ) = ⋂ 𝒯(rᵢ)`.
7. **Coïncidence.** `𝒯(∼) = ∼` si et seulement si `∼` est une congruence. C'est le résultat prouvé
   `anchoredEquivAll_eq_iff`.

## Pistes et limites

- **Classe non complète.** Pour `𝔅 ≠ 𝔐`, `AnchoredEquivAll 𝔅` vaut
  `∀ 𝓗₀, Φ_{𝓗₀}X ∼_{𝓗₀⁻¹𝔅,𝔯} Φ_{𝓗₀}Y` (`anchoredEquivAll_iff`). La classe testée change avec le
  préfixe, et ce n'est plus `𝒯` appliqué à une relation unique. Un opérateur indexé par la famille
  `(𝓗₀⁻¹𝔅)_{𝓗₀}` serait à étudier.
- **Interaction avec le système inverse.** On peut se demander si `𝒯` commute avec les
  projections `q₂₁` du système inverse (G7), et ce qu'il en est de la monotonie de
  `𝒯(∼_{𝔅,𝔯})` en `(𝔅, 𝔯)`. La monotonie de `𝒯` et `prop:G-monotonie-observabilite` le
  suggèrent, mais ce n'est pas vérifié.
- **Lien avec la note sur la congruence ordinaire.** La condition (C1)–(C2) de
  `note_recherche_congruence_ordinaire.md` est un critère suffisant pour que `∼_{𝔐,𝔯}` soit un
  point fixe de `𝒯`.
- **Hors périmètre.** La formalisation de `𝒯` comme opérateur, sur `Setoid 𝔛` ou sur un treillis
  de relations, n'est pas engagée. La simplifiabilité à gauche reste elle aussi hors du périmètre
  initial.
