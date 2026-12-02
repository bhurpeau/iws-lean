# Note de recherche — retrouver la congruence ordinaire pour certaines lectures de chemin

Statut : **note de recherche, hors du périmètre de certification initial de G** (arbitrage S1,
option « ancrage seul »). Aucune résolution n'est tenue de satisfaire les hypothèses ci-dessous.
Aucune déclaration de cette note n'entrera dans `IWS/AnnexG/` sans autorisation séparée.

## Question

Pour une lecture de chemin `ω`, quand l'équivalence **ordinaire** `∼_{𝔅,𝔯}` est-elle transportée
par un préfixe, et donc congruente sur `𝔐` ?

Le contre-exemple CE2 montre qu'en général elle ne l'est pas. Le mécanisme est le suivant : l'égalité des
lectures des mots composés `𝓗₀ · 𝓗` ne permet pas de retrouver l'égalité des lectures des
continuations.

## Énoncé (vérifié par prototype, hors dépôt)

Il faut deux hypothèses.

**(C1) Composition des lectures sur les segments réalisés.** Il existe
`F : 𝒴 → 𝒴 → 𝒴` tel que, pour tous `𝓗₀`, `𝓗` et `X` :
`ω(Exec_{𝓗₀·𝓗}(X)) = F(ω(Exec_{𝓗₀}(X)), ω(Exec_𝓗(Φ_{𝓗₀}(X))))`.

**(C2) Simplifiabilité à gauche.** Pour tout `a`, l'application `F(a, ·)` est injective.

**Conclusion.** Sous (C1) et (C2), si `𝓗₀ ∈ 𝔅` et `X ∼_{𝔅,𝔯} Y`, alors
`Φ_{𝓗₀}(X) ∼_{𝓗₀⁻¹𝔅,𝔯} Φ_{𝓗₀}(Y)`. En particulier, `∼_{𝔐,𝔯}` est une congruence.

```lean
theorem obsEquiv_transport_path_of_injective_comp {F : 𝒴 → 𝒴 → 𝒴}
    (hF : ∀ a, Function.Injective (F a))
    (hcomp : ∀ H₀ H X, ω (M.Exec (H₀ * H) X) = F (ω (M.Exec H₀ X)) (ω (M.Exec H (histMap Φ H₀ X))))
    {𝔅 : Set (FreeMonoid E)} {H₀ : FreeMonoid E} (hH₀ : H₀ ∈ 𝔅) {X Y : 𝔛}
    (h : ObsEquiv (pathResponse M ω) 𝔅 X Y) :
    ObsEquiv (pathResponse M ω) (contClass H₀ 𝔅) (histMap Φ H₀ X) (histMap Φ H₀ Y)
```

Le prototype est `prototype/G0_prototype.lean.txt`, en fin de fichier. Il ne contient aucun
`sorry`, et ses axiomes sont `[propext, Quot.sound]`.

## Rôle de chaque hypothèse

- **(C1)** porte sur les segments *réalisés* seulement, et non sur toutes les paires
  compatibles. Elle n'impose aucune structure algébrique à `Ex`.
- **(C2)** est nécessaire au mécanisme de la preuve. Dans CE2, `F = ∨` sur `Bool` n'est pas
  simplifiable (`vrai ∨ b = vrai ∨ b'`), et la conclusion échoue.
- **`𝓗₀ ∈ 𝔅`** donne l'égalité des lectures du préfixe, `ω(Exec_{𝓗₀}X) = ω(Exec_{𝓗₀}Y)`. Sans
  elle, la conclusion échoue même pour un comptage additif.
  - Exemple : `𝔅 = {𝓗₀·𝓗}`, avec des comptes `(1, 0)` pour `X` et `(0, 1)` pour `Y` (préfixe,
    continuation).
  - Les totaux sont égaux, mais les continuations diffèrent.
- **Forme générale de `F`.** Si `F` dépend du préfixe autrement que par sa lecture, par exemple
  via une translation temporelle par la durée du préfixe, il faut que cette durée soit lisible
  dans `ω(Exec_{𝓗₀}X)`, ou bien remplacer (C1) par une forme tordue.

## Cas documentés

| Lecture | `F` | (C2) | Congruence ordinaire |
|---|---|---|---|
| Nombre de Kairos, dans `(ℕ, +)` | `+` | oui (ℕ simplifiable) | oui |
| Lecture additive dans un monoïde simplifiable à gauche `(A, ⋆)` | `⋆` | oui | oui |
| Signature de calendrier en liste, temps relatifs à l'épisode | `++` | oui | oui |
| Signature de calendrier en temps absolus | `a ++ shift_{d(a)} b` | oui si la durée `d(a)` est lisible dans `a` | sous cette condition |
| « Au moins un événement » (CE2) | `∨` | non | non (CE2) |
| Comptage saturé `min(n, K)` | `min(· + ·, K)` | non | non en général |
| Maximum d'une grandeur le long du chemin | `max` | non | non en général |

## Statut

- C'est une condition suffisante et non une caractérisation. Elle n'est pas proposée pour le
  manuscrit dans le cadre de S1.
- Elle pourrait servir aux lectures de sonde du Tome III (comptages de Kairos) si l'auteur souhaite
  y conserver l'équivalence ordinaire. Cela demanderait de vérifier (C1) pour ces lectures dans le
  modèle concret, ce qui est une obligation d'instanciation.
