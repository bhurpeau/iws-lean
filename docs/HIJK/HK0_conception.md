# Programme H–K — HK0 : dossier de conception et d'audit scientifique

Date : 4 décembre 2026. Branche : `annexe-hijk/hk0-conception`, issue de `main` = `862883a`.
Statut : **validé** (message « Programme H–K — Validation de HK0 et ouverture de HK1 »), avec
les arbitrages A-1 à A-7 intégrés (§ 15). Les 47 théorèmes prototypés sont des **résultats
préparatoires**, sans statut de certification. Aucun module définitif n'est écrit. Aucun manuscrit, aucune copie
`tex/`, aucun module certifié n'est modifié. Aucun tag n'est créé ou déplacé. Aucun engagement de
certification n'est pris.

Source : `Volume_I/Annexes/IWS_ANNEXE_{H,I,J,K}.tex` du dépôt IWS au tag `iws-notations-v1.0`
(`6ec4905`). Les copies historiques `tex/` ne sont pas utilisées. Les références sont données par
étiquette LaTeX.

Prototypes, hors build et non importés par `IWS.lean` (convention de G0) :
- `docs/HIJK/prototype/HK0Topo.lean.txt` : topologie de V-H2, I8, V-J1, V-J2, V-J4 et J6 ;
- `docs/HIJK/prototype/HK0Exec.lean.txt` : couche réponse sur l'interface de G inchangée, pour H,
  I et K, plus les modèles jouets.

Bilan des prototypes : 47 théorèmes, aucun `sorry`, `admit` ni `axiom`, aucun avertissement. Les
axiomes rencontrés sont tous dans `{propext, Classical.choice, Quot.sound}` (§ 12).

Périmètre arbitré : couche abstraite seule, et interfaces de G réutilisées sans modification. Sont
exclus :
- l'instanciation hybride canonique, G10b et l'annexe L ;
- les résultats numériques, l'extinction approchée (`prop:H-extinction-approchee`) et le spectre
  minimal des horloges (K8).

---

## 1. Discipline anti-trivialisation

Chaque annexe est traduite sur **trois niveaux**, qui restent distincts dans les signatures :

| Niveau | Contenu | Exemple H |
|---|---|---|
| **N1 — structure et dynamique** | Hypothèses sur les états, les transitions `Φ` et les exécutions `Exec` | `IsRegraine`, `E3Dyn` |
| **N2 — transitions et exécutions** | Conséquences sur `histMap` et `Exec` | `hproj_histMap` |
| **N3 — observation** | Conséquences sur les réponses, `ObsEquiv` et les frontières | `response_regraine_eq_omega` |

Règles appliquées :
1. **Aucune hypothèse n'est reformulée en conclusion.** Lorsque le manuscrit pose une hypothèse au
   niveau N3, comme (A3) et la forme littérale de (E3), le théorème la prend telle quelle. Un lemme
   de pont la **déduit** alors d'une hypothèse N1 plus forte, et le dossier signale que la
   conclusion est proche de l'hypothèse (V-I1).
2. **Chaque annexe a un modèle jouet non dégénéré**, qui vérifie les hypothèses au niveau N1 et
   satisfait trois conditions :
   - plusieurs réponses distinctes ;
   - une réduction effective d'information : des états distincts ont la même réponse ;
   - un témoin de la nécessité d'au moins une hypothèse.
3. **Les obligations conditionnelles à l'instanciation sont listées** (§ 9). Elles ne sont jamais
   déchargées par construction dans la couche abstraite.

---

## 2. Annexe H — Réduction au contenu survivant

### 2.1 Traduction exacte des hypothèses

État : `Y × P × S × O`.
- `Y` est la configuration mécanique `y`.
- `P` regroupe les variables non survivantes `(p, χ, θ)` ; il porte un zéro.
- `S` est le contenu `𝐬`.
- `O` regroupe les variables internes **omises** du résumé, comme `ssc`. Le manuscrit les évoque
  dans (E3) sans les nommer ; la traduction les rend visibles, comme le fait I avec `ι(z; ssc)`.

Résumé : `hproj (y, p, s, o) = (y, p, s)`.

| Manuscrit | Traduction | Niveau |
|---|---|---|
| O1, déterminisme | Porté par le typage de G (`Exec : FreeMonoid E → 𝔛 → Ex`) | — |
| (E1), regraine canonique (`eq:annexe-H-regraine`) | `IsRegraine Φ g y₀ := ∀ X, hproj (Φ g X) = (y₀, X.p, X.s)`. La regraine est un **épisode** de l'alphabet. Aucune contrainte sur `o` | N1 |
| (E2), extinction exacte | `Extinct := {X ∣ X.p = 0}` | N1 (ensemble d'états) |
| (E3), suffisance comportementale (forme littérale) | `E3Resp R 𝔓 y₀ := ∀ 𝒫 ∈ 𝔓, ∀ s o o', R (y₀,0,s,o) 𝒫 = R (y₀,0,s,o') 𝒫`, paramétrée par la **classe de sondes déclarée** `𝔓` | **N3** |
| (E3), forme dynamique, terminale | `E3Dyn Φ Ψ := ∀ e X, hproj (Φ e X) = Ψ e (hproj X)` : la partie `(y, p, s)` des transitions ne lit pas `o` | N1 |
| (E3), forme exécution, chemin | `∀ 𝒫 ∈ 𝔓, ∀ s o o', Exec 𝒫 (y₀,0,s,o) = Exec 𝒫 (y₀,0,s,o')` : condition **suffisante**, potentiellement forte, non exigée en général | N1 |

Ponts démontrés dans le prototype :
- `e3Resp_of_e3Dyn` : (E3) dynamique entraîne (E3) littérale pour toute lecture terminale de la
  forme `τ ∘ hproj`. Cette factorisation de la lecture par le résumé est une condition du pont ;
- `e3Resp_of_exec` : (E3) au niveau des exécutions entraîne (E3) littérale pour toute lecture de
  chemin.

Les formes N1 sont **suffisantes**, non équivalentes à la forme N3. Le manuscrit restreint (E3) à « la classe considérée ». La traduction la restreint aux états
regrainés éteints `(y₀, 0, s, o)`, ce qui suffit pour H2 et H3.

### 2.2 Signatures cibles

```lean
def omegaH (R : 𝔛 → FreeMonoid E → 𝒴) (y₀ : Y) (o₀ : O) (𝒫 : FreeMonoid E) (s : S) : 𝒴 :=
  R (y₀, 0, s, o₀) 𝒫                       -- eq:annexe-H-definition-omega, o₀ explicite

theorem omegaH_indep (hE3 : E3Resp R y₀) (o₀ o₁ : O) : omegaH R y₀ o₀ = omegaH R y₀ o₁

theorem response_regraine_eq_omega (hE1 : IsRegraine Φ g y₀) (hE3 : E3Resp R y₀) (o₀ : O)
    (hX : X ∈ Extinct) (𝒫) : R (Φ g X) 𝒫 = omegaH R y₀ o₀ 𝒫 X.s      -- H2

theorem terminal_prefix_eq_omega (hE1) (hE3 : E3Resp (terminalResponse Φ τ) y₀) (o₀) (X₀) (𝒜 𝒫)
    (h𝒜 : histMap Φ 𝒜 X₀ ∈ Extinct) :
    terminalResponse Φ τ X₀ (𝒜 * of g * 𝒫) = omegaH … 𝒫 (histMap Φ 𝒜 X₀).s   -- H3, terminale

theorem anchored_prefix_eq_omega (hsc : IsSuffixCompatible M ω ωfin) (hE1)
    (hE3 : E3Resp (pathResponse M ω) y₀) (o₀) (X₀) (𝒜 𝒫) (h𝒜) :
    anchoredResponse M ωfin X₀ (𝒜 * of g) 𝒫 = omegaH (pathResponse M ω) y₀ o₀ 𝒫 …  -- H3, chemin
```

Pour la mise en œuvre définitive :
- `Ω` est **explicite**, et non obtenu par le choix de G9 (`summaryFactor`). Il est calculable dès
  que `R` l'est.
- La carte d'écriture `S_𝒜` est `fun s₀ ↦ (histMap Φ 𝒜 (X₀ s₀)).s`. Elle n'est pas une donnée
  supplémentaire.
- Dans le manuscrit, `𝒜` désigne le préfixe complet, regraine comprise. Le prototype écrit
  `𝒜 · g` pour rendre la regraine visible. Les deux écritures sont équivalentes et le choix est
  à arbitrer (A-6).

### 2.3 Points de vigilance tranchés

**V-H1, définition de `Ω`.** `eq:annexe-H-definition-omega` exécute la sonde depuis
`(y₀, 0, 0, 0, 𝐬)` et ne fixe pas les variables omises. Le prototype fixe une référence `o₀` et
démontre, par `omegaH_indep`, que le choix est indifférent sous (E3).
- **Qualification** : précision définitionnelle (PD-H1), sans effet sur l'énoncé.
- **Remarque** : si `O` est vide, l'énoncé est vacuement vrai mais `Ω` n'est pas définissable.
  L'hypothèse `o₀` est donc nécessaire à la *définition*, et non au théorème.

**V-H2, équation de seuil (`cor:H-equation-seuil`).** Convention vérifiée :
`eq:annexe-H-omega-seuil` écrit `Ω = 𝟏_{[s*,+∞)}`, fermée à droite, « à une orientation près ».
La bascule est définie dans `cor:H-localisation-bascules` : `f` n'est constante sur aucun
voisinage de `s₀` relatif à `I`.

Résultats (prototype `HK0Topo`) :

| Énoncé | Hypothèses | Lean |
|---|---|---|
| Localisation : bascule ⇒ `S(b) ∈ ∂(Ω⁻¹{1})` | `S` continue en `b` relativement à `I` | `switch_mem_frontier` |
| Frontière de `𝟏_{[s*,∞)}` égale à `{s*}` | — | `frontier_thr` |
| Bascule ⇒ solution de `S(b) = s*` | continuité | `switch_solves` |
| **La réciproque échoue** : `S(b) = s* + b²`, `b = 0` est solution mais non bascule | `S` lisse | `tangent_solution_not_switch` |
| Même échec avec la convention ouverte : `S(b) = s* − b²` | — | `tangent_solution_not_switch_open` |
| **Sans continuité, une bascule peut n'avoir aucune solution** : `S = s* ∓ 1` selon le signe de `b` | — | `switch_without_solution` |
| **Réciproque sous condition de traversée** : `S(b) = s*` et `b ∈ adh({u ∈ I ∣ S(u) < s*})` ⇒ bascule | — | `switch_of_crossing` |

Dans le cas de translation, `S(b) = b + δ` est continue et strictement croissante. Une solution
est une bascule si et seulement si elle n'est pas l'extrémité gauche de `I`. C'est une conséquence
directe de `switch_of_crossing` et de `switch_solves`, non prototypée.

Qualification : la phrase « les points de bascule sont les solutions » est **fausse en général**,
même pour `S` lisse. C'est une **correction nécessaire candidate** (CN-H2, § 6).

**V-H3, lecture de chemin.** H3 n'utilise que l'identité de transport :
- `anchoredResponse_eq_of_suffixCompatible` (G4) pour la lecture de chemin ;
- `terminalResponse_transport` pour la lecture terminale.

Aucun transport d'équivalence n'intervient. **S1 est préservée.**

### 2.4 Modèle jouet H (`HK0Exec`, section H)

- **État** : `ℚ × ℚ × ℚ × ℕ`, avec un compteur caché `o` d'épisodes.
- **Épisodes** :
  - `act a` : `y, p, s += a` ;
  - `delay` : `p := 0`, extinction exacte ;
  - `regraine` : `y := 0`.
  Chaque épisode incrémente `o`.
- **Lecture** : `𝟏{1 ≤ s + p}`.

| Propriété | Lean |
|---|---|
| (E3) dynamique vérifiée, avec `Ψ` explicite ne lisant pas `o` | `toy_E3Dyn` |
| (E1) vérifiée | `toy_E1` |
| (E3) littérale **déduite**, non posée | `toy_E3` |
| Les états diffèrent par la variable cachée : (E3) n'est pas une égalité littérale | `toy_hidden_differs` |
| `Ω` sépare les contenus : `Ω(0) = 0`, `Ω(1) = 1` | `toy_omega_separates` |
| **(E2) ne peut pas être supprimée en général** : dans ce jouet, à contenu égal, un résidu non éteint change la réponse. Ce n'est pas une preuve de nécessité dans chaque modèle | `toy_extinction_needed` |
| **Réduction effective** : deux histoires distinctes, issues d'états initiaux distincts, ont la même réponse à **toute** sonde | `toy_reduction` |

### 2.5 Hors périmètre en H

- H5, superposition linéaire : dynamique concrète.
- H7 : extinction approchée.
- H8 : passages descriptifs.
- Les îles de réponse et leur structure.

---

## 3. Annexe I — Suffisance de l'état lent aligné

### 3.1 Traduction exacte

| Manuscrit | Traduction | Niveau |
|---|---|---|
| `ℳ_al`, injection `ι(z; ssc)` (`eq:annexe-I-injection`) | `ι : Z → C → 𝔛` ; `C` porte `ssc`. `ℳ_al` est un ensemble, ou `Function.fixedPoints σ` pour une symétrie déclarée | N1 |
| (A1), déterminisme | Typage de G | — |
| (A2), invariance de `ℳ_al` | `∀ e, Set.MapsTo (Φ e) ℳ_al ℳ_al`. La forme équivariante `σ ∘ Φ e = Φ e ∘ σ` l'entraîne (`mapsTo_fixedPoints`) | N1 |
| (A3), suffisance comportementale (`eq:annexe-I-inertie`) | `∀ 𝒫 ∈ 𝔓, ∀ z c c', R (ι z c) 𝒫 = R (ι z c') 𝒫` : **N3, tel que posé par le manuscrit**, sur la classe déclarée | N3 |
| (A4), regraine commune | Les systèmes comparés sont de la forme `ι z c`, image de la regraine | N1 |

### 3.2 Signatures cibles

```lean
theorem histMap_mapsTo (h : ∀ e, Set.MapsTo (Φ e) M M) (H) : Set.MapsTo (histMap Φ H) M M   -- I2
theorem mapsTo_fixedPoints (h : ∀ x, σ (f x) = f (σ x)) : Set.MapsTo f (fixedPoints σ) (fixedPoints σ)
theorem response_eq_omegaHat (hA3) (c₀ z c 𝒫) : R (ι z c) 𝒫 = R (ι z c₀) 𝒫                 -- I3
theorem factor_unique_on_range (hF) (hG) : Set.EqOn F G (ζ '' D)                              -- V-I2
theorem exists_factor_iff [Nonempty β] (D f π) :
    (∃ F, ∀ x ∈ D, f x = F (π x)) ↔ ∀ x ∈ D, ∀ y ∈ D, π x = π y → f x = f y               -- I7
theorem frontier_preimage_val_subset (D A) : frontier (val ⁻¹' A : Set D) ⊆ val ⁻¹' frontier A  -- I8
```

Réutilisation de G9 pour I5 (`cor:I-emboitement-resumes`) :
- `IsSufficientSummary.of_comp` : composition de résumés ;
- `summaryFactor_unique` : unicité sur l'image.

### 3.3 Points de vigilance tranchés

**V-I1, hypothèses réellement utilisées.** La signature de `response_eq_omegaHat` n'utilise que
(A3), et (A4) à travers la forme `ι z c`. Ni (A2) ni le lemme I2 n'interviennent.
- (A2) et I2 justifient que les états **atteints** restent dans `ℳ_al`, donc que le résumé `z` a
  un sens. Ils servent au domaine, pas à la factorisation.
- (A3) est posée au niveau N3 et la factorisation en est une **conséquence immédiate**. Le contenu
  scientifique se trouve donc dans la **vérification de (A3)** : c'est une obligation
  d'instanciation (OI-I1), et l'encadré « Statut de l'hypothèse markovienne » du manuscrit le dit
  lui-même.
- Proposition : formaliser aussi une forme N1 de (A3), comme `E3Dyn` en H, avec le lemme de pont.

**Distinction entre invariance alignée et suffisance observationnelle.** Le modèle `phiSwap` est
équivariant pour l'échange `σ(a, b, c) = (b, a, c)`, donc (A2) est vraie
(`swap_equivariant`, `mapsTo_fixedPoints`). Pourtant (A3) échoue pour `z = a` : la variable omise
`c` agit (`swap_A3_fails`). L'invariance de `ℳ_al` n'entraîne donc pas la suffisance, ce qui
confirme l'encadré du manuscrit (« (A3) … ne découle pas de l'alignement »).

**V-I2, domaine atteignable et codomaine complet.** Le résumé est déterminé seulement sur l'image
du domaine atteint (`factor_unique_on_range`). Hors de cette image, deux factorisations peuvent
différer (`factor_not_unique_off_range`). Dans les signatures définitives :
- `Ω̂` est défini sur tout `Z` par la référence `c₀` ;
- l'**unicité** n'est énoncée que sur `ζ '' D`.
Qualification : PD-I2.

**V-I3, frontière relative (I8, `∂A^ext = Σ ∩ Z_ext`).**
- **Inclusion sans hypothèse** : la frontière relative de la trace est incluse dans la trace de la
  frontière (`frontier_preimage_val_subset`).
- **Égalité si `Z_ext` est ouvert** dans l'espace ambiant (`frontier_preimage_val_of_isOpen`).
- **Échec de l'égalité en cas de tangence** : avec `D = {y = 0}` et `A = {y > x²}`, l'origine est
  dans la frontière ambiante, mais la trace de `A` est vide (`tangency_counterexample`).

Le manuscrit, l. 335–340 environ, **signale déjà** cet écart. Il conditionne l'égalité à une
intersection « transverse » sans « portion de frontière contenant la section entière », et dit
qu'en général la frontière doit être prise relativement à `Z_ext`.
- **Aucune correction nécessaire.**
- **Précision rédactionnelle** (PR-I3) : le mot « transverse » n'est pas défini. Une condition
  suffisante exploitable est l'**accessibilité bilatérale** : tout point de `Σ ∩ Z_ext` est
  adhérent, dans `Z_ext`, à la trace de `A` et à celle de son complémentaire.
- La condition différentielle de transversalité n'est pas proposée à la formalisation.

**I6, localisation (b).** Si `H` est continue sur un intervalle et `Ω̂` localement constante hors
de `Σ`, tout changement d'issue rencontre `H⁻¹(Σ)`. C'est un argument de préconnexité (Mathlib :
`IsPreconnected`, `IsLocallyConstant`). Il n'est pas prototypé et sa difficulté est jugée faible.

---

## 4. Annexe J — Pli et couture

### 4.1 Traduction exacte, sans hypothèse topologique ajoutée

`D_r` est un sous-espace topologique de l'espace ambiant. `κ : D_r → K` est la signature.

| Objet | Définition |
|---|---|
| `C_k` | `interior {q ∣ κ q = k}`, relatif à `D_r` ; ouvert par construction |
| Cellules | Composantes connexes des `C_k`, **non supposées ouvertes** |
| `K_κ` | `D_r \ ⋃ₖ C_k` |
| `Σ` | `frontier A`, relative à `D_r`, avec `A = Ω̂⁻¹{1}` |
| J2 | `Ω̂|_C = L_C ∘ E_C`, **hypothèse** déclarée et non conclusion |

**Aucune** hypothèse n'est ajoutée : ni variété, ni stratification, ni connexité locale.

### 4.2 Caractérisation exacte, sans hypothèse

Pour `g` continue (`frontier_pos_eq`) :

`∂{g > 0} = {g = 0} ∩ adh{g > 0}`.

C'est la forme exacte de la phrase « la frontière relative de l'ensemble positif est contenue dans
le niveau zéro ».

### 4.3 Points de vigilance tranchés

**V-J1, ouverture des cellules.** Le point (1) parle de « l'intérieur d'une cellule ».
- **Lecture `int_{D_r} C`** : correcte sans hypothèse. Sur un ouvert de `D_r`, la frontière
  relative à l'ouvert est exactement la trace de `Σ` (`frontier_preimage_val_of_isOpen`).
- **Lecture `C`** : peut échouer.
  - Contre-exemple : `D_r = {0} ∪ {1/(n+1)}`, `κ` constante, donc les cellules sont les
    singletons ; `C = {0}`, `A = {1/(2n+2)}`.
  - `0 ∈ Σ`, mais la frontière relative à `C` est vide (`nonopen_cell_frontier`).
  - Le fait que `{0}` soit une composante connexe de `D_r` (`D_r` totalement discontinu) n'est
    pas prototypé ; il sera **complété en HK3**.
- **Qualification** : PD-J1 (lire `int_{D_r} C`). Aucun ajout d'hypothèse de connexité locale.

**V-J2, la phrase « en l'absence de plateau de signe, elle lui est égale localement ».**
- **Lecture « `g` ne s'annule sur aucun ouvert »** : la phrase est fausse. Avec `g(x) = −x²`, il
  n'y a pas de plateau, `{g > 0} = ∅` et la frontière est vide, alors que `{g = 0} = {0}`
  (`no_plateau_counterexample`).
- **Lecture « tout zéro de `g` est adhérent à `{g > 0}` »** : la phrase est exacte, par
  `frontier_pos_eq`. C'est d'ailleurs la condition **minimale**.
- **Qualification** :
  - correction de **démonstration** (CD-J2) ;
  - précision de l'hypothèse 4, « sans plateau de signe » (PD-J2) ;
  - **sans effet sur les énoncés** du point (1). La première égalité ne dépend pas de
    l'hypothèse 4, et la seconde relève de V-J4.

**V-J3, hypersurface locale.** La conclusion du théorème des fonctions implicites n'est pas
nécessaire aux égalités d'ensembles. Proposition :
- ne formaliser que les égalités ;
- laisser l'hypersurface en enrichissement optionnel, **hors programme** (pas de programme
  géométrique de volume II).

**V-J4, valeur régulière sur un domaine relatif.**
- **Contre-exemple** : `D_r = {(x, y) ∣ y ≤ 0}`, `κ` constante, `C = D_r` (ouvert dans `D_r`,
  connexe, d'intérieur relatif égal à lui-même), `g = y`.
  - `g` est `C¹` et `dg = snd ≠ 0` partout, donc `0` est valeur régulière **ambiante**.
  - Pourtant `{g > 0} ∩ C = ∅`, d'où `Σ ∩ C = ∅`, alors que `{g = 0} ∩ C` est la droite `y = 0`
    (`halfplane_counterexample`).
  - La seconde égalité du point (1) **échoue**.
- **Cause** : la régularité ambiante ne donne pas l'**accessibilité bilatérale effective** dans
  `C`. Un zéro peut ne pas être adhérent à `{g > 0} ∩ C`.
- **Conditions suffisantes** :
  - (i) une condition minimale, sans régularité : `{g = 0} ∩ C ⊆ adh_C({g > 0} ∩ C)`. Elle découle
    de `frontier_pos_eq` appliqué sur `C` ;
  - (ii) une condition différentielle : `C` est un voisinage ambiant de `z`, `g` est `C¹` en `z` et
    `dg(z) ≠ 0`. La dérivée directionnelle donne alors des valeurs positives arbitrairement
    proches. C'est classique ; non prototypé, mais prévu en HK3.
- **Qualification** : **correction nécessaire candidate** (CN-J4) de la seconde égalité du
  point (1), sauf si une convention du manuscrit exclut les bords de `D_r`. Aucune convention de ce
  type n'a été trouvée dans J. **À arbitrer.**

### 4.4 Points (2) à (4)

- **(2), chemin restant dans une cellule** : `κ ∘ γ` est constante, donc la transition est de
  type C. Le résultat est immédiat dès que les cellules sont définies.
- **(3), `κ ∘ γ` non localement constante en `t*`** : on a alors `γ(t*) ∈ K_κ`. En effet, si
  `γ(t*) ∈ C_k`, qui est ouvert, la continuité de `γ` rend `κ ∘ γ` localement constante.
  - Le manuscrit dit que la condition est nécessaire mais non suffisante ; la non-suffisance sera
    illustrée par un exemple en HK3.
- **(4), cellules de signatures différentes** : `adh C ∩ adh C' ⊆ K_κ`.
  - Argument : si `z ∈ C_j`, l'ouverture de `C_j` et `z ∈ adh C` donnent `C_j ∩ C ≠ ∅`, donc
    `j = k`. De même `j = k'`, d'où une contradiction.
  - Outil : `closure_inter_open_disjoint`.
  - **Aucune connexité locale requise.** J6 est **limité aux cellules de signatures
    différentes**. Pour deux composantes de même signature, l'énoncé n'est pas affirmé par le
    manuscrit et rien n'est démontré ici.
- **J7 et J8** (axe de type, quatre cas) : exemples jouets sur `ℝ` avec `κ` par morceaux. Ils
  sont planifiés en HK3 et non prototypés.
- **J9** : réutilise I8.

---

## 5. Annexe K — Présentations état–loi

### 5.1 Traduction exacte

Deux modèles d'exécution **distincts** :
- `Mp : ExecModel Φp Exp` sur `𝔛p`, présentation plastique ;
- `Mf : ExecModel Φf Exf` sur `𝔛f`, présentation figée.

La comparaison passe par :
- une identification des états `ι : 𝔛p → 𝔛f`, qui rebaptise `γ` en coordonnée ;
- un type de comparaison `Cm` avec deux **applications de comparaison** `jp : Exp → Cm` et
  `jf : Exf → Cm`, non supposées injectives. L'égalité dans `Cm` n'est pas l'identité complète
  des exécutions.

C'est la réponse à R-G0-17 : G ne fournit pas de type commun, et le choix de l'identification
canonique relève de K.

| Manuscrit | Traduction | Niveau |
|---|---|---|
| (P1) causalité, (P2) fermeture markovienne, (P3) réalisabilité | Conditions de **domaine** : un ensemble `D ⊆ 𝔛p` et une classe `𝔅`. Elles rendent la présentation plastique bien définie comme système d'état ; elles n'apparaissent **pas** dans K4 | N1 |
| (P4) déterminisme et couplage commun | Typage de G pour chaque présentation. L'identité **entre** présentations n'est **pas** donnée par G | N1 |
| (P6) finitude locale | Hypothèse de la sémantique hybride ; n'a pas de sens dans la couche abstraite | N1, sémantique hybride |
| `lem:K-identite-executions` (K3) | `ExecCorrespond Mp Mf ι jp jf D 𝔅 := ∀ X ∈ D, ∀ H ∈ 𝔅, jp (Mp.Exec H X) = jf (Mf.Exec H (ι X))`. **Hypothèse** de K4 ; obligation d'instanciation | N2 |
| (P5) observation par les exécutions | `ObsByExec jp jf ωp ωf := ∃ ω', ωp = ω' ∘ jp ∧ ωf = ω' ∘ jf` | N3, interface |

### 5.2 Signatures cibles

```lean
theorem obsEquiv_of_exec_eq (M : ExecModel Φ Ex) (ω) (h : ∀ H ∈ 𝔅, M.Exec H X = M.Exec H Y) :
    ObsEquiv (pathResponse M ω) 𝔅 X Y                                   -- K2, R-G0-17
theorem response_eq_of_correspond (hK3 : ExecCorrespond …) (hP5 : ObsByExec …) (hX : X ∈ D) (hH : H ∈ 𝔅) :
    pathResponse Mp ωp X H = pathResponse Mf ωf (ι X) H                  -- K4
theorem obsEquiv_iff_of_correspond … (hX : X ∈ D) (hY : Y ∈ D) :
    ObsEquiv (pathResponse Mp ωp) 𝔅 X Y ↔ ObsEquiv (pathResponse Mf ωf) 𝔅 (ι X) (ι Y)
theorem not_exists_factor_of_witness (hx hy) (hπ : π x = π y) (hf : f x ≠ f y) :
    ¬ ∃ F, ∀ z ∈ D, f z = F (π z)                                         -- K6
theorem frontier_eq_of_correspond (ι : 𝔛p ≃ₜ 𝔛f) (hK3 : ExecCorrespond Mp Mf ι jp jf Set.univ 𝔅)
    (hP5 : ObsByExec jp jf ωp ωf) (h𝒫 : 𝒫 ∈ 𝔅) :
    ι ⁻¹' frontier {Z ∣ pathResponse Mf ωf Z 𝒫 = true} = frontier {X ∣ pathResponse Mp ωp X 𝒫 = true}   -- K7
```

### 5.3 Points de vigilance tranchés

**V-K1, hypothèses réellement utilisées.** Les signatures le montrent :
- K4 n'utilise que la **conclusion** de K3 et (P5) ;
- (P4) et (P6) n'interviennent que dans la démonstration de K3 ;
- (P1) à (P3) délimitent `D` et `𝔅` ;
- K6 n'utilise aucune hypothèse de K ;
- K7 demande en plus que `ι` soit un homéomorphisme. C'est une **précision** (PD-K7) : le
  manuscrit parle de « même frontière dans l'état augmenté » après identification.

**V-K2, statut de K3.** Conformément à l'arbitrage, l'identité n'est **pas construite
artificiellement**. `ExecCorrespond` reste une **hypothèse** de K4, et sa preuve dynamique est
l'obligation OI-K1 (§ 9). Cette preuve demande une sémantique hybride : flot entre événements,
unicité locale, prédicat d'événement, induction sur les événements, (P6).

**R-G0-17, résolution partielle seulement.**
- **Résolue** : l'**interface observationnelle**. `obsEquiv_of_exec_eq` traduit (P5) dans le
  langage de G, et `response_eq_of_correspond` sépare proprement la correspondance des exécutions
  de la lecture.
- **Non résolue** : la **preuve dynamique** de l'identité des exécutions entre présentations
  (P4, P6).
- Le signalement **reste ouvert**. Proposition : le requalifier en « interface résolue, preuve
  dynamique conditionnelle à l'instanciation hybride ».

**COL-EQ-01.** K4 est énoncé pour une **classe commune** `𝔅`, conformément à G. Les domaines
admissibles individuels du volume II ne sont pas modélisés, et le signalement n'est pas affecté.

### 5.4 Modèles jouets K

- **Présentation plastique `modelPl`** :
  - loi `x ← x + γu`, `γ ← γ + x` ;
  - l'exécution est un **couple de traces** `(List ℚ × List ℚ)` : trace de l'état `x` et trace de
    la loi `γ`.
- **Présentation figée `traceModel phiPl`** : trace de l'état augmenté `List (ℚ × ℚ)`.
- **Comparaison** : `jp = zip`, `jf = id`.

| Propriété | Lean |
|---|---|
| Deux types d'exécution distincts, une correspondance démontrée **dans le jouet** | `toy_correspond` |
| La correspondance n'est **pas automatique** : avec `γ` gelée (`phiFrozen`), les réponses diffèrent | `toy_not_correspond` |
| Modèle de trace générique, de concaténation démontrée | `traceModel`, `traceList_append` |

`toy_correspond` est un fait sur un jouet, démontré par un lemme de listes. Il **ne constitue pas**
une démonstration du lemme dynamique K3 et ne doit pas être présenté comme tel.

---

## 6. Corrections et précisions scientifiques candidates

Catégories de G11b :
- **A** : correction nécessaire ;
- **CD** : correction de démonstration, sans effet sur l'énoncé ;
- **PD** : précision définitionnelle ;
- **PR** : précision rédactionnelle.

Elles sont **validées** (§ 15) et consignées dans le dossier distinct `HK0_propositions.md`. Aucun manuscrit n'est modifié.

| # | Lieu | Constat | Catégorie proposée | Appui Lean |
|---|---|---|---|---|
| CN-H2 | `cor:H-equation-seuil` | « Les points de bascule **sont** les solutions » est faux en général. Rédaction proposée : (i) si `S_𝒜` est continue, bascules ⊆ solutions ; (ii) une solution est une bascule si elle est adhérente à `{S_𝒜 < s*}`, à orientation près ; (iii) dans le cas de translation, égalité sauf l'éventuelle extrémité gauche de `I` | **A** (candidate) | `switch_solves`, `tangent_solution_not_switch(_open)`, `switch_without_solution`, `switch_of_crossing` |
| CN-J4 | `prop:J-pli-couture` (1), seconde égalité | La valeur régulière ambiante ne suffit pas sur un domaine relatif. Il faut l'accessibilité bilatérale, ou `C` voisinage ambiant du zéro | **A** (candidate), sauf convention excluant les bords | `halfplane_counterexample`, `frontier_pos_eq` |
| CD-J2 | Démonstration de `prop:J-pli-couture` | « En l'absence de plateau de signe … égale localement » est faux si « plateau » veut dire « ouvert d'annulation » | **CD** | `no_plateau_counterexample`, `frontier_pos_eq` |
| PD-J2 | Hypothèse 4 de `prop:J-pli-couture` | Définir « sans plateau de signe » par : tout zéro de `g_C` est adhérent à `{g_C > 0}` | **PD** | `frontier_pos_eq` |
| PD-J1 | `prop:J-pli-couture` (1) | Lire « intérieur d'une cellule » comme `int_{D_r} C` ; les cellules ne sont pas ouvertes en général | **PD** | `frontier_preimage_val_of_isOpen`, `nonopen_cell_frontier` |
| PD-H1 | `eq:annexe-H-definition-omega` | Fixer la valeur de référence des variables omises ; indépendance sous (E3) | **PD** | `omegaH_indep` |
| PD-I2 | `prop:I-etat-lent-aligne` | Unicité de `Ω̂` sur le domaine atteint seulement | **PD** | `factor_unique_on_range`, `factor_not_unique_off_range` |
| PR-I1 | Encadré de (A3) | Signaler que la factorisation n'utilise ni (A2) ni le lemme I2 | **PR** | `response_eq_omegaHat` (signature) |
| PR-I3 | I, l. 335–340 environ | Définir « transverse », par exemple par l'accessibilité bilatérale dans `Z_ext` | **PR** | `frontier_preimage_val_subset`, `tangency_counterexample` |
| PD-K7 | `cor:K-invariance-frontiere` | L'identification `ι` doit être un homéomorphisme pour transporter la frontière | **PD** | `frontier_eq_of_correspond` |
| PR-K1 | `thm:K-equivalence-plasticite` | K4 n'utilise que la conclusion de K3 et (P5) | **PR** | signatures |
| PR-J3 | Démonstration de `prop:J-pli-couture` | L'hypersurface locale n'est pas nécessaire aux égalités | **PR** | — |

Rien n'est proposé au titre des réserves de recherche, de G10b, de L ou des résultats numériques.

---

## 7. Résultats réutilisables

**De G** (interfaces inchangées) :

| Résultat | Usage |
|---|---|
| `histMap`, `histMap_mul_apply`, `histMap_of`, `histMap_one` | H2, H3, I2 |
| `ExecModel`, `SplitExec`, `pathResponse`, `terminalResponse`, `anchoredResponse` | H, I, K |
| `terminalResponse_transport`, `anchoredResponse_eq_of_suffixCompatible`, `IsSuffixCompatible` | H3, et D2 de G11a (identité de transport) |
| `ObsEquiv`, `obsEquiv_congr`, `obsMk` | K4 |
| `IsSufficientSummary`, `.of_comp`, `summaryFactor_unique`, `isSufficientSummary_iff_exists_factor` | I3, I5, I7 |
| `exec_not_determined_by_histMap`, `lengthModel` | Contexte de K : l'exécution n'est pas la transformation terminale |

**De Mathlib** :
- `frontier`, `closure`, `interior` ;
- `Continuous.frontier_preimage_subset`, `IsOpenMap.preimage_frontier_eq_frontier_preimage`,
  `IsOpen.isOpenMap_subtype_val`, `Homeomorph.preimage_frontier` ;
- `frontier_Ici`, `closure_lt_subset_le`, `isOpen_lt`, `Disjoint.closure_right` ;
- `ContinuousWithinAt.eventually`, `mem_nhdsWithin`, `mem_closure_iff` ;
- `HasFDerivAt`, `hasFDerivAt_snd` ;
- `IsPreconnected` et `IsLocallyConstant`, pour I6 (b) et J5.

**Nouveaux lemmes génériques**, proposés pour `IWS/Analysis/` :
- `SwitchLocalization` : `IsSwitch`, `switch_mem_frontier`, `switch_solves`, `switch_of_crossing`,
  `frontier_thr` ;
- `RelativeFrontier` : `frontier_preimage_val_subset`, `frontier_preimage_val_of_isOpen`,
  `frontier_pos_eq` ;
- `FactorThroughProj` : `exists_factor_iff`, `not_exists_factor_of_witness`,
  `factor_unique_on_range`.

`traceModel` est un modèle d'exécution générique. Il serait placé sous `IWS/AnnexHIJK/`, **sans
modifier** `IWS/AnnexG/`.

---

## 8. Graphe des dépendances

```
G (inchangé) : Histories, Executions, Readouts, PrefixTransport, Equivalence, Summaries
      │
      ├── Analysis/SwitchLocalization ──┬── H6, H4 (V-H2)
      │                                 └── I6 (a)
      ├── Analysis/RelativeFrontier ────┬── I8 ── J9
      │                                 └── J4 (V-J1, V-J2, V-J4)
      ├── Analysis/FactorThroughProj ───┬── I7 ── K6
      │                                 └── I3/I5 (avec G9)
      │
      ├── H : cadre, E1–E3 (N1, N3, ponts) → H2 → H3 (identité de transport, S1) → H4, H5 (impl.), H6
      ├── I : cadre, A1–A4 → I2 (indépendant de I3) ; I3 → I4 (= H2 sur la section) → I5 ; I6 ; I7 ; I8
      ├── J : D_r, κ, C_k, cellules, K_κ → J3 → J4 → J5, J6 → J7, J8 (exemples) ; J9 (← I8)
      └── K : deux ExecModel, ι, jp, jf → K2 (R-G0-17) ; K3 (hypothèse) + P5 → K4 → K5, K7 ; K6 (← I7)
```

- I4 (`eq:annexe-I-restriction-H`) relie I à H : `Ω(s) = Ω̂(0, 0, 0, s)` sous des injections
  cohérentes. C'est la seule dépendance entre annexes au sens strict.
- Aucune dépendance circulaire.

---

## 9. Obligations d'instanciation

Ces obligations restent conditionnelles. Elles ne sont pas déchargées par HK.

| # | Obligation | Annexe | Nature |
|---|---|---|---|
| OI-H1 | Le modèle canonique vérifie (E1) : la regraine est un épisode qui impose `y₀` et préserve `(p, χ, θ, 𝐬)` | H | Dynamique concrète |
| OI-H2 | (E3) dans le modèle canonique : `ssc` est inerte sous `𝒢_lin`, au niveau N1 | H, I | Dynamique concrète |
| OI-H3 | Atteinte de l'extinction **exacte** par le délai | H | Dynamique concrète ; l'extinction approchée est exclue |
| OI-H4 | Continuité de `S_𝒜` (V-H2), et condition de traversée pour la réciproque | H | Analyse concrète |
| OI-I1 | (A3) dans le modèle canonique, qui est le contenu scientifique de I3 | I | Dynamique concrète |
| OI-I2 | (A2) : le flot, les événements et la sonde préservent `ℳ_al`, par équivariance et unicité | I | Dynamique concrète |
| OI-J1 | Identification de `κ`, de `C_k` et de `g_C` dans le modèle ; accessibilité bilatérale (V-J4) | J | Concret |
| OI-K1 | `ExecCorrespond` entre les présentations plastique et figée, c'est-à-dire **K3 dynamique** sous (P1) à (P4) et (P6) | K | Sémantique hybride |
| OI-K2 | Choix canonique de `ι`, `jp` et `jf`, et propriété homéomorphe pour K7 | K | Concret |
| OI-G | (O2′) et régime terminal déclaré (C9 de G11b) ; attracteur de référence fixé (D3 de G11a) pour toute lecture binaire d'appropriation | H, I | Héritée de G |

---

## 10. Dépendances aux corrections et précisions de G11a et G11b

| Élément | Résultats H–K concernés | Effet sur la formulation |
|---|---|---|
| **S1** (lectures de chemin, transport d'équivalence) | H3, I (lecture de chemin), J (lecture de chemin) | Seule l'**identité de transport** est utilisée (`anchored_prefix_eq_omega`). Aucune équivalence n'est transportée |
| **D2** (G11a ; I et J) | I, J : passages invoquant le « transport » | À lire comme identité de transport ; la formulation Lean s'y conforme |
| **D3** (G11a ; H et I) | Lecture binaire d'appropriation `𝟏_{A_𝒫}` (H, I) | L'attracteur de référence est déclaré et fixé. Dans la couche abstraite, `R` est **paramètre** et la vérification relève de OI-G |
| **R-G0-17** (G0 ; K) | K2, K4 | Interface résolue ; preuve dynamique ouverte (§ 5.3) |
| **R-G0-23** (G0) | `s*`, seuils expérimentaux, compression sous-critique (H5) | Ces quantités ne sont **pas** typées comme résolutions ; H4 ne prend `s*` que comme paramètre de `Ω` |
| **COL-EQ-01** (G0) | K4 (« pour toute classe `𝔅` ») | Classe commune seulement ; signalement non affecté |
| **COL-RESP-03** | — | Aucune interaction identifiée |
| **C9, C10** (G11b) | H et I, lecture binaire terminale | Régime terminal déclaré ; lecture relative à la référence |

---

## 11. Phasage révisé

Ordre H → I → J → K. Chaque annexe passe par une validation et une clôture documentaire. Chaque
étape donne un rapport, une validation et un commit.

| Étape | Contenu | Livrables |
|---|---|---|
| **HK0** | Le présent dossier | `HK0_conception.md`, prototypes `.lean.txt` |
| **HK1** | Lemmes génériques `SwitchLocalization`, `RelativeFrontier`, `FactorThroughProj` dans `IWS/Analysis/` ; puis H : cadre, E1–E3 sur trois niveaux, ponts, H2, H3, H4 corrigé (selon l'arbitrage de CN-H2), H5 (implication), H6 ; modèle jouet H | Modules H, `HK1_rapport.md`, **clôture H** |
| **HK2** | I : cadre, I2 (`histMap_mapsTo`), I3, I4 (raccord à H), I5 (G9), I6 (a) et (b), I7, I8 ; jouet de symétrie et contre-exemple d'invariance sans suffisance | Modules I, `HK2_rapport.md`, **clôture I** |
| **HK3** | J : définitions, J3, J4 (selon l'arbitrage de V-J1, V-J2 et V-J4), J5, J6, J9 ; exemples J7 et J8 sur `ℝ` | Modules J, `HK3_rapport.md`, **clôture J** |
| **HK4** | K : deux `ExecModel`, `ExecCorrespond`, `ObsByExec`, K2, K4, K5 (partie formelle), K6, K7 ; jouets de correspondance et de non-correspondance | Modules K, `HK4_rapport.md`, **clôture K** |
| **HK5** | Certification commune : build intégral, audit exhaustif, `#print axioms`, table de correspondance, propositions, tag **provisoire** `annex-hijk-abstract-certified-v4.36.0` | `HK5_certification.md`, `HK5_correspondance.md`, `HK5_propositions.md` |

Hors phasage :
- la sémantique hybride de K3 (OI-K1) ;
- l'instanciation canonique ;
- G10b, L, les résultats numériques, `prop:H-extinction-approchee` et K8.

Estimation : HK1 et HK3 sont les étapes les plus lourdes, en raison de la topologie relative et des
exemples. HK2 et HK4 sont légères.

---

## 12. Prototypes : compilation et audit

| Fichier | Contenu | Compilation (`lake env lean`) |
|---|---|---|
| `prototype/HK0Topo.lean.txt` (`import Mathlib`) | `IsSwitch`, 15 théorèmes | Sans erreur ni avertissement |
| `prototype/HK0Exec.lean.txt` (`import IWS.AnnexG.PrefixTransport`, `IWS.AnnexG.Summaries`, `Mathlib`) | 32 théorèmes, jouets H, I et K | Sans erreur ni avertissement |

**Audit des axiomes** : `#print axioms` sur les 47 théorèmes, au moyen d'une copie temporaire hors
dépôt.

| Profil | Nombre |
|---|---|
| `[propext, Classical.choice, Quot.sound]` | 28 |
| `[propext, Quot.sound]` | 6 |
| `[propext]` | 5 |
| `[Quot.sound]` | 1 |
| Aucun axiome | 7 |

- Aucun `sorryAx`, aucun axiome hors liste.
- Aucun jeton `sorry`, `admit` ou `axiom` dans les fichiers.
- Aucun module de `IWS/` n'est modifié, et `IWS.lean` est inchangé.

---

## 13. Points soumis à arbitrage (tranchés, voir § 15)

1. **A-1, CN-H2** : adopter la correction de `cor:H-equation-seuil` (inclusion sous continuité,
   réciproque sous traversée) et la formaliser telle quelle en HK1.
2. **A-2, CN-J4** : qualifier la seconde égalité du point (1) de `prop:J-pli-couture` en correction
   nécessaire. Formaliser en HK3 la forme corrigée, sous l'accessibilité bilatérale, et la
   condition différentielle (ii).
3. **A-3** : accepter les précisions PD-H1, PD-I2, PD-J1, PD-J2, PD-K7, la correction CD-J2 et les
   précisions rédactionnelles PR-I1, PR-I3, PR-K1, PR-J3.
4. **A-4, forme de (E3) et de (A3)** : théorèmes énoncés sous la forme littérale N3, avec les
   formes N1 et leurs ponts, comme dans le prototype.
5. **A-5, R-G0-17** : requalifier le signalement en « interface résolue, preuve dynamique
   ouverte », sans le clore.
6. **A-6, notation de H3** : `𝒜 · g · 𝒫` avec la regraine explicite, comme dans le prototype, ou
   `𝒜 · 𝒫` avec `𝒜` incluant la regraine, comme dans le manuscrit.
7. **A-7, emplacement des modules** : lemmes génériques dans `IWS/Analysis/`, annexes dans
   `IWS/AnnexH/` … `IWS/AnnexK/` ou dans un répertoire commun `IWS/AnnexHIJK/`.

## 14. Remarque hors périmètre

`lakefile.toml` porte une modification locale, antérieure à HK0 et sans lien avec lui : `version`
passe de `"0.1.11"` à `"0.4.11"`. Elle n'est ni commitée ni modifiée ici. Elle attend la décision
de l'auteur.

---

## 15. Arbitrages de validation intégrés

Message « Programme H–K — Validation de HK0 et ouverture de HK1 ». Les corrections et précisions
sont consignées séparément dans `HK0_propositions.md`.

| # | Décision | Effet sur HK0 et la suite |
|---|---|---|
| A-1 | CN-H2 validée comme **correction nécessaire**. Caractérisation exacte, sous continuité relative et convention fermée : `b` est une bascule ⟺ `b ∈ I`, `S(b) = s*` et `b ∈ adh({u ∈ I ∣ S(u) < s*})`. Pas de traversée stricte des deux côtés ; notion d'**accessibilité locale de la région de réponse opposée**. Cas de translation et exclusion de l'extrémité gauche : **domaine intervalle** | HK1a (`SwitchLocalization`) ; contre-exemples de tangence et de discontinuité conservés |
| A-2 | CN-J4 validée comme **correction nécessaire**. Résultat fondamental : `∂_C{g > 0} = {g = 0} ∩ adh_C{g > 0}` ; condition nécessaire et suffisante d'égalité avec le niveau zéro : tout zéro est adhérent à la région positive ; accessibilité des deux signes stricts distinguée, plus forte | Partie topologique en HK1a (`RelativeFrontier`) ; condition différentielle en HK3 |
| A-3 | PD-H1, PD-I2, PD-J1, PD-J2, PD-K7, CD-J2, PR-I1, PR-I3, PR-K1, PR-J3 validées. J : cellules = composantes connexes, non supposées ouvertes ; cellule, intérieur relatif et adhérence distingués ; témoin V-J1 complété en HK3 ; J6 limité aux signatures différentes. K7 : correspondance sur tout l'espace pour les frontières ambiantes, frontières relatives à `D` et à son image sinon | Commentaires corrigés (§ 4.4, `closure_inter_open_disjoint`) ; signature de K7 alignée (§ 5.2) |
| A-4 | Formes N3 littérales de (E3) et (A3) validées, avec les formes N1 suffisantes et leurs ponts, **non équivalentes**. Paramétrage par les classes de sondes déclarées. Pont terminal sous factorisation de la lecture. Égalité intégrale des exécutions = condition suffisante potentiellement forte. Jouet H validé ; `toy_extinction_needed` requalifié. Jouet positif satisfaisant (A3) prévu en HK2 | Prototype : `E3Resp R 𝔓 y₀`, `hA3` sur `𝔓` |
| A-5 | R-G0-17 : interface observationnelle établie, preuve dynamique ouverte ; **non clos**. `ExecCorrespond`, `ObsByExec` validés dans leur principe. `jp`, `jf` : applications de comparaison, injectivité non imposée. K3 dynamique : obligation hors périmètre | Terminologie corrigée |
| A-6 | Notation `𝒜 · g · 𝒫`, regraine explicite ; raccord au manuscrit : `𝒜_complet = 𝒜 · g`. S1 et identité de transport seule | HK1b |
| A-7 | `IWS/Analysis/` (lemmes génériques, sans dépendance à G), `IWS/AnnexHIJK/` (outils d'exécution communs), `IWS/AnnexH/` … `IWS/AnnexK/`. `FactorThroughProj` distingue la factorisation sur l'image (sans `Nonempty`) et l'extension au codomaine (avec `Nonempty`) | HK1a |

Phasage : HK1 est subdivisé en **HK1a** (lemmes génériques : topologie relative, localisation des
bascules, factorisation par projection ; sans conditions différentielles) et **HK1b** (H). HK1a
est soumis à validation avant HK1b. I, J et K ne sont pas commencés.
