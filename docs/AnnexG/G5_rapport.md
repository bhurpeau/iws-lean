# Annexe G — Rapport G5 : congruence de Nerode (`IWS/AnnexG/Nerode.lean`)

Statut : **validé** (message « Validation de G5 et ouverture de G6 »), avec les précisions du
§ 12.

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (`6ec4905`),
section `annexe-histoires-nerode`, `prop:G-congruence-nerode`. Dossier : `G0_conception.md`,
§ 4.4 à 4.7. Écart S1 : `S1_proposition_correction.md` (N1, et E1 à E6).

## 1. Fichiers

| Fichier | Nature |
|---|---|
| `IWS/AnnexG/Nerode.lean` | Nouveau. Importe `IWS.AnnexG.PrefixTransport` seulement |
| `IWS.lean` | Ajout d'un import |
| `docs/AnnexG/G5_rapport.md` | Ce rapport |

G1 à G4 ne sont pas modifiés, et aucun manuscrit n'est modifié. Les deux notes de recherche, sur
la simplifiabilité à gauche et sur l'opérateur d'intérieur, restent hors périmètre et ne sont
pas formalisées.

## 2. Signatures exactes et hypothèses

Notations : `hsc : IsSuffixCompatible M ω ωfin` (compatibilité au suffixe) ; `univ` désigne `𝔐`.

**Résultats historiques corrigés (N1).**

| Déclaration | Énoncé | Hypothèses | Quantification |
|---|---|---|---|
| `nerode_congruence_terminal h H₀` | `ObsEquiv (terminalResponse Φ τ) univ X Y →` `ObsEquiv (terminalResponse Φ τ) univ (histMap Φ H₀ X) (histMap Φ H₀ Y)` | aucune | `𝔐`, équivalence **ordinaire**, tout `H₀` |
| `nerode_congruence_anchored hsc h H₁` | `AnchoredEquivAll M ωfin univ X Y →` `AnchoredEquivAll M ωfin univ (histMap Φ H₁ X) (histMap Φ H₁ Y)` | `hsc` | toutes les coupes de `𝔐`, équivalence **ancrée** |
| `obsEquiv_of_anchoredEquivAll hsc h` | `AnchoredEquivAll M ωfin 𝔅 X Y → ObsEquiv (pathResponse M ω) 𝔅 X Y` | `hsc` | `𝔅` quelconque, sans `ε ∈ 𝔅` |
| `obsEquiv_terminal_univ_iff X Y` | `ObsEquiv (terminalResponse Φ τ) univ X Y ↔` `∀ H₀, ObsEquiv (terminalResponse Φ τ) univ (histMap Φ H₀ X) (histMap Φ H₀ Y)` | aucune | coïncidence, cas terminal |
| `CE2.not_congruence` | `¬ ∀ X Y, ObsEquiv (pathResponse M₂ ω₂) univ X Y → ∀ H₀,` `ObsEquiv … (histMap Φ₂ H₀ X) (histMap Φ₂ H₀ Y)` | modèle CE2 | remarque de N1 |

**Enrichissements (E1 à E6, non énoncés dans le manuscrit harmonisé).**

| # | Déclaration | Énoncé | Hypothèses |
|---|---|---|---|
| E1 | `le_anchoredEquivAll_of_congruence hsc r hcong hle h` | toute `r` compatible avec `𝓗₁ ↦ Φ_{𝓗₁}` et contenue dans `∼_{𝔐,𝔯}` est contenue dans `AnchoredEquivAll M ωfin univ` | `hsc` |
| E2 | `anchoredEquivAll_univ_iff hsc X Y` | `AnchoredEquivAll M ωfin univ X Y ↔` `∀ H₀, ObsEquiv (pathResponse M ω) univ (histMap Φ H₀ X) (histMap Φ H₀ Y)` | `hsc` |
| E3 | `anchoredEquivAll_eq_iff hsc` | `(∀ X Y, AnchoredEquivAll … ↔ ObsEquiv …) ↔ (∼_{𝔐,𝔯} est une congruence)` | `hsc` |
| E4 | `anchoredSetoid M ωfin`, `AnchoredQuotient M ωfin` | setoïde et quotient ancrés sur `𝔐` | aucune |
| E4 | `anchoredToObs hsc : AnchoredQuotient M ωfin → ObsQuotient (pathResponse M ω) univ` | `[X]^{anc} ↦ [X]` | `hsc` |
| E4 | `anchoredToObs_mk`, `anchoredToObs_surjective` | la projection est surjective | `hsc` |
| E4 | `anchoredToObs_injective_iff hsc` | injective `↔ (∀ X Y, ObsEquiv … → AnchoredEquivAll …)` | `hsc` |
| E5 | `classCongruence_terminal h𝔅 hH₀ h` | `IsContinuationClosed 𝔅 → H₀ ∈ 𝔅 → ObsEquiv (terminalResponse Φ τ) 𝔅 X Y →` `ObsEquiv … 𝔅 (histMap Φ H₀ X) (histMap Φ H₀ Y)` | `h𝔅`, `hH₀` |
| E5 | `classCongruence_anchored hsc h𝔅 hH₀ h` | `… → AnchoredEquiv M ωfin 𝔅 H₀ X Y →` `ObsEquiv (pathResponse M ω) 𝔅 (histMap Φ H₀ X) (histMap Φ H₀ Y)` | `hsc`, `h𝔅`, `hH₀` |
| E6 | `CE2.not_anchoredEquivAll_xy`, `CE2.strict` | inclusion stricte | modèle CE2 |
| E4 | `CE2.not_injective_anchoredToObs` | projection non injective | modèle CE2 |

**Aucune congruence n'est attribuée à l'équivalence ordinaire de chemin.**
- Pour une lecture de chemin, la congruence de `∼_{𝔐,𝔯}` n'est jamais affirmée sans
  justification. Elle n'apparaît que comme **condition** dans E3 et dans
  `anchoredToObs_injective_iff`.
- `CE2.not_congruence` la réfute en général.

## 3. Correspondance avec `prop:G-congruence-nerode`

| Élément du manuscrit | Déclaration | Statut |
|---|---|---|
| Énoncé, lecture terminale | `nerode_congruence_terminal` | **Historique, exact** |
| Énoncé, lecture de chemin compatible au suffixe, avec `∼_{𝔐,𝔯}` | — | **Non certifié, réfuté** par `CE2.not_congruence` (S1) |
| Énoncé corrigé (N1, ii) : équivalence ancrée sur `𝔐`, congruence et contenue dans `∼_{𝔐,𝔯}` | `nerode_congruence_anchored`, `obsEquiv_of_anchoredEquivAll` | **Historique corrigé** |
| Démonstration : « `𝓗₀⁻¹𝔐 = 𝔐` », puis transport | via `obsEquiv_transport_terminal` et `anchoredEquivAll_prefix` (G4), `contClass_univ` | Conforme |
| « Le quotient `𝔛/∼_{𝔐,𝔯}` est le quotient comportemental complet » | `ObsQuotient (terminalResponse Φ τ) univ` en lecture terminale ; `AnchoredQuotient` en lecture de chemin | Vocabulaire validé (N4) |
| « deux représentants d'une même classe restent indiscernables après toute histoire préalable » | `nerode_congruence_terminal`, `nerode_congruence_anchored` | Conforme, avec la même restriction S1 |
| Tableau de portée, « stabilité par continuation » | `classCongruence_terminal`, `classCongruence_anchored` | Résultat dérivé distinct (S2, E5) |

**Coïncidence dans le cas terminal.**
- `obsEquiv_terminal_univ_iff` montre que l'équivalence ordinaire terminale sur `𝔐` est égale à
  l'intersection de ses préimages par les `Φ_{𝓗₀}`. C'est la forme terminale de E2 et E3.
- Les trois quotients complets y coïncident donc, et le vocabulaire historique est préservé.
- **Limite de cette formulation.** Une lecture terminale n'est pas une lecture de chemin dans le
  cadre abstrait, puisque `Ex` ne porte aucune application vers `𝔛`. La coïncidence est donc
  énoncée directement sur l'équivalence terminale, et non via `AnchoredEquivAll`, qui exige un
  `ExecModel`.

## 4. Portée de la maximalité (E1)

- **Ce qui est comparé.** La maximalité est relative à l'**action déclarée** des histoires,
  `𝓗₁ ↦ Φ_{𝓗₁}` (hypothèse `hcong`), et à l'**inclusion dans l'équivalence ordinaire**
  `∼_{𝔐,𝔯}` de la lecture de chemin (hypothèse `hle`).
- **Assemblage.** Avec `nerode_congruence_anchored` (c'est une congruence) et
  `obsEquiv_of_anchoredEquivAll` (elle est contenue dans `∼_{𝔐,𝔯}`), on obtient que
  `AnchoredEquivAll M ωfin univ` est la plus grande relation compatible avec cette action et
  contenue dans `∼_{𝔐,𝔯}`.
- **Ce qui n'est pas affirmé.** Aucune maximalité relativement à une autre action, à un autre
  ordre ou à une autre relation n'est affirmée.
- **Généralité de `r`.** `r` n'est pas supposée être une relation d'équivalence : le résultat vaut
  pour toute relation.

## 5. CE2, intégré au périmètre compilé

**Modèle.**
- `𝔛 = Fin 4`, avec `0 = x`, `1 = y`, `2 = x'`, `3 = y'`.
- `E = Unit`, avec `Φ_e x = x'`, `Φ_e y = y'`, et `x'`, `y'` fixes.
- `Ex = List Bool` (indicateurs d'événement), `Compat = True`, `concat = (++)`.

**Vérification explicite des hypothèses.**
- **Interface `ExecModel`.** `exec_compat` est trivial, et `exec_mul` est **démontré** à l'aide de
  `CE2.trace_append`.
- **Compatibilité au suffixe.** `ωfin₂ = suffixAnchoring M₂ ω₂`, et `CE2.suffixCompatible` est
  dérivé du lemme général de G2.
- **Équivalence ordinaire initiale.** `CE2.obsEquiv_xy` établit `x ∼_{𝔐,𝔯} y`, pour toutes les
  histoires de `𝔐`.
- **Non-conservation après préfixage.** `CE2.not_obsEquiv_after` montre que
  `Φ_e x ≁_{𝔐,𝔯} Φ_e y`, et `CE2.not_congruence` en déduit que `∼_{𝔐,𝔯}` n'est pas une
  congruence.

**Ce que CE2 certifie.**
- **Distinction stricte (E6).** `CE2.not_anchoredEquivAll_xy` et `CE2.strict` :
  `AnchoredEquivAll … univ ⊊ ∼_{𝔐,𝔯}`.
- **Projection (E4).** `CE2.not_injective_anchoredToObs`, déduit de `anchoredToObs_injective_iff`.

**CE1 et CE2 restent logiquement distincts.**
- CE1 (G4) : l'identité de transport intégrale peut échouer alors que la congruence tient. Il
  porte sur une lecture **non** compatible au suffixe.
- CE2 (G5) : la congruence ordinaire peut échouer pour une lecture **compatible** au suffixe.

## 6. Écarts avec le dossier de conception et le prototype

1. **Signatures.** Celles du dossier (§ 4.4 et 4.5) sont reprises à l'identique, sauf les
   setoïdes.
2. **Setoïdes.**
   - `obsSetoidPath` du prototype est remplacé par `obsSetoid (pathResponse M ω) univ` de G3 : le
     quotient d'observation complet est `ObsQuotient (pathResponse M ω) univ`, sans doublon.
   - `anchoredSetoid` utilise `anchoredEquivAll_equivalence` (G4).
   - `AnchoredQuotient` est une abréviation nouvelle, qui nomme le quotient comportemental
     complet ancré.
3. **Ajouts.**
   - `obsEquiv_terminal_univ_iff` : coïncidence dans le cas terminal, demandée.
   - `anchoredToObs_injective_iff` : l'injectivité équivaut à l'inclusion inverse. Il rend
     `CE2.not_injective_anchoredToObs` immédiat et relie E4 à E3.
   - `CE2.not_congruence` : remarque de N1, sous forme universelle.
   - `CE2.strict` : E6, sous forme existentielle.
4. **CE2.** `ωfin₂` est défini par `suffixAnchoring`, ce qui donne la compatibilité au suffixe par
   le lemme général. Le modèle et les preuves sont identiques au prototype.
5. **Preuves de E5.** Elles passent par les conditions suffisantes de G4
   (`obsEquiv_*_of_subset_contClass`) et `subset_contClass` (G1). Les énoncés sont inchangés.
6. **Non formalisé**, comme demandé : la simplifiabilité à gauche
   (`nerode_congruence_path_of_injective_comp` du prototype reste hors périmètre) et l'opérateur
   d'intérieur.

## 7. Compilation

- `lake env lean IWS/AnnexG/Nerode.lean` : 0 erreur, 0 avertissement.
- `lake build` complet : succès, 6662 tâches. Les avertissements affichés sont tous antérieurs et
  hors de G.
- Aucun `sorry`, `admit` ni `axiom` dans `IWS/AnnexG/`.

## 8. Audit des axiomes (`#print axioms`, 29 déclarations)

| Dépendances | Nombre | Déclarations |
|---|---|---|
| aucune | 1 | `CE2.ω₂` |
| `[propext]` | 4 | `CE2.Φ₂`, `CE2.ev`, `CE2.trace`, `CE2.trace_append` |
| `[propext, Quot.sound]` | 24 | toutes les autres |

Aucune dépendance à `Classical.choice` ni à `sorryAx`.

## 9. Bilan du cadre G1 à G5 (couches réponse et dynamique)

Le noyau de S1 est entièrement certifié dans le dépôt compilé :
- transport (G4) ;
- Nerode corrigé (G5) ;
- enrichissements E1 à E6 ;
- CE1 et CE2.

Le prototype de conception n'est plus nécessaire pour ces résultats. Il reste archivé hors du
`lake build`.

## 10. Difficultés

- **Mathématiques.** Aucune nouvelle.
- **Techniques.** Aucune.

## 11. Prochain objectif

Après validation : commit de G5 sur `annexe-g/formalisation`, puis G6 (`Monotonicity.lean`,
`prop:G-monotonie-observabilite`).

## 12. Précisions de portée (validation)

Seule la docstring du module est complétée : aucune signature ni aucune preuve n'est modifiée,
et le compte reste de 29 déclarations.

- **`obsEquiv_terminal_univ_iff`.** La caractérisation reste directe, sur l'équivalence
  terminale, sans conversion artificielle vers une lecture de chemin.
- **E5.** `classCongruence_*` gardent les hypothèses `IsContinuationClosed 𝔅` et `H₀ ∈ 𝔅`. La
  restriction au préfixe appartenant à la classe est préservée.
- **Lien congruence, coïncidence, bijectivité.** C'est une conséquence des résultats démontrés,
  et non un théorème nouveau. Sous `hsc` et sur `𝔐`, trois propriétés sont équivalentes :
  1. `∼_{𝔐,𝔯}` est une congruence ;
  2. `AnchoredEquivAll M ωfin univ` et `∼_{𝔐,𝔯}` coïncident ;
  3. `anchoredToObs hsc` est injective, donc bijective.

  Les justifications sont les suivantes.
  - **(1 ⇔ 2)** est `anchoredEquivAll_eq_iff` (E3).
  - **(2 ⇔ 3)** combine trois résultats :
    - `anchoredToObs_injective_iff` : l'injectivité équivaut à `∼_{𝔐,𝔯} ⊆ ∼^{anc}` ;
    - `obsEquiv_of_anchoredEquivAll` : l'inclusion réciproque est toujours vraie ;
    - `anchoredToObs_surjective` : la surjectivité est toujours acquise.
  - CE2 réalise la négation des trois propriétés.
- **Maximalité (E1).** Elle reste relative à l'action déclarée `𝓗₁ ↦ Φ_{𝓗₁}` et à l'inclusion
  dans `∼_{𝔐,𝔯}` (§ 4).
