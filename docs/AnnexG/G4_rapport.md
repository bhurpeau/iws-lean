# Annexe G — Rapport G4 : transport par préfixe (`IWS/AnnexG/PrefixTransport.lean`)

Statut : **validé** (message « Validation de G4 et ouverture de G5 »), avec les précisions de
portée du § 11.

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (`6ec4905`),
section `annexe-histoires-transport`. Dossier : `G0_conception.md`, § 4.1 à 4.3 et § 4.6 ; écart
S1 : `S1_proposition_correction.md`.

## 1. Fichiers

| Fichier | Nature |
|---|---|
| `IWS/AnnexG/PrefixTransport.lean` | Nouveau. Importe `Readouts` (couche dynamique) et `Equivalence` (couche réponse) |
| `IWS.lean` | Ajout d'un import |
| `docs/AnnexG/G4_rapport.md` | Ce rapport |

Les modules G1 à G3 ne sont pas modifiés. Aucun manuscrit n'est modifié, et les propositions S1
restent dans leur dossier.

## 2. Signatures exactes et hypothèses

Notations : `hsc : IsSuffixCompatible M ω ωfin`, qui est la compatibilité au suffixe.

| Déclaration | Énoncé | Hypothèses |
|---|---|---|
| `terminalResponse_transport τ X H₀ H` | `terminalResponse Φ τ (histMap Φ H₀ X) H = terminalResponse Φ τ X (H₀ * H)` | aucune |
| `anchoredResponse_eq_of_suffixCompatible hsc X H₀ H` | `anchoredResponse M ωfin X H₀ H = pathResponse M ω (histMap Φ H₀ X) H` | `hsc` |
| `anchoredResponse_one hsc X H` | `anchoredResponse M ωfin X 1 H = pathResponse M ω X H` | `hsc` |
| `anchoredResponse_mul hsc X H₁ H₀ H` | `anchoredResponse M ωfin X (H₁ * H₀) H = anchoredResponse M ωfin (histMap Φ H₁ X) H₀ H` | `hsc` |
| `AnchoredEquiv M ωfin 𝔅 H₀ X Y` (déf.) | `∀ H ∈ contClass H₀ 𝔅, anchoredResponse M ωfin X H₀ H = anchoredResponse M ωfin Y H₀ H` | — |
| `AnchoredEquivAll M ωfin 𝔅 X Y` (déf.) | `∀ H₀, AnchoredEquiv M ωfin 𝔅 H₀ X Y` | — |
| `anchoredEquiv_equivalence`, `anchoredEquivAll_equivalence` | relations d'équivalence | aucune |
| `anchoredEquiv_one_iff hsc 𝔅 X Y` | `AnchoredEquiv M ωfin 𝔅 1 X Y ↔ ObsEquiv (pathResponse M ω) 𝔅 X Y` | `hsc` |
| `obsEquiv_transport_terminal h H₀` | `ObsEquiv (terminalResponse Φ τ) 𝔅 X Y →` `ObsEquiv (terminalResponse Φ τ) (contClass H₀ 𝔅) (histMap Φ H₀ X) (histMap Φ H₀ Y)` | aucune (classe minimale) |
| `anchoredEquiv_iff hsc 𝔅 H₀ X Y` | `AnchoredEquiv M ωfin 𝔅 H₀ X Y ↔` `ObsEquiv (pathResponse M ω) (contClass H₀ 𝔅) (histMap Φ H₀ X) (histMap Φ H₀ Y)` | `hsc` |
| `obsEquiv_transport_path hsc h` | `AnchoredEquiv M ωfin 𝔅 H₀ X Y →` `ObsEquiv (pathResponse M ω) (contClass H₀ 𝔅) (histMap Φ H₀ X) (histMap Φ H₀ Y)` | `hsc` |
| `anchoredEquivAll_iff hsc 𝔅 X Y` | `AnchoredEquivAll M ωfin 𝔅 X Y ↔ ∀ H₀,` `ObsEquiv (pathResponse M ω) (contClass H₀ 𝔅) (histMap Φ H₀ X) (histMap Φ H₀ Y)` | `hsc` |
| `anchoredEquivAll_prefix hsc h H₁` | `AnchoredEquivAll M ωfin 𝔅 X Y →` `AnchoredEquivAll M ωfin (contClass H₁ 𝔅) (histMap Φ H₁ X) (histMap Φ H₁ Y)` | `hsc` |
| `obsEquiv_terminal_of_subset_contClass hsub h` | `𝔅 ⊆ contClass H₀ 𝔅 → ObsEquiv (terminalResponse Φ τ) 𝔅 X Y →` `ObsEquiv (terminalResponse Φ τ) 𝔅 (histMap Φ H₀ X) (histMap Φ H₀ Y)` | `hsub` |
| `obsEquiv_path_of_subset_contClass hsc hsub h` | `𝔅 ⊆ contClass H₀ 𝔅 → AnchoredEquiv M ωfin 𝔅 H₀ X Y →` `ObsEquiv (pathResponse M ω) 𝔅 (histMap Φ H₀ X) (histMap Φ H₀ Y)` | `hsc`, `hsub` |
| `not_subset_contClass_budget_length_le_one e` | `¬ budget (cumulative 1) 1 ⊆ contClass (of e) (budget (cumulative 1) 1)` | `e : E` |
| `CE1.isIntegralAnchoring` | `IsIntegralAnchoring (lengthModel E 𝔛) id (integralAnchoring _ id)` | aucune |
| `CE1.not_isSuffixCompatible e X` | `¬ IsSuffixCompatible (lengthModel E 𝔛) id (integralAnchoring _ id)` | `e : E`, `X : 𝔛` |
| `CE1.identity_fails e X` | `anchoredResponse (lengthModel E 𝔛) (integralAnchoring _ id) X (of e) (of e) ≠` `pathResponse (lengthModel E 𝔛) id (histMap Φ (of e) X) (of e)` | `e`, `X` |
| `CE1.congruence_holds h H₀` | `ObsEquiv (pathResponse (lengthModel E 𝔛) id) univ X Y →` `ObsEquiv … univ (histMap Φ H₀ X) (histMap Φ H₀ Y)` | aucune |

Ce module ne fait aucune hypothèse sur `𝔅`, sur `Φ` ni sur `Ex`. La compatibilité au suffixe
n'intervient que là où elle est indiquée. Aucune lecture intégrale n'est jamais supposée
compatible au suffixe.

## 3. Distinctions préservées

- **Identité de transport et transport d'une équivalence.**
  - Les identités (`terminalResponse_transport`, `anchoredResponse_eq_of_suffixCompatible`) sont
    des égalités de réponses.
  - Les transports (`obsEquiv_transport_terminal`, `obsEquiv_transport_path`) sont des
    implications entre relations.
- **Pas de transport ordinaire pour une lecture de chemin.**
  - Le transport de chemin part de `AnchoredEquiv … H₀`, et non de `ObsEquiv (pathResponse …) 𝔅`.
  - Aucun énoncé n'infère le transport de l'équivalence ordinaire pour une lecture de chemin, ni,
    a fortiori, pour une lecture intégrale arbitraire.
  - Pour l'ancrage intégral, CE1 montre que l'identité elle-même échoue.
- **Hypothèses distinctes.**
  - Le cas terminal n'exige rien.
  - Le cas de chemin exige `hsc`.
  - La conservation sur le même budget exige `hsub`.
  - La stabilité sous préfixages est établie sous `hsc`. Sans `hsc`, elle peut échouer, puisqu'un
    ancrage intégral relit le préfixe. Sa nécessité dans chaque modèle n'est pas établie (§ 11).
- **Arbitrage S1, « ancrage seul ».** Aucune condition de simplifiabilité à gauche, et aucun
  opérateur d'intérieur.

## 4. Correspondance avec `lem:G-transport-prefixe`

| Élément du manuscrit | Déclaration | Statut |
|---|---|---|
| `eq:annexe-G-identite-transport`, cas terminal (« se réduit à `τ(Φ_𝓗(Φ_{𝓗₀}X)) = τ(Φ_{𝓗₀·𝓗}X)` ») | `terminalResponse_transport` | **Historique, exact** |
| `eq:annexe-G-identite-transport`, cas de chemin compatible au suffixe | `anchoredResponse_eq_of_suffixCompatible` | **Historique, exact.** Le membre de droite `𝓡^{fin}(𝓗₀·𝓗 ; 𝓗)` est la lecture de la coupe `(𝓗₀, 𝓗)` (P1) |
| `eq:annexe-G-transport`, lecture terminale | `obsEquiv_transport_terminal` | **Historique, exact** |
| `eq:annexe-G-transport`, lecture de chemin, « à condition que […] la même convention d'ancrage terminal pour les histoires préfixées » | `AnchoredEquiv`, `obsEquiv_transport_path` | **Historique corrigé** (S1, N2 et N3) : la clause d'ancrage est explicitée par `AnchoredEquiv` au préfixe `𝓗₀`, sans renforcer ni affaiblir l'énoncé |
| Démonstration : « l'égalité des réponses sur cette histoire, avec la convention terminale déclarée » | `anchoredEquiv_iff` | La démonstration du manuscrit, rendue exacte (équivalence et non seulement implication) |
| « Portée » : l'identité ne vaut pas pour une lecture intégrale (nombre total de Kairos) | `CE1.identity_fails`, `CE1.not_isSuffixCompatible` | **Historique, certifié par contre-exemple** |
| « Portée » : « il suffit naturellement que `𝔅 ⊆ 𝓗₀⁻¹𝔅` » | `obsEquiv_terminal_of_subset_contClass`, `obsEquiv_path_of_subset_contClass` | **Historique** (cas de chemin : à partir de l'équivalence ancrée) |
| « Portée » : la condition « n'est pas satisfaite par la plupart des budgets finis » | `not_subset_contClass_budget_length_le_one` | Un **exemple** seulement, et non l'énoncé quantitatif |
| (préparation de Nerode) toutes les coupes admissibles, stabilité sous préfixages | `AnchoredEquivAll`, `anchoredEquivAll_iff`, `anchoredResponse_mul`, `anchoredEquivAll_prefix` | **Correction S1** (N1 et N3), au service de G5 |

**Enrichissements et compléments.** Aucun n'est présenté comme figurant dans le manuscrit :
- `anchoredEquiv_iff` : réciproque exacte du transport de chemin. Facultative dans S1, § 4.2.
- `anchoredEquiv_one_iff` : au préfixe vide, l'équivalence ancrée est l'équivalence ordinaire.
- `anchoredEquiv_equivalence` et `anchoredEquivAll_equivalence`.
- `CE1.congruence_holds` : témoin de la distinction CE1 / CE2.

## 5. Contre-exemples

- **CE1, intégré au périmètre compilé.** Le modèle est `lengthModel E 𝔛` de G2 : transitions
  identiques, exécution = nombre d'épisodes, concaténation = somme. La lecture est `ω = id`,
  avec un ancrage **intégral**.
  - **Interfaces satisfaites.** `exec_mul` est prouvé (en G2), et `CE1.isIntegralAnchoring`
    établit l'ancrage intégral. `CE1.not_isSuffixCompatible` montre que l'hypothèse `hsc` est bien
    absente.
  - **Ce qu'il certifie.** L'identité de transport échoue (`identity_fails` : 2 ≠ 1), mais la
    congruence de l'équivalence ordinaire tient (`congruence_holds`). C'est un échec possible de
    l'identité, sans échec nécessaire de la congruence.
  - **Généralisation du prototype.** CE1 vaut ici pour `E` et `𝔛` quelconques, `E` étant non
    vide, et non plus seulement pour `Unit`.
- **CE2, conservé pour G5.** Il met à l'épreuve la congruence de l'équivalence ordinaire,
  c'est-à-dire Nerode, et n'est donc pas anticipé. Ses éléments (`Fin 4`, `List Bool`,
  `List.any id`) ne sont nécessaires à aucun énoncé de G4.
- **Distinction logique.**
  - CE1 : l'identité de transport peut échouer, sans que la congruence échoue.
  - CE2 (G5) : la congruence ordinaire peut échouer, pour une lecture compatible au suffixe.

## 6. Écarts avec le dossier de conception et le prototype

1. **Signatures.** Celles du dossier (§ 4.2 et 4.3) sont reprises à l'identique :
   `anchoredResponse_eq_of_suffixCompatible`, `anchoredResponse_one`, `anchoredResponse_mul`,
   `AnchoredEquiv`, `AnchoredEquivAll`, `terminalResponse_transport`,
   `obsEquiv_transport_terminal`, `anchoredEquiv_iff`, `obsEquiv_transport_path`,
   `anchoredEquivAll_iff` et `anchoredEquivAll_prefix`.
2. **CE1 reformulé.**
   - Le prototype comparait deux réponses de chemin intégrales,
     `pathResponse (Φ X) (e) ≠ pathResponse X (e·e)`.
   - G4 compare la lecture ancrée intégrale de la coupe à la réponse depuis l'état transformé,
     ce qui est exactement la forme de `eq:annexe-G-identite-transport`.
   - Les deux formes sont équivalentes par `anchoredResponse_eq_of_integral` (G2).
   - CE1 réutilise `lengthModel`, et est généralisé à `E` et `𝔛` quelconques.
3. **Ajouts.** `anchoredEquiv_one_iff`, les deux lemmes d'équivalence, la conservation sur le même
   budget avec son témoin, `CE1.isIntegralAnchoring` et `CE1.not_isSuffixCompatible`.
4. **Reportés en G5**, car ils relèvent de Nerode ou des enrichissements :
   - `obsEquiv_of_anchoredEquivAll` ;
   - `nerode_congruence_terminal` et `nerode_congruence_anchored` ;
   - `classCongruence_*` ;
   - `anchoredEquivAll_univ_iff`, `le_anchoredEquivAll_of_congruence` et
     `anchoredEquivAll_eq_iff` ;
   - les setoïdes, la projection `anchoredToObs`, et CE2.
5. **Preuves.** Elles sont identiques au prototype, à l'adaptation des noms G1 près
   (`histMap_mul_apply`).

## 7. Compilation

- `lake env lean IWS/AnnexG/PrefixTransport.lean` : 0 erreur, 0 avertissement.
- `lake build` complet : succès, 6660 tâches. Les avertissements affichés sont tous antérieurs et
  hors de G.
- Aucun `sorry`, `admit` ni `axiom` dans `IWS/AnnexG/`.

## 8. Audit des axiomes (`#print axioms`, 21 déclarations)

Les 21 déclarations, y compris `CE1.*`, dépendent de **`[propext, Quot.sound]`**. Aucune ne
dépend de `Classical.choice` ni de `sorryAx`.

## 9. Difficultés

- **Mathématiques.** Aucune nouvelle. S1 est traité par l'ancrage, comme arbitré.
- **Techniques.** Aucune.

## 10. Prochain objectif

Après validation : commit de G4 sur `annexe-g/formalisation`, puis G5 (`Nerode.lean`) :
- Nerode terminal (équivalence ordinaire) et Nerode de chemin (équivalence ancrée complète) ;
- congruence relative à la classe ;
- enrichissements E1 à E6 (maximalité, coïncidence, projection), distingués des corrections
  nécessaires ;
- CE2.

## 11. Précisions de portée (validation)

Seules les docstrings sont précisées : aucune signature ni aucune preuve n'est modifiée, et le
compte reste de 21 déclarations.

- **Compatibilité au suffixe.** C'est une condition **suffisante**, qui garantit les propriétés
  générales de transport et de stabilité. Aucun résultat n'établit sa nécessité dans chaque
  modèle particulier.
- **Échec possible et nécessité.** CE1 (`identity_fails`, `not_isSuffixCompatible`) certifie un
  **échec possible** de l'identité de transport en l'absence de compatibilité au suffixe, dans un
  modèle précis. Ce n'est pas la nécessité de l'hypothèse dans toutes les instanciations : un
  modèle non compatible au suffixe peut satisfaire l'identité par coïncidence. La docstring de
  `anchoredResponse_mul`, qui disait « l'hypothèse est nécessaire », est corrigée en ce sens.
- **Transport de chemin.** `obsEquiv_transport_path` est fidèle à l'interprétation ancrée prévue
  par la clause du manuscrit (« même convention d'ancrage terminal pour les histoires
  préfixées »). Il est **distinct** du transport de l'équivalence ordinaire, qui n'est pas
  affirmé.
- **S1.** S1 reste une correction scientifique de portée : l'énoncé historique de Nerode, pris
  avec l'équivalence ordinaire pour une lecture de chemin, n'est pas certifié.
