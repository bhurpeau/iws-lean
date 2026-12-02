# Annexe G — G11a : propositions consolidées de modification du manuscrit

Statut : **propositions**, soumises à l'auteur. **Aucun manuscrit n'est modifié.** Le tag
`iws-notations-v1.0` (dépôt IWS, `6ec4905`) est préservé. L'harmonisation G0 n'est pas rouverte.

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` à ce tag. Les textes historiques et les textes
cibles des corrections S1 sont dans `S1_proposition_correction.md` (révision 2), qui fait foi pour
N1 à N5 et E1 à E6. Ce dossier les regroupe avec les autres propositions issues de G1 à G9.

Chaque proposition est classée dans l'une des quatre catégories suivantes :

| Catégorie | Sens | Adoption |
|---|---|---|
| **A. Correction nécessaire** | Sans elle, le manuscrit contient un énoncé faux | Requise |
| **B. Enrichissement mathématique** | Résultat nouveau, certifié, non énoncé par le manuscrit | Au choix de l'auteur |
| **C. Précision rédactionnelle** | Clarifie la portée d'un énoncé juste, sans contenu nouveau | Recommandée |
| **D. Précision issue de l'audit des usages** | Porte sur d'autres annexes du Tome III | Selon les décisions validées en G0 |

## A. Corrections nécessaires (S1)

| # | Lieu | Proposition | Certification |
|---|---|---|---|
| N1 | `prop:G-congruence-nerode` | Restreindre l'équivalence ordinaire au cas **terminal** ; énoncer le cas de chemin compatible au suffixe avec l'**équivalence ancrée complète** | `nerode_congruence_terminal`, `nerode_congruence_anchored` ; énoncé historique réfuté par `CE2.not_congruence` |
| N2 | Clause de `eq:annexe-G-transport` (« même convention d'ancrage terminal ») | Préciser que l'hypothèse, dans le cas de chemin, est l'équivalence **ancrée au préfixe `𝓗₀`** | `AnchoredEquiv`, `anchoredEquiv_iff`, `obsEquiv_transport_path` |
| N3 | `annexe-histoires-transport`, avant le lemme | Définir l'équivalence ancrée (préfixe fixé, puis toutes les coupes) | `AnchoredEquiv`, `AnchoredEquivAll` |
| N4 | Paragraphe sur le quotient comportemental complet, encadré « Vocabulaire », tableau de portée, conclusion, `TABLE_ENONCES.tex` | Cohérence avec N1 et avec le vocabulaire validé | — (rédactionnel, conséquence de N1) |
| N5 | Annexe L, l. 404–406 | « quotient de Nerode lorsque le budget est complet » devient « quotient d'observation complet » | — (vocabulaire ; seul relevé nécessaire de l'audit) |

## B. Enrichissements mathématiques certifiés (au choix de l'auteur)

| # | Résultat | Déclarations |
|---|---|---|
| E1 | Maximalité : l'équivalence ancrée complète est la plus grande congruence contenue dans `∼_{𝔐,𝔯}` (relativement à l'action déclarée) | `le_anchoredEquivAll_of_congruence` |
| E2 | Caractérisation par intersection des préimages par les `Φ_{𝓗₀}` | `anchoredEquivAll_univ_iff` |
| E3 | Coïncidence ancrée = ordinaire si et seulement si `∼` est une congruence | `anchoredEquivAll_eq_iff` |
| E4 | Projection surjective du quotient ancré vers le quotient d'observation complet, non injective en général ; injective si et seulement si les relations coïncident | `anchoredToObs`, `anchoredToObs_surjective`, `anchoredToObs_injective_iff`, `CE2.not_injective_anchoredToObs` |
| E5 | Congruence relative à une classe stable par continuation, préfixe dans la classe | `classCongruence_terminal`, `classCongruence_anchored` |
| E6 | Inclusion stricte en général | `CE2.not_anchoredEquivAll_xy`, `CE2.strict` |
| G6–G9 | Antitonie de la profondeur `ℓ` sous enrichissement, à `c` fixée ; caractérisation de l'injectivité de `q₂₁` ; noyau de `toLimit` ; factorisation unique d'un résumé suffisant par son image | `sepDepth_anti`, `quotProj_injective_iff`, `ker_toLimit`, `summaryFactor_unique` |

## C. Précisions rédactionnelles (recommandées)

| # | Lieu | Proposition |
|---|---|---|
| C1 | `annexe-histoires-systeme-inverse`, phrase « La condition (O4) assure, en amont, […] Les quotients forment donc un système inverse » | La cohérence `q₃₁ = q₂₁ ∘ q₃₂` découle de la seule inclusion des setoïdes, comme le dit la phrase précédente. Elle est **indépendante** de (O4), qui ne concerne que la cohérence des projections **de lecture** `π_{ji}`. Proposition : remplacer « donc » par une formulation qui ne fasse pas dépendre le système inverse des quotients de (O4) |
| C2 | idem, et encadré « Lecture effective » | Distinguer quatre objets : (1) le quotient de `𝔛` par l'intersection des équivalences des niveaux déclarés ; (2) l'**image** de l'application canonique `ι : 𝔛 → lim` (en bijection avec (1)) ; (3) la **limite projective entière** des familles cohérentes, qui contient (2) sans égalité établie ; (4) le quotient comportemental complet, relié à (1) par les noyaux seulement, lorsque `⋃ₖ 𝔅ₖ = 𝔐`. La « limite idéale » de l'encadré reste interprétative |
| C3 | `prop:G-c-independance-quotient`, « la profondeur […] dépend de `c` » et « Cette valeur change lorsque `c` change » | Écrire « **peut** dépendre de `c` » et « peut changer » : un changement de complexité peut modifier la profondeur, sans la modifier nécessairement (par exemple, `ℓ = +∞` pour toute `c` lorsque la paire est équivalente) |
| C4 | idem, second alinéa | Conserver explicitement la distinction entre l'indépendance **directe** du quotient (à classe fixée) et sa dépendance **indirecte** lorsque `c` définit le budget (le changement passe par la classe) |
| C5 | `eq:annexe-G-longueur-separation` | Signaler que l'infimum n'est pas nécessairement atteint et que `ℓ` peut être nulle pour une paire séparée (`exists_sepDepth_eq_zero`) ; distinguer `ℓ` de la profondeur événementielle du Volume II |
| C6 | `annexe-histoires-consequences` | La suffisance est relative au niveau `(𝔅, 𝔯)` : préférer une écriture où le niveau qualifie la **propriété** de suffisance plutôt que le résumé lui-même (`Z` suffisant pour `(𝔅, 𝔯)`), ce qui rend lisible la comparaison d'un même résumé à plusieurs niveaux |
| C7 | `annexe-histoires-transport`, « Portée » : « non satisfaite par la plupart des budgets finis » | L'énoncé quantitatif n'est pas certifié, seulement illustré par un exemple (`not_subset_contClass_budget_length_le_one`) ; formulation possible : « n'est pas satisfaite, par exemple, par … » |
| C8 | `annexe-histoires-monotonie`, « peut scinder des classes […] mais ne peut pas en fusionner » | Préciser que l'inclusion est **non stricte** : une scission est possible, non garantie |

## D. Précisions issues de l'audit des usages (Tome III et annexes H à L)

Décisions validées à la clôture de G0 (`G0_conception.md`, § 12 ; `audit_usages_S1.md`) :

| # | Lieu | Décision |
|---|---|---|
| D1 | Annexe L, l. 404–406 | Correction nécessaire du vocabulaire (= N5) |
| D2 | Annexes I et J | Préciser que le « transport » invoqué est l'**identité de transport** |
| D3 | Annexes H et I | Expliciter l'attracteur de référence du verdict d'appropriation, **après vérification**, lors de l'application, qu'il est effectivement fixé par le protocole |
| D4 | Tome III, l. 424 | **Conservé tel quel**, en l'absence de nécessité démontrée |

L'usage éventuel de lectures de sonde de chemin avec un quotient complet dans le Tome III reste
signalé à l'auteur, pour vérification (`S1_proposition_correction.md`).

## Ce qui n'est pas proposé

- Aucune modification fondée sur les réserves de recherche :
  - simplifiabilité à gauche ;
  - opérateur de congruence ;
  - inégalité `ℓ(X,Z) ≥ min(ℓ(X,Y), ℓ(Y,Z))` ;
  - réalisabilité des familles cohérentes ;
  - distance de l'annexe L.
- Aucune résolution des quatre signalements documentaires ouverts (COL-RESP-03, R-G0-23,
  COL-EQ-01, R-G0-17).
- Aucune modification au titre des obligations d'instanciation, qui relèvent de G10a.
