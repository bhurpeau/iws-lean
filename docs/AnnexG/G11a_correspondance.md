# Annexe G — G11a : table de correspondance exhaustive manuscrit ↔ Lean

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (dépôt IWS, commit
`6ec4905`). Les numéros de ligne renvoient à ce fichier, à ce tag. Formalisation : branche
`annexe-g/formalisation`, modules `IWS/AnnexG/*.lean` (G1 à G9). Le manuscrit n'est pas modifié.

## Légende des statuts

| Code | Statut |
|---|---|
| **H** | Résultat ou définition **certifié conformément au manuscrit** |
| **S1** | Résultat **certifié après correction S1** (`S1_proposition_correction.md`, N1 à N5) |
| **E** | **Enrichissement mathématique nouveau**, non énoncé par le manuscrit (E1 à E6, ou issu du dossier G0) |
| **PD** | **Précision définitionnelle** : la formalisation fixe un point que le texte laisse implicite (P1 à P5, S2, S3) |
| **PR** | **Précision rédactionnelle** proposée, sans contenu mathématique nouveau |
| **I** | **Passage interprétatif** ou programmatique, **non formalisé** |
| **O** | **Obligation reportée aux instanciations** (G10a ou ultérieures) |
| **R** | **Réserve de recherche** hors périmètre de certification |
| **NC** | Énoncé historique **non certifié** (réfuté par contre-exemple) |

## 1. Objet et statut (`annexe-histoires-objet`, l. 1–41)

| Passage | Déclarations | Statut |
|---|---|---|
| Résultats indépendants de la réalisation numérique, ne dépendant que de la composition et de la détermination des réponses | architecture en deux couches (dynamique : G1, G2, G4, G5 ; réponse : G3, G6 à G9) | H (architecture) |
| Encadré « Principe de relativité observationnelle » : aucune classe, profondeur ni résumé n'est attaché à un système isolément | paramètres `𝔅`, `R` (et `c`) explicites dans `ObsEquiv`, `sepDepth`, `IsSufficientSummary` ; `obsEquiv_relative` | H (dans la mesure où il est formel) ; sinon I |

## 2. Systèmes, épisodes, histoires (`annexe-histoires-monoide`, l. 43–114)

| Passage | Déclarations | Statut |
|---|---|---|
| `𝔐 = 𝓔*`, `ε`, `·`, monoïde libre | `FreeMonoid E`, `1`, `*` (Mathlib) | H |
| `𝓔 = 𝓔_act ∪ 𝓓` (décision D-06 : délais comme générateurs) | alphabet `E` quelconque ; docstring de `Histories` | I (aucun objet dédié) |
| `Φ_e`, `Φ_𝓗 = Φ_{eₙ} ∘ ⋯ ∘ Φ_{e₁}`, `Φ_ε = Id` | `histMap`, `histMap_one`, `histMap_one_apply`, `histMap_of` | H |
| `eq:annexe-G-composition` | `histMap_mul`, `histMap_mul_apply`, `histMap_of_mul`, `histMap_mul_of`, `histMap_mul_mul_apply` | H |
| Lecture chronologique, distincte de la composition usuelle | `histMap` par `foldl` (choix T1) | PD (technique) |
| Histoires non identifiées par leur effet | `histMap_eq_of_ne` (possibilité de non-injectivité seulement) | E (G1) |
| Encadré « A-H1 — statut de la regraine » | aucun objet ; la regraine est un épisode de l'alphabet | I |

## 3. Protocoles et classes admissibles (`annexe-histoires-admissibilite`, l. 116–187)

| Passage | Déclarations | Statut |
|---|---|---|
| Classe déclarée `𝔅 ⊆ 𝔐` ; seule hypothèse : réponses définies | `Set (FreeMonoid E)` ; réponse totale `R : 𝔛 → 𝔐 → 𝒴` (choix T2, `obsEquiv_congr`) | H, PD (T2) |
| Classe minimale | absence d'hypothèse sur `𝔅` dans G3, G6 à G9 | H |
| Classe préfixe-fermée | `IsPrefixClosed`, `one_mem_of_isPrefixClosed`, `isPrefixClosed_univ`, `isPrefixClosed_empty`, `IsPrefixClosed.inter`, `isPrefixClosed_iInter` | H |
| « Budgets […] ensembles inférieurs d'une complexité croissante par préfixe […] automatiquement préfixe-fermés » | `IsPrefixMonotone`, `isPrefixClosed_budget`, `isPrefixClosed_budget_cumulative`, `isPrefixClosed_budget_cumulative_of_nonneg` | H |
| Stabilité par continuation ; automatique sur `𝔐` | `IsContinuationClosed`, `isContinuationClosed_univ`, `isContinuationClosed_empty`, `IsContinuationClosed.inter`, `isContinuationClosed_iff_subset_contClass` | H |
| « Les deux dernières propriétés sont distinctes » | `not_isContinuationClosed_budget_length_le_one`, `isContinuationClosed_nonempty`, `not_isPrefixClosed_nonempty` | H (certifié par témoins) |
| `eq:annexe-G-quotient-gauche`, `𝓗₀⁻¹𝔅` (notation ensembliste seulement) | `contClass`, `mem_contClass`, `contClass_one`, `contClass_mul`, `contClass_univ`, `contClass_empty`, `contClass_mono`, `contClass_inter`, `contClass_iInter`, `one_mem_contClass`, `IsPrefixClosed.contClass`, `mem_of_contClass_nonempty`, `subset_contClass` | H |

## 4. Exécutions, résolutions et lectures (`annexe-histoires-observation`, l. 189–297)

| Passage | Déclarations | Statut |
|---|---|---|
| `Exec_𝓗(X)`, « supposé déterminé par `X` et `𝓗` » | `ExecModel.Exec` | H ; (O1) garantie par le typage (P4) |
| `eq:annexe-G-concatenation-executions`, segments compatibles | `ExecModel.Compat`, `concat`, `exec_compat`, `exec_mul` (champs de `ExecModel`) | H, PD (T3 : `concat` partiel) |
| Suffixe terminal de l'exécution composée, non identique à l'exécution complète | `SplitExec`, `split`, `split_init`, `split_term`, `concat_split`, `concat_split_eq_of_mul_eq`, `exec_eq_concat_one_left`, `exec_eq_concat_one_right`, `concat_exec_assoc` | H, PD (coupe déclarée P1 ; absorption sur segments réalisés seulement) |
| Exécution non déterminée par l'action sur les états | `lengthModel`, `exec_not_determined_by_histMap` | E (G2) |
| Lecture terminale `τ_𝔯(Φ_𝓗(X))` | `terminalResponse` | H |
| Invariance de la lecture terminale par prolongation de la relaxation (« rend bien définie la lecture du bassin terminal ») | non formalisée | O (O2′) |
| Lecture de chemin `ω_𝔯(Exec_𝓗(X))` | `pathResponse` | H |
| `eq:annexe-G-compatibilite-suffixe` | `anchoredResponse`, `IsSuffixCompatible`, `suffixAnchoring`, `isSuffixCompatible_suffixAnchoring`, `IsSuffixCompatible.eq_suffixAnchoring` | H, PD (P1 : `ωfin` porte sur une coupe, non sur le concaténé) |
| Lecture intégrale (« nombre total de Kairos de toute l'exécution composée ») | `IsIntegralAnchoring`, `integralAnchoring`, `isIntegralAnchoring_integralAnchoring`, `IsIntegralAnchoring.eq_integralAnchoring`, `anchoredResponse_eq_of_integral`, `anchoredResponse_depends_on_cut` | H, PD (P1) |
| (O1) exécution et lecture déterminées | typage de `ExecModel.Exec` et des réponses | PD (P4 : garantie de la construction abstraite) |
| (O2) lecture non invasive | typage (la lecture est une fonction de l'exécution) | PD (P4) |
| (O2′) invariance par prolongation de la relaxation | — | O (instanciation) |
| (O3) raffinement, existence de `π₂₁` | `Refines`, `Refines.refl`, `Refines.trans`, `refines_isPreorder`, `refines_terminal_of`, `refines_path_of`, `refines_anchored_of`, `suffixAnchoring_comp` | H, PD (P3 : au niveau des réponses ; préordre) |
| Raffinement non antisymétrique | `not_antisymm_refines` | E (G2) |
| (O4) cohérence `π₃₁ = π₂₁ ∘ π₃₂` | non imposée, non utilisée | PD (P4 : optionnelle) ; voir § 10 |
| Résolution binaire terminale ; attracteur de référence fixé ; verdict d'appropriation du Tome II | non formalisés | O (G10a, R-G0-23) |
| Lecture de chemin compatible au suffixe jointe à l'issue (nombre de Kairos de la sonde) | `pathResponse` + `IsSuffixCompatible` (cadre) ; aucune lecture concrète | O |

## 5. Équivalence et quotient d'observation (`annexe-histoires-equivalence`, l. 299–348)

| Passage | Déclarations | Statut |
|---|---|---|
| Application globale `𝓡^{𝔅,𝔯} : 𝔛 → (𝒴_𝔯)^𝔅`, sans structure | `globalResponse`, `globalResponse_apply` | H |
| `eq:annexe-G-equivalence` | `ObsEquiv` | H |
| `X ∼ Y ⇔ 𝓡^{𝔅,𝔯}(X) = 𝓡^{𝔅,𝔯}(Y)` | `obsEquiv_iff_globalResponse_eq` | H |
| Réflexive, symétrique, transitive | `ObsEquiv.refl`, `ObsEquiv.symm`, `ObsEquiv.trans`, `obsEquiv_equivalence` | H |
| Quotient `𝔛/∼_{𝔅,𝔯}`, classe `[X]_{𝔅,𝔯}` | `obsSetoid`, `obsSetoid_r_iff`, `ObsQuotient`, `obsMk`, `obsMk_surjective`, `obsMk_eq_iff`, `ObsQuotient.ind` | H |
| Factorisation de la réponse par le quotient | `ObsQuotient.response`, `ObsQuotient.response_obsMk`, `ObsQuotient.response_comp_obsMk`, `ObsQuotient.response_injective`, `obsQuotientEquivRange` (bijection sur l'**image**) | E (G3) |
| Seules les réponses sur `𝔅` comptent | `obsEquiv_congr` | PD (T2) |
| Budget vide | `obsEquiv_empty`, `obsQuotient_subsingleton_empty` | E (cas limite) |
| Réunion de budgets | `obsEquiv_iUnion` | E (G3) |
| « Une même paire peut être confondue à une résolution et séparée à une autre » | `obsEquiv_relative` | H (certifié par témoin) |
| Encadré « Vocabulaire » : quotient d'observation, quotient de Nerode réservé à `𝔐` | vocabulaire validé (S1) | S1 (N4) ; PR |
| Encadré « Vocabulaire » : usage du Volume II (fibre d'opacité, égalité des domaines) | aucun objet ; classe commune `𝔅` | I ; signalement COL-EQ-01 ouvert |

## 6. Transport par préfixe (`annexe-histoires-transport`, l. 350–461)

| Passage | Déclarations | Statut |
|---|---|---|
| `eq:annexe-G-identite-transport`, cas terminal | `terminalResponse_transport` | H |
| `eq:annexe-G-identite-transport`, cas de chemin compatible au suffixe | `anchoredResponse_eq_of_suffixCompatible`, `anchoredResponse_one`, `anchoredResponse_mul` (condition suffisante) | H, PD (P1 : `𝓡^fin(𝓗₀·𝓗 ; 𝓗)` = lecture de la coupe `(𝓗₀, 𝓗)`) |
| `eq:annexe-G-transport`, lecture terminale | `obsEquiv_transport_terminal` | H |
| `eq:annexe-G-transport`, lecture de chemin, « même convention d'ancrage terminal pour les histoires préfixées » | `AnchoredEquiv`, `anchoredEquiv_equivalence`, `anchoredEquiv_one_iff`, `anchoredEquiv_iff`, `obsEquiv_transport_path` | **S1** (N2, N3) ; PD (P2) |
| Démonstration (égalité des réponses avec la convention déclarée) | `anchoredEquiv_iff` (équivalence, non seulement implication) | S1 |
| « Portée » : échec pour une lecture intégrale (Kairos totaux) | **CE1** : `CE1.isIntegralAnchoring`, `CE1.not_isSuffixCompatible`, `CE1.identity_fails`, `CE1.congruence_holds` | H (certifié par contre-exemple) |
| « Ne touche ni les lectures terminales ni les lectures de sonde du Tome III » | — | I (vérifié par l'audit ciblé, `audit_usages_S1.md`, pour les usages audités seulement) |
| « Il suffit naturellement que `𝔅 ⊆ 𝓗₀⁻¹𝔅` » | `obsEquiv_terminal_of_subset_contClass`, `obsEquiv_path_of_subset_contClass` | H (chemin : depuis l'équivalence ancrée, S1) |
| « Non satisfaite par la plupart des budgets finis » | `not_subset_contClass_budget_length_le_one` (un exemple) | H pour l'exemple ; l'énoncé quantitatif « la plupart » est I |
| Toutes les coupes admissibles ; stabilité sous préfixage | `AnchoredEquivAll`, `anchoredEquivAll_equivalence`, `anchoredEquivAll_iff`, `anchoredEquivAll_prefix` | S1 (N1, N3) |

**CE1 (`PrefixTransport.lean`, modèle `lengthModel`).** Rôle logique : certifier la clause
« Portée ». L'identité de transport échoue pour une lecture intégrale, **alors même que** la
congruence tient (`CE1.congruence_holds`). L'identité de transport est donc une condition
suffisante, et non nécessaire, de la congruence.

## 7. Congruence comportementale complète (`annexe-histoires-nerode`, l. 463–516)

| Passage | Déclarations | Statut |
|---|---|---|
| `prop:G-congruence-nerode`, lecture terminale, `∼_{𝔐,𝔯}` | `nerode_congruence_terminal` | H |
| idem, lecture terminale, forme directe sans conversion | `obsEquiv_terminal_univ_iff` | E (G5) |
| **`prop:G-congruence-nerode`, lecture de chemin compatible au suffixe, avec `∼_{𝔐,𝔯}` ordinaire** | — | **NC** : réfuté par `CE2.not_congruence`. **Non présenté comme certifié** |
| Énoncé corrigé (N1, ii) : équivalence ancrée complète, congruence, contenue dans `∼_{𝔐,𝔯}` | `nerode_congruence_anchored`, `obsEquiv_of_anchoredEquivAll` | **S1** (N1) |
| Démonstration : `𝓗₀⁻¹𝔐 = 𝔐` puis transport | `contClass_univ`, `obsEquiv_transport_terminal`, `anchoredEquivAll_prefix` | H (terminal), S1 (chemin) |
| « Quotient comportemental complet » `𝔛/∼_{𝔐,𝔯}` | `ObsQuotient (terminalResponse Φ τ) univ` (terminal) ; `anchoredSetoid`, `AnchoredQuotient` (chemin) | S1 (N4) |
| « Deux représentants d'une même classe restent indiscernables après toute histoire préalable » | `nerode_congruence_terminal`, `nerode_congruence_anchored` | H (terminal), S1 (chemin) |
| « La disponibilité de toutes les continuations est utilisée exactement ici » | `classCongruence_terminal`, `classCongruence_anchored` (préfixe dans la classe) | E (E5) ; PD (S2) |
| Maximalité de l'équivalence ancrée complète | `le_anchoredEquivAll_of_congruence` | E (E1), relative à l'action déclarée et à l'inclusion dans `∼` |
| Caractérisation par intersection des préimages | `anchoredEquivAll_univ_iff` | E (E2) |
| Critère de coïncidence ancrée = ordinaire ⇔ congruence | `anchoredEquivAll_eq_iff` | E (E3) |
| Projection quotient ancré → quotient d'observation complet | `anchoredToObs`, `anchoredToObs_mk`, `anchoredToObs_surjective`, `anchoredToObs_injective_iff` | E (E4) |
| Inclusion stricte en général ; projection non injective | `CE2.not_anchoredEquivAll_xy`, `CE2.strict`, `CE2.not_injective_anchoredToObs` | E (E6, E4) |

**CE2 (`Nerode.lean`, espace de noms `CE2`).** Constituants : `Φ₂`, `ev`, `trace`,
`trace_append`, `M₂`, `ω₂`, `ωfin₂`, `suffixCompatible`, `obsEquiv_xy`, `not_obsEquiv_after`,
`not_congruence`, `not_anchoredEquivAll_xy`, `strict`, `not_injective_anchoredToObs`.

Rôle logique :
1. **Réfuter** l'énoncé historique de chemin : une lecture compatible au suffixe pour laquelle
   `∼_{𝔐,𝔯}` n'est pas une congruence (`not_congruence`). C'est l'origine de S1.
2. **Établir** l'inclusion stricte de l'équivalence ancrée dans l'équivalence ordinaire (E6).
3. **Établir** la non-injectivité de `anchoredToObs` (E4).

**CE1 et CE2 sont logiquement distincts.** CE1 porte sur une lecture **non** compatible au
suffixe, pour laquelle la congruence tient. CE2 porte sur une lecture compatible au suffixe, pour
laquelle la congruence ordinaire échoue.

**Lien documenté (G5, sans théorème nouveau).** Sous compatibilité au suffixe et sur `𝔐`, trois
propriétés sont équivalentes : « `∼` est une congruence » ⇔ « ancrée = ordinaire » (E3) ⇔
« `anchoredToObs` injective », donc bijective (`anchoredToObs_injective_iff`, surjectivité).

## 8. Budgets et graduations (`annexe-histoires-budgets`, l. 517–576)

| Passage | Déclarations | Statut |
|---|---|---|
| Graduations `|𝓗|_ep`, durée active, durée totale, dose `Σ gₖTₖ` | `cumulative`, `cumulative_one`, `cumulative_of`, `cumulative_mul`, `cumulative_nonneg`, `cumulative_one_eq_length` | H (forme générique additive) ; aucune graduation concrète |
| Hypothèses algébriques des contraintes cumulatives | `isPrefixMonotone_cumulative` (ordre canonique), `isPrefixMonotone_cumulative_of_nonneg`, `not_isPrefixMonotone_cumulative_neg` | E (G1) : l'additivité seule ne suffit pas |
| `eq:annexe-G-complexite-vectorielle`, `eq:annexe-G-budget-vectoriel` | `budget`, `mem_budget`, `budget_mono`, `budget_pi`, `isPrefixMonotone_pi_iff`, `IsPrefixMonotone.prod`, `budget_prod` | H ; `budget_pi`, `budget_prod` limités aux bornes composante par composante |
| « Évite d'imposer trop tôt une compensation arbitraire » | — | I |
| `c : 𝔐 → ℝ₊` scalaire, « ne participe pas à la définition de l'équivalence » | `c : FreeMonoid E → ℝ≥0` dans `sepDepth` ; `ObsEquiv` sans `c` | H, PD (T5) |
| « ou construire une distance » | — | R (distance `d_{c,𝔅,𝔯}`, annexe L, hors périmètre) |

## 9. Indépendance vis-à-vis de la complexité (`annexe-histoires-c-independance`, l. 578–634)

| Passage | Déclarations | Statut |
|---|---|---|
| `prop:G-c-independance-quotient`, première partie (`∼` ne dépend d'aucune `c`) | métathéorique ; ombre formelle `sepDepth_eq_top_iff`, `sepDepth_eq_top_iff_indep` | H, PD (P5) |
| Seconde partie (la profondeur dépend de `c`) | `exists_sepDepth_ne` | H (exemple existentiel) ; PR : « **peut** dépendre », non « dépend nécessairement » |
| Budget défini par `c` : `𝔅_b^c` ; « changer `c` peut changer le quotient » | `budget`, `exists_budget_quotient_depends` | H (exemple) ; dépendance **indirecte** via la classe |
| `eq:annexe-G-longueur-separation` | `sepSet`, `mem_sepSet`, `sepDepth`, `sepDepth_le`, `le_sepDepth` | H |
| Convention `ℓ = +∞` | `sepDepth_eq_top_iff`, `sepDepth_lt_top_iff`, `sepSet_eq_empty_iff`, `sepSet_empty`, `sepDepth_empty` | H (infimum vide) |
| « Même si l'ensemble des histoires séparatrices reste identique » | `sepSet` indépendant de `c` | H (définitionnel) |
| `ℓ` relative au quadruplet `(X, Y, 𝔅, 𝔯)`, puis à `c` | signature de `sepDepth` ; `sepDepth_self`, `sepDepth_comm` | H, E (propriétés élémentaires) |
| Questions « diffèrent-ils ? » / « à quelle profondeur ? » | — | I |
| Positivité stricte de `ℓ` pour les paires séparées | `exists_sepDepth_eq_zero` (contre-exemple) | E (portée : non supposée) |
| Atteinte de l'infimum | non supposée | PD |
| Distinction avec la profondeur événementielle du Volume II (`≡_k^𝓗`, Kairos) | docstrings | PD |

## 10. Monotonie bidimensionnelle (`annexe-histoires-monotonie`, l. 636–713)

| Passage | Déclarations | Statut |
|---|---|---|
| Budgets ordonnés par inclusion ; `𝔯₁ ⪯ 𝔯₂` sous (O3) | `⊆`, `Refines` | H, PD (P3) |
| `prop:G-monotonie-observabilite`, `eq:annexe-G-monotonie` | `obsEquiv_mono`, `obsSetoid_mono` | H |
| Cas particulier budget | `obsEquiv_mono_budget`, `obsSetoid_mono_budget` | H |
| Cas particulier résolution | `obsEquiv_mono_refines`, `obsSetoid_mono_refines` | H |
| Sens de l'ordre des setoïdes (le plus fin est le plus petit) | `obsSetoid_le_iff` | PD |
| « Peut scinder des classes, mais ne peut pas en fusionner » | inclusion `≤` non stricte ; scission possible : `obsEquiv_relative` | H (non stricte) |
| Antitonie de la profondeur `ℓ` sous enrichissement, à `c` fixée | `sepSet_mono_budget`, `sepSet_mono_refines`, `sepDepth_anti_of_sepSet_subset`, `sepDepth_anti_budget`, `sepDepth_anti_refines`, `sepDepth_anti` | **E** (dossier G0 ; non énoncée par le manuscrit) |

## 11. Système inverse (`annexe-histoires-systeme-inverse`, l. 715–772)

| Passage | Déclarations | Statut |
|---|---|---|
| `eq:annexe-G-ordre-produit` | `ObsLevel`, `instPreorderObsLevel`, `ObsLevel.le_def` | H, PD (T4 : familles déclarées `κ`, `ι` ; préordre seulement) |
| `eq:annexe-G-projection-quotients`, `q₂₁([X]₂) = [X]₁` | `quotProj`, `quotProj_mk`, `LevelQuotient`, `levelProj`, `levelProj_mk` | H |
| « Bien définie grâce à `eq:annexe-G-monotonie` » | `quotProj_wellDefined`, `levelProj := quotProj (obsSetoid_mono …)` | H |
| `q₃₁ = q₂₁ ∘ q₃₂` | `quotProj_comp`, `levelProj_comp` | H |
| Identité, surjectivité | `quotProj_refl`, `levelProj_refl`, `quotProj_surjective`, `levelProj_surjective` | E (G7) |
| Injectivité caractérisée (relations égales ; aucune stabilisation définitive) | `quotProj_injective_iff` | E (G7) |
| « (O4) assure, en amont, […] les quotients forment donc un système inverse » | la cohérence des `q` découle de l'inclusion des setoïdes seule | PR (§ 12, point 5) |
| Famille cohérente de classes, limite projective | `ObsLimit`, `ObsLimit.ext` | H |
| Application canonique et noyau | `toLimit`, `toLimit_apply`, `toLimit_eq_iff`, `ker_toLimit`, `toLimit_eq_iff_iUnion` | E (G7) |
| Comparaison au quotient complet, sous `⋃ₖ 𝔅ₖ = 𝔐` | `toLimit_eq_iff_of_iUnion_eq_univ` (noyaux seulement) | E, PD (S3) |
| « Ne suppose pas que la filtration se stabilise » | aucune hypothèse de stabilisation | H |
| Encadré « Lecture effective » : quotient comportemental complet comme « limite idéale » | **non formalisé** ; aucune identification de `ObsLimit` au quotient complet | I |
| Absence de nouvelle séparation sur quelques budgets ≠ stationnarité | — | I |
| Réalisabilité des familles cohérentes (surjectivité de `toLimit`) | non supposée, non étudiée | R |

## 12. Résumés et seuils (`annexe-histoires-consequences`, l. 774–806)

| Passage | Déclarations | Statut |
|---|---|---|
| `eq:annexe-G-resume-suffisant` | `IsSufficientSummary` (niveau en **paramètre du prédicat**) | H, PD |
| « Ne vaut pas automatiquement après enrichissement » | `exists_sufficient_not_mono_budget`, `exists_sufficient_not_mono_refines` | H (contre-exemples) |
| « Reste suffisant après projection vers un niveau moins exigeant » | `IsSufficientSummary.mono`, `.mono_budget`, `.mono_refines` | H |
| Caractérisation par le noyau | `isSufficientSummary_iff_ker_le` | E |
| Factorisation (noyau, image, unicité, caractérisation) | `summaryKerFactor`, `summaryKerFactor_mk`, `summaryFactor`, `summaryFactor_spec`, `summaryFactor_unique`, `isSufficientSummary_iff_exists_factor` | E (dossier G0) ; image seulement, pas de codomaine entier |
| Exemples élémentaires, réciproque non requise | `isSufficientSummary_obsMk`, `isSufficientSummary_globalResponse`, `isSufficientSummary_id`, `isSufficientSummary_empty`, `IsSufficientSummary.of_comp`, `exists_sufficient_not_converse` | E |
| Ensembles de commutation `Θ`, surfaces de frontière, horloges indexés par `(𝔅, 𝔯)` | — | I (objets des chapitres suivants) |
| « Deux résolutions peuvent faire apparaître des séparations à des niveaux d'histoire différents. Deux budgets peuvent donner des valeurs différentes de `ℓ` » | `obsEquiv_relative`, `sepDepth_anti_*` (inégalités) | I pour l'existence ; aucun exemple dédié n'est ajouté |
| « L'individualité comportementale est ce qui résiste à une famille déclarée… » | — | I |

## 13. Tableau de portée (`annexe-histoires-table-portee`, l. 808–859)

| Ligne | Déclarations témoins | Statut |
|---|---|---|
| Définition de `∼` : classe minimale | `ObsEquiv` sans hypothèse sur `𝔅` | H |
| `lem:G-transport-prefixe` : classe minimale | `obsEquiv_transport_terminal`, `obsEquiv_transport_path` sans hypothèse sur `𝔅` | H, S1 (chemin) |
| `prop:G-congruence-nerode` : « stabilité par continuation » | énoncé sur `𝔐` ; variante relative à la classe | PD (S2) ; S1 (N4) pour la ligne |
| `prop:G-monotonie-observabilite` : classes minimales ordonnées | `obsEquiv_mono` (seules `⊆` et `Refines`) | H |
| `prop:G-c-independance-quotient` : classe minimale | `sepDepth_eq_top_iff` sans hypothèse sur `𝔅` | H |
| « Seule la congruence complète requiert la stabilité par continuation » | les autres modules n'utilisent ni `IsContinuationClosed` ni `contClass` (audit de dépendances G11a) | H |

## 14. Notations et conclusion (l. 861–970)

| Passage | Déclarations | Statut |
|---|---|---|
| Table des notations : `∼_{𝔅,𝔯}`, `ℓ_{c,𝔅,𝔯}`, `q₂₁`, etc. | voir sections précédentes | H (renvois) |
| Conclusion : composition et compatibilité ⇒ transport | G4 | H (terminal), S1 (chemin) |
| Conclusion : stabilité par continuation ⇒ congruence de Nerode | G5 | H (terminal), S1 (chemin ancré) ; NC (chemin ordinaire) |
| Conclusion : budget plus riche ou résolution plus fine ⇒ quotient plus fin | G6 | H |
| Conclusion : complexité ⇒ géométrie de la séparation, non définition du quotient | G8 (partie « non définition ») | H ; « géométrie » : I |
| « Contenu survivant, état lent, frontière d'appropriation, plasticité » | — | I (Volume III ; aucune identification aux résumés suffisants) |

## 15. Signalements documentaires de l'harmonisation (maintenus **ouverts**)

| Signalement | Objet | État |
|---|---|---|
| COL-RESP-03 | Familles de réponses : triplet `𝓡_𝓗(𝔲)` (Livre II), `𝓡_{𝓗₀}(𝔲)` (Livre III), `𝓡_X^𝔯(𝓗)` | Ouvert. Seule la troisième forme est formalisée |
| R-G0-23 | Raccord entre lectures et quantités expérimentales `T*`, `g_app`, `𝓐_∞` | Ouvert. Ni lecture terminale ni lecture de chemin ; aucun pont vers `minExposure` |
| COL-EQ-01 | Terme « Nerode » : Volume I (classe complète) et Volume II (fibre d'opacité, égalité des domaines) | Ouvert. Domaines individuels non modélisés |
| R-G0-17 | (P4) de l'annexe K : identité des exécutions de deux présentations | Ouvert. Relève de l'annexe K |

## 16. Obligations reportées aux instanciations (G10a et suivantes)

| Obligation | Origine |
|---|---|
| (O2′) invariance de la lecture terminale par prolongation de la relaxation | `annexe-histoires-observation` |
| Construction de `Exec` (translation temporelle), preuve de `exec_compat` et `exec_mul` | `eq:annexe-G-concatenation-executions` |
| Existence globale sous forçage constant ; propriété de redémarrage (cocycle) | G0, § 8 (G10a) |
| Lecture terminale « bassin relativement au repos », attracteur de référence fixé | R-G0-23, audit H et I |
| Convention pré-saut ou post-saut (non arbitrée) | G0, § 8 |
| (O4), si une instanciation la requiert pour des projections de lecture | `annexe-histoires-observation` |

## 17. Réserves de recherche (hors périmètre, non formalisées)

| Réserve | Document |
|---|---|
| Simplifiabilité à gauche, congruence ordinaire de chemin | `note_recherche_congruence_ordinaire.md` |
| Opérateur de congruence (contractant, monotone, idempotent) | `note_recherche_operateur_congruence.md` |
| `ℓ(X,Z) ≥ min(ℓ(X,Y), ℓ(Y,Z))` à `(𝔅, 𝔯, c)` fixés | `G8_rapport.md`, § 13 |
| Distance `d_{c,𝔅,𝔯}` (annexe L) | hors périmètre de G |
| Réalisabilité des familles cohérentes (image de `toLimit` dans `ObsLimit`) | `G7_rapport.md`, § 12 |
