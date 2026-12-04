# Programme H–K — HK5 : correspondance manuscrit ↔ Lean

Statut : **validé** (dossier HK5, message « HK5 — Validation définitive et publication de la certification H–K »). Source : `Volume_I/Annexes/IWS_ANNEXE_{H,I,J,K}.tex`
au tag `iws-notations-v1.0` (`6ec4905`, inchangé) ; libellés identiques dans les copies `tex/`.
Namespaces : `IWS.Analysis` (HK1a), `IWS.AnnexH` (HK1b), `IWS.AnnexI` (HK2), `IWS.AnnexJ`
(HK3a, HK3b), `IWS.AnnexHIJK`, `IWS.AnnexK` (HK4). Les décomptes et audits sont dans
`HK5_certification.md` ; les corrections et précisions dans `HK5_propositions.md`.

**Avertissement de portée.** Toute la certification H–K porte sur la **couche abstraite** :
espaces d'états, familles de transitions et lectures quelconques, munis des hypothèses déclarées.
Elle **n'est pas** une vérification du modèle canonique. Les modèles jouets montrent la
non-vacuité des hypothèses et la nécessité de certaines d'entre elles ; ils ne disent rien du
modèle canonique.

## Statuts

| Code | Statut |
|---|---|
| **C** | Certifié sous les hypothèses déclarées, fidèle au manuscrit |
| **C\*** | Certifié **après correction** (A, CD) du manuscrit |
| **E** | Enrichissement : résultat nouveau ou renforcement, non énoncé par le manuscrit |
| **P** | Précision définitionnelle ou rédactionnelle (PD, PR) intégrée à la formalisation |
| **H** | Résultat **conditionnel** : une hypothèse du théorème Lean est une obligation dynamique ou d'instanciation non déchargée |
| **N** | Démonstration non entreprise (hors périmètre) |
| **O** | Obligation d'instanciation (modèle canonique) |
| **I** | Passage interprétatif, descriptif ou numérique : non formalisable ou non formalisé comme tel |

## Annexe H — réduction au contenu survivant (HK1a, HK1b)

| Manuscrit | Lean | Statut | Hypothèses, portée |
|---|---|---|---|
| (E1) `eq:annexe-H-regraine` | `IsRegraine` | P | Regraine comme épisode ; aucune contrainte sur les variables omises |
| (E2) `eq:annexe-H-extinction` | `Extinct` | P | Extinction **exacte** |
| (E3), forme littérale | `E3Resp R 𝔓 y₀` | P | Relative à la classe de sondes déclarée `𝔓` (niveau N3) |
| (E3), formes dynamique et exécution | `E3Dyn`, `e3Resp_of_e3Dyn`, `e3Resp_of_exec_eq`, `hproj_histMap` | E | Conditions **suffisantes** ; ni nécessaires ni équivalentes à la forme littérale |
| `eq:annexe-H-etat-reduit` | `regraine_eq_reduced` | C | (E1), état éteint |
| `eq:annexe-H-definition-omega` | `omegaH`, `omegaH_indep` | P (PD-H1) | Référence `o₀` des variables omises explicite ; indépendance sous (E3) |
| `thm:H-contenu-survivant`, `eq:annexe-H-theoreme-reduction` | `response_regraine_eq_omegaH`, `exists_responseMap` | C | (E1), (E2), (E3) littérale sur `𝔓` ; **pas** (E3) dynamique |
| `eq:annexe-H-carte-ecriture` | `writeMap` | C | Définition, non donnée supplémentaire |
| `cor:H-prediction-prefixe`, `eq:annexe-H-composition` | `terminal_prefix_eq_omegaH`, `anchored_prefix_eq_omegaH` | C | Extinction effective après le préfixe ; compatibilité au suffixe pour la lecture ancrée |
| `cor:H-equation-seuil`, `eq:annexe-H-seuil-general`, `eq:annexe-H-seuil-translation` | `IWS.Analysis.isSwitch_closedThreshold_iff`, `prefixed_isSwitch_iff_threshold`, `prefixed_isSwitch_iff_translation`, `isSwitch_translation_iff` | C\* (CN-H2) | Continuité relative de la carte d'écriture ; commutation unique sur les contenus **atteints** (B-H2) ; domaine intervalle pour la translation |
| `eq:annexe-H-superposition` (superposition linéaire) | — | N | Dynamique concrète, hors couche abstraite |
| `cor:H-compression-sous-critique`, `eq:annexe-H-compression-equivalence` | `terminal_compression`, `terminal_injection`, `anchored_compression` | C, E | (E1), (E3) littérale, extinction effective, égalité des contenus ; **sans linéarité** (la classe linéaire du manuscrit est un cas particulier) |
| `cor:H-localisation-bascules`, `eq:annexe-H-preimage-frontiere` | `IWS.Analysis.switch_mem_frontier`, `prefixed_switch_mem_frontier` | C | Continuité relative de la carte d'écriture **au point** ; frontière relative à `Λ` |
| `prop:H-extinction-approchee` | — | N | Exclu (extinction approchée) |
| Suffisance observationnelle sans autonomie dynamique | `Toy.drift_E3Resp`, `Toy.drift_not_E3Dyn` | E (B-H1) | Témoin dans un jouet |
| Modèle jouet H | `IWS.AnnexH.Toy.*` | — | Non-vacuité ; `toy_extinction_needed`, `toy_tangent_not_switch`, `toy_endpoint_not_switch` |
| Raccord au modèle canonique | — | O | OI-H1 (E1), OI-H2 (E3), OI-H3 extinction exacte, OI-H4 carte d'écriture et commutation unique, OI-G |
| Passages descriptifs (îles de réponse, lecture biologique) | — | I | — |

## Annexe I — état lent aligné (HK1a, HK2)

| Manuscrit | Lean | Statut | Hypothèses, portée |
|---|---|---|---|
| (A2) par épisode | `IsAlignedInvariant` | P | — |
| `lem:I-invariance-alignee` | `histMap_mapsTo` | C | (A2) |
| (A2), forme structurelle | `IsEquivariant`, `mapsTo_fixedPoints_of_equivariant`, `histMap_mapsTo_fixedPoints` | E | Équivariance ⇒ invariance de `Fix σ` |
| (A3) `eq:annexe-I-inertie` | `A3Resp R 𝔓 ι` | P | Relative à `𝔓` |
| (A3), forme structurelle | `SummaryAutonomous`, `histMap_semiconj`, `a3Resp_of_autonomous` | E | Condition suffisante, non nécessaire |
| `eq:annexe-I-definition-Omega` | `omegaHat`, `omegaHat_indep` | P | Référence `c₀` explicite |
| `prop:I-etat-lent-aligne`, `eq:annexe-I-proposition` | `response_eq_omegaHat`, `terminal_history_eq_omegaHat` | C | (A3), (A4) ; (A2) seulement pour rester dans le domaine de (A4) (PR-I1) |
| Unicité de `Ω̂` | `omegaHat_unique_on_image` | P (PD-I2) | Sur l'image du domaine atteint seulement |
| Raccord à G9 | `obsEquiv_of_same_summary`, `a3Resp_iff_isSufficientSummary` | C | (A3) |
| `eq:annexe-I-restriction-H` | `omegaH_eq_omegaHat_of_ref`, `omegaH_eq_omegaHat` | C | Injections `j`, `κ` cohérentes ; référence ou (E3) |
| `cor:I-emboitement-resumes` | `factor_of_section`, `isSufficientSummary_of_inert`, `factor_trans` | C | Section sur `D` (coordonnées éteintes) ; (A3) (coordonnées inertes) |
| `eq:annexe-I-Sigma`, `cor:I-localisation-bascules` (a) | `switch_mem_Sigma`, `historic_switch_mem_frontier` ; contre-exemple `switch_not_mem_frontier_of_discontinuous` | C\* (CN-I6a) | Continuité de `H` au point, relative à `I` |
| `cor:I-localisation-bascules` (b) | `exists_mem_frontier_of_ne`, `exists_mem_Sigma_of_ne`, `path_meets_Sigma`, `eventually_eq_of_not_mem_frontier` | C, E | Continuité de `H`, domaine préconnexe ; la constance locale hors de `Σ` est automatique |
| Frontière de la section éteinte | `frontier_preimage_val_eq_iff`, `frontier_restriction_eq_of_twoSided` ; HK1a `frontier_preimage_val_subset`, `frontier_preimage_val_of_isOpen` | E (PR-I3) | Accessibilité bilatérale des deux régions : **nécessaire et suffisante** |
| `annexe-I-activite` | `IsActivePoint`, `IsActiveGlobal`, `IsActiveLocal`, `IsActiveLocalLit`, `isActiveLocalLit_iff`, `activeLocalLit_not_activeLocal`, `activeLocal_not_activePoint` | C\* (CN-I-act) | Formulation 2 retenue ; les deux formulations ne sont pas équivalentes |
| `cor:I-factorisation-ablation` | `not_isActiveGlobal_iff_factor`, `not_isActiveGlobal_iff_factor_image`, `not_factor_of_isActiveGlobal`, `not_factor_of_ablation` | C | `Nonempty 𝒴` pour l'extension au codomaine (suffisante) |
| Invariance sans suffisance | `Toy.toyBad_equivariant`, `toyBad_alignedInvariant`, `toyBad_not_A3` | E | Témoin |
| Modèle jouet I | `IWS.AnnexI.Toy.*` | — | Non-vacuité, réduction `ℝ⁵ → ℝ²` |
| `annexe-I-verification-canonique` | — | O | OI-I1 (A3), OI-I2 (équivariance des transitions), raccord H–I, continuité de `H` |

## Annexe J — couture, pli et transitions (HK1a, HK3a, HK3b)

| Manuscrit | Lean | Statut | Hypothèses, portée |
|---|---|---|---|
| `C_k`, cellules | `sigOpen`, `IsCellOf`, `IsCell` et leurs propriétés | P (PD-J1) | Cellules non supposées ouvertes ; `D_r` espace topologique quelconque |
| `eq:annexe-J-K` | `seam`, `mem_seam_iff`, `isClosed_seam`, `seam_eq_setOf_isSwitch` | E (PR-J-K) | `K_κ` est **exactement** le lieu de non-constance locale de la signature |
| J2 `eq:annexe-J-factorisation-cellule` | `CellFactorization` | H | Hypothèse déclarée |
| `eq:annexe-J-decomposition` | `respFront_decomposition`, `eq_seam_union_cells` | C | Identité ensembliste, disjointe |
| `prop:J-pli-couture` (1), première égalité | `frontier_interior_cell`, `frontier_interior_cell_of_factor`, `frontier_sigOpen` | C (PD-J1) | Sur l'intérieur relatif de la cellule |
| `prop:J-pli-couture` (1), seconde égalité | `respFront_interior_eq`, `respFront_interior_eq_zero_iff` ; HK1a `frontier_pos_eq`, `frontier_pos_eq_zero_iff` | C\* (CN-J4) | Lecture au signe, continuité de `g_C` sur l'intérieur relatif ; condition minimale : tout zéro adhérent à `{g_C > 0}` |
| Condition différentielle | `mem_closure_pos_of_hasFDerivAt`, `frontier_pos_eq_zero_of_hasFDerivAt`, `respFront_interior_eq_zero_of_hasFDerivAt` | E | Différentiabilité de Fréchet **au point**, différentielle non nulle, accessibilité ambiante ; suffisante, non nécessaire |
| Demi-plan | `halfplane` | — | Contre-exemple de CN-J4 |
| Démonstration de (1) : « absence de plateau » | `no_plateau_of_accessible` ; HK1a `neg_sq_frontier_pos` | C\* (CD-J2), P (PD-J2) | — |
| `prop:J-pli-couture` (2) | `not_isSwitch_of_mapsTo_cell`, `not_isSwitch_of_mapsTo_sigOpen`, `isTypeC_of_mapsTo_cell` | C | Aucune continuité |
| `prop:J-pli-couture` (3) | `mem_seam_of_isSwitch`, `IsTypeK.mem_seam` | C | Continuité du chemin au point |
| `prop:J-pli-couture` (4), J6 | `IsCellOf.closure_subset`, `closure_inter_closure_subset_seam`, `closure_respFront_pieces_subset_seam` | C\* (CD-J6) | Cellules de signatures **différentes** |
| Hypersurface locale, fonctions implicites | — | N | PR-J3 : inutile aux égalités d'ensembles |
| `annexe-J-chemins`, bascule effective | `IsSwitch` | P (PD-J-switch) | Bascule effective ⇒ `IsSwitch` ; réciproque fausse (vérification hors build) |
| Types C, K, mixte | `IsTypeC`, `IsTypeK`, `IsMixed`, `isTypeC_or_isTypeK`, `not_isTypeC_and_isTypeK`, `mem_respFront_of_isSwitch`, `IsTypeC.mem_cellFold`, `mem_respFront_iff` | C, P (PD-J-mixte) | C et K partitionnent les bascules ; mixte transverse |
| Type mixte réalisé, sans transition | `mixed_typeC`, `mixed_typeK`, `seam_front_fold_without_transition` | E | — |
| `cor:J-axe-type` (J7) | `j7_axis_both_types` | C | « Paramètre » ou « variable d'état » ne sont pas formalisés |
| `annexe-J-independance` (J8) | `j8_four_cases`, `j8_along_axis` | C | Exemples sur `ℝ` |
| `cor:J-domaine-realisable` | `respFront_restrict_subset`, `respFront_restrict_eq_iff` | C, E | Accessibilité des deux régions dans `D_r` ; aucune transversalité différentielle |
| Témoins | `nonopen_cell`, `seam_without_switch` | — | V-J1 ; couture sans changement de signature |
| Durée dans une marche, état coupé | — | N | Au-delà du point (2) |
| `annexe-J-structure-activite` | — | I | — |
| Instanciation | — | O | OI-J1 (`κ`, `C_k`, `D_r`, `g_C`), J2 dans le modèle, continuité des chemins, accessibilité ambiante |

## Annexe K — présentations plastique et figée (HK1a, HK4)

| Manuscrit | Lean | Statut | Hypothèses, portée |
|---|---|---|---|
| Deux présentations `annexe-K-deux-presentations` | `ExecModel` (G) ×2, `traceModel` | P | Types d'exécution distincts, identification `ι`, comparaisons `jp`, `jf` |
| (P1)–(P3) | domaine `D`, classe commune `𝔅` | P | N'apparaissent pas dans K4 |
| (P5) | `ObsByExec` | P | Lecture factorisée par la comparaison |
| `lem:K-identite-executions` (K3) | `ExecCorrespond` (hypothèse) | **H, N** | **Non démontré** : obligation dynamique OI-K1 (sémantique hybride, (P4), (P6)) |
| Interface R-G0-17 (K2) | `obsEquiv_of_exec_eq` | C | Égalité des exécutions dans un même modèle |
| `thm:K-equivalence-plasticite` | `response_eq_of_correspond`, `responseOn_eq_of_correspond` | **H** (PR-K1) | Conditionnel à `ExecCorrespond` et (P5) ; classe commune `𝔅` |
| Conséquences sur `ObsEquiv` | `obsEquiv_iff_of_correspond`, `obsEquiv_of_comparison_eq` | H, E | Sans injectivité |
| Comparaison fidèle | `exec_eq_iff_of_faithful` | H, E (PR-K-comp) | `jp`, `jf` injectives ; correspondance des **relations d'égalité**, non identité d'objets de types différents |
| `cor:K-horloge-ontologie`, sous-détermination | `experiment_indistinguishable` | H (PR-K-exp) | Propriétés de la réponse restreinte à `𝔅`, lectures compatibles avec (P5) ; non étendu à toute expérience |
| `cor:K-horloge-ontologie`, points 1–2 | `not_isSufficientSummary_of_witness`, `not_factor_fifth` | C | Insuffisance d'un résumé, activité d'une coordonnée |
| `cor:K-horloge-ontologie`, point 3 | — | N | Lois d'usage, échelles de temps : hors périmètre |
| `annexe-K-fermeture`, existence de `Ω̂⁽⁵⁾` | — | N | Raccord conditionnel à I, non reformalisé ; `Ω5` est une donnée |
| `annexe-K-fermeture`, critère | `factor_fifth_iff` ; HK1a `exists_factor_iff` | C | `Nonempty 𝒴` |
| `prop:K-cinquieme-coordonnee` (K6) | `not_factor_fifth` ; HK1a `not_exists_factor_of_witness` | C (PR-K6) | Aucune hypothèse de K ; **pas** de minimalité dimensionnelle |
| `cor:K-invariance-frontiere` (K7) | `frontier_eq_of_correspond` ; `relFrontier_eq_of_correspond` | H, P (PD-K7) | Ambiante : `ι` homéomorphisme, correspondance sur tout l'espace ; relative : correspondance sur `D`, homéomorphisme ambiant condition suffisante |
| Jouets K | `IWS.AnnexK.Toy.*` | — | `toy_correspond` n'est **pas** K3 ; `toy_not_correspond`, `trivial_comparison`, `toy_fifth`, `restricted_correspondence`, `restricted_relFrontier` |
| `annexe-K-espece-individu` (D-08) | — | I | Décision de modélisation |
| `annexe-K-spectre` (K8, spectre minimal des horloges) | — | N | Exclu |
| `annexe-K-instance` | — | O | OI-K1, OI-K2 |

## Obligations dynamiques et d'instanciation non déchargées

| # | Obligation | Annexe |
|---|---|---|
| **K3 / OI-K1** | Identité des exécutions entre présentations du modèle hybride canonique, sous (P1)–(P4) et (P6) | K |
| OI-K2 | Choix canonique de `ι`, `jp`, `jf` ; propriété homéomorphe pour K7 | K |
| OI-J1, J2 | `κ`, `C_k`, `D_r`, `g_C` ; factorisation cellulaire ; continuité des chemins ; accessibilité ambiante | J |
| OI-I1, OI-I2, raccord H–I | (A3) canonique ; équivariance des transitions ; `j`, `κ`, `hinj` | I |
| OI-H1 à OI-H4 | (E1), (E3), extinction exacte, carte d'écriture | H |
| OI-G | (O2′), régime terminal déclaré, référence fixée | H, I |

**R-G0-17** : « Interface observationnelle résolue ; preuve dynamique ouverte ».
