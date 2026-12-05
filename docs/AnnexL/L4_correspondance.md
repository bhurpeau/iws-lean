# Annexe L — L4 : correspondance manuscrit ↔ Lean

- **Statut** : **validé** (message « Annexe L — Validation définitive de L4 et publication »).
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_L.tex` au tag `iws-notations-v1.0` (`6ec4905`,
  inchangé). Les libellés sont identiques dans la copie `tex/IWS_ANNEXE_L.tex`.
- **Espace de noms** : `IWS.AnnexL`. Modules :
  - `Depth` (L1) ;
  - `Geometry` (L2) ;
  - `Invariance` et `Toy` (L3).
- **Interfaces réutilisées sans modification** :
  - G3 : `ObsEquiv`, `obsSetoid`, `ObsQuotient` ;
  - G4/O3 : `Refines` ;
  - G7 : `IsSufficientSummary`, `isSufficientSummary_iff_ker_le`, `summaryFactor` ;
  - G8 : `sepSet`, `sepDepth` et leurs lemmes ;
  - HK4 : `ExecCorrespond`, `ObsByExec`, `pathResponse`.
- Les décomptes et audits sont dans `L4_certification.md`, les corrections et précisions dans
  `L4_propositions.md`.

**Avertissement de portée.** La certification porte sur la **couche abstraite** :
- domaine `𝔛`, alphabet `E`, histoires `FreeMonoid E`, sorties `𝒴` quelconques ;
- budget `𝔅` quelconque ;
- complexité `c : FreeMonoid E → ℝ≥0` quelconque, définie sur toutes les histoires mais utilisée
  sur `𝔅` seulement.

Ce n'est pas une vérification du modèle canonique. Les modèles jouets (`Toy`, `Witness`) sont des
**témoins** : ils montrent la non-vacuité des hypothèses ou la nécessité de certaines d'entre
elles, et ne disent rien du modèle canonique.

## Statuts

| Code | Statut |
|---|---|
| **C** | Certifié sous les hypothèses déclarées, fidèle au manuscrit |
| **C\*** | Certifié **après correction nécessaire** (CN) d'une remarque du manuscrit |
| **E** | Enrichissement : résultat nouveau ou renforcement, non énoncé par le manuscrit |
| **P** | Précision définitionnelle, rédactionnelle ou de portée (PD, PR) intégrée à la formalisation |
| **H** | Résultat **conditionnel** : une hypothèse du théorème Lean est une obligation non déchargée |
| **R** | Réutilisé : résultat certifié antérieurement (G, K), non redémontré |
| **T** | Témoin : contre-exemple ou instance certifiée, qui délimite une portée |
| **N** | Non formalisé (hors périmètre, ou relevé préservé) |
| **I** | Passage interprétatif, descriptif ou méta : non formalisable comme tel |

## 1. `annexe-L-objet` : objet et portée

| Manuscrit | Lean | Statut | Hypothèses, portée |
|---|---|---|---|
| Domaine `𝔛`, classe `𝔅`, résolution `𝔯`, complexité `c : 𝔅 → ℝ₊` | variables `𝔛`, `𝔅 : Set (FreeMonoid E)`, `R : 𝔛 → FreeMonoid E → 𝒴`, `c : FreeMonoid E → ℝ≥0` | P | La résolution est portée par la carte de réponse `R` (convention G). `c` est définie sur toutes les histoires ; seules ses valeurs sur `𝔅` interviennent |
| « géométrie canonique » | — | P (PR-L-can) | Canonique **relativement aux données déclarées** : quotient par `(𝔅, 𝔯)`, profondeur et filtration aussi par `c`, structure ultramétrique aussi par `φ` (§ 11 ci-dessous). Aucune notion formelle de canonicité |
| Encadré « Résultat directeur » | `min_sepDepth_le`, `sepDist_le_max` | I → C | Lecture informelle des énoncés certifiés aux § 3 et 4 |

## 2. `annexe-L-separateurs` et `def:L-profondeur-separabilite`

| Manuscrit | Lean | Statut | Hypothèses, portée |
|---|---|---|---|
| Carte de réponse `R_X^𝔯 : 𝔅 → 𝒴_𝔯` | `R : 𝔛 → FreeMonoid E → 𝒴` (G) | R | Interface G |
| `X ∼_{𝔅,𝔯} Y` | `ObsEquiv R 𝔅 X Y` (G3) | R | — |
| `eq:annexe-L-separateurs`, `Sep(X,Y)` | `sepSet R 𝔅 X Y` (G8) | R | — |
| `Sep` symétrique ; vide ⇔ `X ∼ Y` | `sepDepth_comm` (symétrie, au niveau de la profondeur), `sepSet_eq_empty_iff` (G8) | R | La symétrie de `Sep` est établie dans la preuve de `sepDepth_comm` (G8), sans lemme nommé |
| `eq:annexe-L-ell`, `ℓ = inf c` sur `Sep`, `inf ∅ = +∞` | `sepDepth c R 𝔅 X Y : ℝ≥0∞` (G8) | R | Infimum dans `ℝ≥0∞` ; la convention `inf ∅ = ⊤` est celle de `iInf` |
| `X ∼ Y ⇔ ℓ = +∞` | `sepDepth_eq_top_iff` (G8) ; `obsDepth_eq_top_iff` (au quotient) | R ; E | Pour toute `c` |
| « changer `c` ne modifie pas le quotient » | `sepDepth_eq_top_iff` (G8) : le quotient ne dépend pas de `c` | R | — |
| « … mais peut modifier sa géométrie » | `Toy.cAlt`, `alt_ab`, `alt_ac`, `alt_bc`, `noncanonical` | T | Mêmes paires séparées, ordre des profondeurs différent (§ 11) |
| (implicite) indépendance du représentant | `sepSet_congr_left`, `sepSet_congr_right`, `sepDepth_congr`, `sepDist_congr`, `obsDepth`, `obsDepth_obsMk` | E | `obsDepth` est une **fonction** sur `ObsQuotient`, sans structure métrique sur `ObsQuotient` |

## 3. `annexe-L-inegalite` : `prop:L-inegalite-ultrametrique`

| Manuscrit | Lean | Statut | Hypothèses, portée |
|---|---|---|---|
| `eq:annexe-L-ell-forte`, `ℓ(X,Z) ≥ min(ℓ(X,Y), ℓ(Y,Z))` | `min_sepDepth_le` | C | **Aucune** hypothèse sur `c`, `𝔅`, `E`, `𝒴` : ni infimum atteint, ni histoires entières, ni additivité, ni budget fini |
| Lemme de la preuve : sous la profondeur, réponses égales | `eq_of_lt_sepDepth` | C | `c H < ℓ(X,Y)`, `H ∈ 𝔅` |
| « Ce que la proposition ne suppose pas » | signatures de `min_sepDepth_le` et de `sepDist_le_max` ; témoin `Witness.not_attained` | C ; T | Les hypothèses déclarées inutiles par le manuscrit ne figurent dans aucune signature |

## 4. `annexe-L-distance` : `cor:L-geometrie-ultrametrique`

| Manuscrit | Lean | Statut | Hypothèses, portée |
|---|---|---|---|
| Jauge `φ : [0,+∞] → [0,+∞)` strictement décroissante, `φ(+∞) = 0` | `Gauge` (structure : `toFun : ℝ≥0∞ → ℝ`, `strictAnti`, `map_top`) ; `Gauge.nonneg`, `injective`, `eq_zero_iff`, `pos_iff`, `le_iff`, `lt_iff` | C | La positivité découle des axiomes de la structure ; aucune continuité n'est exigée |
| « Le choix canonique » `φ(r) = e^{-r}` | `Gauge.expNeg`, `expNeg_coe`, `expNeg_zero` | C ; P (PR-L-can) | Spécialisation ; choix de jauge déclaré |
| `eq:annexe-L-distance`, `d = e^{-ℓ}` | `sepDist φ c R 𝔅 X Y := φ (ℓ)` ; `sepDist Gauge.expNeg` | C ; E | Énoncés pour **toute** jauge, puis spécialisés |
| `d(X,Z) ≤ max(d(X,Y), d(Y,Z))` | `sepDist_le_max` | C | Toute jauge |
| `d` pseudo-ultramétrique sur `𝔛` | `SepSpace`, `toSep`, `ofSep` ; `instPseudoMetricSpaceSepSpace`, `instIsUltrametricDistSepSpace` ; `sepDist_nonneg`, `sepDist_comm`, `sepDist_self`, `dist_toSep` | C | Instances posées sur le synonyme `SepSpace φ c R 𝔅 := 𝔛`, jamais sur `𝔛` : plusieurs géométries coexistent sur un même domaine |
| `d = 0 ⇔ X ∼ Y` | `sepDist_eq_zero_iff`, `inseparable_toSep_iff` | C | — |
| Ultramétrique sur `𝔛/∼` | `SeparationQuotient (SepSpace …)` (structure `MetricSpace` de Mathlib), `instIsUltrametricDistSeparationQuotientSepSpace` ; `sepMk`, `sepMk_surjective`, `dist_sepMk`, `sepMk_eq_iff` | C | Quotient métrique de Mathlib (A-L3) |
| Identification de ce quotient à `𝔛/∼` | `quotientEquiv : SeparationQuotient (SepSpace …) ≃ ObsQuotient R 𝔅`, `quotientEquiv_sepMk`, `quotientEquiv_symm_obsMk` | C | **Équivalence de types** ; aucune métrique n'est transportée sur `ObsQuotient` |
| (implicite) les comparaisons de distance ne dépendent pas de la jauge | `sepDist_le_sepDist_iff`, `sepDist_le_sepDist_iff_gauge` | E | Comparaisons et filtration seulement ; pas la topologie (§ 6) |

## 5. `annexe-L-filtration` : `cor:L-boules-budgets`

| Manuscrit | Lean | Statut | Hypothèses, portée |
|---|---|---|---|
| Budget strict `𝔅^c_{<b}` | `budgetLT c 𝔅 b`, `mem_budgetLT`, `budgetLT_subset` | C | `b : ℝ≥0∞`, ce qui inclut `b = ⊤` |
| `X ≡_b Y` | `ObsEquiv R (budgetLT c 𝔅 b) X Y` | C | — |
| `eq:annexe-L-boules`, 1ʳᵉ équivalence, `≡_b ⇔ ℓ ≥ b` | `obsEquiv_budgetLT_iff`, `not_obsEquiv_budgetLT_iff` | C | **Sans** infimum atteint |
| 2ᵉ équivalence, `ℓ ≥ b ⇔ d ≤ e^{-b}` | `sepDist_expNeg_le_iff` ; `sepDist_le_gauge_iff` (toute jauge) | C ; E | — |
| Boule fermée de rayon `e^{-b}` = classes indiscernables sous `c < b` | `toSep_preimage_closedBall_expNeg`, `toSep_preimage_closedBall`, `sepMk_preimage_closedBall` | C ; E | Toute jauge, rayon `φ(b)` |
| « évite de supposer l'infimum atteint » | `obsEquiv_budgetLT_iff` ; témoin `Witness.threshold` | C ; T | — |
| Lecture par étages dans le cas discret | `exists_sepDepth_eq_of_nat`, `exists_sepDepth_eq_of_isWF`, `exists_sepDepth_eq_of_finite`, `sepSet_nonempty_of_attained` | E | Sous **non-vacuité** des séparateurs : conditions suffisantes, non nécessaires |
| `b₁ ≤ b₂ ⇒ 𝔅_{<b₁} ⊆ 𝔅_{<b₂}` | `budgetLT_mono` | C | — |
| `≡_{b₂} ⊆ ≡_{b₁}` | `obsEquiv_budgetLT_anti`, `obsSetoid_budgetLT_anti` | C | — |
| Filtration décroissante de relations d'équivalence | `obsSetoid_budgetLT_anti` | C | Chaque `≡_b` est un `Setoid` (G3) |
| (implicite) `⋂_b ≡_b = ∼`, cas extrêmes | `obsEquiv_iff_forall_budgetLT`, `iUnion_budgetLT`, `budgetLT_zero`, `budgetLT_top`, `obsEquiv_budgetLT_zero`, `obsEquiv_budgetLT_top`, `obsEquiv_budgetLT_empty` | E | — |
| (implicite) profondeur infinie ou nulle | `sepDepth_eq_top_iff_forall_budgetLT`, `sepDepth_eq_zero_iff_forall_budgetLT`, `sepDepth_eq_zero_of_cost` | E | — |
| (implicite) boules de budget nul | `closedBall_gauge_zero`, `toSep_preimage_closedBall_zero`, `closedBall_sepMk_zero` | E | — |

## 6. `annexe-L-arbre`

| Manuscrit | Lean | Statut | Hypothèses, portée |
|---|---|---|---|
| Boules de même rayon disjointes ou identiques | `closedBall_gauge_eq_or_disjoint` | C | Via `IsUltrametricDist.closedBall_eq_or_disjoint` (Mathlib) |
| Boules qui se rencontrent : emboîtées | `closedBall_gauge_trichotomy`, `closedBall_sepMk_trichotomy` | C | Rayons quelconques, dans `SepSpace` et au quotient |
| « deux classes ne peuvent se recouvrir partiellement » | `obsSetoid_budgetLT_anti` et `toSep_preimage_closedBall` | C | — |
| Dendrogramme : feuilles, nœuds de hauteur `b` | — | N | Aucun type d'arbre ni de dendrogramme (A-L5). Classes de `≡_b` = boules (§ 5) |
| « une bifurcation marque l'apparition d'une histoire séparatrice de complexité correspondante » | `sepThreshold` (seuil) ; `Witness.depth_zero`, `Witness.not_attained` (témoin) ; cas discret (§ 5) | **C\*** (CN-L-arbre) | Faux sans infimum atteint. Le seuil de séparation est certifié en général ; l'histoire minimale ne l'est que dans le cas discret, sous non-vacuité |
| Encadré « profondeur commune de décision » | — | I | Interprétation |
| « L'arbre n'ajoute aucun résultat au quotient » ; non-réification | — | I | Conforme : aucun objet arbre |
| (portée) topologie de la géométrie | `discreteTopology_of_gap`, `Gauge.jump`, `one_le_jump`, `discreteTopology_jump` | E ; T | **Pour la jauge `jump`** (ou sous un écart uniforme), le quotient est discret. Aucune affirmation pour `expNeg`. Filtration, distance et topologie sont distinctes |

## 7. `annexe-L-monotonie`

| Manuscrit | Lean | Statut | Hypothèses, portée |
|---|---|---|---|
| `𝔅₁ ⊆ 𝔅₂`, `𝔯₁ ⪯ 𝔯₂ ⇒ ∼₂ ⊆ ∼₁` (`prop:G-monotonie-observabilite`) | `obsEquiv_mono` (G4/O3) | R | — |
| `eq:annexe-L-monotonie-ell`, `ℓ₂ ≤ ℓ₁` | `sepDepth_anti`, `sepDepth_anti_budget`, `sepDepth_anti_refines` (G8) | R ; P (PR-L-mon) | La « projection de `𝔯₂` vers `𝔯₁` » est l'**hypothèse** `Refines R₁ R₂` |
| `d₂ ≥ d₁` | `sepDist_mono`, `sepDist_mono_budget`, `sepDist_mono_refines` | C | Toute jauge, la même des deux côtés |
| « ne compare pas directement deux complexités » | `sepDepth_mono_cost`, `sepDist_anti_cost` | E | Comparaison ponctuelle des coûts **sur `𝔅`** seulement |
| « Un changement de `c` … peut réordonner les profondeurs sans modifier le quotient » | `Toy.noncanonical` | T | Instance |

## 8. `annexe-L-invariance` : `cor:L-invariance-rebapteme`

| Manuscrit | Lean | Statut | Hypothèses, portée |
|---|---|---|---|
| Présentations à cartes de réponse égales | `PreservesResponse R R' f D 𝔅` | P | Sur un domaine `D` ; `f` **non** supposée injective |
| « exactement les mêmes histoires séparatrices » | `sepSet_map_eq` | C | `X, Y ∈ D` |
| Conservation de `ℓ` | `sepDepth_map_eq` | C | idem |
| Conservation de `d` | `sepDist_map_eq`, `dist_toSep_map` | C | idem, jauge fixée |
| (implicite) conservation de `∼` | `obsEquiv_map_iff` | E | idem |
| « même ultramétrique sur leurs classes correspondantes » | `classesOf`, `inducedMap`, `inducedMap_apply`, `isometry_inducedMap`, `inducedMap_injective` | C ; P | **Injection isométrique** des classes des points de `D`. La surjectivité n'est **pas** établie |
| « En particulier, les deux présentations état–loi de `thm:K-equivalence-plasticite` » | `preservesResponse_of_correspond`, `sepDepth_eq_of_correspond`, `sepDist_eq_of_correspond`, `isometry_inducedMap_of_correspond` | **H** ; P (PR-L-K) | Sous `ExecCorrespond` (conclusion de K3, OI-K1) et `ObsByExec` ((P5)), sur `D`. K3, OI-K1, OI-K2, R-G0-17 ouverts |
| Démonstration (séparateurs, infima, images) | idem | C | Même schéma de preuve |
| « la géométrie appartient au comportement observable » | — | I | Lecture des énoncés précédents |

## 9. `annexe-L-resumes`

| Manuscrit | Lean | Statut | Hypothèses, portée |
|---|---|---|---|
| Résumé suffisant `z` | `IsSufficientSummary Z R 𝔅` (G7) | R | — |
| `z(X) = z(Y) ⇒ ℓ = +∞` | `sepDepth_eq_top_of_summary` | C | — |
| « ne contracte que des paires à distance nulle » | `sepDist_eq_zero_of_summary` | C | Toute jauge |
| Quotient = résumé minimal au sens ensembliste | `isSufficientSummary_iff_ker_le`, `summaryFactor`, `summaryFactor_unique` (G7) | R | Minimalité **au sens de la factorisation** seulement ; aucune minimalité dimensionnelle |
| « coïncide avec le quotient de Nerode lorsque le budget est complet » (l. 404–406) | — | N | Relevé **N5** de **S1**, préservé, non dupliqué. Aucune identification automatique au quotient de Nerode |
| « ne fournit pas automatiquement une coordonnée finie, régulière ou physiquement interprétable » | — | I | Conforme : rien de tel n'est revendiqué |
| Réalisation par `s`, `z₄`, `z₅` (H, I, K) | — | N | Hors L ; relève des certifications H–K |

## 10. `annexe-L-exemple`

| Manuscrit | Lean | Statut | Hypothèses, portée |
|---|---|---|---|
| « le triplet de cet exemple » | `Toy.len`, `hist`, `length_hist`, `R3` | P (PD-L-ex) ; T | **Reconstitution** : alphabet `Unit`, `c` = nombre d'épisodes, réponses booléennes. Ce n'est pas le triplet du manuscrit, qui n'est défini nulle part |
| `ℓ(a,b) = 2`, `ℓ(a,c) = ℓ(b,c) = 1` | `Toy.depth_ab`, `depth_ac`, `depth_bc` | T | Sur la reconstitution |
| `d(a,b) = e^{-2} < d(a,c) = d(b,c) = e^{-1}` | `Toy.dist_triplet` | T | idem |
| Triangle isocèle à base courte | `dist_triplet` (et `sepDist_le_max`) | T | idem |
| Au niveau `b = 1`, les trois sont groupés | `Toy.classes_le_one` | T | `b ≤ 1` |
| Au niveau suivant, `c` se sépare, `a` et `b` restent groupés | `Toy.classes_one_two`, `classes_gt_two` | T | `1 < b ≤ 2`, puis `b > 2` |
| « leur unique histoire séparatrice de complexité deux » | — | N | L'unicité n'est pas certifiée (elle vaut trivialement sur l'alphabet `Unit` de la reconstitution) |
| « n'intervient pas dans la preuve » | — | I | Conforme : `Toy` n'est importé par aucun autre module |

## 11. `annexe-L-limites`

| Manuscrit | Lean | Statut | Hypothèses, portée |
|---|---|---|---|
| **Complexité non canonique** : même quotient, hauteurs différentes | `Toy.cAlt`, `noncanonical` | T | Dépendance de la hiérarchie envers la complexité déclarée |
| « comparables seulement si une transformation monotone déclarée les relie » | `sepDepth_comp_of_continuousAt`, `sepDepth_comp_of_attained`, `sepDepth_comp_of_obsEquiv` ; `Toy.gJump`, `gJump_monotone`, `gJump_top`, `cJump`, `cJump_eq`, `regrade_fails`, `not_continuousAt_gJump` | C ; P (PR-L-c) ; T | La monotonie seule ne regradue pas. La regraduation exacte demande `g` croissante, `g(⊤) = ⊤` et la continuité **au point de profondeur** ; ou bien l'infimum atteint ; ou bien l'absence de séparateur |
| **Budgets non emboîtés** : pas de monotonie directe ; cadre englobant | `Toy.Rpair`, `B₁`, `B₂`, `depth_B₁_X`, `depth_B₂_X`, `depth_B₁_Z`, `depth_B₂_Z`, `nonnested`, `union_le` | T | Aucune comparaison monotone, dans un sens ni dans l'autre. Le cadre englobant minore les deux profondeurs |
| **Résolutions incompatibles** : projection nécessaire | hypothèse `Refines R₁ R₂` de `sepDepth_anti_refines` (G8), `sepDist_mono_refines` | P | Sans projection, les sorties sont de types différents et l'énoncé ne se pose pas (par typage) |
| **Pseudo-distance avant quotient** | `sepDist_eq_zero_iff` ; `SepSpace` pseudo-métrique, `SeparationQuotient` métrique | C | — |
| **Infimum non atteint** ; « première histoire » à proscrire | `Witness.cInv`, `Rid`, `sepSet_eq_univ`, `depth_zero`, `not_attained`, `threshold` | T ; C\* (CN-L-arbre) | Profondeur nulle, aucun séparateur de complexité nulle ; formes par budgets stricts exactes |
| **Sorties stochastiques** : critère d'égalité transitif | `critSepSet`, `critDepth`, `critDepth_eq_eq`, `critDepth_setoid`, `min_critDepth_le` ; `Toy.tol`, `Rtol`, `not_transitive_tol`, `critDepth_tol_01`, `critDepth_tol_12`, `critDepth_tol_02`, `tol_violates` | C ; P (PR-L-stoch) ; T | L'hypothèse utile : le critère de non-séparation est une **équivalence** déclarée. Un critère de tolérance non transitif viole l'inégalité forte **sur une instance**. Aucune théorie probabiliste |
| **Arbre non causal** | — | I | Conforme : aucun objet arbre |
| **Échantillon fini** : approximation inférieure | `sepDepth_anti_budget` (G8), `sepDist_mono_budget` | R ; C | Un sous-budget donne une distance plus petite. Aucun arbre numérique n'est certifié |

## 12. `annexe-L-dependances`, `annexe-L-notations`, `annexe-L-conclusion`

| Manuscrit | Lean | Statut | Hypothèses, portée |
|---|---|---|---|
| Chaîne G ⇒ H ⇒ I ⇒ J ⇒ K ⇒ L | imports | I | Conforme |
| `prop:L-inegalite-ultrametrique` ne requiert que G | `Depth` et `Geometry` n'importent que G8 et Mathlib | C | Seul `Invariance` importe K, pour le corollaire conditionnel |
| Table des notations | §§ 2 à 5 | — | `≡_b` = `ObsEquiv R (budgetLT c 𝔅 b)` |
| Conclusion : « arbre », « boules emboîtées », « factorisations » | §§ 5, 6, 9 | I | Pas d'objet arbre (CN-L-arbre) |
| Conclusion : « invariante sous tout changement de présentation qui conserve les exécutions, notamment … l'équivalence plastique » | § 8 | H ; P (PR-L-K) | Conditionnel à K3 et (P5), sur `D` ; même portée que PR-L-K |
| Conclusion : « relative à l'observateur, mais non arbitraire » | — | P (PR-L-can) | `L4_propositions.md` § 5 |

## 13. Déclarations écrites sans ligne propre dans le manuscrit

Outils, toutes classées **P** ou **E** :
- `ofSep_toSep`, `toSep_ofSep` : isomorphisme de synonymes ;
- `Gauge.eq_zero_iff`, `Gauge.pos_iff`, `Gauge.le_iff`, `Gauge.lt_iff` : lemmes de jauge.

Chacune des 157 déclarations écrites figure dans l'une des sections ci-dessus ou dans cette liste.
Récapitulatif par module :

| Module | Écrites | Sections |
|---|---|---|
| `Depth` | 31 | §§ 3, 5, 6, 11 |
| `Geometry` | 50 | §§ 4, 5, 6, 13 |
| `Invariance` | 37 | §§ 2, 7, 8, 9, 11 |
| `Toy` | 39 | §§ 2, 7, 10, 11 |
