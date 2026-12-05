# Annexe L — L4 : dossier consolidé des corrections, précisions et enrichissements

- **Statut** : **validé** (message « Annexe L — Validation définitive de L4 et publication »),
  avec la requalification de O-L-can en PR-L-can (§ 5). Ce document consolide
  `L0_propositions.md`, validé en conception, avec les appuis désormais **certifiés** en L1 à L3.
  `L0_propositions.md` n'est pas modifié.
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_L.tex` au tag `iws-notations-v1.0` (`6ec4905`).
- **Aucun manuscrit n'est modifié**, ni aucune copie `tex/`. La consolidation scientifique et
  éditoriale du volume I est une opération distincte.

Sont préservés, distincts et inchangés :
- la correction **S1** et son relevé **N5** (`docs/AnnexG/S1_proposition_correction.md`). N5
  couvre la phrase « coïncide avec le quotient de Nerode lorsque le budget est complet »
  (`annexe-L-resumes`, l. 404–406). Ce relevé n'est **pas dupliqué** ici. Le quotient
  d'observation complet n'est pas automatiquement un quotient comportemental de Nerode ;
- les dossiers G11a, G11b et H–K (`HK5_propositions.md`) ;
- les signalements COL-RESP-03, R-G0-23, COL-EQ-01 et R-G0-17.

K3, OI-K1, OI-K2 et R-G0-17 restent **ouverts**.

## 1. Synthèse

| # | Lieu | Nature | Statut de l'appui |
|---|---|---|---|
| **CN-L-arbre** | `annexe-L-arbre` | correction nécessaire (remarque interprétative) | certifié (L1) |
| **PD-L-ex** | `annexe-L-exemple` | définition manquante | certifié sur reconstitution (L3) |
| **PR-L-K** | `cor:L-invariance-rebapteme` ; conclusion | portée | certifié, **conditionnel** (L3) |
| **PR-L-mon** | `annexe-L-monotonie` | rédaction | réutilisé (G8) et certifié (L3) |
| **PR-L-c** | `annexe-L-limites`, « Complexité non canonique » | portée | certifié (L3) |
| **PR-L-stoch** | `annexe-L-limites`, « Sorties stochastiques » | portée (optionnelle) | certifié (L3) |
| **PR-L-can** | `annexe-L-objet`, `annexe-L-distance`, `annexe-L-conclusion` | portée | appuis certifiés (L1 à L3) ; aucune notion formelle |
| (S1, N5) | `annexe-L-resumes`, l. 404–406 | **préservé** | — |

Aucun énoncé **encadré** de L n'est faux : tous sont exacts sous leurs hypothèses déclarées.

## 2. Correction nécessaire

### CN-L-arbre

- **Lieu** : `annexe-L-arbre`, liste du dendrogramme.
- **Énoncé fautif** : « une bifurcation marque l'apparition d'une histoire séparatrice de
  complexité correspondante ». Il est faux si l'infimum n'est pas atteint, ce que l'annexe
  elle-même déclare ne pas supposer (`annexe-L-filtration` : « Cette formulation stricte évite
  de supposer que l'infimum est atteint » ; `annexe-L-limites`, « Infimum non atteint »).
- **Correction proposée** : distinguer le **seuil de séparation** de l'**histoire séparatrice
  minimale**.
  - Pour une profondeur `a`, la paire est équivalente au budget strict `b` si `b ≤ a`, et séparée
    si `b > a`. Cela vaut sans infimum atteint.
  - Une histoire séparatrice de complexité exactement `a` existe :
    - si les coûts sont entiers ;
    - ou si l'ensemble des coûts séparateurs est bien fondé, en particulier fini ;
    - **et**, dans chaque cas, si l'ensemble des séparateurs est **non vide**.

    Ces conditions sont **suffisantes**, non nécessaires.
- **Appuis certifiés** :
  - seuil : `obsEquiv_budgetLT_iff`, `sepThreshold` ;
  - cas discret : `exists_sepDepth_eq_of_nat`, `exists_sepDepth_eq_of_isWF`,
    `exists_sepDepth_eq_of_finite`, `sepSet_nonempty_of_attained` ;
  - témoin : `Witness.depth_zero` et `Witness.not_attained`. Avec `c = 1/(n+1)`, la profondeur est
    nulle et aucun séparateur n'est de complexité nulle (`Witness.threshold`).
- **Portée** : aucun type d'arbre ni de dendrogramme n'est construit. Sont certifiés :
  - la dichotomie des boules ;
  - l'égalité entre classes de `≡_b` et boules fermées ;
  - la filtration.

## 3. Précisions

### PD-L-ex

- **Lieu** : `annexe-L-exemple`.
- **Constat** : « le triplet de cet exemple » n'est défini ni dans L ni ailleurs dans le
  volume I.
- **Précision proposée** : définir le triplet, ou renvoyer à sa définition.
- **Appui certifié** : la **reconstitution** `Toy.R3` (alphabet `Unit`, `c` = nombre d'épisodes,
  réponses booléennes : `c` répond dès un épisode, `b` dès deux, `a` jamais) atteint exactement
  les valeurs annoncées :
  - profondeurs : `depth_ab`, `depth_ac`, `depth_bc` ;
  - distances : `dist_triplet` ;
  - lecture par niveaux : `classes_le_one`, `classes_one_two`, `classes_gt_two`.

  C'est un **témoin d'existence**, non le triplet du manuscrit.

### PR-L-K

- **Lieu** : `cor:L-invariance-rebapteme`, « en particulier ». Même portée pour la phrase de
  `annexe-L-conclusion` : « invariante sous tout changement de présentation qui conserve les
  exécutions, notamment sous l'équivalence plastique ».
- **Précision proposée** : le cas K est conditionnel à la **conclusion** de K3
  (`ExecCorrespond`, hypothèse, OI-K1) et à (P5) (`ObsByExec`), et vaut sur le domaine `D`.
  Trois énoncés sont distincts :
  - la pseudo-distance est **préservée sur `D`** ;
  - l'application induite est une **injection isométrique** des classes des points de `D` ;
  - la **surjectivité** n'est pas établie.

  `ι` n'est pas supposée injective avant quotient. Rien n'est affirmé hors de `D`.
- **Appuis certifiés** :
  - forme générique, **inconditionnelle**, sous `PreservesResponse` : `sepSet_map_eq`,
    `sepDepth_map_eq`, `obsEquiv_map_iff`, `sepDist_map_eq`, `dist_toSep_map`,
    `isometry_inducedMap`, `inducedMap_injective` ;
  - forme K, **conditionnelle** : `preservesResponse_of_correspond`, `sepDepth_eq_of_correspond`,
    `sepDist_eq_of_correspond`, `isometry_inducedMap_of_correspond`.
- **Ouverts** : R-G0-17, OI-K1, OI-K2.

### PR-L-mon

- **Lieu** : `annexe-L-monotonie`, `eq:annexe-L-monotonie-ell`.
- **Précision proposée** : la « projection de `𝔯₂` vers `𝔯₁` » est l'**hypothèse** `𝔯₁ ⪯ 𝔯₂`
  (`Refines`, O3). Elle ne porte pas sur les valeurs des profondeurs, qui se comparent
  directement dans `[0, +∞]`.
- **Appuis** :
  - `sepDepth_anti`, `sepDepth_anti_budget`, `sepDepth_anti_refines` (G8, réutilisés) ;
  - `sepDist_mono`, `sepDist_mono_budget`, `sepDist_mono_refines` (L3).

### PR-L-c

- **Lieu** : `annexe-L-limites`, « Complexité non canonique » : « Elles ne sont comparables que
  si une transformation monotone déclarée les relie ».
- **Précision proposée** : quatre opérations sont distinctes.
  1. **Changement de jauge** `φ`, à coût fixé. Il préserve les comparaisons de profondeur et la
     filtration (`sepDist_le_sepDist_iff_gauge`), pas nécessairement la topologie
     (`discreteTopology_jump`).
  2. **Regraduation exacte** `c' = g ∘ c`, avec `ℓ_{c'} = g ∘ ℓ_c`. Elle vaut sous l'une de trois
     hypothèses :
     - `g` croissante, `g(+∞) = +∞` et `g` **continue au point de profondeur**
       (`sepDepth_comp_of_continuousAt`) ;
     - `g` croissante et infimum **atteint**, sans continuité ni condition en `+∞`
       (`sepDepth_comp_of_attained`) ;
     - **absence de séparateur**, avec `g(+∞) = +∞` seulement (`sepDepth_comp_of_obsEquiv`).
  3. **Changement quelconque de coût**. Seule la comparaison ponctuelle des coûts sur `𝔅` donne la
     monotonie des profondeurs (`sepDepth_mono_cost`, `sepDist_anti_cost`).
  4. **Changement de capacité observationnelle** (budget, lecture) : PR-L-mon.

  La monotonie seule ne garantit pas la regraduation. Le témoin est `Toy.gJump` : `g(0) = 0`,
  `g(r) = r + 1` sinon, composé avec `Witness.cInv`. On a `regrade_fails`, d'où
  `not_continuousAt_gJump`.

  Sans transformation déclarée, deux coûts peuvent donner les **mêmes paires séparées** et des
  **ordres de profondeur différents**. Le témoin `Toy.cAlt` (`noncanonical`) en est un exemple :
  il montre la dépendance de la hiérarchie envers la complexité déclarée.

### PR-L-stoch

Précision **optionnelle**.

- **Lieu** : `annexe-L-limites`, « Sorties stochastiques » : « dès que … l'égalité de ces objets
  est transitive ».
- **Précision proposée** :
  - L'égalité est toujours transitive. L'hypothèse utile est que le **critère de non-séparation
    déclaré** soit une **relation d'équivalence**.
  - On se ramène alors à l'égalité dans le quotient des réponses, et toute la géométrie
    s'applique.
  - **Un** critère de tolérance non transitif viole l'inégalité forte. Il n'est pas affirmé que
    toute non-transitivité produise un tel échec.
  - Aucune théorie probabiliste, distance entre lois ou test statistique n'est introduite.
- **Appuis certifiés** :
  - `critSepSet`, `critDepth`, `critDepth_eq_eq`, `critDepth_setoid`, `min_critDepth_le` ;
  - témoin `Toy.tol`, `not_transitive_tol`, `critDepth_tol_01`, `critDepth_tol_12`,
    `critDepth_tol_02`, `tol_violates`.

## 4. Enrichissements (au choix de l'auteur)

| Contenu | Appui certifié | Limite |
|---|---|---|
| Inégalité forte et géométrie pour **toute** jauge strictement décroissante avec `φ(+∞) = 0` | `Gauge`, `sepDist_le_max`, instances sur `SepSpace` | Deux jauges préservent comparaisons et filtration, pas nécessairement la topologie (`discreteTopology_jump`, pour cette jauge seulement) |
| Quotient métrique et identification au quotient d'observation | `SeparationQuotient (SepSpace …)`, `quotientEquiv` | Équivalence de types ; pas de métrique sur `ObsQuotient` |
| Intersection de la filtration : `⋂_b ≡_b = ∼` | `obsEquiv_iff_forall_budgetLT` | — |
| Profondeur infinie ⇔ équivalence à tout budget strict | `sepDepth_eq_top_iff_forall_budgetLT` | — |
| Profondeur nulle ⇔ séparation à tout budget strict positif | `sepDepth_eq_zero_iff_forall_budgetLT` | — |
| Indépendance du représentant ; profondeur sur le quotient | `sepDepth_congr`, `obsDepth`, `obsDepth_eq_top_iff` | `obsDepth` est une fonction, pas une métrique |
| Conservation de l'équivalence ; injection isométrique induite | `obsEquiv_map_iff`, `isometry_inducedMap` | Surjectivité non établie |
| Monotonie en coût | `sepDepth_mono_cost`, `sepDist_anti_cost` | Comparaison ponctuelle sur `𝔅` |
| Inégalité forte pour tout critère d'équivalence déclaré | `min_critDepth_le`, `critDepth_setoid` | — |
| Budgets non emboîtés : cadre englobant | `Toy.nonnested`, `Toy.union_le` | Témoin seulement |

## 5. PR-L-can : portée du terme « canonique »

Précision de portée, issue de la requalification du point O-L-can (arbitrage du message « Annexe L
— Validation définitive de L4 et publication »).

- **Lieux** :
  - `annexe-L-objet` : « identifier la géométrie canonique portée par la question » ;
  - `annexe-L-distance` : « Le choix canonique utilisé ici est `φ(r) = e^{-r}` » ;
  - `annexe-L-conclusion` : « relative à l'observateur, mais non arbitraire ».
- **Constat formel** : la géométrie certifiée dépend de données déclarées, à trois niveaux
  distincts :
  - le **quotient observationnel** est déterminé par le budget et la lecture `(𝔅, 𝔯)`
    (`sepDepth_eq_top_iff`, pour toute `c`) ;
  - la **profondeur et la filtration** dépendent également du coût `c` (`Toy.noncanonical`) ;
  - la **structure ultramétrique** dépend également de la jauge `φ` : distance numérique et,
    possiblement, topologie (`discreteTopology_jump`, pour cette jauge seulement).

  Le manuscrit le reconnaît lui-même en `annexe-L-limites` (« Complexité non canonique »).
- **Arbitrage** : le terme « canonique » est **conservé**, au sens d'une canonicité **relative aux
  données déclarées**.
- **Formulation proposée** pour la future révision du manuscrit :

  > La construction détermine canoniquement une géométrie ultramétrique du quotient
  > observationnel, relativement à la classe d'histoires admissibles, à la résolution de lecture,
  > à la complexité et à la jauge déclarées. Elle ne postule pas l'existence d'une géométrie
  > intrinsèque indépendante de ces choix.
- **Portée** : aucun manuscrit n'est modifié. Aucune notion formelle de canonicité n'est
  introduite, et aucun énoncé Lean n'en dépend. La révision relève du programme distinct de
  consolidation du volume I.

## 6. Ce qui n'est pas proposé

- Aucune modification des énoncés encadrés :
  - `prop:L-inegalite-ultrametrique` ;
  - `cor:L-geometrie-ultrametrique` ;
  - `cor:L-boules-budgets` ;
  - `cor:L-invariance-rebapteme`, hors la portée de son « en particulier » (PR-L-K).
- Rien sur la phrase « quotient de Nerode » au-delà du relevé N5 de S1.
- Aucune minimalité dimensionnelle du résumé minimal, aucune surjectivité générale entre
  quotients.
- Aucun type d'arbre ou de dendrogramme, aucune théorie générale des jauges ni de la préservation
  des infimums.
- Aucune complétude, compacité, dimension, stratification ou modération ; aucune compatibilité
  avec les topologies de I et J.
- Rien au titre de G10b, de l'instanciation hybride canonique, du volume II, de la profondeur
  événementielle en Kairos ou des réserves de recherche.
