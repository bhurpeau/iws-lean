# Annexe L — L0 : corrections et précisions candidates

Statut : **validé en conception** (message « Annexe L — Validation de L0 et ouverture de L1 »).
Les appuis Lean sont **préparatoires** (prototype `docs/AnnexL/prototype/L0Proto.lean.txt`) tant
que les jalons L1 à L3 ne les ont pas certifiés. **Aucun manuscrit n'est modifié**, ni aucune
copie `tex/`. Source : `Volume_I/Annexes/IWS_ANNEXE_L.tex` au tag `iws-notations-v1.0`
(`6ec4905`).

Sont préservés, distincts et inchangés :
- la correction **S1** et son relevé **N5**, qui couvre la phrase « coïncide avec le quotient de
  Nerode lorsque le budget est complet » (l. 404–406). Le quotient d'observation complet n'est
  pas automatiquement un quotient comportemental de Nerode ;
- les dossiers G11a et G11b, ainsi que les dossiers H–K (`HK5_propositions.md`) ;
- les signalements COL-RESP-03, R-G0-23, COL-EQ-01 et R-G0-17.

La révision scientifique et éditoriale du manuscrit est une opération distincte.

## 1. Correction nécessaire

Aucun énoncé encadré de L n'est faux. Une **remarque interprétative** l'est.

| # | Lieu | Énoncé fautif | Correction | Appui |
|---|---|---|---|---|
| **CN-L-arbre** | `annexe-L-arbre`, liste du dendrogramme | « une bifurcation marque l'apparition d'une histoire séparatrice de complexité correspondante » : faux si l'infimum n'est pas atteint, ce que l'encadré de L déclare ne pas supposer | Distinguer le **seuil de séparation** de l'**histoire séparatrice minimale**. Pour une profondeur finie `a`, la paire est équivalente au budget strict `b` si `b ≤ a`, séparée si `b > a`, sans infimum atteint. Une histoire séparatrice de complexité `a` existe dans le cas discret (coûts entiers, ou ensemble des coûts séparateurs bien fondé, en particulier fini) **et** si l'ensemble des séparateurs est non vide | L1 : seuil et cas discret ; prototype `Toy.not_attained`, `Toy.depth_zero` (profondeur nulle, aucun séparateur de complexité nulle) |

## 2. Précisions

| # | Lieu | Nature | Précision | Appui |
|---|---|---|---|---|
| **PD-L-ex** | `annexe-L-exemple` | définition manquante | « le triplet de cet exemple » n'est défini ni dans L ni ailleurs dans le volume I. Il faut définir le triplet ou renvoyer à sa définition. Le témoin Lean est une **reconstitution** (un épisode, `c` = nombre d'épisodes, réponses booléennes) et n'est pas le triplet du manuscrit | prototype `Toy.depth_ab`, `depth_ac`, `depth_bc` |
| **PR-L-K** | `cor:L-invariance-rebapteme`, « en particulier » | portée | Le résultat est conditionnel à la **conclusion** de K3 (`ExecCorrespond`, hypothèse, OI-K1) et à (P5) (`ObsByExec`), et vaut sur le domaine `D`. Il donne : la pseudo-distance est préservée sur `D` ; l'application induite est une injection isométrique au quotient ; la surjectivité n'est pas établie ; `ι` n'est pas supposée injective avant quotient. R-G0-17, OI-K1 et OI-K2 restent ouverts | prototype `sepDepth_map_eq`, `sepDepth_eq_of_correspond` |
| **PR-L-mon** | `annexe-L-monotonie`, `eq:annexe-L-monotonie-ell` | rédaction | La « projection de `𝔯₂` vers `𝔯₁` » est l'**hypothèse** `𝔯₁ ⪯ 𝔯₂` (`Refines`, O3). Les profondeurs se comparent directement dans `[0, +∞]` | `IWS.AnnexG.sepDepth_anti` (G8, certifié) |
| **PR-L-c** | `annexe-L-limites`, « Complexité non canonique » | portée | Trois niveaux sont distincts : comparaison ponctuelle des coûts, monotonie des profondeurs, regraduation exacte de l'infimum. La monotonie seule ne garantit pas la regraduation. Si `c' = g ∘ c` avec `g` croissante, `g(+∞) = +∞` et `g` continue au point de profondeur, alors `ℓ_{c'} = g ∘ ℓ_c`. Le cas d'infimum atteint ne demande pas de continuité. Un témoin de transformation discontinue est prévu | prototype `sepDepth_comp_monotone` ; L3 : cas atteint, témoin de saut |
| **PR-L-stoch** | `annexe-L-limites`, « Sorties stochastiques » | portée | L'égalité est toujours transitive. L'hypothèse utile est que le critère de non-séparation déclaré soit une **relation d'équivalence**. On se ramène alors à l'égalité dans le quotient des réponses, et toute la géométrie s'applique. Un témoin montre qu'**un** critère de tolérance non transitif viole l'inégalité forte. Il n'est pas affirmé que toute non-transitivité produise un tel échec. Aucune théorie probabiliste n'est introduite | L3 : forme quotient et témoin |

## 3. Enrichissements (au choix de l'auteur)

| Contenu | Appui | Limite |
|---|---|---|
| Inégalité forte et géométrie pour **toute** jauge strictement décroissante avec `φ(+∞) = 0` | prototype `Gauge`, `sepDist_le_max` | Deux jauges préservent comparaisons et filtration, pas nécessairement la topologie (un saut en `+∞` peut rendre le quotient discret) |
| Intersection de la filtration : `⋂_b ≡_b = ∼` | L1 | — |
| Profondeur infinie ⇔ équivalence à tout budget strict | L1 | — |
| Profondeur nulle ⇔ séparation à tout budget strict positif | L1 | — |

## 4. Ce qui n'est pas proposé

- Aucune modification des énoncés encadrés `prop:L-inegalite-ultrametrique`,
  `cor:L-geometrie-ultrametrique`, `cor:L-boules-budgets` ou `cor:L-invariance-rebapteme` :
  ils sont exacts sous leurs hypothèses.
- Rien sur la phrase « quotient de Nerode » au-delà du relevé N5 de S1.
- Aucun type d'arbre ou de dendrogramme, aucune théorie générale des jauges ni de la préservation
  des infimums.
- Aucune compatibilité entre la topologie de L et celles de I et J.
- Rien au titre de G10b, de l'instanciation hybride canonique, du volume II, de la profondeur
  événementielle en Kairos ou des réserves de recherche.
