# Annexe L — L0 : dossier de conception et d'audit scientifique

Date : 5 décembre 2026. Branche : `annexe-l/l0-conception`, issue de `main` = `55da2d3`.
Statut : **validé** (message « Annexe L — Validation de L0 et ouverture de L1 »), avec les
arbitrages intégrés (§ 8 et § 11). Les 24 théorèmes du prototype sont des **résultats préparatoires**
et n'ont aucun statut de certification. Aucun module définitif n'est écrit. Ne sont modifiés ni un
manuscrit, ni une copie `tex/`, ni un module certifié, ni `lakefile.toml`. Aucun tag n'est créé ou
déplacé. Aucun engagement de certification n'est pris.

Source : `Volume_I/Annexes/IWS_ANNEXE_L.tex` du dépôt IWS au tag `iws-notations-v1.0` (`6ec4905`).
Le dépôt IWS est un commit plus loin (`a129eb6`, procès-verbal G0), mais ce commit ne modifie ni
`IWS_ANNEXE_L.tex` ni `IWS_ANNEXE_G.tex` (diff vide), donc la référence reste le tag. Les
références sont données par étiquette LaTeX ou par section.

Prototype, hors build et non importé par `IWS.lean` (convention de G0 et HK0) :
`docs/AnnexL/prototype/L0Proto.lean.txt`.

Périmètre proposé : la **couche abstraite** de L, sur les interfaces de G et de K **réutilisées sans
modification**. Restent exclus :
- G10b et l'instanciation hybride canonique ;
- le volume II et les réserves de recherche ;
- la profondeur événementielle du volume II (`≡_k^𝓗`, comptée en Kairos), distincte de `ℓ` ;
- les arbres reconstruits numériquement.

---

## 1. Discipline

- La profondeur `ℓ` est la définition certifiée de G8, `IWS.AnnexG.sepDepth`. Elle n'est **pas**
  redéfinie.
- Les conclusions de L ne sont **pas** obtenues en renforçant les hypothèses : la complexité `c`
  reste quelconque à valeurs dans `ℝ≥0`, et sont admis un budget vide, un infimum non atteint et
  une profondeur nulle.
- Pour chaque hypothèse que le manuscrit déclare inutile (« Ce que la proposition ne suppose
  pas »), l'énoncé Lean ne la prend pas en argument.
- Pour chaque limite de portée, on prévoit un **témoin** (contre-exemple certifié) quand la limite
  est une négation formalisable.
- L'invariance par présentation état–loi reste **conditionnelle** à la conclusion de K3
  (hypothèse, OI-K1). Elle ne clôt pas R-G0-17.

## 2. Inventaire du manuscrit

| Lieu | Contenu | Nature | Cible Lean | Statut prévu |
|---|---|---|---|---|
| `annexe-L-separateurs` | `Sep(X,Y)` : symétrie ; vide ⇔ `X ∼ Y` | rappel de G | `sepSet`, `sepSet_eq_empty_iff`, `sepDepth_comm` (G8) | réutilisé |
| `def:L-profondeur-separabilite` | `ℓ = inf c` sur `Sep`, `inf ∅ = +∞` ; `ℓ = +∞ ⇔ ∼` ; `c` ne change pas le quotient | définition (G) | `sepDepth`, `sepDepth_eq_top_iff`, `sepDepth_eq_top_iff_indep`, `exists_sepDepth_ne` (G8) | réutilisé |
| `prop:L-inegalite-ultrametrique` | `ℓ(X,Z) ≥ min(ℓ(X,Y), ℓ(Y,Z))` | proposition | `min_sepDepth_le` | **prototypé** |
| « ne requiert ni concaténation… » | aucune structure sur les histoires ni sur les sorties | portée | absence d'hypothèse dans la signature | par construction |
| `cor:L-geometrie-ultrametrique` | `d = e^{-ℓ}` pseudo-ultramétrique ; ultramétrique sur le quotient | corollaire | `Gauge`, `sepDist`, `SepSpace`, instances `PseudoMetricSpace` et `IsUltrametricDist`, `inseparable_iff`, `quotientEquiv` | **prototypé** |
| encadré « Ce que la proposition ne suppose pas » | ni infimum atteint, ni histoires indexées par des entiers, ni additivité, ni budgets finis | portée | signatures ; témoin `Toy.not_attained` | **prototypé** |
| `cor:L-boules-budgets` | `X ≡_b Y ⇔ ℓ ≥ b ⇔ d ≤ e^{-b}` | corollaire | `budgetLT`, `obsEquiv_budgetLT_iff`, `sepDist_expNeg_le_iff` | **prototypé** |
| `annexe-L-filtration` | `b₁ ≤ b₂ ⇒ ≡_{b₂} ⊆ ≡_{b₁}` ; filtration décroissante | remarque | `budgetLT_mono`, `obsEquiv_budgetLT_anti` | **prototypé** |
| (implicite) | `⋂_b ≡_b = ∼` | enrichissement | `obsEquiv_iff_forall_budgetLT` | **prototypé** |
| `annexe-L-arbre` | boules emboîtées ou disjointes ; dendrogramme | remarque | lecture de `IsUltrametricDist.closedBall_eq_or_disjoint` (Mathlib) sur `SepSpace` ; classes de `≡_b` = boules fermées ; seuil de séparation (L1) | L1, L2 (§ 4, V-L4 ; **CN-L-arbre**) |
| `annexe-L-monotonie` | `𝔅₁ ⊆ 𝔅₂`, `𝔯₁ ⪯ 𝔯₂ ⇒ ℓ₂ ≤ ℓ₁` et `d₂ ≥ d₁` | conséquence de G | `sepDepth_anti` (G8) ; forme `sepDist` | L3 |
| `annexe-L-invariance`, `cor:L-invariance-rebapteme` | conservation des cartes de réponse ⇒ conservation de `ℓ` et `d` ; « en particulier » les deux présentations de K | corollaire | `sepDepth_map_eq`, `sepDepth_congr_left`, `sepDepth_eq_of_correspond` (sous K3) | **prototypé** |
| `annexe-L-resumes` | `z(X) = z(Y) ⇒ ℓ = +∞` ; quotient = résumé minimal | remarque | `sepDepth_eq_top_of_summary` ; minimalité : `isSufficientSummary_iff_ker_le`, `summaryFactor` (G) | **prototypé** / réutilisé |
| `annexe-L-resumes`, l. 404–406 | « coïncide avec le quotient de Nerode lorsque le budget est complet » | affirmation | **non formalisée** ; relève de **S1, N5** | préservé (V-L2) |
| `annexe-L-exemple` | `ℓ(a,b) = 2`, `ℓ(a,c) = ℓ(b,c) = 1` | exemple | `Toy.depth_ab`, `depth_ac`, `depth_bc` (**reconstitution**) | **prototypé** (V-L1) |
| `annexe-L-limites` | complexité non canonique, budgets non emboîtés, résolutions, pseudo-distance, infimum non atteint, sorties stochastiques, arbre non causal, échantillon fini | limites | témoins et formes positives (§ 4) | L3 |
| `annexe-L-dependances` | chaîne G ⇒ … ⇒ L, qui n'est pas une dépendance de preuve | méta | imports : G (et K pour le seul corollaire conditionnel) | par construction |

## 3. Acquis réutilisés (sans modification)

- **G3** `Equivalence.lean` : `ObsEquiv`, `obsSetoid`, `ObsQuotient`, `obsMk_eq_iff`,
  `obsEquiv_iUnion`.
- **G4/O3** `Readouts.lean`, `Monotonicity.lean` : `Refines`, `obsEquiv_mono`.
- **G7** `Summaries.lean` : `IsSufficientSummary`, `isSufficientSummary_iff_ker_le`,
  `summaryFactor`, `summaryFactor_unique`.
- **G8** `SeparationDepth.lean` :
  - `sepSet`, `sepDepth`, `sepDepth_le`, `le_sepDepth` ;
  - `sepDepth_eq_top_iff`, `sepDepth_self`, `sepDepth_comm` ;
  - `sepDepth_anti`, `exists_sepDepth_ne`, `exists_sepDepth_eq_zero`.

  L'en-tête de G8 déclare explicitement hors périmètre « la distance de l'annexe L » : L la
  prend en charge **sans toucher** G8.
- **G5** `Nerode.lean` : la discussion Nerode n'est pas reprise (V-L2).
- **K (HK4)** `Presentations.lean` : `ExecCorrespond`, `ObsByExec`, `response_eq_of_correspond`.
- **Mathlib** :
  - `IsUltrametricDist`, `closedBall_eq_or_disjoint`, `ball_subset_trichotomy` ;
  - `Metric.inseparable_iff`, `SeparationQuotient` (avec sa structure `MetricSpace`) ;
  - `Monotone.map_iInf_of_continuousAt` ;
  - `Real.exp`.

## 4. Points de vigilance

**V-L1 — Exemple fondateur non défini.** `annexe-L-exemple` écrit « Pour le triplet de cet
exemple », mais aucun triplet `a, b, c` n'est défini dans L, ni ailleurs dans le volume I (aucune
occurrence trouvée). Les valeurs `ℓ(a,b) = 2`, `ℓ(a,c) = ℓ(b,c) = 1` sont donc
**sous-déterminées**.

Le prototype en donne une **reconstitution** : alphabet à un épisode, `c` = nombre d'épisodes,
réponses booléennes (« `c` répond dès un épisode, `b` dès deux, `a` jamais »). Cette instance
atteint exactement les valeurs annoncées. Elle sera présentée comme un **témoin d'existence**, non
comme le triplet du manuscrit. Les lectures « au niveau `b = 1` les trois sont groupés » et « au
niveau suivant `c` se sépare » seront certifiées sur ce témoin.

*Précision candidate PD-L-ex* : définir le triplet ou renvoyer à sa définition.

**V-L2 — Quotient de Nerode.** La phrase des l. 404–406 est exactement le relevé **N5** de S1
(`docs/AnnexG/S1_proposition_correction.md`). Selon le vocabulaire validé, c'est le quotient
d'observation complet. Il n'est comportemental (congruence) que dans le cas terminal ; le
contre-exemple est `CE2.not_congruence`. L0 **ne duplique pas** ce relevé : il le préserve, sans
proposition nouvelle. Aucun énoncé Lean de L ne mentionne Nerode.

**V-L3 — « En particulier » pour K.** `cor:L-invariance-rebapteme` attribue la même ultramétrique
aux deux présentations état–loi. Cela demande la conclusion de K3, qui est une **hypothèse**
(`ExecCorrespond`, OI-K1, preuve dynamique ouverte), ainsi que (P5). Le résultat vaut sur le
domaine `D`, à travers `ι`. Plus précisément :
- la pseudo-distance est **préservée sur `D`** : `d(ιX, ιY) = d(X, Y)` ;
- au quotient, `ι` induit une **injection isométrique** des classes de points de `D` ;
- la surjectivité n'est **pas établie** en général.

`ι` n'est **pas** supposée injective avant quotient. Il n'y a aucune affirmation hors de `D`.
`ExecCorrespond` et `ObsByExec` restent des **hypothèses** du corollaire. OI-K1, OI-K2 et R-G0-17
restent ouverts. Prototype :
`sepDepth_eq_of_correspond`.

*Précision candidate PR-L-K* : « sous la conclusion de K3 et (P5), sur le domaine déclaré ».
R-G0-17 reste **ouvert**.

**V-L4 — Bifurcations du dendrogramme.** La phrase « une bifurcation marque l'apparition d'une
histoire séparatrice de complexité correspondante » suppose l'infimum atteint. Contre-exemple
prototypé, `Toy.not_attained` et `Toy.depth_zero` : avec `c = 1/(n+1)`, la profondeur est
**nulle**, et aucune histoire séparatrice n'a cette complexité. Cela contredit l'encadré de L lui-même (« ne
suppose pas que l'infimum soit atteint »).

La formulation exacte distingue le **seuil de séparation** de l'**existence d'une histoire
séparatrice minimale**. Pour une profondeur finie `a`, la paire reste équivalente au budget strict
`b` lorsque `b ≤ a`, et elle est séparée lorsque `b > a`, sans supposer l'infimum atteint.
L'infimum est atteint dans le cas discret (`c` à valeurs dans `ℕ`, ou ensemble des coûts
séparateurs bien fondé, en particulier fini), **sous non-vacuité** de l'ensemble des séparateurs.
Ces formes positives sont certifiées en L1. Arbitrage : **correction nécessaire d'une remarque
interprétative** (CN-L-arbre).

Le dendrogramme lui-même (structure d'arbre) n'est **pas** formalisé comme type de données.
Seront certifiés :
- la dichotomie des boules (emboîtées ou disjointes) ;
- l'égalité entre classes de `≡_b` et boules fermées de rayon `e^{-b}` ;
- la filtration.

*Correction candidate CN-L-arbre* (`L0_propositions.md`).

**V-L5 — Monotonie des observateurs.** L'équation (`eq:annexe-L-monotonie-ell`) compare des
profondeurs, à valeurs dans `[0, +∞]` : la clause « après projection de `𝔯₂` vers `𝔯₁` » ne porte
pas sur ces valeurs. Elle porte sur l'**hypothèse** `𝔯₁ ⪯ 𝔯₂`, soit l'existence d'une projection
de lecture (`Refines`, O3). C'est le contenu exact de `sepDepth_anti`.

*Précision rédactionnelle candidate PR-L-mon.*

**V-L6 — Complexité non canonique.** « Elles ne sont comparables que si une transformation monotone
déclarée les relie. » La monotonie seule ne suffit pas pour regraduer la profondeur.

Trois niveaux sont distincts : la comparaison ponctuelle des coûts, la monotonie des profondeurs
et la regraduation exacte de l'infimum. Prototypé (`sepDepth_comp_monotone`) : si `c' = g ∘ c`,
avec `g` croissante, `g(+∞) = +∞` et `g` **continue au point `ℓ_c(X,Y)`** (`ContinuousAt`),
alors `ℓ_{c'} = g ∘ ℓ_c`. Le cas d'infimum atteint ne demande pas de continuité. Pour un `g` croissant mais **discontinu**, l'égalité
échoue : avec un saut en `1` et des complexités qui décroissent vers `1`, on a
`inf (g ∘ c) = 2 ≠ g(1) = 1`. Ce témoin est à certifier en L3.

*Précision candidate PR-L-c* : « transformation croissante continue », ou « croissante, dans le
cas où l'infimum est atteint ».

**V-L7 — Sorties stochastiques.** « La preuve reste valide dès que […] l'égalité de ces objets est
transitive. » L'égalité est toujours transitive. L'hypothèse réellement utile porte sur le
**critère de séparation déclaré** : il doit être le complémentaire d'une relation d'**équivalence**.
- Forme positive (enrichissement) : pour une équivalence déclarée `≈` sur `𝒴`, on se ramène à
  l'égalité dans `𝒴/≈`. On compose `R` avec le quotient, et toute la géométrie s'applique.
- Témoin négatif : **un** critère de tolérance non transitif viole l'inégalité forte. Il n'est
  pas affirmé que toute non-transitivité entraîne un échec ultramétrique dans chaque instance.
- Aucune théorie probabiliste, distance entre lois ou test statistique n'est introduit.

*Précision candidate PR-L-stoch* (optionnelle).

**V-L8 — Jauge.** Le manuscrit pose une jauge `φ : [0,+∞] → [0,+∞)` strictement décroissante, avec
`φ(+∞) = 0`, et ne démontre que le cas `e^{-r}`. Le prototype démontre le corollaire pour **toute**
jauge (`Gauge`), puis le spécialise à `expNeg`. La stricte décroissance sert à la séparation au
quotient et aux boules. Aucune continuité n'est exigée pour la pseudo-ultramétrique. Aucune
divergence : c'est une généralisation conforme à l'énoncé.

Deux jauges strictement décroissantes préservent les comparaisons de profondeur et les classes de
la filtration, mais ne définissent **pas nécessairement la même topologie** : une jauge avec un
saut en `+∞` (par exemple `φ(r) ≥ 1` pour `r < +∞`) induit la topologie discrète sur le quotient.
Aucune théorie générale des jauges n'est développée. Aucune compatibilité n'est présupposée entre
la topologie observationnelle de L et les topologies déclarées dans I et J.

**V-L9 — Points vérifiés conformes.**
- Symétrie et vide de `Sep`.
- `ℓ = +∞ ⇔ ∼`, pour toute `c`.
- Boules : `X ≡_b Y ⇔ ℓ ≥ b ⇔ d ≤ e^{-b}` pour tout `b ≥ 0`. Le cas `b = 0` est trivial, car
  `d ≤ 1`.
- Filtration décroissante.
- Pseudo-distance nulle ⇔ indiscernabilité.
- Échantillon fini : un sous-budget **augmente** `ℓ` (`sepDepth_anti_budget`) et donne donc une
  approximation inférieure de `d`, conformément au texte.
- Restreindre les systèmes à un sous-ensemble est isométrique.
- Le triangle isocèle « à base courte » de l'exemple est bien la signature ultramétrique.

**Aucun énoncé encadré** de L n'est faux : tous sont exacts sous leurs hypothèses déclarées. Les
écarts portent sur :
- une remarque interprétative, fausse sans infimum atteint : **correction nécessaire** CN-L-arbre
  (V-L4) ;
- deux formulations de portée (V-L6, V-L7) ;
- une précision de dépendance (V-L3) ;
- une rédaction (V-L5) ;
- un exemple non défini (V-L1).

## 5. Architecture proposée

Espace de noms `IWS.AnnexL`, dossier `IWS/AnnexL/` :

| Module | Contenu | Imports |
|---|---|---|
| `Depth.lean` | inégalité forte, budgets stricts, filtration, intersection, cas discret (infimum atteint) | `IWS.AnnexG.SeparationDepth` |
| `Geometry.lean` | `Gauge`, `expNeg`, `sepDist`, `SepSpace`, `PseudoMetricSpace`, `IsUltrametricDist`, quotient `≃ ObsQuotient`, boules ⇔ budgets, dichotomie des boules, monotonie des observateurs en `d` | `Depth`, Mathlib `Ultra.Basic`, `SpecialFunctions.Exp` |
| `Invariance.lean` | `sepDepth_map_eq`, `sepDepth_congr_left`, isométrie sur `D`, forme conditionnelle K, résumés, regraduation | `Geometry`, `IWS.AnnexG.Summaries`, `IWS.AnnexK.Presentations` |
| `Toy.lean` | trois systèmes, infimum non atteint, regraduation discontinue, critère non transitif, budgets non emboîtés | les précédents |

Ce découpage n'introduit aucune dépendance circulaire. Le synonyme `SepSpace φ c R 𝔅 := 𝔛`
porte les instances, ce qui évite d'en poser sur `𝔛` : plusieurs géométries coexistent pour un même
domaine.

Les audits suivraient la convention HK :
- `scripts/AuditL.lean`, audit ciblé et exhaustif, archivé dans `audits/` ;
- l'ajout d'une section à `audits/AuditAxioms-lean-4.36.0.txt`.

## 6. Jalons proposés

| Jalon | Contenu | Branche |
|---|---|---|
| **L1** | `Depth.lean` : `prop:L-inegalite-ultrametrique`, budgets, filtration, `⋂ ≡_b = ∼`, cas discret | `annexe-l/l1` |
| **L2** | `Geometry.lean` : `cor:L-geometrie-ultrametrique` (jauge générale et `e^{-r}`), quotient, `cor:L-boules-budgets`, lecture « arbre » | `annexe-l/l2` |
| **L3** | `Invariance.lean` et `Toy.lean` : `cor:L-invariance-rebapteme` (générique et conditionnel K), résumés, monotonie, limites de portée et témoins | `annexe-l/l3` |
| **L4** | certification : build intégral, audits, correspondance exhaustive, dossier de propositions, fusion en avance rapide, tag | `annexe-l/l4` |

Chaque jalon est soumis à validation avant le suivant, selon la procédure H–K. Les quatre jalons
restent distincts (arbitrage).

## 7. Corrections et précisions candidates

Le détail est dans `docs/AnnexL/L0_propositions.md`.

| # | Lieu | Nature | Contenu | Appui prévu |
|---|---|---|---|---|
| PD-L-ex | `annexe-L-exemple` | définition manquante | le triplet n'est pas défini | `Toy.depth_ab/ac/bc` (reconstitution) |
| PR-L-K | `cor:L-invariance-rebapteme` | portée | conditionnel à la conclusion de K3 (OI-K1) et (P5), sur `D` | `sepDepth_eq_of_correspond` |
| **CN-L-arbre** | `annexe-L-arbre` | correction nécessaire (remarque interprétative) | seuil de séparation au sens des budgets stricts ; histoire séparatrice de complexité exacte seulement si l'infimum est atteint | `Toy.not_attained`, `Toy.depth_zero`, cas discret (L1) |
| PR-L-mon | `annexe-L-monotonie` | rédaction | la projection porte sur l'hypothèse `𝔯₁ ⪯ 𝔯₂` | `sepDepth_anti` (G8) |
| PR-L-c | `annexe-L-limites` | portée | coûts, monotonie des profondeurs et regraduation exacte distingués ; regraduation pour `g` croissante, continue (au point de profondeur) et préservant `+∞` | `sepDepth_comp_monotone` + cas atteint + témoin de saut |
| PR-L-stoch | `annexe-L-limites` | portée (optionnelle) | le critère doit être une équivalence | forme quotient + témoin |
| (S1, N5) | l. 404–406 | **préservé** | quotient de Nerode : relevé existant | — |

Sont aussi préservés, distincts et inchangés :
- S1, les dossiers G11a et G11b ;
- les dossiers HK0 à HK5 (propositions, corrections CN et CD) ;
- les signalements COL-RESP-03, R-G0-23, COL-EQ-01 et R-G0-17.

## 8. Arbitrages (retenus)

| # | Question | Décision |
|---|---|---|
| A-L1 | Référence du manuscrit | tag `iws-notations-v1.0` (`6ec4905`) ; L et G identiques à `a129eb6` |
| A-L2 | Jauge | générale (`Gauge`) avec spécialisation `e^{-r}` ; aucune continuité exigée |
| A-L3 | Quotient métrique | `SeparationQuotient (SepSpace …)` avec équivalence vers `ObsQuotient` de G3, plutôt qu'une métrique posée directement sur `ObsQuotient` |
| A-L4 | Exemple fondateur | témoin **reconstitué**, explicitement signalé comme tel |
| A-L5 | Dendrogramme | aucun type d'arbre ; dichotomie des boules, classes = boules, filtration |
| A-L6 | Corollaire K | forme générique inconditionnelle + forme K conditionnelle à `ExecCorrespond` ; R-G0-17 inchangé |
| A-L7 | Enrichissements | `⋂ ≡_b = ∼`, cas discret, regraduation continue, sorties à équivalence déclarée : à inclure |
| A-L8 | Tag final | provisoirement `annex-l-abstract-certified-v4.36.0` |

## 9. Prototype

`docs/AnnexL/prototype/L0Proto.lean.txt` : **24 théorèmes**, compilés avec
`lake env lean` sur une copie `.lean` placée hors du dépôt.
- Le fichier ne contient aucun `sorry`, `admit`, `axiom` ou `native_decide`, et la compilation ne
  produit aucun avertissement.
- Les axiomes (`#print axioms`, 24 sur 24) sont `[propext, Classical.choice, Quot.sound]`.
- Le prototype n'est ni importé par `IWS.lean` ni compilé par `lake build`.

Contenu :
- inégalité forte ;
- jauge générale et `expNeg` ;
- instances `PseudoMetricSpace` et `IsUltrametricDist` sur `SepSpace` ;
- `inseparable_iff`, `quotientEquiv` ;
- budgets stricts, filtration, intersection, boules ⇔ budgets ;
- invariance générique et forme K conditionnelle ;
- résumés suffisants ;
- regraduation sous continuité au point de profondeur ;
- témoins des trois systèmes, de l'infimum non atteint et de sa profondeur nulle.

Recompilé après l'intégration des arbitrages (passage à `ContinuousAt`, ajout de
`Toy.depth_zero`). Ces 24 énoncés seront réécrits en modules définitifs aux jalons L1 à L3, avec docstrings et
références. Leurs signatures pourront changer après arbitrage.

## 10. Hors périmètre

- G10b, l'instanciation hybride canonique, la preuve dynamique de K3 (OI-K1, OI-K2), R-G0-17.
- Le volume II, sa profondeur événementielle et ses arbres généalogiques.
- Les arbres reconstruits numériquement et les échantillons finis calculés.
- Toute modification des manuscrits, des modules G, H–K certifiés, des scripts historiques ou de
  `lakefile.toml`.

## 11. Arbitrages intégrés (message « Annexe L — Validation de L0 et ouverture de L1 »)

- **Conception** : L0 et le prototype validés ; A-L1 à A-L7 retenus ; tag provisoire
  `annex-l-abstract-certified-v4.36.0` ; quatre jalons distincts ; interfaces G et K réutilisées
  sans modification.
- **Jauge et géométrie** : `Gauge` générale avec spécialisation exponentielle, sans continuité ;
  `SepSpace` porte les instances, `SeparationQuotient` est le quotient métrique, avec équivalence
  vers `ObsQuotient`. Deux jauges strictement décroissantes préservent comparaisons et filtration,
  pas nécessairement la topologie (saut en `+∞` ⇒ topologie discrète possible). Pas de théorie des
  jauges ; aucune compatibilité présupposée avec les topologies de I et J (V-L8).
- **Bifurcations et exemple** : PD-L-ex et le témoin reconstitué validés, sans le présenter comme
  défini dans le manuscrit. PR-L-arbre requalifiée en **CN-L-arbre**. Seuil de séparation distinct
  de l'histoire séparatrice minimale ; résultats sans infimum atteint ; non-vacuité explicite dans
  le cas discret ; témoin d'infimum non atteint de profondeur nulle ; aucun type d'arbre (V-L4).
- **Complexité** : PR-L-c avec trois niveaux distincts ; regraduation sous `g` croissante,
  préservant `+∞`, continue au point de profondeur (`ContinuousAt`, retenue car directe) ; cas
  atteint et témoin de saut conservés ; pas de théorie générale des infimums (V-L6).
- **Invariance et K** : PR-L-K et PR-L-mon validées ; `ExecCorrespond` et `ObsByExec` restent des
  hypothèses ; préservation sur `D`, injection isométrique au quotient, surjectivité non établie,
  `ι` non supposée injective ; OI-K1, OI-K2, R-G0-17 ouverts ; S1 et N5 préservés (V-L2, V-L3).
- **Critères d'indiscernabilité** : PR-L-stoch et l'enrichissement par quotient des réponses
  validés ; témoin de tolérance non transitive ; aucune théorie probabiliste ; pas de
  généralisation de l'échec ultramétrique (V-L7).
- **L1** ouvert sur `annexe-l/l1` (`Depth.lean`), après le commit de L0.
