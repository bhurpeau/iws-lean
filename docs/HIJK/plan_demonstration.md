# Annexes H, I, J, K — Plan de démonstration et de formalisation

Date : 4 décembre 2026. Statut : **proposition de plan**, soumise à arbitrage. Aucun code Lean n'est
écrit, aucune branche n'est créée, aucun manuscrit n'est modifié.

Source : `Volume_I/Annexes/IWS_ANNEXE_{H,I,J,K}.tex` du dépôt IWS au tag `iws-notations-v1.0`
(`6ec4905`). Aucun plan antérieur écrit pour H à K n'a été trouvé dans le dépôt `iws-lean` : ce
plan transpose la méthode validée pour G (conception, étapes validées une à une, certification
indépendante).

## 0. Constat d'ensemble

1. **Nature des résultats.** H, I, J et K énoncent surtout des **factorisations** de la réponse
   (par un résumé d'état, par une cellule hybride, par un rebaptême état–loi) et des **lemmes de
   localisation topologique** des bascules. Les démonstrations du manuscrit sont courtes. Une fois
   les hypothèses traduites, l'essentiel se ramène à l'interface abstraite de G : `histMap`,
   `ExecModel`, `terminalResponse` et `pathResponse`, `ObsEquiv` et `IsSufficientSummary` (G9).
2. **Le risque principal n'est pas la difficulté technique, mais la trivialisation.** Si (E1)–(E3),
   (A1)–(A4) ou (P1)–(P6) sont posées directement sous forme de conclusion, les théorèmes
   deviennent tautologiques. Deux garde-fous :
   - formuler chaque hypothèse au niveau où le manuscrit la pose (état, transition, exécution), et
     non au niveau de la réponse ;
   - exhiber pour chaque annexe un **modèle jouet** qui satisfait les hypothèses, pour en exclure la
     vacuité, comme les contre-exemples CE1 et CE2 de G.
3. **Deux couches, de statuts très différents.**
   - **Couche abstraite** (certifiable, à la manière de G1–G9) : énoncés généraux sur un espace
     d'états, des épisodes et des lectures déclarés.
   - **Couche concrète** : vérification des hypothèses dans le **modèle canonique**. Elle porte sur
     la regraine, l'extinction exacte, l'inertie de `ssc` sous `𝒢_lin`, la symétrie d'échange,
     l'absence de Zénon et la dynamique de `γ`. Ce modèle **n'existe pas** en Lean : l'annexe A
     formalise le système hybride en réseau, sans ces variables. C'est un programme du type G10b,
     reporté jusqu'ici. Il est **exclu** de ce plan, sauf arbitrage contraire.
4. **Résultats numériques.** Les « Vérifications numériques » (H), « Vérification dans le modèle
   canonique » (I, J) et l'« Instance canonique à cinq horloges » (K) ne sont pas certifiables.
   Ils restent `[PROP-NUM]`.

## 1. Architecture proposée

```
IWS/Analysis/                  lemmes génériques (topologie relative, factorisation)
  RelativeFrontier.lean        frontière relative d'une restriction ⊆ trace de la frontière
  SwitchLocalization.lean      bascules ⊆ préimage de la frontière ; changement d'issue sur un chemin
  FactorThroughProj.lean       factorisation par une projection ⟺ absence de paire séparatrice
IWS/AnnexH/                    réduction au contenu survivant
  Reduction.lean, Composition.lean, Thresholds.lean, Toy.lean
IWS/AnnexI/                    état lent aligné
  Alignment.lean, SlowState.lean, Activity.lean, Toy.lean
IWS/AnnexJ/                    pli et couture
  Cells.lean, FoldSeam.lean, Examples.lean
IWS/AnnexK/                    présentations état–loi
  Presentations.lean, Equivalence.lean, FifthCoordinate.lean
```

- Import de l'**interface abstraite de G seulement**. Ni D ni l'instanciation scalaire ne sont
  importées.
- Aucune modification de G. Le lemme d'interface de R-G0-17 (§ 5) est ajouté dans `AnnexK`, et non
  dans G.
- Chaîne d'imports conforme au manuscrit : H ← I ← J, et K ← (H, I). K ne dépend pas de J pour son
  théorème principal ; seule la discussion des frontières y renvoie.

## 2. Annexe H — Réduction au contenu survivant

| # | Énoncé | Traduction Lean envisagée | Difficulté | Statut prévu |
|---|---|---|---|---|
| H1 | Cadre : état `X = (y, p, χ, θ, s)` (A-H1), regraine `Φ_𝒢` (`eq:annexe-H-regraine`), régime d'extinction, état réduit | Espace d'états produit, épisode de regraine déclaré dans l'alphabet, ensemble d'extinction, injection `X_r(s)` | définitions | H |
| H2 | `thm:H-contenu-survivant` | Sous O1 (déterminisme, assuré par le typage de G), (E1), (E2), (E3) : `∃ Ω, ∀ X ∈ extinction, R X (𝒢·𝒫) = Ω (s X)` | faible | H, avec construction **explicite** de `Ω` (`eq:annexe-H-definition-omega`) et non par le choix de G9 |
| H3 | `cor:H-prediction-prefixe` (`eq:annexe-H-composition`) | Via `histMap_mul` : `R X₀ (𝒜·𝒫) = Ω (S_𝒜 s₀)`. Lecture terminale ; lecture de chemin par identité de transport (G4) | faible | H |
| H4 | `cor:H-equation-seuil` | Voir V-H2 | moyenne | à arbitrer |
| H5 | `cor:H-compression-sous-critique` | L'implication découle de H2 ; la superposition linéaire (`eq:annexe-H-superposition`) demande la dynamique concrète | faible / hors couche | H (implication) ; superposition exclue |
| H6 | `cor:H-localisation-bascules` | Lemme générique `SwitchLocalization` : `S` continue, `Ω` binaire ⇒ bascules de `Ω ∘ S` ⊆ `S⁻¹(frontière relative de Ω⁻¹{1})` ; l'inclusion stricte est illustrée | moyenne (topologie relative, `nhdsWithin`) | H, plus un exemple de stricte inclusion |
| H7 | `prop:H-extinction-approchee` | Énoncé conditionnel, rattaché à QO-74 ; le manuscrit interdit de l'utiliser comme acquis | — | **non formalisée** (R), sauf demande |
| H8 | Îles, structure des motifs | Passages descriptifs | — | I |

**Points de vigilance H** (à confirmer en phase de conception, non affirmés ici) :
- **V-H1, définition de `Ω`.** `eq:annexe-H-definition-omega` exécute la sonde depuis
  `(y₀, 0, 0, 0, s)`. Or (E3) admet des variables internes omises du résumé, comme `ssc`. Il faut
  fixer leur valeur et montrer, par (E3), que le choix est indifférent. C'est ce que fait I avec
  `ι(z; ssc₀)`. Précision définitionnelle probable (PD).
- **V-H2, équation de seuil.** Le corollaire affirme que les points de bascule **sont** les
  solutions de `S_𝒜(b) = s*`. Sous commutation unique, on n'obtient en général qu'une inclusion des
  bascules dans les solutions, et seulement si `S_𝒜` est continue.
  - Candidat contre-exemple à la réciproque : `S(b) = s* + b²`. On a `f ≡ 1`, et pourtant `b = 0`
    résout l'équation.
  - Inversement, sans continuité de `S_𝒜`, une bascule peut n'avoir aucune solution.
  - Correction ou précision à arbitrer, analogue au corollaire H6, qui est correctement énoncé
    comme inclusion.
- **V-H3, lecture de chemin.** La composition de H3 avec une lecture de chemin passe par
  l'identité de transport. Le transport d'équivalence est hors sujet (S1 et propositions D2 et D3
  de G11a, préservées).

## 3. Annexe I — Suffisance de l'état lent aligné

| # | Énoncé | Traduction Lean envisagée | Difficulté | Statut prévu |
|---|---|---|---|---|
| I1 | Cadre : `ℳ_al`, injection `ι(z; ssc)` (`eq:annexe-I-injection`), (A1)–(A4) | Symétrie déclarée `σ`, sous-espace des points fixes, injection paramétrée par les variables omises | définitions | H |
| I2 | `lem:I-invariance-alignee` | Transitions équivariantes (`σ ∘ Φ_e = Φ_e ∘ σ`) ⇒ `Φ_e` préserve `Fix σ`, puis récurrence sur l'histoire, sur le modèle de `histMap_mapsTo_restManifold` (P3). Le passage du flot continu à l'équivariance de `Φ_e` (par unicité) relève de la couche concrète | faible (abstrait) | H ; démonstration par équivariance et unicité, plus courte que la décomposition `q_∥ + q_⊥` du manuscrit |
| I3 | `prop:I-etat-lent-aligne` (`eq:annexe-I-proposition`) | `Ω̂(z) := ω(Exec_𝒫(ι(z; ssc₀)))`, bien définie par (A3) ; unicité **sur le domaine atteignable** | faible | H |
| I4 | `eq:annexe-I-restriction-H` | `Ω(s) = Ω̂(0, 0, 0, s)`, à injections cohérentes | faible | H |
| I5 | `cor:I-emboitement-resumes` | Composition de factorisations par projections ; réutilisation de G9 (`IsSufficientSummary`) | faible | H |
| I6 | `cor:I-localisation-bascules` | (a) inclusion, comme H6 ; (b) si `H` est continue sur un intervalle et `Ω̂` localement constante hors de `Σ`, tout changement d'issue entre `a` et `b` rencontre `H⁻¹(Σ)`. Argument de connexité : image préconnexe et fonction localement constante | moyenne | H |
| I7 | Activité ponctuelle, locale, globale ; `cor:I-factorisation-ablation` | Lemme générique `FactorThroughProj` : `f` se factorise par `π` sur `D` ⟺ aucune paire de `D` de même projection n'est séparée | faible | H |
| I8 | `∂A^ext = Σ ∩ Z_ext` « lorsque l'intersection est transverse » | Lemme générique : la frontière relative de la restriction est toujours **incluse** dans la trace de la frontière ; l'égalité échoue en général (exemple de tangence) | faible | E, plus une précision rédactionnelle |

**Points de vigilance I :**
- **V-I1.** Telle que (A3) est formulée, au niveau des réponses, la factorisation I3 n'utilise ni
  (A2) ni le lemme I2. Ceux-ci justifient l'interprétation scalaire du résumé, et non l'existence
  de `Ω̂`. À confirmer ; à documenter comme la dépendance « technique » de G11a.
- **V-I2.** L'unicité de `Ω̂` ne vaut que sur le domaine atteignable. Hors de celui-ci, `Ω̂` est un
  prolongement arbitraire.

## 4. Annexe J — Pli et couture

| # | Énoncé | Traduction Lean envisagée | Difficulté | Statut prévu |
|---|---|---|---|---|
| J1 | Domaines `D_r ⊆ D_m ⊆ D_c`, signature `κ`, `C_k`, cellules, `K_κ` (`eq:annexe-J-K`) | `D_r` sous-espace topologique ; `C_k := interior {κ = k}` ; cellules = composantes connexes ; `K_κ := D_r \ ⋃ C_k` | définitions | H |
| J2 | `eq:annexe-J-factorisation-cellule` | Factorisation `Ω̂|_C = L_C ∘ E_C` comme **hypothèse** déclarée | — | H |
| J3 | `eq:annexe-J-decomposition` | Partition `Σ = Σ_K ⊔ ⨆ Σ_C` | faible | H |
| J4 | `prop:J-pli-couture` (1) | Si `Ω̂ = 1 ⟺ g_C > 0` sur `C` : `Σ ∩ C = ∂_C {g_C > 0}` ; si `g_C` est `C¹` et `0` valeur régulière, `Σ ∩ C = {g_C = 0}` (dérivée non nulle ⇒ valeurs positives au voisinage de chaque zéro) | **moyenne à élevée** | H, sous réserve de V-J1 et V-J2 |
| J5 | `prop:J-pli-couture` (2), (3) | Chemin restant dans une cellule ⇒ type C ; `κ ∘ γ` non localement constante en `t*` ⇒ `γ(t*) ∈ K_κ` ; exemple montrant la non-suffisance | moyenne | H, plus un exemple |
| J6 | `prop:J-pli-couture` (4) | Deux cellules distinctes : `closure C ∩ closure C' ⊆ K_κ` | moyenne | H |
| J7 | `cor:J-axe-type` | « Aucune implication générale » : deux exemples jouets, une durée de type C et une variable d'état de type K | moyenne (construction d'exemples) | H, sous forme d'exemples |
| J8 | Indépendance de `K_κ` et `Σ` (quatre cas) | Réalisation des quatre cas dans un modèle jouet | moyenne | E (optionnel) |
| J9 | `cor:J-domaine-realisable` | Réutilise le lemme I8 | faible | H |

**Points de vigilance J :**
- **V-J1, ouverture des cellules.** Les composantes connexes d'un ouvert ne sont ouvertes que si
  `D_r` est localement connexe. Le manuscrit admet un `D_r` de dimension faible, muni de la
  topologie relative, sans hypothèse de connexité locale. Le point (1), qui identifie frontière
  relative à `D_r` et frontière relative à `C`, en dépend. Le point (4) n'en dépend pas. À trancher
  en conception : hypothèse explicite, ou cellules prises comme les `C_k`.
- **V-J2, phrase de la démonstration.** Pour une observable continue, la démonstration affirme
  qu'« en l'absence de plateau de signe », la frontière de `{g_C > 0}` est localement égale au
  niveau zéro.
  - Candidat contre-exemple : `g(x) = −x²`. Il n'y a pas de plateau (`g = 0` sur aucun ouvert),
    `{g > 0} = ∅` et la frontière est vide, alors que `{g = 0} = {0}`.
  - Les **énoncés** du point (1) restent exacts, l'égalité étant affirmée sous l'hypothèse de
    valeur régulière ; c'est le passage intermédiaire qui serait faux.
  - À confirmer, selon le sens exact de « plateau de signe » dans le manuscrit. Correction de la
    démonstration probable, sans effet sur l'énoncé.
- **V-J3.** La conclusion « hypersurface locale » (fonctions implicites) n'est pas nécessaire à
  l'égalité d'ensembles. Proposition : ne formaliser que l'égalité, et laisser l'hypersurface en
  enrichissement optionnel.

## 5. Annexe K — Équivalence de présentations état–loi

| # | Énoncé | Traduction Lean envisagée | Difficulté | Statut prévu |
|---|---|---|---|---|
| K1 | Présentations plastique et à loi figée | Deux `ExecModel` sur `X` (paramétré par `γ`) et sur `X × Γ`, avec une identification canonique des exécutions | définitions | H |
| K2 | Lemme d'interface de R-G0-17 (dossier G0) | `(∀ H ∈ 𝔅, Exec H X = Exec H Y) → ObsEquiv (pathResponse M ω) 𝔅 X Y`, traduction de (P5) | faible | H ; **clôt R-G0-17** sous réserve de validation |
| K3 | `lem:K-identite-executions` | Au niveau abstrait, l'identité découle de la construction (même système couplé). Le contenu réel (unicité entre événements, instants et types d'événements, absence de Zénon (P6), récurrence sur les événements) exige une **sémantique hybride** | faible (abstrait) / élevée (hybride) | H au niveau abstrait ; sémantique hybride à arbitrer |
| K4 | `thm:K-equivalence-plasticite` | K3 + (P5) ⇒ égalité des réponses pour toute `𝔅` et toute `𝔯` | faible | H |
| K5 | `cor:K-horloge-ontologie` | Les points (1) et (2) se ramènent à K6 ; le point « ne peut pas établir » est la contraposée de K4 pour toute lecture fondée sur les exécutions | faible | H pour la partie formelle ; I pour la lecture ontologique |
| K6 | `prop:K-cinquieme-coordonnee` | Réutilise `FactorThroughProj` (I7) | faible | H |
| K7 | `cor:K-invariance-frontiere` | Même `A⁽⁵⁾`, même frontière, car mêmes cartes de réponse | faible | H |
| K8 | D-08, spectre des horloges actives | Décision déclarative ; existence et unicité d'un spectre minimal hors de portée selon le manuscrit | — | I et R |

**Points de vigilance K :**
- **V-K1, usage des hypothèses.** La démonstration de K4 n'utilise que (P4), (P5) et (P6), via K3.
  (P1)–(P3) sont des conditions de domaine, qui rendent la présentation plastique bien définie
  comme système d'état. Il faudra l'établir par audit des dépendances, comme pour la couche réponse
  de G.
- **V-K2, sémantique hybride.** Deux options pour K3 :
  - (a) rester au niveau abstrait de G, où l'identité est quasi définitionnelle ;
  - (b) la démontrer dans une sémantique hybride générique (flot entre événements, prédicat
    d'événement, finitude locale), éventuellement réutilisée depuis `IWS/Core/Hybrid` (annexe A).
  L'option (b) est la seule à porter le contenu mathématique du lemme, mais elle est nettement plus
  lourde. **Arbitrage requis.**

## 6. Phasage proposé

Chaque étape fait l'objet d'un rapport, d'une validation et d'un commit, comme pour G.

| Étape | Contenu | Livrable |
|---|---|---|
| **HK0** | Dossier de conception : signatures exactes, traduction de (E1)–(E3), (A1)–(A4) et (P1)–(P6) ; arbitrage des points V-H1 à V-K2 ; prototypes des modèles jouets et des contre-exemples candidats | `docs/HIJK/HK0_conception.md` ; aucun module certifié |
| **HK1** | Lemmes génériques d'`Analysis` (frontière relative, localisation des bascules, factorisation par projection) | 3 modules |
| **H1–H3** | H : cadre et théorème ; composition et compression ; seuils et localisation ; modèle jouet | `IWS/AnnexH/*` |
| **I1–I3** | I : invariance alignée ; état lent et restriction à H ; activité, ablation et frontières | `IWS/AnnexI/*` |
| **J1–J3** | J : cellules et décomposition ; pli et couture ; exemples de types C, K et mixte | `IWS/AnnexJ/*` |
| **K1–K2** | K : présentations et interface R-G0-17 ; théorème, cinquième coordonnée, frontières | `IWS/AnnexK/*` |
| **HK11** | Certification abstraite : build propre, audit exhaustif (nouveau script, scripts G inchangés), rejeu des audits historiques et de la comparaison G, correspondance, propositions, fusion fast-forward, tag | `annex-hijk-abstract-certified-v4.36.0` (nom à valider) |

L'ordre H → I → J → K suit la chaîne du manuscrit. Variante possible : K avant J, car son théorème
ne dépend pas de J, ce qui clôt R-G0-17 plus tôt.

**Ordre de grandeur** (indicatif, avant conception) : 30 à 50 déclarations écrites par annexe ;
J est la plus coûteuse (topologie relative, exemples) ; H et K sont les plus courtes.

## 7. Exclusions proposées

- Le modèle canonique et la vérification concrète des hypothèses : regraine, extinction, inertie de
  `ssc` sous `𝒢_lin`, symétrie d'échange, absence de Zénon, dynamique de `γ`. Ils relèvent d'un
  programme d'instanciation hybride (type G10b), à arbitrer séparément.
- `prop:H-extinction-approchee` (QO-74) et toute borne quantitative d'extinction approchée.
- La superposition linéaire des résidus (`eq:annexe-H-superposition`).
- Le spectre minimal des horloges actives et les plasticités non markoviennes (questions ouvertes
  de K).
- Toutes les vérifications numériques (`[PROP-NUM]`).
- L'annexe L, qui dépend de K (ultramétrique), est hors de ce plan.
- Toute modification de G, de D, de l'instanciation scalaire ou des manuscrits. Les propositions
  sont consolidées à part, comme en G11a et G11b.

## 8. Arbitrages demandés avant HK0

1. Ouvrir le programme H–K, après les décisions de clôture du programme G (« ne pas ouvrir de
   nouvelle annexe » sans arbitrage).
2. Périmètre : couche abstraite seule (recommandé), ou avec une instanciation concrète.
3. K3 : niveau abstrait (a) ou sémantique hybride (b).
4. Ordre : H → I → J → K, ou K avant J.
5. Un tag unique pour H–K, ou un tag par annexe.
