# IWS

Traduction en Lean 4 / mathlib de la preuve formelle de l'Annexe A d'IWS (*Inner World
System*), en suivant pas à pas la dérivation mathématique du `.tex` source, sans raccourci.

## Sources externes

Ce dépôt vendore (copie dans son propre arbre) deux morceaux de mathématiques formalisées
qui ne sont pas — ou pas encore — dans mathlib, plutôt que de les redémontrer de zéro.
Les fichiers concernés portent chacun leur propre en-tête de provenance ; ce qui suit en est
le résumé.

### Sherman-Morrison (`IWS/Core/ShermanMorrison.lean`)

Preuve formelle du théorème de Sherman-Morrison (inversion d'une matrice sous perturbation de
rang 1), utilisée pour les résultats de régularité du préconditionneur `M(τ)` (Annexe A,
« Régularité et dérivée de M »).

- Auteur : Michael J. Kane (`michael.kane@r-project.org`, ORCID 0000-0003-1899-6662)
- Co-auteur : Daniel Zelterman (`daniel.zelterman@yale.edu`, ORCID 0000-0003-0711-8688)
- Co-auteur : Aristotle (Harmonic) (`aristotle-harmonic@harmonic.fun`) — assistant de preuve IA
- Version Lean d'origine : `leanprover/lean4:v4.24.0`
- Mathlib d'origine (commit) : `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`
- Project UUID d'origine : `72000105-cc0a-45d1-a3d9-9c2c76ac72d6`

### Carathéodory (`IWS/Vendor/Caratheodory.lean`, `IWS/Vendor/Caratheodory/Picard.lean`,
`IWS/Vendor/Caratheodory/Global.lean`)

Théorie de l'existence-unicité pour les EDO de Carathéodory (mesurables en `t`, pas
nécessairement continues), absente de mathlib (qui ne fournit que Picard-Lindelöf classique,
continu en `t`). Sert de brique de base pour formaliser l'existence-unicité *locale* de la
trajectoire hybride (Annexe A, « Existence et unicité locale »), via une adaptation
ball-restreinte (en cours) combinant ce matériel avec le motif de restriction en boule de
`IsPicardLindelof` de mathlib.

- Dépôt source : [`mcdoll/DynamicalSystems`](https://github.com/mcdoll/DynamicalSystems)
- Branche : `AdoHaha/DynamicalSystems:feat/caratheodory`
- Pull request : #69, « feat(Analysis/ODE/Caratheodory) », ouverte le 12 septembre 2026 par
  AdoHaha — **non mergée** au moment du vendoring (22 septembre 2026)
- Auteurs : Moritz Doll, Igor Zubrycki
- Licence : Apache 2.0 (en-têtes de copyright d'origine conservés dans chaque fichier)
- Mathlib d'origine (pin du fork) : `v4.35.0-rc2` (ce dépôt pin `v4.33.1`, voir
  `lakefile.toml` / `lean-toolchain`)
- Article associé : Moritz Doll, Iman Shames, *Foundations of Machine-Checked Control Theory
  in Lean*, arXiv:2607.19727 (2026)

Références mathématiques citées dans les fichiers eux-mêmes :

- Dalibor Pražák (2024), *Carathéodory theory of ODEs*, notes de cours, Charles University.
- Donal O'Regan (1997), *Existence Theory for Nonlinear Ordinary Differential Equations*,
  Mathematics and Its Applications 398, Kluwer Academic Publishers / Springer.
- Paulo M. de Carvalho-Neto, Cícero L. Frota, Pedro G. P. Torelli (2025),
  *A general version of Carathéodory's existence and uniqueness theorem*,
  arXiv:2505.24516 [math.CA].
- Filip Rindler (2018), *Calculus of Variations*, Universitext, Springer (Lemme 2.4).

## Correspondance Annexe A ↔ Lean

| Section du `.tex` | Fichier(s) | Résultat principal |
|---|---|---|
| Matrice relationnelle normalisée, saturation | `IWS/Core/Relational.lean` | `normalizedAdjacencyMatrix_lipschitz`, `norm_tanh_matMul_sub_le` |
| Trace | `Relational.lean`, `NonExplosion/DiniBounds.lean` | `norm_tau_le_max` |
| Préconditionneur, dérivée de `M`, friction | `IWS/Core/Preconditioner.lean` | `Mmat_eq_inv_Qmat`, `Mmat_loewner_bounds`, `DMmat_mulVec_norm_le`, `abs_Gamma_sub_le` |
| Champ de vecteurs (hypothèses de Carathéodory) | `VectorField.lean`, `VectorFieldBundle.lean` | `isCaratheodory_F_A_bundle`, `isCaratheodoryPicardLindelof_F_A_bundle` |
| Existence-unicité locale | `CaratheodoryPicardLindelof.lean`, `NonExplosion/HybridContinuation.lean` | `exists_local_solution_F_A_bundle` |
| Absence d'explosion (horizon fini) | `NonExplosion/FiniteHorizonExistence.lean` | `exists_caratheodorySolutionOn_finite_horizon`, `eqOn_of_caratheodorySolutionOn_finite_horizon` |
| `prop:A-non-explosion-flot` (flot global) | `Hybrid/GlobalFlow.lean` | `exists_global_caratheodorySolution`, `eqOn_Ici_of_caratheodorySolutionOn` |
| Premier saut, saut bien défini, événements simultanés | `NonExplosion/JumpMechanics.lean` | `isLeast_firstJumpTime`, `card_edgeFinset_rewiredGraph`, `thresholdSet_cascadeState_eq_empty_of_le_N` |
| Borne sur horizon fini malgré les sauts | `Hybrid/WellPosedness.lean` | `segment_bounds`, `finalFlow_bounds` |
| `prop:A-absence-zenon` | `NonExplosion/NonZenoAndBounds.lean`, `Hybrid/WellPosedness.lean` | `isNonZeno_of_caratheodory_steps` (cas `K_T>0` et `K_T=0`) |
| `prop:A-execution-hybride-unique` | `Hybrid/WellPosedness.lean`, `Hybrid/Existence.lean` | `exists_unique_caratheodoryExecution`, `hybridDomain_eq`, `eq_on_hybridDomain` |

Note : l'unicité est énoncée pour les exécutions *de Carathéodory* (`IsCaratheodoryExecution` :
segments continus solutions de l'équation intégrale). Le prédicat plus faible `IsFlowSegment`
(dérivée seulement presque partout) n'assure pas l'unicité — une fonction de type escalier de
Cantor pourrait s'y ajouter ; il en est une conséquence (`isFlowSegment_of_caratheodory`).

L'unicité porte sur le **domaine hybride valide** (`hybridDomain`) : les points `(t,j)` d'un
indice actif avec `t` dans son segment physique. Les valeurs des fonctions Lean
`state j : ℝ → StateVec N d` hors de ce domaine sont des prolongements sans signification.

Domaine initial : le théorème final suppose `ContinuousState.FlowAdmissible Θ`
(`0 ≤ P_i ≤ Θ`, c'est-à-dire un état de `C`), et montre que toute l'exécution reste dans `C`. Sur ces
états, la garde Lean `P_i = Θ` coïncide avec la garde `P_i ≥ Θ` du noyau, et le reset Lean
`r_P Θ` avec le reset `r_P P_i^-`. Hors de `C`, les deux sémantiques divergent, et ce cas
n'est pas traité ici.

## Dépendances logiques du théorème final

Vérifié le 25 novembre 2026 (Lean `v4.33.1`, mathlib `v4.33.1`), avec `lake build` réussi :

```lean
import IWS
#print axioms IWS.exists_unique_caratheodoryExecution
-- 'IWS.exists_unique_caratheodoryExecution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Ce sont les trois axiomes standard de Lean/mathlib : extensionnalité propositionnelle, choix,
quotients. Aucun `sorryAx` et aucun axiome propre au projet n'apparaissent. Les résultats
empruntés (Sherman-Morrison et Carathéodory, dans `IWS/Vendor/`) sont dans la clôture
transitive du théorème : ils sont donc couverts par cette vérification. Une recherche
textuelle de `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` et `@[extern]` dans `IWS/`
ne renvoie rien.
