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
- Mathlib d'origine (pin du fork) : `v4.35.0-rc2` (ce dépôt pin `v4.36.0`, voir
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

### LeanForControl (dépendance externe épinglée, non vendorée)

Théorie de la stabilité des systèmes continus : méthode indirecte de Lyapunov (linéarisation),
Chetaev, LaSalle, équations de Lyapunov matricielles. Destinée aux Annexes C et D (stabilité
des équilibres des systèmes réduits). Elle est requise dans `lakefile.toml`, épinglée, et
n'est pas copiée dans ce dépôt.

- Dépôt : [`AnandGokhale/LeanForControl`](https://github.com/AnandGokhale/LeanForControl)
- Commit épinglé : `21cb162342b7b93780136e7950fda6853886d39e` (25 novembre 2026)
- Licence : Apache 2.0
- Toolchain amont : `leanprover/lean4:v4.36.0`, mathlib `v4.36.0` (`fc4f59e`), la même que ce dépôt
- Contrainte de `lakefile.toml` : `mathlib` doit être requise **en dernier**, pour que les
  dépendances partagées avec LeanArchitect restent aux versions du cache mathlib.
- Audit (`scripts/AuditLeanForControl.lean`) : 515 théorèmes dans la fermeture de
  `Stability.Continuous.Linearization` et `Stability.Continuous.LaSalle`, axiomes
  `{propext, Classical.choice, Quot.sound}`, aucun `sorryAx`.

Restrictions connues, à traiter dans des modules d'interopérabilité :
- `hurwitz_linearization_locally_exponentially_stable` et
  `unstable_of_exists_complex_eigenvalue_re_pos` exigent `ContDiff ℝ 1 f` **globalement**. Le champ
  réduit d'IWS n'est pas `C¹` en `θ = 0` (terme `γ₁‖θ‖v`), mais il y est Fréchet-différentiable.
  Ces deux restrictions sont levées dans `IWS/Analysis/LocalLinearization.lean` et
  `IWS/Analysis/LocalChetaev.lean`. La branche stable n'y demande que `HasFDerivAt` au point
  d'équilibre. La branche instable demande `HasFDerivAt` au point, plus la continuité et une
  constante de Lipschitz sur une boule ; le Chetaev sous-jacent est généralisé de la même façon.
- `lasalle_invariance_principle` exige `f` globalement lipschitzien et ne prouve que
  l'invariance **positive** de l'ensemble ω-limite : l'ensemble `M` doit absorber tous les
  sous-ensembles positivement invariants de `{∇V·f = 0}`.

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

## Modules génériques et d'interopérabilité

### Interopérabilité avec LeanForControl (`IWS/Interop/LeanForControl.lean`)

| Pont | Résultat principal |
|---|---|
| Solution de Carathéodory ⇒ courbe intégrale (intégrande continue) | `isIntegralCurveOn_Icc_of_isCaratheodorySolutionOn`, variante `…_Ici_…` |
| Solution de Carathéodory ⇒ trajectoire d'un système autonome `ẋ = g(x)`, `g` continue | `isTrajectoryOn_Icc_of_isCaratheodorySolutionOn`, variante `…_Ici_…` |
| Changement d'espace d'état par `L : E ≃L[ℝ] F` | `ContinuousSystem.mapEquiv`, `isTrajectoryOn_mapEquiv_iff` |
| Invariance de la stabilité par ce changement | `stable_mapEquiv_iff`, `unstable_mapEquiv_iff`, `locallyExponentiallyStable_mapEquiv_iff` |

### Analyse spectrale générique (`IWS/Analysis/`)

| Résultat | Fichier | Théorème |
|---|---|---|
| Routh–Hurwitz cubique (`a₂ > 0`, `a₀ > 0`, `a₂a₁ > a₀`), au niveau polynomial | `RouthHurwitz.lean` | `cubic_re_neg_of_routhHurwitz` |
| Racine réelle positive d'une cubique unitaire telle que `a₀ < 0` | `RouthHurwitz.lean` | `exists_pos_root_of_cubic_coeff_neg` |
| Routh–Hurwitz pour une matrice `3 × 3`, vers `IsHurwitz` | `RouthHurwitz.lean` | `isHurwitz_fin_three_of_routhHurwitz` |
| `-det A < 0`, vers une valeur propre réelle `> 0` (forme `hunstable`) | `RouthHurwitz.lean` | `exists_eigenpair_re_pos_fin_three_of_charCoeff₀_neg` |
| Invariance par similitude et par réindexation | `BlockDiagonalization.lean` | `isHurwitz_conj_iff`, `isHurwitz_reindex_iff`, ainsi que les variantes `HasEigenvalueRePos` |
| Blocs diagonaux `diag(A, D)` | `BlockDiagonalization.lean` | `isHurwitz_fromBlocks_zero_iff`, `HasEigenvalueRePos.fromBlocks_left`/`_right` |
| Méthode indirecte, branche stable, sous **différentiabilité ponctuelle** (`HasFDerivAt f A x_eq`) | `LocalLinearization.lean` | `locallyExponentiallyStable_of_hasFDerivAt_of_isHurwitz` |
| Localisation : des champs égaux sur une boule donnent la même stabilité | `LocalLinearization.lean` | `stable_of_eq_on_ball`, `unstable_of_eq_on_ball` |
| Méthode indirecte, branche instable, sous régularité **`C¹` locale** (prolongement plateau) | `LocalLinearization.lean` | `unstable_of_contDiffOn_ball_of_hasEigenvalueRePos` |
| Chetaev (géométrique et exponentiel) pour un champ **continu et lipschitzien sur une boule** | `LocalChetaev.lean` | `unstable_of_geometric_chetaev_of_lipschitzOnWith`, `unstable_of_exponential_chetaev_of_lipschitzOnWith` |
| Méthode indirecte, branche instable, sous **différentiabilité ponctuelle** et lipschitzianité locale | `LocalChetaev.lean` | `unstable_of_hasFDerivAt_of_hasEigenvalueRePos` |
| Unicité sur `[a, b]` des courbes intégrales d'un champ autonome **localement** lipschitzien (espace propre) | `ODEUniqueness.lean` | `eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz` |

### Troncature d'une solution de Carathéodory (`IWS/Core/Hybrid/ClampSolution.lean`)

Une solution sur `[a, b]`, seulement continue sur `[a, b]`, coïncide sur `[a, b]` avec une solution continue sur `ℝ` de même donnée initiale (`exists_continuous_eqOn_of_caratheodorySolutionOn_Icc`). Le lemme vaut pour tout champ et regroupe `clampIcc`, `continuous_clampIcc` et `solOn_congr`.

## Correspondance Annexe C ↔ Lean (en cours)

| Section du `.tex` | Fichier | Résultat principal |
|---|---|---|
| Invariance de `Δ` le long du flot (tout graphe, entrée uniforme) : le système sur `Δ` est le réseau de l'Annexe A à un nœud | `IWS/AnnexC/Homogeneous.lean` | `F_A_bundle_liftΔ`, `isCaratheodorySolutionOn_liftΔ`, `eqOn_liftΔ_of_caratheodorySolutionOn`, `inDelta_of_caratheodorySolutionOn` |
| Rétablissement de `Δ` après une cascade complète : `N` sauts élémentaires instantanés, puis `v⁺ = r_V v` et `p⁺ = r_P Θ` | `IWS/AnnexC/Cascade.lean` | `fullJumpStep_cascadePartial`, `cascade_of_homogeneous_threshold`, `inDelta_after_cascade` |
| Invariance de `Δ` sur un segment **seulement continu sur l'intervalle** (forme utilisée le long d'une exécution) | `IWS/AnnexC/HomogeneousSegment.lean` | `eqOn_liftΔ_of_caratheodorySolutionOn_continuousOn`, `inDelta_of_caratheodorySolutionOn_continuousOn` |
| **Invariance de `Δ` le long d'une exécution** (entrée uniforme, `x₀ ∈ Δ`) : pour tout `t` avec `(t, mN)` dans le domaine hybride, `state (mN) t ∈ Δ` ; la cascade qui suit chaque segment `mN` est instantanée. Les états intermédiaires de cascade (`mN + r`, `0 < r < N`) sont exclus | `IWS/AnnexC/DeltaExecution.lean` | `inDelta_of_segment`, `inDelta_period`, `inDelta_segStart_mul`, `segStart_succ_mul_eq`, `inDelta_of_mem_hybridDomain` |
| Raccord réseau → `field6` entre deux sauts (sans entrée) : la partie structurelle d'une solution du réseau issue de `Δ` est une trajectoire de `field6` | `IWS/AnnexC/Reduction.lean` | `structProj_F_A_bundle`, `isCaratheodorySolutionOn_structProj`, `isTrajectoryOn_field6_of_network` |
| Réduction exacte sur la diagonale `𝒟` : `field6 ∘ ιD = ιD ∘ field(c = √2)` | `Reduction.lean` | `field6_ιD`, `isTrajectoryOn_field6_ιD` |
| `field6` localement lipschitzien (origine comprise), unicité de ses trajectoires ; **`𝒟` invariant** (par l'échange et l'unicité, sans existence) et réciproque de C1d : une trajectoire issue de `𝒟` est `ιD ∘ ψ`, `ψ` trajectoire scalaire | `IWS/AnnexC/DiagonalInvariance.lean` | `locallyLipschitz_field6`, `eqOn_of_isTrajectoryOn_field6`, `swapFun_eq_self_iff`, `mem_range_ιD_of_isTrajectoryOn_field6`, `exists_scalar_of_isTrajectoryOn_field6` |
| Équilibres structurels (`d` quelconque) : `équilibre ⇔ v = 0 ∧ θ = k tanh h ∧ h = ζΛ(h) tanh h` | `IWS/AnnexC/Equilibria.lean` | `structural_F_A_bundle_eq_zero_iff`, `isStructuralEquilibrium_iff` |
| Amplitude commune des composantes actives, et son équation `x = ζΛ tanh x` | `Equilibria.lean` | `abs_eq_abs_of_isStructuralEquilibrium`, `amplitude_eq_of_isStructuralEquilibrium`, `Real.strictMonoOn_xOverTanh` |
| Extinction structurelle : `ζ(1+λ) ≤ 1` ⇒ l'origine est le seul équilibre | `Equilibria.lean` | `eq_zero_of_isStructuralEquilibrium` |
| **Extinction dynamique globale** pour `λ = 0`, `ζ < 1` : toute trajectoire `(h, v, θ) → 0` (Lyapunov, compact invariant, troncature, LaSalle, filtre stable) | `IWS/AnnexC/GlobalExtinction.lean` | `lie_Vext`, `isForwardInvariant_OmegaSet`, `tendsto_hv_zero`, `tendsto_zero_of_stable_filter`, `tendsto_zero_of_lam_zero` |
| Seuil `τ_ign` de la raideur effective `m(r) - ζ` ; `τ_ign = 1/√7` aux paramètres de référence | `Equilibria.lean` | `mpar_eq_zeta_iff`, `mpar_tauIgn`, `zeta_lt_mpar_of_lt_tauIgn`, `mpar_lt_zeta_of_tauIgn_lt`, `tauIgn_reference` |
| Pression et « puits » : l'origine est un vrai équilibre hybride ; un équilibre structurel actif est un **régime hybride périodique** (flot de durée `Δ_p`, puis cascade, puis retour exact) | `IWS/AnnexC/PressureWell.lean` | `F_A_bundle_liftΔ_zero`, `eqOn_network_wellTraj`, `wellReturn`, `wellStep`, `well_periodic` |
| Système scalaire `(x, v, ϑ)` (`d = 1` si `c = 1`, réduction sur `𝒟` si `c = √2`, forçage `u`) | `IWS/AnnexC/ScalarSystem.lean` | `field`, `fieldPlus`, `jac`, `hasFDerivAt_fieldPlus` |
| Stabilité locale de l'origine (`ζ < 1`) | `ScalarSystem.lean` | `locallyExponentiallyStable_origin` |
| Instabilité de l'origine (`ζ > 1`) | `ScalarSystem.lean` | `unstable_origin` |
| Stabilité d'un équilibre en dimension un : coefficients `a₂, a₁, a₀` | `ScalarSystem.lean` | `charCoeffs_jac_equilibrium` |
| Routh–Hurwitz ⇒ stabilité ; `a₀ < 0` ⇒ instabilité (équilibre tel que `ϑ* > 0`) | `ScalarSystem.lean` | `locallyExponentiallyStable_equilibrium_of_routhHurwitz`, `unstable_equilibrium_of_charCoeff₀_neg` |
| Système sur `Δ` en `d = 2` (`ℝ⁶`), identique au champ de l'Annexe A (`Gamma`, `Mmat`) | `IWS/AnnexC/PlanarSystem.lean` | `field6`, `field6_velocity_eq_annexA`, `hasFDerivAt_field6` |
| Terme constant et pente de branche : `a₀ = β G'(x*)`, pour tout `c` et tout `u` ; `G'(x*) < 0` ⇒ instable | `IWS/AnnexC/BranchSlope.lean` | `charCoeff₀_jac_eq_beta_mul_deriv`, `isEquilibrium_iff_Gfun_eq_zero`, `unstable_of_deriv_Gfun_neg` |
| Points d'axe : `J = diag(J∥, J⊥)`, instabilité transverse si `a₀,⊥ = β(1-ζ) - αb⊥ < 0` | `PlanarSystem.lean` | `reindex_jac6_axisPt`, `unstable_axisPt_of_transverse`, `…_of_longitudinal`, `locallyExponentiallyStable_axisPt` |
| Points à deux composantes actives : `J ∼ diag(J₊, J₋)` dans la base `(e₊, e₋)` | `PlanarSystem.lean` | `reindex_conj_jac6_diagPt`, `locallyExponentiallyStable_diagPt`, `unstable_diagPt_of_longitudinal`, `…_of_disagreement` |
| Symétries de `field6` (changements de signe, échange des composantes) et transport de la stabilité : les quatre points `(±x, ±x)`, et les quatre points d'axe | `IWS/AnnexC/Symmetry.lean` | `field6_signFlip`, `field6_swap`, `stability_iff_of_equivariant`, `locallyExponentiallyStable_diagPt_signs`, `stability_axisPt_images` |
| Dérivée de `tanh` (absente de Mathlib) | `IWS/Analysis/Tanh.lean` | `Real.hasDerivAt_tanh`, `Real.contDiff_tanh` |

Les racines numériques (`[PROP-NUM]`) ne sont pas certifiées. Les équations d'équilibre et les
signes des coefficients figurent en hypothèses des théorèmes.

## Dépendances logiques du théorème final

Vérifié le 26 novembre 2026 (Lean `v4.36.0`, mathlib `v4.36.0`), avec `lake build` réussi.
L'audit complet (`scripts/AuditAxioms.lean`, sortie dans `audits/`) couvre les 706 théorèmes
des modules `IWS.*` (438 pour l'Annexe A, 14 pour l'interopérabilité, 21 pour l'analyse spectrale, 12 pour la linéarisation et Chetaev locaux, 2 pour l'unicité et la troncature génériques, 219 pour l'Annexe C, `tanh` compris) : axiomes `{propext, Classical.choice, Quot.sound}`, aucun `sorryAx`.
La version certifiée précédente (Lean `v4.33.1`) est conservée sous le tag
`annex-a-certified-v4.33.1`, avec le même résultat d'audit (438 théorèmes).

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

## Migration Lean 4.33.1 → 4.36.0 (26 novembre 2026)

La migration a été faite sur la branche `experiment/leanforcontrol`. Aucun énoncé, aucune
définition et aucune hypothèse n'ont été modifiés. Seules quatre preuves ont été adaptées :

| Fichier | Cause | Adaptation |
|---|---|---|
| `IWS/Vendor/Caratheodory/Picard.lean` (×2) | `Set.Subset.eventuallyLE` n'existe plus | `Filter.EventuallySubset.of_subset` |
| `IWS/Core/VectorFieldBundle.lean` | signature de `measurable_pi_lambda` modifiée | `measurable_pi_iff.mpr` |
| `IWS/Core/NonExplosion/DiniBounds.lean` | dépassement de `whnf` (`tau_eq_variationOfConstants`) | `set_option maxHeartbeats 800000 in` |
| `IWS/Core/NonExplosion/FiniteHorizonExistence.lean` | dépassement de `whnf` (`tau_eq_variationOfConstants_on`) | `set_option maxHeartbeats 800000 in` |

**Dette de performance (non mathématique).** Les deux dépassements portent sur le même
raisonnement de variation de la constante, dans sa version globale puis locale. Cela suggère
une cause commune d'élaboration ou de réduction, plutôt qu'une difficulté de preuve. La
validité logique n'est pas en cause, l'audit axiomatique étant inchangé. La cause n'a pas
encore été identifiée.
