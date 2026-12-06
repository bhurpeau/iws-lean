# IWS

Formalisation en Lean 4 / mathlib des annexes mathématiques d'IWS (*Inner World System*),
en suivant pas à pas la dérivation des sources `.tex` (`tex/`), sans raccourci. Trois annexes
sont certifiées :

- **Annexe A** : bien-posé du système hybride (existence et unicité des exécutions de
  Carathéodory, absence d'explosion et de Zénon). Tag `annex-a-certified-v4.33.1`.
- **Annexe C** : réductions exactes (invariance de `Δ` et de `𝒟`, cascades), équilibres
  structurels, stabilité locale, extinction globale, puits, réduction modale à graphe figé.
  Tag `annex-c-certified-v4.36.0`.
- **Annexe D** : système réduit forcé, seuil `g_c`, naissance transcritique de la branche
  résistante, condition spectrale de Hopf, couplage mutuel, seuil de compétition,
  appropriation.

L'**Annexe G** (histoires, observation et quotients) :
- **cadre abstrait** (étapes G1 à G9) : certifié (G11a), tag `annex-g-abstract-certified-v4.36.0` ;
  voir la section « Correspondance Annexe G ↔ Lean » ;
- **instanciation scalaire** sur le système réduit forcé de D (G10a, jalons P1a à P3) : formalisée
  et validée ; certification concrète (G11b) validée, tag `annex-g-scalar-instance-certified-v4.36.0`
  (posé après les contrôles sur `main`) ; voir la section « Instanciation scalaire de l'Annexe G ↔
  Lean ».

Le **programme H–K** (annexes H, I, J, K ; couche abstraite) : formalisé et validé jalon par
jalon (HK1a à HK4) ; certification HK5 validée, tag
`annex-hijk-abstract-certified-v4.36.0` (posé après les contrôles sur `main`) ; voir la section « Programme H–K ↔ Lean ».

L'**Annexe L** (séparabilité ultramétrique ; couche abstraite) : formalisée et validée jalon par
jalon (L1 à L3) ; certification L4 validée, tag `annex-l-abstract-certified-v4.36.0` (posé
après les contrôles sur `main`) ; voir la section « Annexe L ↔ Lean ».

L'**Annexe B** (bornitude énergétique conditionnelle) : formalisée et validée jalon par jalon
(B1 à B3b) ; certification B4 validée, tag `annex-b-certified-v4.36.0` (posé après les contrôles
sur `main`) ; voir la section « Annexe B ↔ Lean ».

L'**Annexe E** (interfaces réduites R1 et R2) : formalisée et validée jalon par jalon (E1 à
E3b) ; certification E4 validée, tag `annex-e-reduced-interfaces-certified-v4.36.0` (posé
après les contrôles sur `main`) ; voir la section « Annexe E ↔ Lean ».

Les tables de correspondance ci-dessous relient chaque section du manuscrit aux fichiers et
théorèmes Lean. Elles distinguent les résultats démontrés des résultats numériques
(`[PROP-NUM]`), qui ne sont pas certifiés.

## Sources `tex/` et manuscrit harmonisé (note du 1er décembre 2026)

Note documentaire. Elle ne modifie aucun énoncé, aucune définition ni aucune preuve, et
n'étend pas le périmètre certifié.

- **Rôle historique des copies `tex/`.** Les annexes A à L de `tex/` (ajoutées le
  23 septembre 2026, commit `4bebae9`) sont l'instantané du manuscrit sur lequel la
  formalisation a été conduite et certifiée. Les tables de correspondance ci-dessous renvoient
  à leurs sections. Elles sont conservées telles quelles et ne sont pas synchronisées avec le
  manuscrit actuel : les remplacer romprait la traçabilité de la certification. Elles n'ont pas
  d'équivalent versionné dans le dépôt IWS, dont l'historique commence le 27 novembre 2026, et
  diffèrent de son état de référence `g0-baseline` (`c74fa04`).
- **Référence de certification.** Les résultats certifiés sont ceux du commit `e9fb1a6`
  (tag `annex-d-certified-v4.36.0`), qui reste la référence de la certification historique.
- **Raccord avec le manuscrit harmonisé.** L'harmonisation notationnelle G0 du dépôt IWS
  (branche `harmonisation/g0`) a établi le tableau `notations/lean_crosswalk.csv`, qui relie
  chaque objet du manuscrit harmonisé (notation, site) aux déclarations Lean de ce dépôt, avec
  un statut (établie, conditionnelle, non formalisée, indéterminée) et un écart (aucun, notation
  seule, différence de portée, divergence scientifique potentielle). Il a été établi à l'état IWS
  `23acd16` contre le commit `e9fb1a6` ; une colonne `resolution` y signale les écarts résolus
  depuis dans le manuscrit. Pour retrouver un site du manuscrit harmonisé, se reporter à ce
  tableau plutôt qu'aux numéros de ligne des copies `tex/`.
- **Actualisation du raccord (G0.9, 1er décembre 2026).** Le tableau historique est conservé.
  Les sites qu'il cite sont recalculés dans le manuscrit harmonisé courant par
  `audits/G0/G0_09_controls/lean_sites_check.py` (dépôt IWS ; sortie `lean_sites_final.csv`) :
  les labels cités y sont tous présents, et les plages de lignes y sont reportées. Les
  actualisations documentaires de ce dépôt sont faites sur des branches dédiées
  (`g0.8-d/documentation`, puis `g0.9/documentation`), sans modifier `main` ni le tag de
  certification.

## Sources externes

Ce dépôt vendore (copie dans son propre arbre) deux morceaux de mathématiques formalisées
qui ne sont pas — ou pas encore — dans mathlib, plutôt que de les redémontrer de zéro.
Les fichiers concernés portent chacun leur propre en-tête de provenance ; ce qui suit en est
le résumé.

### Sherman-Morrison (`IWS/Vendor/ShermanMorrison.lean`)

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
trajectoire hybride (Annexe A, « Existence et unicité locale »). L'adaptation restreinte en
boule, qui combine ce matériel avec le motif de restriction en boule de `IsPicardLindelof` de
mathlib, est achevée dans `IWS/Core/CaratheodoryPicardLindelof.lean` : opérateur de Picard
`next`, contraction d'un itéré, point fixe unique et existence-unicité locale
(`exists_eq_forall_mem_Icc_eq_caratheodoryPicard`, `eqOn_of_isCaratheodorySolutionOn`).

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
Chetaev, LaSalle, équations de Lyapunov matricielles. Utilisée pour les Annexes C et D
(stabilité des équilibres des systèmes réduits). Elle est requise dans `lakefile.toml`, épinglée, et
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
| Réciproque de Routh–Hurwitz cubique (par racine réelle et facteur quadratique) ; équivalence `IsHurwitz A ⇔ (c₂ > 0, c₀ > 0, c₂c₁ > c₀)` en `3 × 3` | `RouthHurwitzConverse.lean` | `routhHurwitz_of_cubic_roots_re_neg`, `isHurwitz_fin_three_iff_routhHurwitz` |
| Frontière `a₂a₁ = a₀` : `p(s) = (s + a₂)(s² + a₁)`, racine `i√a₁`, perte du caractère Hurwitz (énoncé spectral, **pas** un théorème de Hopf) | `RouthHurwitzConverse.lean` | `cubic_eq_of_boundary`, `cubic_root_I_sqrt_of_boundary`, `not_isHurwitz_of_boundary` |
| Matrices compagnes `2 × 2` : Hurwitz si `g, a > 0` ; valeur propre réelle `> 0` si `a < 0` | `Companion2.lean` | `isHurwitz_companion2`, `hasEigenvalueRePos_companion2` |
| Spectre réel d'une matrice symétrique réelle, et par similitude | `SymmetricSpectrum.lean` | `im_eq_zero_of_eigenpair_of_transpose_eq`, `im_eq_zero_of_eigenpair_of_conj_symm` |
| Unicité sur `[a, b]` des courbes intégrales d'un champ autonome **localement** lipschitzien (espace propre) | `ODEUniqueness.lean` | `eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz` |
| Lemme de la moyenne en grand O : `f(x₀) = 0`, `f' = O((x - x₀)ⁿ)` ⇒ `f = O((x - x₀)ⁿ⁺¹)` (Mathlib n'a que la version petit o) | `TaylorBigO.lean` | `isBigO_pow_succ_of_hasDerivAt` |

### Troncature d'une solution de Carathéodory (`IWS/Core/Hybrid/ClampSolution.lean`)

Une solution sur `[a, b]`, seulement continue sur `[a, b]`, coïncide sur `[a, b]` avec une solution continue sur `ℝ` de même donnée initiale (`exists_continuous_eqOn_of_caratheodorySolutionOn_Icc`). Le lemme vaut pour tout champ et regroupe `clampIcc`, `continuous_clampIcc` et `solOn_congr`.

## Correspondance Annexe C ↔ Lean

Statuts : **D** démontré tel quel ; **D⁺** démontré sous une hypothèse supplémentaire, signalée ;
**P** démontré pour une partie de l'énoncé ; **N** non formalisé (numérique `[PROP-NUM]` ou
approximation).

| Section du manuscrit (`tex/IWS_ANNEXE_C.tex`) | Statut | Fichier(s) | Résultats principaux |
|---|---|---|---|
| Invariance de `Δ` le long des flots, `prop:C-invariance-flot-delta` (tout graphe, entrée uniforme) | D | `Homogeneous.lean`, `HomogeneousSegment.lean` | `eqOn_liftΔ_of_caratheodorySolutionOn`, `inDelta_of_caratheodorySolutionOn`, variantes `…_continuousOn` |
| Effet d'une cascade Kairos, `prop:C-invariance-cascade-delta` | D | `Cascade.lean` | `cascade_of_homogeneous_threshold`, `inDelta_after_cascade` |
| Enchaînement flot + cascade le long d'une exécution : `state (mN) t ∈ Δ` sur le domaine hybride, cascades instantanées (états intermédiaires exclus) | D | `DeltaExecution.lean` | `inDelta_period`, `inDelta_segStart_mul`, `segStart_succ_mul_eq`, `inDelta_of_mem_hybridDomain` |
| Système réduit sur `Δ` ; raccord réseau → `field6` (`d = 2`) et réseau → `fExt` (`d` quelconque, `λ = 0`), entre deux sauts | D | `Reduction.lean`, `NetworkExtinction.lean` | `structProj_F_A_bundle`, `isTrajectoryOn_field6_of_network`, `structProjD_F_A_bundle`, `isTrajectoryOn_fExt_of_network`, `…_Ici` |
| Équilibres structurels, `prop:C-equilibres-structurels` : `v = 0`, `θ = k tanh h`, composantes dans `{0, ±x_q}`, `x = ζ Λ_q(x) tanh x` | D | `Equilibria.lean`, `FrozenTrace.lean` | `isStructuralEquilibrium_iff`, `abs_eq_abs_of_isStructuralEquilibrium`, `mem_zero_pm_of_isStructuralEquilibrium`, `norm_blockTanh_sq_of_isStructuralEquilibrium`, `amplitude_eq_LambdaQ` |
| Développement près de l'origine (`x_{u,q}` approché) | N | — | approximation locale, non revendiquée comme théorème par le manuscrit |
| Extinction structurelle, `prop:C-extinction-structurelle` (`ζ(1+λ) ≤ 1`, tout `ζ`) | D | `Equilibria.lean` | `eq_zero_of_isStructuralEquilibrium_of_mul_le_one` ; version historique sous `ζ ≥ 0` : `eq_zero_of_isStructuralEquilibrium` |
| Stabilité locale de l'origine (`ζ < 1` stable, `ζ > 1` instable) | D | `ScalarSystem.lean`, `PlanarSystem.lean` | `locallyExponentiallyStable_origin`, `unstable_origin` |
| Seuil de trace `τ_ign` ; bloc `2 × 2` à trace gelée : Hurwitz sous le seuil, valeur propre `> 0` au-delà, aucun seuil si `ζ(1+λ) ≤ 1` (énoncés à `r` fixé, **pas** une bifurcation du système complet) | D | `Equilibria.lean`, `FrozenTrace.lean` | `mpar_tauIgn`, `tauIgn_reference`, `isHurwitz_frozenBlock_of_lt_tauIgn`, `hasEigenvalueRePos_frozenBlock_of_tauIgn_lt`, `isHurwitz_frozenBlock_of_no_threshold` |
| Extinction globale pour `λ = 0`, `ζ < 1` (Lyapunov, LaSalle, filtre stable) ; transport au flot homogène du réseau | D | `GlobalExtinction.lean`, `NetworkExtinction.lean` | `tendsto_zero_of_lam_zero_of_zeta_lt_one`, `tendsto_hv_zero_of_zeta_lt_one`, `tendsto_zero_of_network_of_zeta_lt_one`, `Vext_lower_max` ; versions historiques sous `ζ ≥ 0` : `tendsto_zero_of_lam_zero`, `tendsto_zero_of_network` |
| Stabilité d'un équilibre en dimension un : coefficients, Routh–Hurwitz, `a₀ = βG'(x*)` ; `G'(x*) < 0` ⇒ instable | D (`ϑ* ≠ 0` sans forçage ; `ϑ* > 0` avec forçage) | `ScalarSystem.lean`, `BranchSlope.lean`, `ScalarSymmetry.lean` | `charCoeffs_jac_equilibrium`, `locallyExponentiallyStable_equilibrium_of_routhHurwitz` (et `…_of_neg`), `charCoeff₀_jac_eq_beta_mul_deriv`, `unstable_of_deriv_Gfun_neg_of_ne`, `unstable_of_deriv_Gfun_neg_of_x_ne` |
| Classification en dimension deux ; points d'axe non attractifs | D | `PlanarSystem.lean`, `Symmetry.lean` | `reindex_jac6_axisPt`, `unstable_axisPt_of_transverse`, `stability_axisPt_images` |
| Points à deux composantes actives : `J ∼ diag(J₊, J₋)`, symétries de signe | D | `PlanarSystem.lean`, `Symmetry.lean` | `reindex_conj_jac6_diagPt`, `locallyExponentiallyStable_diagPt`, `unstable_diagPt_of_disagreement`, `locallyExponentiallyStable_diagPt_signs` |
| Paysage autonome aux paramètres de référence (racines, spectres) | N (`[PROP-NUM]`) | — | les signes des coefficients figurent en hypothèses des théorèmes |
| Pression et sens du mot « puits » : régime **périodique en état** (le graphe n'est pas périodique), infinité de sauts, sans accumulation | D | `PressureWell.lean`, `WellIteration.lean` | `well_periodic`, `well_iterate`, `isCaratheodoryStep_of_well`, `tendsto_segStart_well` |
| Réduction scalaire du Livre II sur `𝒟` (`c = √2`) ; invariance de `𝒟` et réciproque | D (sans forçage) | `Reduction.lean`, `DiagonalInvariance.lean` | `field6_ιD`, `isTrajectoryOn_field6_ιD`, `locallyLipschitz_field6`, `mem_range_ιD_of_isTrajectoryOn_field6`, `exists_scalar_of_isTrajectoryOn_field6` |
| Portée pour le réseau complet : réduction modale à graphe figé, `J(ρ)`, modes `ρ` réels (flot continu seulement) | D | `ModalReduction.lean` | `hasDerivAt_nodeStruct_modal`, `transpose_degSqrt_mul_normalizedAdjacencyMatrix`, `im_eq_zero_of_eigenpair_normalizedAdjacencyMatrix` |
| Décroissance numérique des modes transverses ; stabilité hybride transverse | N | — | hors périmètre (manuscrit : « non démontré ici ») |

**Clôture.** La formalisation analytique de l'Annexe C est close : toutes les sections
analytiques ont le statut D, sous les hypothèses du manuscrit. Ce qui n'est pas formalisé relève
du numérique (`[PROP-NUM]`), d'une approximation locale, ou de ce que le manuscrit déclare
lui-même non démontré (stabilité hybride transverse, bassins, états mixtes du réseau complet).

**Limites de périmètre conservées.**
* Entrée uniforme pour l'invariance de `Δ`.
* Raccord avec `field6` et `fExt` pendant le flot seulement.
* Symétries énoncées en `d = 2`.
* Restriction `ϑ* > 0` en présence de forçage, qui concerne l'Annexe D.
* Les équations d'équilibre et les signes des coefficients sont des hypothèses : les racines
  numériques (`[PROP-NUM]`) ne sont pas certifiées.
* Dérivée de `tanh` (absente de Mathlib) : `IWS/Analysis/Tanh.lean`.

## Correspondance Annexe D ↔ Lean

L'Annexe D est formalisée au niveau du **système réduit forcé**, comme dans le manuscrit. C'est
le système scalaire `field` de l'Annexe C avec `c = √2` et `u = g w`. Le forçage agit sur la
trace, alors que l'entrée `uᵢ` de l'Annexe A agit sur la vitesse : aucun raccord avec le réseau
de l'Annexe A n'est revendiqué pour ce forçage. Le couplage mutuel (D8a) repose sur un modèle à
deux copies **défini ici**, conforme au texte.

Statuts : **D** démontré ; **P** démontré pour une partie de l'énoncé ; **N** non formalisé
(numérique `[PROP-NUM]` ou construction approchée).

| Section du manuscrit (`tex/IWS_ANNEXE_D.tex`) | Statut | Fichier(s) | Résultats principaux |
|---|---|---|---|
| Système réduit forcé (D0) | D | `IWS/AnnexD/ForcedSystem.lean` | `forcedParams`, `locallyLipschitz_field`, `eqOn_of_isTrajectoryOn_field` |
| Le repos exact reste invariant, `prop:D-repos-invariant`, pour toute intensité `g` ; la trace converge vers `gw/β` (D1) | D | `IWS/AnnexD/RestInvariance.lean` | `eq_restState_of_isTrajectoryOn`, `isForwardInvariant_rest`, `tendsto_rest` |
| Perte de stabilité du repos : `g_c = βτ_ign/(√2 w)`, `r₀(g) < τ_ign ⇔ g < g_c` ; repos **localement exponentiellement stable** pour `0 ≤ g < g_c`, **instable** pour `g > g_c` (dynamique non linéaire ; `1/(1+λ) < ζ < 1`, `β, w > 0`, `γ₀ > 0`) (D2) | D | `IWS/AnnexD/RestStability.lean` | `gCrit`, `r0_lt_tauIgn_iff`, `locallyExponentiallyStable_rest_of_lt_gc`, `unstable_rest_of_gc_lt` |
| Fonction `tanhc = tanh x/x` prolongée par 1 : analytique, `C^∞`, paire, `tanhc'(0) = 0`, `tanhc''(0) = -2/3` (D5a) | D | `IWS/Analysis/Tanhc.lean` | `Real.tanhc`, `Real.contDiff_tanhc`, `Real.mul_tanhc`, `Real.hasDerivAt_tanhc_zero`, `Real.hasDerivAt_deriv_tanhc_zero` |
| Branche résistante (théorème des fonctions implicites de Mathlib) : `G(g_c, 0) = 0`, `∂ₓG = m₁A ≠ 0`, branche `xRes` unique localement et `C^∞`, `xRes'(g_c) = -w/α`, `xRes < 0` pour `g > g_c`, `xRes > 0` pour `g < g_c` (D5b) ; près de `(g_c, 0)`, équilibre forcé ⇔ `x = 0` ou `x = xRes(g)` (D5c) | D | `IWS/AnnexD/ResistantBranch.lean` | `Gres`, `Gfun_forced_eq`, `Gres_crit`, `xRes`, `eventually_Gres_eq_zero_iff`, `contDiffAt_xRes`, `hasDerivAt_xRes`, `xRes_neg_of_gt`, `xRes_pos_of_lt`, `eventually_equilibrium_iff` |
| **Naissance transcritique**, `prop:D-bifurcation-transcritique` : près de `(g_c, 0)`, équilibres = `{x = 0} ∪ {x = xRes(g)}`, croisement en `g_c` de pente `-w/α` ; pour `g < g_c` repos stable et branche (`xRes > 0`) instable, pour `g > g_c` repos instable et branche antiparallèle stable (`a₀ = β·xRes·∂ₓG`, écart RH `Γ_c²β + Γ_cβ² > 0` en `g_c`). Au sens de la structure locale des équilibres et de leur stabilité, sans variété centrale (D6) | D | `IWS/AnnexD/ExchangeStability.lean` | `unstable_branch_of_lt`, `locallyExponentiallyStable_branch_of_gt`, `transcritical_bifurcation` |
| Terme quadratique : annulation des termes en `m''` (`quad_cancel`, identité algébrique sous la seule hypothèse `A c₁ + B = 0`), forme close `c₂ = -ζc₁²/(3m₁A)` (`c2_eq_closed`, sous `α > 0`, `β > 0`, `GxCrit ≠ 0`) ; `c₂ > 0` sous `ζ > 0`, `w ≠ 0`, `α > 0`, `GxCrit < 0` (`c2_pos`) ; `xRes''(g_c) = 2c₂` (la norme de trace a une dérivée nulle en `g_c` le long de la branche) ; `xRes(g) = c₁δ + c₂δ² + O(δ³)` (D10). La valeur `0.3220` relève de `[PROP-NUM]` | D | `IWS/AnnexD/QuadraticTerm.lean`, `IWS/Analysis/TaylorBigO.lean` | `quad_cancel`, `c2_eq_closed`, `c2_pos`, `hasDerivAt_deriv_xRes`, `isLittleO_xRes`, `isBigO_xRes`, `isBigO_pow_succ_of_hasDerivAt` |
| La trace n'est pas épinglée au seuil : `m(r*) = ζ tanh x*/x*`, donc `m(r*) < ζ`, et `m(r*) = ζ - (ζ/3)x*² + O(x*⁴)` uniformément (`tanhc x = 1 - x²/3 + O(x⁴)`) (D4) | D | `IWS/AnnexD/ForcedBranch.lean`, `IWS/AnnexD/MarginalityExpansion.lean`, `IWS/Analysis/Tanhc.lean` | `mpar_eq_zeta_tanh_div`, `mpar_lt_zeta_of_equilibrium`, `Real.isBigO_tanhc`, `marginality_expansion` |
| Jacobien sur une branche forcée et signe des coefficients : `sech² x < tanh x/x` (`x ≠ 0`), `κ* > 0`, `b* < 0`, `a₂, a₁, a₀ > 0` sur la branche antiparallèle, `a₂a₁ - a₀ = Γ²β + Γβ² + Γκ + αb*s*` (D3) | D | `IWS/AnnexD/ForcedBranch.lean` | `sech_sq_lt_tanh_div`, `kappa_pos_of_equilibrium`, `charCoeffs_pos_of_resistant`, `routhHurwitz_gap_eq`, `locallyExponentiallyStable_of_resistant` |
| Condition de Hopf (algébrique) : si `a₂a₁ = a₀` et `a₁ > 0`, le spectre est exactement `{-a₂, ±i√a₁}`, `ω_H = √a₁`. Énoncé **spectral** : transversalité, coefficient de Lyapunov et orbites périodiques non traités (D7) | D | `IWS/Analysis/HopfSpectral.lean` | `boundary_roots_iff`, `hopf_spectral_condition`, `exists_eigenvector_I_omegaH` |
| Localisation numérique de la perte de stabilité (`g_H = 0.1285`, `ω_H ≃ 0.334`), transversalité de Hopf, premier coefficient de Lyapunov | N (`[PROP-NUM]`) | — | continuation numérique ; seule la condition spectrale est formalisée (D7) |
| Trois seuils de natures différentes : `g_c` (spectral, D2), `g_H` (condition `a₂a₁ = a₀`, D7), `g_ign` (frontière de bassin, dépendante du protocole et de la condition initiale) ; influence du protocole | N pour `g_ign` et les protocoles | — | `g_ign ≃ 0.0556` et la hiérarchie `g_c < g_ign < g_H` sont des observations numériques |
| Appropriation par les bassins, `def:D-appropriation`, et durée minimale `T*` (définitions relationnelles par les trajectoires, ω-limites de Mathlib, `T* ∈ ℝ≥0∞` avec `T* = +∞` si aucune durée ne convient) ; la notion d'attracteur reste une hypothèse (D9) | D (définitions) | `IWS/AnnexD/Appropriation.lean` | `IsExposure`, `HasAutonomousOmega`, `IsAppropriated`, `minExposure`, `minExposure_eq_top`, `minExposure_le`, `minExposure_lt_top_iff`, `not_appropriated_of_transient` |
| Trajectoire de charge, système linéaire non autonome, prédicteur `T*_lin`, comparaison avec la dynamique complète ; « prolonger l'exposition ne suffit pas toujours » | N (`[PROP-NUM]`) | — | construction approchée, statut numérique selon le manuscrit |
| Réductions exactes sous couplage mutuel (modèle à deux copies couplées par la trace, défini ici) : sous-espaces aligné `z_B = z_A` et antipodal `z_B = -z_A` (état complet) invariants, réduits exactement au système scalaire avec `α_eff = α ± g` ; `α_eff < 0` admis (D8a) | D | `IWS/AnnexD/MutualCoupling.lean` | `coupledField`, `coupledField_aligned`, `coupledField_antipodal`, `mem_aligned_of_isTrajectoryOn`, `mem_antipodal_of_isTrajectoryOn`, `isTrajectoryOn_aligned`, `isTrajectoryOn_antipodal` |
| Seuil de compétition : **correction du manuscrit**, le minimum `ζ_min(k)` n'existe pas toujours (pour `k = 0`, `Ψ_0 > 1` et l'infimum `1` n'est pas atteint). Avec `ζ_inf(k) = inf_{x>0} Ψ_k`, `ζ > ζ_inf` ⇒ amplitude active, `ζ < ζ_inf` ⇒ aucune, `ζ_inf < 1` ⇒ infimum atteint, donc pour `ζ < 1`, existence ⇔ `ζ ≥ ζ_inf(k)` ; `g_comp` numérique `[PROP-NUM]` (D8b) | D | `IWS/AnnexD/CompetitionThreshold.lean` | `psiComp`, `zetaInf`, `amplitude_eq_iff_psiComp`, `exists_amplitude_of_zetaInf_lt`, `not_exists_amplitude_of_lt_zetaInf`, `exists_psiComp_eq_zetaInf`, `exists_amplitude_iff`, `psiComp_zero_k_gt_one` |

**Écarts et corrections signalés.**
* Seuil de compétition : le manuscrit écrit `min_{x>0}` alors que ce minimum n'existe pas
  toujours. La formalisation utilise l'infimum `ζ_inf(k)` et démontre l'équivalence attendue
  dans le régime `ζ < 1`. *Actualisation (1er décembre 2026)* : constat historique, relatif à la
  copie `tex/` ; le manuscrit harmonisé emploie désormais `ζ_inf(k)` et l'énoncé d'existence
  de la formalisation (IWS, harmonisation G0.7, lot L5, commit `02edfd9`).
* Terme quadratique (D10) : la copie `tex/` présente l'annulation des contributions au
  numérateur de `c₂` comme approchée (« They almost cancel ») ; `quad_cancel` établit que les
  termes en `m''` s'annulent exactement, d'où la forme close `c₂ = -ζc₁²/(3m₁A)`
  (`c2_eq_closed`). *Actualisation (1er décembre 2026)* : le manuscrit harmonisé intègre cette
  annulation exacte et la forme close (IWS, G0.8, lot A15, commit `3bb8103`) ; la valeur
  `0.3220` reste `[PROP-NUM]`.
* « Transcritique » s'entend au sens de la structure locale des équilibres et de l'échange de
  stabilité linéarisée, sans variété centrale ni forme normale.
* Condition de Hopf : énoncé spectral uniquement (`hopf_spectral_condition`).

## Correspondance Annexe G ↔ Lean

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` du dépôt IWS au tag `iws-notations-v1.0`
(`6ec4905`). La table **exhaustive**, passage par passage, est dans
`docs/AnnexG/G11a_correspondance.md` ; le dossier de certification dans
`docs/AnnexG/G11a_certification.md` ; les rapports d'étape dans `docs/AnnexG/G1_rapport.md` à
`G9_rapport.md`.

Statuts : **H** certifié conformément au manuscrit ; **S1** certifié après correction S1 ;
**E** enrichissement nouveau ; **NC** énoncé historique non certifié (réfuté).

| Section du manuscrit | Statut | Fichier | Résultats principaux |
|---|---|---|---|
| Histoires, action chronologique, `eq:annexe-G-composition` | H | `Histories.lean` | `histMap`, `histMap_mul` |
| Classes admissibles, fermetures, `eq:annexe-G-quotient-gauche`, budgets | H | `Histories.lean` | `IsPrefixClosed`, `IsContinuationClosed`, `contClass`, `budget`, `isPrefixClosed_budget`, `cumulative` |
| Exécutions, `eq:annexe-G-concatenation-executions`, lectures, (O3) | H | `Executions.lean`, `Readouts.lean` | `ExecModel`, `SplitExec`, `terminalResponse`, `pathResponse`, `anchoredResponse`, `IsSuffixCompatible`, `Refines` |
| Équivalence et quotient, `eq:annexe-G-equivalence` | H | `Equivalence.lean` | `globalResponse`, `ObsEquiv`, `obsSetoid`, `ObsQuotient`, `obsMk_eq_iff` |
| `lem:G-transport-prefixe`, cas terminal | H | `PrefixTransport.lean` | `terminalResponse_transport`, `obsEquiv_transport_terminal` |
| `lem:G-transport-prefixe`, cas de chemin (clause d'ancrage) | S1 | `PrefixTransport.lean` | `AnchoredEquiv`, `anchoredEquiv_iff`, `obsEquiv_transport_path` ; portée : CE1 |
| `prop:G-congruence-nerode`, lecture terminale | H | `Nerode.lean` | `nerode_congruence_terminal` |
| `prop:G-congruence-nerode`, lecture de chemin, équivalence **ordinaire** | **NC** | `Nerode.lean` | réfuté par `CE2.not_congruence` |
| `prop:G-congruence-nerode`, lecture de chemin, équivalence **ancrée** | S1 | `Nerode.lean` | `nerode_congruence_anchored`, `obsEquiv_of_anchoredEquivAll` |
| Maximalité, caractérisation, coïncidence, projection, classe, stricte (E1 à E6) | E | `Nerode.lean` | `le_anchoredEquivAll_of_congruence`, `anchoredEquivAll_univ_iff`, `anchoredEquivAll_eq_iff`, `anchoredToObs`, `classCongruence_*`, `CE2.strict` |
| `prop:G-monotonie-observabilite` et ses deux cas particuliers | H | `Monotonicity.lean` | `obsEquiv_mono`, `obsSetoid_mono`, `obsSetoid_le_iff` |
| Système inverse, `eq:annexe-G-ordre-produit`, `eq:annexe-G-projection-quotients`, limite | H (+ E) | `InverseSystem.lean` | `ObsLevel`, `quotProj`, `levelProj_comp`, `ObsLimit`, `toLimit_eq_iff` |
| `prop:G-c-independance-quotient`, `eq:annexe-G-longueur-separation` | H (+ E) | `SeparationDepth.lean` | `sepDepth`, `sepDepth_eq_top_iff`, `exists_sepDepth_ne`, `exists_budget_quotient_depends` |
| `eq:annexe-G-resume-suffisant`, sens grossier | H (+ E) | `Summaries.lean` | `IsSufficientSummary`, `IsSufficientSummary.mono`, `summaryFactor` |

**Écart scientifique S1.** L'énoncé historique de `prop:G-congruence-nerode` pour une lecture de
chemin compatible au suffixe, avec l'équivalence ordinaire `∼_{𝔐,𝔯}`, est **faux en général**
(CE2). Il n'est pas présenté comme certifié. La correction proposée (équivalence ancrée) est dans
`docs/AnnexG/S1_proposition_correction.md`, et l'ensemble des propositions pour le manuscrit dans
`docs/AnnexG/G11a_propositions_manuscrit.md`. **Aucun manuscrit n'est modifié.**

**Hors formalisation.** Passages interprétatifs (encadré « Lecture effective », limite idéale),
obligations d'instanciation ((O2′), construction concrète de `Exec`, attracteur de référence),
quatre signalements documentaires ouverts (COL-RESP-03, R-G0-23, COL-EQ-01, R-G0-17) et réserves
de recherche : voir `G11a_correspondance.md`, § 15 à 17.

**Architecture et dépendances.** Couche dynamique : `Histories`, `Executions`, `Readouts`,
`PrefixTransport`, `Nerode`. Couche réponse : `Equivalence`, `Monotonicity`, `InverseSystem`,
`SeparationDepth`, `Summaries`. La couche réponse importe `Readouts` (pour `Refines`), qui
importe `Executions` : la dépendance de **modules** existe, mais l'audit G11a vérifie qu'aucune
constante de la couche réponse ne dépend **logiquement**, même transitivement, de la couche
dynamique.

**Audit (G11a).** `scripts/AuditAnnexG.lean`, sortie dans `audits/AuditAnnexG-lean-4.36.0.txt` :
242 déclarations source (et 111 constantes engendrées). Axiomes `{propext, Classical.choice,
Quot.sound}` seulement, aucun `sorryAx`, aucune déclaration `axiom`. `Classical.choice` intervient
dans 22 déclarations, pour des raisons documentées : bijection sur l'image (G3, G9) et `ℝ≥0∞` ou
double négation (G8).

## Instanciation scalaire de l'Annexe G ↔ Lean

Statut : G10a validé et clos ; certification G11b validée (tag
`annex-g-scalar-instance-certified-v4.36.0`). Dossier :
`docs/AnnexG/G11b_certification.md` ; table des obligations : `docs/AnnexG/G11b_correspondance.md`
; propositions : `docs/AnnexG/G11b_propositions.md` ; rapports d'étape :
`docs/AnnexG/G10a_faisabilite.md` et `G10a_P1a_rapport.md` à `G10a_P3_rapport.md`.

Les obligations O1 à O13 sont celles du tableau de faisabilité ; elles ne sont **pas** les
conditions (O1) à (O4) du manuscrit. Hypothèse commune : `0 ≤ λ`.

| Jalon | Fichiers | Résultats principaux | Hypothèses supplémentaires |
|---|---|---|---|
| P1a, existence à horizon fini (O5a, O5c) | `Analysis/ODEExistence.lean`, `ScalarInstance/Existence.lean` | `exists_isIntegralCurveOn_field`, `existsUnique_isIntegralCurveOn_field` | — |
| P1b, transitions et exécutions (O2–O4, O7, O8, O11) | `ScalarInstance/Transitions.lean`, `ExecutionModel.lean`, `Exposure.lean` | `Episode`, `Phi`, `execModel`, `RunValid`, `isExposure_iff_eq_Phi` | — |
| P2a, existence globale et cocycle (O5d, O6) | `Analysis/ODEGlobal.lean`, `ScalarInstance/GlobalFlow.lean`, `Cocycle.lean` | `existsUnique_isIntegralCurveOn_field_Ici`, `flow_add`, `Phi_act_add` | — |
| P2b, bassin, (O2′), appropriation (O9b, O9c, O10, O12) | `Analysis/OmegaLimitCurve.lean`, `ScalarInstance/Basin.lean` | `basin`, `existsUnique_hasAutonomousOmega`, `basin_Phi_delay`, `readout_Phi_delay_of_equilibrium`, `not_forall_readout_delay_eq`, `isAppropriated_abrupt_iff` | équilibres autonomes (régime suffisant) ; `β ≠ 0` pour le contre-exemple |
| P3, variété de repos (O13), illustration de G3 | `Analysis/OmegaLimitTendsto.lean`, `ScalarInstance/Rest.lean` | `Phi_mem_restManifold`, `histMap_mapsTo_restManifold`, `Phi_rest`, `hasAutonomousOmega_rest`, `obsEquiv_basin_rest`, `not_obsEquiv_trace_rest` | aucune pour l'invariance ; `β ≠ 0` (flot explicite) ; `β > 0` (convergence, ω-limite, bassin) |

**Portée.** Le flot est un semi-flot **algébrique** : ni continuité en l'état initial ou conjointe,
ni inversibilité, ni dissipation, ni convergence générale ne sont établies. La lecture du bassin
est relative à l'ensemble de référence déclaré ; la non-vacuité de cet ensemble n'est pas établie
en général, et il n'est pas qualifié d'attracteur. Aucun verdict effectif d'appropriation n'est
revendiqué. Exclus : G10b, protocoles temporels arbitraires, lectures de Kairos, caractérisation
des attracteurs et des bassins, réserves de recherche géométrique.

**Audit (G11b).** `scripts/AuditScalarCertification.lean`, sortie dans
`audits/AuditScalarCertification-lean-4.36.0.txt` : 178 déclarations écrites (dont 3 privées) et
130 constantes engendrées, soit 308 constantes. Axiomes `{propext, Classical.choice, Quot.sound}`
seulement, aucun `sorryAx`, aucune déclaration `axiom`. Aucun module extérieur n'importe un
module de l'instanciation. L'inventaire de l'audit abstrait rejoué est identique en contenu à
celui de G11a (`audits/CompareAbstractAudit-G11b-lean-4.36.0.txt`).

## Programme H–K ↔ Lean

Statut : HK1a à HK4 validés et clos ; certification HK5 validée (tag
`annex-hijk-abstract-certified-v4.36.0`). Dossier :
`docs/HIJK/HK5_certification.md` ; correspondance exhaustive : `docs/HIJK/HK5_correspondance.md` ;
propositions consolidées : `docs/HIJK/HK5_propositions.md` ; conception :
`docs/HIJK/HK0_conception.md` ; rapports d'étape `HK1a_rapport.md` à `HK4_rapport.md` et clôtures
`HK1_cloture.md` à `HK4_cloture.md`.

| Jalon | Fichiers | Objet |
|---|---|---|
| HK1a | `Analysis/SwitchLocalization.lean`, `RelativeFrontier.lean`, `FactorThroughProj.lean` | Bascules et leur localisation, frontières relatives et niveau zéro, factorisation par une projection |
| HK1b (annexe H) | `AnnexH/Framework.lean`, `SurvivingContent.lean`, `Threshold.lean`, `Toy.lean` | Réduction au contenu survivant, prédiction après préfixe, compression, équation de seuil corrigée (CN-H2) |
| HK2 (annexe I) | `AnnexI/Framework.lean`, `Nesting.lean`, `Switches.lean`, `Activity.lean`, `Toy.lean` | État lent aligné, emboîtement, localisation des bascules (CN-I6a), activité (CN-I-act), ablation |
| HK3a, HK3b (annexe J) | `AnnexJ/Cells.lean`, `Relative.lean`, `Toy.lean`, `Fold.lean`, `Transitions.lean`, `Examples.lean` | Cellules, couture, pli (CN-J4, CD-J2, CD-J6), transitions C/K/mixte, J7, J8 |
| HK4 (annexe K) | `AnnexHIJK/Trace.lean`, `AnnexK/Presentations.lean`, `AnnexK/Toy.lean` | Présentations plastique et figée : K4 **conditionnel** à la correspondance des exécutions, critère de la cinquième coordonnée, K7 ambiant et relatif |

**Portée.** Certification de la **couche abstraite** sous hypothèses déclarées ; ce n'est pas une
vérification du modèle canonique. K3 (identité dynamique des exécutions) n'est **pas** démontré :
`ExecCorrespond` est une hypothèse (OI-K1, OI-K2 ouvertes) ; R-G0-17 reste ouvert (« Interface
observationnelle résolue ; preuve dynamique ouverte »). Exclus : G10b, l'instanciation hybride
canonique, L, le volume II, l'extinction approchée, la superposition linéaire, le spectre minimal
des horloges, les résultats numériques, les réserves de recherche.

**Audit (HK5).** `scripts/AuditHKCertification.lean`, sortie dans
`audits/AuditHKCertification-lean-4.36.0.txt` : 314 déclarations écrites (aucune privée) et
183 constantes engendrées, soit 497 constantes ; 436 selon le critère des audits ciblés ; 300
théorèmes selon le critère de l'audit global. Axiomes `{propext, Classical.choice, Quot.sound}`
seulement, aucun `sorryAx`, aucune déclaration `axiom`. Aucun module antérieur au programme
n'importe un module H–K. Attribution des lemmes d'équation : `scripts/AuditHKAttribution.lean`.

## Annexe L ↔ Lean

Statut : L1 à L3 validés ; certification L4 validée (tag `annex-l-abstract-certified-v4.36.0`).
Dossier : `docs/AnnexL/L4_certification.md` ; correspondance exhaustive :
`docs/AnnexL/L4_correspondance.md` ; propositions consolidées : `docs/AnnexL/L4_propositions.md` ;
conception : `docs/AnnexL/L0_conception.md` ; rapports d'étape `L1_rapport.md` à `L3_rapport.md`.

| Jalon | Fichier | Objet |
|---|---|---|
| L1 | `AnnexL/Depth.lean` | Inégalité forte sans infimum atteint, budgets stricts, seuil de séparation, filtration, cas discret (CN-L-arbre) |
| L2 | `AnnexL/Geometry.lean` | Jauges, pseudo-ultramétrique `φ ∘ ℓ`, quotient métrique ultramétrique, boules = classes, dichotomie des boules, témoin de jauge à saut |
| L3 | `AnnexL/Invariance.lean`, `AnnexL/Toy.lean` | Invariance par conservation des réponses (injection isométrique), corollaire K **conditionnel**, résumés, monotonie, regraduation, critères déclarés ; témoins |

**Portée.** Couche abstraite, sous hypothèses déclarées. Le corollaire K est conditionnel à
`ExecCorrespond` et `ObsByExec` ; K3, OI-K1, OI-K2 et R-G0-17 restent ouverts. La géométrie est
canonique **relativement aux données déclarées** (PR-L-can) : le quotient dépend de `(𝔅, 𝔯)`, la
profondeur et la filtration aussi de `c`, la structure ultramétrique aussi de `φ` ; aucune
géométrie intrinsèque n'est revendiquée. Le triplet de l'exemple est reconstitué (PD-L-ex). Ne
sont revendiqués ni complétude, ni compacité, ni dimension, ni stratification, ni modération, ni
compatibilité avec les topologies de I et J, ni identification à un quotient de Nerode (S1, N5).
Exclus : G10b, l'instanciation hybride canonique, le volume II, la profondeur événementielle,
les arbres numériques, les réserves de recherche.

**Audit (L4).** `scripts/AuditLCertification.lean`, sortie dans
`audits/AuditLCertification-lean-4.36.0.txt` : 157 déclarations écrites (aucune privée) et
65 constantes engendrées, soit 222 constantes ; 189 selon le critère des audits ciblés ; 150
théorèmes selon le critère de l'audit global. Axiomes `{propext, Classical.choice, Quot.sound}`
seulement, aucun `sorryAx`, aucune déclaration `axiom`. Aucun module de G, de H–K ou des annexes
antérieures n'importe L.

## Annexe B ↔ Lean

Statut : B1 à B3b validés ; certification B4 validée (tag `annex-b-certified-v4.36.0`).
Dossier : `docs/AnnexB/B4_certification.md` ; correspondance exhaustive :
`docs/AnnexB/B4_correspondance.md` ; propositions consolidées : `docs/AnnexB/B4_propositions.md` ;
conception : `docs/AnnexB/B0_conception.md` ; rapports d'étape `B1_rapport.md` à `B3b_rapport.md`.

| Jalon | Fichier | Objet |
|---|---|---|
| B1 | `AnnexB/Constants.lean`, `AnnexB/Functionals.lean` | Constantes, `(S)` ⇔ ε admissible, fonctionnelles `E` et `ℒ`, équivalence, effet exact des sauts, dérivée formelle (CN-B-ζ) |
| B2 | `AnnexB/FlowEstimate.lean` | Estimation de flot effective sur les segments (entrée mesurable bornée), borne de trace sur le domaine hybride |
| B3a | `AnnexB/Dwell.lean` | Temps de séjour sans division, comptage conditionnel des sauts (PD-B-ν) |
| B3b | `AnnexB/Boundedness.lean` | Majorant affine, fenêtres, induction hybride non circulaire (PR-B-franch), `ℒ ≤ R̂` sur tout le domaine hybride (CN-B-ZR), bornes sur `H`, `V`, témoin conjoint |

**Portée.** **Bornitude** conditionnelle seulement, sous `(S)`, `0 ≤ ζ` et `(Z_R^♯)` corrigée
(ou `ZRwin`) ; ni convergence, ni stabilité asymptotique, ni attracteur. La bornitude dans le
régime principal `λ = 2` reste une **question ouverte** ; les déficits numériques et les
simulations ne sont pas formalisés. Témoin de non-vacuité pour `λ = 0` sans forçage seulement ;
rien pour `B > 0`. Exclus : optimisation des constantes, nouvelle fonctionnelle de Lyapunov, B5,
G10b, volume II, réserves de recherche.

**Audit (B4).** `scripts/AuditBCertification.lean`, sortie dans
`audits/AuditBCertification-lean-4.36.0.txt` : 252 déclarations écrites (aucune privée) et
198 constantes engendrées, soit 450 constantes ; 329 selon le critère des audits ciblés ; 252
théorèmes attribués à B selon le critère de l'audit global, dont 3 préexistants réattribués
(`F_A_H.eq_1`, `jumpNode.congr_simp`, `Mmat_apply.eq_1`), soit une contribution nette de 249.
Axiomes `{propext, Classical.choice, Quot.sound}` seulement, aucun `sorryAx`, aucune déclaration
`axiom`. Aucun module certifié n'importe B. Attribution : `scripts/AuditBEquations.lean`.

## Annexe E ↔ Lean

Statut : E1 à E3b validés ; certification E4 validée (tag
`annex-e-reduced-interfaces-certified-v4.36.0`). Dossier : `docs/AnnexE/E4_certification.md` ;
correspondance exhaustive : `docs/AnnexE/E4_correspondance.md` ; propositions consolidées :
`docs/AnnexE/E4_propositions.md` ; conception : `docs/AnnexE/E0_conception.md` ; rapports
d'étape `E1_rapport.md` à `E3b_rapport.md`.

| Jalon | Fichier | Objet |
|---|---|---|
| E1 | `AnnexE/Permeability.lean` | R1 : solution exacte, convergence, couplage effectif, transport quasi-statique du seuil et inaccessibilité stricte, fenêtre initiale, absence d'hystérésis propre |
| E1b | `AnnexE/R1Coupled.lean`, `Analysis/BlockTriangular.lean` | Transport dynamique local de `g_c` (E-E-R1dyn) et transport spectral de Hopf ; spectre des matrices triangulaires par blocs |
| E2a | `AnnexE/EventInterface.lean` | R2 au repos : solutions explicites, premier passage (`Δ` éventuellement absent), `g_K`, temps de séjour, application de retour, suite d'événements (E-E-seq) |
| E2b | `AnnexE/Cycle.lean` | Cycle à période donnée, carte de trace contractante, trace moyenne sous un cycle (`prop:E-trace-moyenne-R2`), bilan |
| E2c | `AnnexE/CycleExistence.lean` | Existence d'un cycle pour `g > g_K` (E-E-cyc), caractérisation exacte de `g_K` |
| E3a.1 | `Analysis/LinearImpulsive.lean` | Matrice fondamentale non autonome, Liouville, composition impulsive |
| E3a.2 | `Analysis/Schur2.lean` | Critère de Schur–Jury en dimension deux, décroissance (Gelfand), instabilité |
| E3b | `AnnexE/Monodromy.lean` | Monodromie du repos périodique réduit, déterminant (E-E-det, E-E-det-exact), Floquet, multiplicateurs critiques |

**Portée.** Existence du cycle de l'interface, sans unicité ni attractivité démontrées
(l'éventuelle multiplicité des cycles n'est pas exclue par les résultats démontrés) ; stabilité
de Floquet **linéaire** du repos périodique réduit, pour un cycle donné ; ni stabilité non
linéaire, ni saltation du noyau complet, ni franchissement spectral en `g`, ni monotonie du
rayon spectral, ni appropriation, ni ordre analytique des seuils. La contraction du
déterminant n'est pas une preuve de stabilité ; les multiplicateurs critiques ne constituent
pas un théorème de bifurcation. Valeurs numériques (`g_K = 0,03608`, `g_F = 0,0763`, …) non
formalisées ; l'approximation quasi-statique de `g_F` (`annexe-r2-quasi-statique`) est hors
périmètre, l'identité `θ_ign = τ_ign/√2` n'étant qu'un changement de variable exact.

**Audit (E4).** `scripts/AuditECertification.lean`, sortie dans
`audits/AuditECertification-lean-4.36.0.txt` : 346 déclarations écrites (dont 22 privées) et
215 constantes engendrées (122 internes), soit 561 constantes ; 417 selon le critère des
audits ciblés ; 318 théorèmes attribués à E selon le critère de l'audit global, sans
réattribution. Axiomes `{propext, Classical.choice, Quot.sound}` seulement, aucun `sorryAx`,
aucune déclaration `axiom`. Aucun module certifié n'importe E. Réutilisation générique
autorisée de `ODEExistence` (G10a) par `LinearImpulsive`, sans cycle ni dépendance inverse et
sans usage des constructions spécifiques de G (aucune constante `IWS.AnnexG.*`). LeanForControl :
audit complémentaire du module `Discrete.Schur`, nouvellement importé
(`scripts/AuditELeanForControl.lean`).

## Dépendances logiques du théorème final

Vérifié le 26 novembre 2026 (Lean `v4.36.0`, mathlib `v4.36.0`), avec `lake build` réussi.
L'audit complet (`scripts/AuditAxioms.lean`, sortie dans `audits/`) couvre les 905 théorèmes
des modules `IWS.*` (438 pour l'Annexe A, 14 pour l'interopérabilité, 35 pour l'analyse spectrale, 12 pour la linéarisation et Chetaev locaux, 2 pour l'unicité et la troncature génériques, 276 pour l'Annexe C, `tanh` compris, 128 pour l'Annexe D, `tanhc`, condition spectrale de Hopf et restes de Taylor en grand O compris) : axiomes `{propext, Classical.choice, Quot.sound}`, aucun `sorryAx`.
*Correction documentaire (1er décembre 2026)* : le sous-total de l'Annexe D indiquait 124 ; les
quatre théorèmes ajoutés au commit `e9fb1a6` (`isBigO_tanhc`, `isBigO_pow_succ_of_hasDerivAt`,
`marginality_expansion`, `isBigO_xRes`) n'y avaient pas été comptés. Le total de 905 est
inchangé et la ventilation somme désormais à 905 (438 + 14 + 35 + 12 + 2 + 276 + 128).
*Annexe G (2 décembre 2026, branche `annexe-g/formalisation`)* : après build intégral
reproductible, le même script audite 1131 théorèmes : les 905 précédents, inchangés, et 226 dans
`IWS.AnnexG` (critère du script : théorèmes non internes, lemmes engendrés compris). Axiomes
inchangés, aucun `sorryAx`. Le décompte par déclaration source (242) est donné par
`scripts/AuditAnnexG.lean`.
*Instanciation scalaire (4 décembre 2026, certification G11b)* : après build intégral propre (6694 tâches), le même script audite 1320 théorèmes :
905 hors G et 226 dans le cadre abstrait, inchangés, et 189 dans les douze modules de G10a (même
critère). Axiomes inchangés, aucun `sorryAx`. Le décompte par déclaration écrite (178) est donné
par `scripts/AuditScalarCertification.lean`.
*Programme H–K (4 décembre 2026, certification HK5)* : après build intégral propre (6740 tâches), le
même script audite 1620 théorèmes : les 1320 précédents, inchangés, et 300 dans les 21 modules
H–K (HK1a 25, HK1b 60, HK2 75, HK3a 51, HK3b 57, HK4 32, attribution effective ; même critère).
Axiomes inchangés, aucun `sorryAx`. Le décompte par déclaration écrite (314) est donné par
`scripts/AuditHKCertification.lean`.
*Annexe L (5 décembre 2026, certification L4)* : après build intégral propre (6750 tâches), le
même script audite 1770 théorèmes : les 1620 précédents, inchangés, et 150 dans les quatre
modules de L (L1 30, L2 49, L3 71). Axiomes inchangés, aucun `sorryAx`.
*Annexe B (5 décembre 2026, certification B4)* : après build intégral propre (6760 tâches), le
même script audite 2019 théorèmes : les 1770 précédents, inchangés en contenu, et 249 nouveaux.
Trois lemmes engendrés préexistants étant désormais attribués à B, 1767 sont attribués hors de B
et 252 aux cinq modules de B (B1 125, B2 36, B3a 26, B3b 65). Axiomes inchangés, aucun
`sorryAx`.
*Annexe E (6 décembre 2026, certification E4)* : après build intégral propre (6780 tâches),
le même script audite 2337 théorèmes : les 2019 précédents, inchangés en contenu et en
attribution, et 318 nouveaux, attribués aux neuf modules de E (E1 59, E1b 36, E2a 65, E2b 55,
E2c 15, E3a.1 33, E3a.2 10, E3b 45). Axiomes inchangés, aucun `sorryAx`.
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

## Refactorisation autorisée : extinction globale pour `ζ < 1` (26 novembre 2026)

Branche `refactor/extinction-zeta-lt-one`. L'hypothèse `ζ ≥ 0` de `tendsto_hv_zero` ne servait
qu'à la borne de coercivité `Vext_lower`, et non au mécanisme d'extinction. La preuve a donc été
réorganisée en trois niveaux, dans `IWS/AnnexC/GlobalExtinction.lean` :

1. **Coercivité** : `Vext_lower` (`ζ ≥ 0`) et `Vext_lower_max` (tout `ζ`, déplacée depuis
   `NetworkExtinction.lean`), complétées par `norm_le_coerciveRadius` et
   `isCompact_OmegaSet_of_coercive`.
2. **Cœur analytique** : le corps de l'ancienne preuve de `tendsto_hv_zero` devient le lemme privé
   `tendsto_hv_zero_of_coercive`. Il reçoit seulement `𝒱 ≥ ½‖v‖² + κ‖h‖²`, `κ > 0`. Seules les
   lignes qui bornaient `Ω` changent : `coerciveRadius` remplace `omegaRadius`. L'étape sur `θ`
   devient le lemme privé `tendsto_zero_of_tendsto_hv_zero`.
3. **Théorèmes publics** : `tendsto_hv_zero` et `tendsto_zero_of_lam_zero` gardent leur
   signature à l'identique et deviennent des corollaires. Les nouveaux théorèmes
   `tendsto_hv_zero_of_zeta_lt_one`, `tendsto_zero_of_lam_zero_of_zeta_lt_one` et
   `tendsto_zero_of_network_of_zeta_lt_one` ne supposent que `ζ < 1`.

Aucune définition n'est modifiée (`fExt`, `Vext`, `OmegaSet`, `omegaRadius`, ni le champ). Aucune
signature existante ne change. La machinerie de LaSalle n'est pas dupliquée. La compilation
intégrale est réussie, et l'audit ciblé des six théorèmes d'extinction figure dans
`audits/AuditAxioms-lean-4.36.0.txt`.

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
