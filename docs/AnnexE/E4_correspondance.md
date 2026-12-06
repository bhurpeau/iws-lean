# Annexe E — E4 : correspondance exhaustive manuscrit ↔ Lean

- **Date** : 6 décembre 2026.
- **Branche** : `annexe-e/e4`, issue de `annexe-e/e3b` = `3ef303f` (E3b validé).
- **Statut** : **validé** (message « Annexe E — Validation définitive de E4 et publication »),
  avec le reclassement de l'entrée 22 hors périmètre (§ 4, point 1).
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_E.tex`, dépôt IWS, tag `iws-notations-v1.0`. Le `HEAD`
  du dépôt IWS (`a129eb6`) a ce fichier identique au tag ; arbre propre. Les numéros de ligne
  renvoient à ce fichier.
- **Référence** : la table d'inventaire de `E0_conception.md` (27 entrées), arbitrée en E0 et
  amendée. Les écarts constatés avec cette table sont signalés au § 4.
- **Périmètre Lean** : les 9 modules de E, soit **346 déclarations écrites** (285 théorèmes dont
  22 privés, 56 définitions, 5 structures), inventoriées une à une au § 3. Les 4 `example` de
  `Schur2` ne sont pas des déclarations (§ 3.10).

## 1. Catégories

| Catégorie | Sens |
|---|---|
| **Certifié tel quel** | énoncé du manuscrit démontré sous ses hypothèses manifestes, sans précision nécessaire |
| **Conditionnel** | démontré sous une hypothèse explicite que le manuscrit suppose implicitement (cycle donné, période connue, paramètres non dégénérés) |
| **Précision** | démontré avec une précision définitionnelle (PD) ou rédactionnelle (PR) consignée dans `E4_propositions.md` ; aucune correction nécessaire |
| **Enrichissement** | énoncé au-delà de la lettre du manuscrit, retenu en E0 ou recensé à la validation d'un jalon |
| **Numérique** | valeur, tableau ou constat de simulation : **non formalisé** |
| **Hors périmètre** | interprétation, bassin, protocole, approximation, ou renvoi à F : non formalisé |

Une entrée peut relever de plusieurs catégories (par exemple une implication certifiée et des
valeurs numériques). Aucune entrée ne relève d'une **correction nécessaire** : il n'y en a aucune
dans l'annexe E.

## 2. Les 27 entrées de l'inventaire E0

| # | Lieu (label, lignes) | Catégorie | Déclarations Lean principales | Hypothèses exactes |
|---|---|---|---|---|
| 1 | `annexe-interfaces-objet`, 1–43 | Hors périmètre (INT) ; seule l'hypothèse `0 < w` est formalisée | champs `w_pos` de `R1Params.Hyp` et `R2Params.Hyp` | — |
| 2 | `annexe-r1-modele`, 47–90 | Certifié tel quel | `R1Params`, `R1Params.Hyp`, `field`, `IsSolution` ; écriture `q g w` : `coupledField`, `recv_coupledField`, `coupledField_q` | `ρ, η, w > 0` (`Hyp`) ; `g ≥ 0` ; `q₀ ∈ [0, 1]` en hypothèse locale |
| 3 | `annexe-r1-solution`, 92–162 | Certifié tel quel ; existence et unicité explicitées (enrichissement mineur) | `qSol`, `hasDerivAt_qSol`, `isSolution_qSol`, `eqOn_qSol_of_isSolution`, `abs_sub_qInf_of_isSolution`, `tendsto_of_isSolution`, `qSol_mem_Icc`, `mem_Icc_of_isSolution` | `Hyp`, `g ≥ 0` ; invariance : `q₀ ∈ [0, 1]`, `t ≥ 0` |
| 4 | `annexe-r1-couplage-effectif`, 164–211 | Certifié tel quel ; caractère **strict** du plafond explicité | `gEffInf_eq`, `hasDerivAt_gEffInf`, `strictMonoOn_gEffInf`, `gEffInf_lt_cap`, `tendsto_gEffInf_cap` | `Hyp`, `g ≥ 0` |
| 5 | `annexe-r1-transport-seuil`, 213–312, **`prop:E-transport-seuil-R1`** | Précision (PR-E-qs) ; transport strict conditionnel à `0 < g⋆⁰ < ρ/(ηw)` | `gEffInf_transported`, `gEffInf_eq_iff_eq_transported`, `gEffInf_lt_iff_lt_transported`, `lt_transported`, `gEffInf_lt_of_cap_le`, `inaccessible_limit_case` | voir § 2.1 |
| 6 | `annexe-r1-protection`, 314–379 | Certifié (implications) ; **enrichissement E-E-R1dyn** ; valeurs numériques non formalisées | `gEffInf_lt_of_cap_le`, `protection_resistant` (E1) ; `locallyExponentiallyStable_coupledRest*`, `unstable_coupledRest*`, `hopf_spectral_coupled_equilibrium` (E1b) | hypothèses exactes de D2, `g ↦ g_eff^∞(g)` ; `g_c⁰`, `g_H⁰` en données, non évalués |
| 7 | `annexe-r1-fenetre-initiale`, 381–455 | Certifié tel quel (PD-E-g **examinée puis retirée**) ; **E-E-int** : certification de la formule du manuscrit ; `0,0913` / `0,0863` numériques | `excess_eq`, `excess_pos_iff`, `pos_of_qInf_lt`, `excess_pos`, `integrableOn_excess`, `integral_excess` | `Hyp`, `g ≥ 0` ; positivité : `q₀ ≤ 1`, `q∞(g) < q₀` (d'où `g > 0`) |
| 8 | `annexe-r1-absence-hysteresis`, 457–476 | Précision (PR-E-hyst) : portée du sous-système `q` | `field_eq_zero_iff`, `noHysteresis` | `Hyp`, `g ≥ 0` |
| 9 | `annexe-r1-duree`, 478–504 | Numérique | — | — |
| 10 | `annexe-r2-modele`, 508–600 | Certifié (définitions du modèle réduit au repos) ; valeurs de référence numériques | `R2Params`, `R2Params.Hyp`, `IsSolution`, `jump_mem_Icc` ; trace : `R2Trace.flow`, `hasDerivAt_flow` (E2b), `hasDerivAt_theta` (E3b) | `Hyp` (`λ_χ, κ_χ, κ₃, Θ, w > 0`) ; `r_χ ∈ [0, 1]`, `r_P < 1` selon les énoncés |
| 11 | `annexe-r2-solution-chi`, 602–629 | Certifié tel quel ; unicité explicitée | `chiSol`, `hasDerivAt_chiSol`, `eqOn_sol_of_isSolution`, `tendsto_chiSol` | `Hyp` |
| 12 | `annexe-r2-solution-pression`, 631–730 | Certifié (deux cas) ; **précision PD-E-Δ** (`Δ` peut être absent) | `pSol_of_ne`, `pSol_of_eq`, `hasDerivAt_pSol`, `IsFirstPassage`, `firstPassage`, `firstPassage_eq_none_iff`, `firstPassage_eq_some_iff`, `isFirstPassage_unique` | `Hyp` ; cas limite `κ₃ = λ_χ` séparé |
| 13 | `annexe-r2-gk`, 732–804 | Certifié avec **précision PD-E-χ** (domaine `0 ≤ χ ≤ χ∞`, `p < Θ`) ; **E-E-seq** ; `0,03608` numérique | `pInf_eq`, `gK`, `pInf_eq_Theta_iff`, `Theta_lt_pInf_iff`, `exists_isFirstPassage`, `not_isFirstPassage_of_le_gK`, `exists_eventSequence` ; `exists_isCycle_iff` (E2c) | trois caractérisations, § 2.3 |
| 14 | `annexe-r2-retour-chi`, 806–865 | Précision (PD-E-Δ) : `𝓡_g` défini là où `Δ` est fini | `returnMap`, `returnMap_eq_some`, `returnMap_eq_none`, `returnMap_isSome`, `returnMap_mem_Icc` | `Hyp` ; domaine `[0, χ∞]` |
| 15 | `annexe-r2-cycle-fixe`, 867–964 | Formules certifiées (conditionnelles à `Δ`) ; **E-E-cyc** (existence) ; attractivité **numérique**, non formalisée | `chiStarMinus`, `chiStarPlus`, `isChargeClosure_iff_mul`, `eq_chiStarMinus_of_isChargeClosure`, `isCycle_iff`, `exists_isCycle`, `exists_isCycle_iff` | existence : `Hyp`, `r_χ ∈ [0, 1]`, `r_P < 1`, `g > g_K` ; **ni unicité ni attractivité** démontrées (l'éventuelle multiplicité n'est pas exclue) |
| 16 | `annexe-r2-retour-trace`, 966–1032 | Certifié tel quel ; convergence des itérés (enrichissement mineur) | `step_eq`, `factor_mem_Ioo`, `dist_step`, `thetaPlus`, `step_thetaPlus`, `eq_thetaPlus_of_step_eq`, `thetaPlus_eq_jump`, `tendsto_step_iterate` | `β > 0`, `Δ > 0` |
| 17 | `annexe-r2-moyenne-trace`, 1034–1112, **`prop:E-trace-moyenne-R2`** | **Conditionnel** (sous `IsCycle`) ; **E-E-bilan** ; non-vacuité pour `g > g_K` | `trace_mean_R2`, `mean_eq`, `balance`, `exists_trace_mean` | voir § 2.2 |
| 18 | `annexe-r2-verification-moyenne`, 1114–1138 | Numérique (relève de F) | — | — |
| 19 | `annexe-r2-dynamique-lineaire`, 1140–1254 | Certifié **pour un cycle donné** ; précisions PD-E-tri, PR-E-gF ; **E-E-det**, **E-E-det-exact** ; définition de `g_F` : partiel (aucun franchissement en `g`) | `theta`, `Amat`, `resetV`, `fund`, `mono`, `mono_eq`, `fund_spec`, `isSchur_monodromy_iff`, `exists_decay`, `decay_of_jumps`, `exists_unbounded`, `det_monodromy*`, `norm_lt_one_of_im_ne_zero`, `exists_pm_one_of_critical` ; outils `LinearImpulsive`, `Schur2` | `Hyp p rV` (`λ ≥ 0`, `γ₀ > 0`, `γ₁ ≥ 0`, `c ≥ 0`, `r_V ∈ [0, 1]`), `Δ > 0` ; forme exacte : `β > 0`, `κ_Q χ⁻ ≥ 0` |
| 20 | `annexe-r2-portee-monodromie`, 1256–1280 | Certifié (réduction `(x, v)` à horaire fixé, **hypothèse de modèle**) ; saltation **hors périmètre** | `field_eq_linBlock`, `hasDerivAt_tanh_sub_self`, `field_rest`, `jac_rest_col`, `jac_rest_block` | `λ ≥ 0` ; `θ ≥ 0` pour `jac_rest_block` |
| 21 | `annexe-r2-gf`, 1282–1309 | Numérique (`g_F = 0,0763`, `g_K < g_F`) ; seul le prédicat de stabilité est formalisé | `IsSchur (mono …)` | — |
| 22 | `annexe-r2-quasi-statique`, 1311–1363 | **Hors périmètre** (arbitré) : `θ_ign = τ_ign/√2` est un changement de variable exact, porté par la paramétrisation (`c = √2`) ; son usage dans l'approximation quasi-statique de `g_F` (APP, NUM) n'est pas formalisé ; voir § 4, point 1 | — (aucune déclaration E) | — |
| 23 | `annexe-r2-validation-appropriation`, 1365–1438 | Hors périmètre (INT, BAS, NUM) | — | — |
| 24 | `annexe-r2-resistance-pulsee`, 1440–1478 | Numérique, bassin | — | — |
| 25 | `annexe-r2-hierarchie`, 1480–1540 | Numérique ; précision PR-E-hier | — | — |
| 26 | `annexe-interfaces-comparaison`, 1542–1596 | Débit : définition certifiée ; reste interprétatif | `writeRate`, `mean_eq_writeRate` | `β > 0`, `Δ > 0` |
| 27 | `annexe-interfaces-limites`, 1598–1686 | Contrôle de portée (E4) : `E4_certification.md` § 8 et `E4_propositions.md` § 6 | — | — |

### 2.1 `prop:E-transport-seuil-R1` (l. 302–312)

**Énoncé du manuscrit.** R1 transporte un seuil `g⋆⁰` par la formule
`g⋆^{R1} = ρ g⋆⁰ / (ρ − η w g⋆⁰)` lorsque `ρ/(ηw) > g⋆⁰` ; si `ρ/(ηw) ≤ g⋆⁰`, le seuil est
inaccessible par une augmentation finie de `g`.

**Formalisation** (`IWS/AnnexE/Permeability.lean`, espace `IWS.AnnexE.R1Params`).

| Volet | Théorème | Hypothèses | Conclusion |
|---|---|---|---|
| Transport | `gEffInf_transported` | `hP : P.Hyp`, `0 < gs`, `gs < P.cap` | `P.gEffInf (P.transported gs) = gs` |
| Unicité | `gEffInf_eq_iff_eq_transported` | idem, `0 ≤ g` | `P.gEffInf g = gs ↔ g = P.transported gs` |
| Ordre | `gEffInf_lt_iff_lt_transported` | idem | `P.gEffInf g < gs ↔ g < P.transported gs` |
| Seuil relevé | `lt_transported`, `transported_pos` | `P.Hyp`, `0 < gs`, `gs < P.cap` | `gs < P.transported gs`, `0 < P.transported gs` |
| Inaccessibilité | `gEffInf_lt_of_cap_le` | `P.Hyp`, `P.cap ≤ gs`, `0 ≤ g` | `P.gEffInf g < gs` |
| Cas limite | `inaccessible_limit_case` | `P.Hyp`, `P.cap = gs` | `(∀ g ≥ 0, P.gEffInf g < gs) ∧ P.gEffInf → gs` en `+∞` |

`P.cap = ρ/(ηw)`, `P.transported gs = ρ gs / (ρ − ηw gs)`, `P.gEffInf g = g q∞(g)`.

**Statut.**
- **Précision PR-E-qs** : le seuil transporté est le seuil **quasi-statique**, défini par
  `g_eff^∞(g) = g⋆⁰` (l. 225–234) ; l'énoncé encadré ne le rappelle pas.
- **Conditionnel** : le transport strict suppose `0 < g⋆⁰`. Pour `g⋆⁰ = 0`, la formule donne
  `0` et `lt_transported` serait faux ; ce cas dégénéré n'est pas couvert. L'inaccessibilité ne
  suppose pas la positivité du seuil.
- **Précisions démontrées** : unicité du seuil transporté ; inaccessibilité **stricte** (le
  plafond n'est atteint pour aucun `g` fini, y compris à l'égalité, où il n'est atteint
  qu'asymptotiquement).
- **Distinct** du transport **dynamique** E-E-R1dyn (E1b) et du transport **spectral** de Hopf
  (E1b) : aucun des trois n'entraîne les autres hors des énoncés démontrés.

### 2.2 `prop:E-trace-moyenne-R2` (l. 1099–1112)

**Énoncé du manuscrit.** Dans le cycle événementiel stationnaire de R2, la trace moyenne vaut
le quantum par événement divisé par le produit de la période et du taux d'oubli ; le texte
précise que l'identité est exacte une fois `Δ` connu.

**Formalisation.**

| Volet | Théorème | Hypothèses | Conclusion |
|---|---|---|---|
| Énoncé principal | `R2Params.trace_mean_R2` (E2b) | `hP : P.Hyp`, `0 ≤ P.rχ`, `0 < β`, `κQ`, `P.IsCycle g Δ χm` | `R2Trace.mean β κQ Δ χm = κQ * P.chiStarMinus g Δ / (β * Δ)` |
| Forme sans cycle | `R2Trace.mean_eq` (E2b) | `0 < β`, `0 < Δ` | `mean β κQ Δ χm = quantum κQ χm / (β Δ)` |
| Bilan (E-E-bilan) | `R2Trace.balance` (E2b) | `0 < β`, `0 < Δ` | `β ∫₀^Δ θ* = κQ χm` |
| Débit | `R2Trace.mean_eq_writeRate` (E2b) | idem | moyenne = débit / `β` |
| Non-vacuité | `R2Params.exists_trace_mean` (E2c) | `P.Hyp`, `r_χ ∈ [0, 1]`, `r_P < 1`, `g_K < g`, `0 < β` | `∃ Δ χm, 0 < Δ ∧ P.IsCycle g Δ χm ∧ mean = κQ χ*⁻(Δ)/(βΔ)` |

**Statut.**
- **Conditionnel** : l'énoncé est paramétré par un cycle **donné** `(Δ, χm)` ; c'est la lecture
  exacte de « une fois `Δ` connu ». La moyenne utilise la trace périodique continue à droite ;
  son intégrale coïncide avec celle du profil (`integral_periodic`).
- La **non-vacuité** (`exists_trace_mean`) découle de l'existence d'un cycle (E-E-cyc) ; elle ne
  dit rien de l'unicité de `Δ`, donc de la trace moyenne, à `g` fixé.
- `IsCycle` impose que `Δ` soit un **premier** passage effectif ; `isCycle_iff` montre que c'est
  automatique pour un zéro positif de l'équation de période, sous `r_χ ∈ [0, 1]`, `r_P < 1`,
  `g ≥ 0`.
- Les valeurs prédites et mesurées (l. 1114–1138) restent **numériques**.

### 2.3 Les trois caractérisations de `g_K`

| Caractérisation | Énoncés | Hypothèses exactes |
|---|---|---|
| Seuil asymptotique de pression | `pInf_eq_Theta_iff`, `Theta_lt_pInf_iff`, `pInf_le_Theta_iff` (E2a) | `Hyp` |
| Seuil d'activité événementielle soutenue sur le domaine invariant | `exists_isFirstPassage`, `not_isFirstPassage_of_le_gK`, `returnMap_isSome`, `returnMap_eq_none`, `exists_eventSequence` (E2a) | `Hyp`, `p₀ < Θ` ; absence : `χ₀ ≤ χ∞` ; répétition : `0 ≤ r_P < 1`, `r_χ ∈ [0, 1]`, `χ₀ ∈ [0, χ∞]` |
| Seuil exact d'existence d'un cycle admissible | `exists_isCycle_iff`, `exists_returnMap_fixed_iff` (E2c) | `Hyp`, `r_χ ∈ [0, 1]`, `r_P < 1`, `g ≥ 0` |

Rien n'est affirmé pour `χ₀ > χ∞` au-delà de l'existence du premier passage pour `g > g_K`, ni
pour `g < 0`. La valeur `0,03608` n'est pas formalisée.

## 3. Inventaire exhaustif des 346 déclarations écrites

Chaque déclaration écrite est rattachée à une ou plusieurs entrées du § 2. Les noms sont
relatifs aux espaces `IWS.AnnexE`, `IWS.Analysis` ou `IWS`. *(p)* marque un lemme privé.
L'inventaire est contrôlé mécaniquement contre `audits/AuditECertification-lean-4.36.0.txt`
(§ 3.11).

### 3.1 `IWS.AnnexE.Permeability` (E1) — 60

| Entrées | Déclarations (`R1Params.`) |
|---|---|
| 2 (modèle) | `R1Params`, `R1Params.Hyp`, `field`, `field_eq`, `field_sub_field`, `IsSolution` |
| 3 (solution, convergence, invariance) | `aR`, `aR_pos`, `qInf`, `qInf_pos`, `qInf_zero`, `qInf_le_one`, `tR`, `tR_pos`, `qSol`, `qSol_zero`, `qSol_eq_convex`, `qSol_sub_qInf`, `abs_qSol_sub_qInf`, `hasDerivAt_qSol`, `isSolution_qSol`, `eqOn_qSol_of_isSolution`, `abs_sub_qInf_of_isSolution`, `exp_neg_aR_mul`, `exp_neg_aR_mul_le_one`, `tendsto_exp_neg_aR_mul`, `tendsto_qSol`, `tendsto_of_isSolution`, `qSol_mem_Icc`, `mem_Icc_of_isSolution` |
| 4 (couplage effectif) | `gEffInf`, `gEffInf_eq`, `gEffInf_nonneg`, `denom_pos`, `hasDerivAt_gEffInf`, `strictMonoOn_gEffInf`, `cap`, `lt_cap_iff`, `gEffInf_lt_cap`, `tendsto_gEffInf_cap` |
| 5 (`prop:E-transport-seuil-R1`) | `transported`, `transported_pos`, `lt_transported`, `gEffInf_transported`, `gEffInf_eq_iff_eq_transported`, `gEffInf_lt_iff_lt_transported`, `gEffInf_lt_of_cap_le`, `cap_le_iff`, `inaccessible_limit_case` |
| 6 (protection) | `protection_resistant` |
| 7 (fenêtre initiale, E-E-int, PD-E-g) | `gEff`, `qInf_lt_one_iff`, `pos_of_qInf_lt`, `excess_eq`, `excess_pos_iff`, `excess_pos`, `integrableOn_excess`, `integral_excess` |
| 8 (absence d'hystérésis propre) | `field_eq_zero_iff`, `noHysteresis` |

### 3.2 `IWS.AnnexE.R1Coupled` (E1b) — 39, dont 5 privées

| Entrées | Déclarations (`R1Params.` sauf `recv`, `recv_apply`) |
|---|---|
| 2 (écriture `q g w`, autonomie de `q`) | `recv`, `recv_apply`, `coupledField`, `recv_coupledField`, `coupledField_q`, `isSolution_of_isTrajectoryOn`, `tendsto_q_of_isTrajectoryOn`, `field_forced_eq` *(p)*, `coupledField_eq'` *(p)* |
| 6 (E-E-R1dyn : équilibres, jacobienne, spectre) | `coupledRest`, `coupledRest_zero`, `recv_coupledRest`, `coupledField_coupledRest`, `coupledField_eq_zero_iff`, `couplingCol`, `coupledJac`, `coupledJac_eq_reindex`, `jac_forcedParams`, `hasFDerivAt_field_of_pos`, `hasFDerivAt_coupledField`, `hasFDerivAt_coupledField_of_pos`, `hasFDerivAt_coupledField_coupledRest`, `eigen_coupledJac_iff`, `isHurwitz_coupledJac_iff`, `hasEigenvalueRePos_coupledJac_iff`, `isHurwitz_jac_restPoint`, `hasEigenvalueRePos_jac_restPoint`, `gCrit_pos`, `eigen_one_iff` *(p)*, `isHurwitz_negAR` *(p)*, `coord3_nonneg_of_mem_ball` *(p)* |
| 6 (E-E-R1dyn : transport dynamique) | `locallyExponentiallyStable_coupledRest`, `locallyExponentiallyStable_coupledRest_of_lt_transported`, `locallyExponentiallyStable_coupledRest_of_cap_le`, `locallyExponentiallyStable_coupledRest_zero`, `unstable_coupledRest`, `unstable_coupledRest_of_transported_lt` |
| 6 (transport spectral de Hopf) | `hopf_spectral_coupledJac`, `hopf_spectral_coupled_equilibrium` |

### 3.3 `IWS.Analysis.BlockTriangular` (E1b, générique) — 5, dont 2 privées

| Entrées | Déclarations (`IWS.`) |
|---|---|
| 6 (outil spectral de E-E-R1dyn) | `eigen_fromBlocks_lower_iff`, `isHurwitz_fromBlocks_lower_iff`, `hasEigenvalueRePos_fromBlocks_lower_iff`, `complexify_fromBlocks_lower` *(p)*, `fromBlocks_lower_eigen_iff` *(p)* |

### 3.4 `IWS.AnnexE.EventInterface` (E2a) — 73, dont 7 privées

| Entrées | Déclarations (`R2Params.`) |
|---|---|
| 10 (modèle, sauts) | `R2Params`, `R2Params.Hyp`, `IsSolution`, `isSolution_sol`, `eqOn_sol_of_isSolution`, `jump_mem_Icc`, `eqOn_zero_of_linear` *(p)* |
| 11 (solution `χ`) | `chiInf`, `chiInf_nonneg`, `chiInf_pos`, `chiSol`, `chiSol_zero`, `chiSol_eq_convex`, `chiSol_le`, `chiSol_mem_Icc`, `chiSol_nonneg`, `hasDerivAt_chiSol`, `tendsto_chiSol`, `tendsto_exp_neg_mul` *(p)*, `exp_neg_le_one` *(p)* |
| 12 (pression, premier passage, PD-E-Δ) | `kern`, `kern_zero`, `kern_of_ne`, `kern_of_eq`, `hasDerivAt_kern`, `tendsto_kern`, `pSol`, `pSol_zero`, `pSol_of_ne`, `pSol_of_eq`, `hasDerivAt_pSol`, `continuous_pSol`, `pSol_nonneg`, `tendsto_pSol`, `IsFirstPassage`, `isFirstPassage_unique`, `firstPassage`, `firstPassage_eq_some_iff`, `firstPassage_eq_none_iff`, `deriv_pos_of_isFirstPassage`, `Theta_lt_pSol_of_isFirstPassage`, `exists_strictMonoOn_of_isFirstPassage`, `eq_of_pSol_eq_Theta`, `weightedSlope`, `hasDerivAt_weightedSlope`, `monotoneOn_weightedSlope`, `hasDerivAt_pSol_sub_weighted` *(p)*, `monotoneOn_Ici_of_hasDerivAt` *(p)* |
| 13 (`g_K`, PD-E-χ, temps de séjour, E-E-seq) | `pInf`, `pInf_eq`, `gK`, `gK_pos`, `pInf_eq_Theta_iff`, `Theta_lt_pInf_iff`, `pInf_le_Theta_iff`, `cχ`, `cχ_pos`, `pSol_le_add`, `pSol_le_bound`, `pSol_lt_Theta_of_le_gK`, `not_isFirstPassage_of_le_gK`, `exists_isFirstPassage`, `dwell_bound`, `dwell_bound_post`, `le_dwell`, `exists_eventSequence`, `pInf_sub` *(p)*, `slope_pos` *(p)* |
| 14 (application de retour) | `returnMap`, `returnMap_eq_some`, `returnMap_eq_none`, `returnMap_isSome`, `returnMap_mem_Icc` |

### 3.5 `IWS.AnnexE.Cycle` (E2b) — 62, dont 2 privées

| Entrées | Déclarations |
|---|---|
| 15 (cycle à période donnée) | `R2Params.` : `IsChargeClosure`, `isChargeClosure_iff`, `isChargeClosure_iff_mul`, `cycDen`, `cycDen_pos`, `chiStarMinus`, `isChargeClosure_chiStarMinus`, `eq_chiStarMinus_of_isChargeClosure`, `chiStarMinus_eq_chiSol`, `chiStarMinus_mem_Icc`, `chiStarMinus_pos`, `chiStarMinus_of_rχ_eq_zero`, `chiStarMinus_of_rχ_eq_one`, `chiStarPlus`, `chiStarPlus_mem_Icc`, `chiStarPlus_pos`, `chiStarPlus_le_chiStarMinus`, `chiStarPlus_of_rχ_eq_zero`, `chiStarPlus_of_rχ_eq_one`, `IsCycle`, `isCycle_charge_unique`, `periodFun`, `isFirstPassage_iff_of_le`, `isCycle_iff`, `returnMap_of_isCycle`, `exists_isCycle_of_returnMap_eq`, `pSol_lt_of_lt` *(p)* |
| 16 (carte de la trace) | `R2Trace.` : `flow`, `flow_zero`, `hasDerivAt_flow`, `quantum`, `step`, `step_eq`, `factor_mem_Ioo`, `dist_step`, `step_iterate`, `tendsto_step_iterate`, `thetaPlus`, `step_thetaPlus`, `eq_thetaPlus_of_step_eq`, `thetaMinus`, `thetaPlus_eq_jump`, `one_sub_factor_pos` *(p)* |
| 17 (`prop:E-trace-moyenne-R2`, E-E-bilan) | `R2Trace.` : `profile`, `profile_zero`, `profile_period`, `continuous_profile`, `hasDerivAt_profile`, `profile_mem_Icc`, `periodic`, `periodic_eq_profile`, `periodic_int_mul`, `periodic_periodic`, `tendsto_periodic_left`, `integral_profile`, `integral_periodic`, `mean`, `mean_eq`, `balance` ; `R2Params.trace_mean_R2` |
| 26 (débit) | `R2Trace.` : `writeRate`, `mean_eq_writeRate` |

### 3.6 `IWS.AnnexE.CycleExistence` (E2c) — 15

| Entrées | Déclarations (`R2Params.`) |
|---|---|
| 15 (E-E-cyc : équation de période) | `continuous_kern`, `pSol_eq_add`, `le_pSol`, `continuousOn_chiStarPlus`, `pSol_chiStarPlus_mem_Icc`, `periodFun_eq`, `continuousOn_periodFun`, `tendsto_periodFun_zero`, `tendsto_periodFun_atTop`, `exists_periodFun_eq_zero`, `exists_isCycle`, `exists_returnMap_fixed` |
| 13, 15 (caractérisation de `g_K` par les cycles) | `exists_isCycle_iff`, `exists_returnMap_fixed_iff` |
| 17 (non-vacuité) | `exists_trace_mean` |

### 3.7 `IWS.Analysis.LinearImpulsive` (E3a.1, générique) — 38, dont 3 privées

| Entrées | Déclarations (`LinearImpulsive.`) |
|---|---|
| 19 (`Φ_g`, existence et unicité) | `norm_mulVec_le`, `exists_coeff_bound`, `trunc`, `norm_trunc_sub_le`, `norm_trunc_le_norm`, `norm_trunc_le`, `trunc_eq_self`, `IsLinSol`, `exists_isLinSol`, `isLinSol_unique`, `linSol`, `linSol_spec`, `fundamental`, `fundamental_zero`, `hasDerivWithinAt_fundamental`, `continuousOn_fundamental`, `fundamental_unique`, `isLinSol_fundamental_mulVec`, `eq_fundamental_mulVec`, `norm_fundamental_mulVec_le`, `abs_le_norm` *(p)*, `norm_le_of_deriv` *(p)*, `isLinSol_col` *(p)* |
| 19 (Liouville, monodromie) | `hasDerivWithinAt_det_fin_two`, `det_fundamental`, `det_fundamental_pos`, `isUnit_fundamental`, `monodromy`, `det_monodromy`, `det_monodromy_ne_zero_iff` |
| 19 (composition impulsive) | `segment`, `segment_zero`, `segment_period`, `jump_segment`, `isLinSol_segment`, `postState_succ`, `eq_segment_of_jumps`, `norm_segment_le` |

### 3.8 `IWS.Analysis.Schur2` (E3a.2, générique) — 13, dont 2 privées

| Entrées | Déclarations (`Schur2.`) |
|---|---|
| 19 (critère `ρ_sp < 1` en dimension deux) | `Jury`, `charpoly_complexify`, `exists_eigenpair_iff`, `jury_iff`, `roots_norm_lt_one_iff_jury`, `isSchur_iff_jury`, `isSchur_iff_abs`, `root_iff` *(p)*, `real_roots_iff` *(p)* |
| 19 (décroissance, instabilité) | `exists_norm_pow_mulVec_le_of_jury`, `exists_norm_pow_le_of_jury`, `exists_not_bddAbove_of_eigenpair`, `exists_not_bddAbove_of_root` |

### 3.9 `IWS.AnnexE.Monodromy` (E3b) — 41, dont 1 privée

| Entrées | Déclarations (`R2Monodromy.`) |
|---|---|
| 10, 19 (profil de trace, raccord au receveur) | `theta`, `continuous_theta`, `hasDerivAt_theta`, `theta_nonneg` |
| 19 (constructions) | `friction`, `continuous_friction_theta`, `linBlock`, `trace_linBlock`, `Amat`, `continuous_Amat`, `continuousOn_Amat`, `resetV`, `det_resetV`, `fund`, `fund_spec`, `mono`, `mono_eq`, `Hyp` |
| 20 (réduction `(x, v)`, PD-E-tri) | `field_eq_linBlock`, `hasDerivAt_tanh_sub_self`, `field_rest`, `jac_rest_col`, `jac_rest_block` |
| 19 (E-E-det, E-E-det-exact) | `det_monodromy`, `friction_ge`, `integral_friction_ge`, `det_monodromy_le`, `det_monodromy_mem_Ico`, `det_monodromy_of_rV_eq_zero`, `integral_friction_eq`, `det_monodromy_exact`, `det_monodromy_exact_of_isCycle`, `exists_isCycle_det_mem_Ico` |
| 19 (Floquet) | `isSchur_monodromy_iff`, `exists_decay`, `decay_of_jumps`, `exists_unbounded` |
| 19 (multiplicateurs critiques ; `g_F` : partiel) | `norm_lt_one_of_im_ne_zero`, `eq_one_or_neg_one_of_norm_eq_one`, `exists_pm_one_of_critical`, `sq_norm_of_im_ne_zero` *(p)* |

### 3.10 Vérifications anonymes

- **4 `example`** dans `Schur2.lean` (l. 288–306) : Jury pour le bloc de Jordan nilpotent
  `!![0,1;0,0]`, le bloc non diagonalisable `!![½,1;0,½]`, la matrice singulière `diag(½,0)`, et
  l'échec de Jury pour `I`. Ils sont **vérifiés par le noyau** à la compilation mais
  n'introduisent **aucune constante** : ils ne figurent dans aucun audit et ne sont comptés dans
  aucun décompte. Ils relèvent de l'entrée 19 (couverture des cas non diagonalisables).
- **Aucune autre vérification anonyme** dans les 9 modules : ni `#check`, ni `#eval`, ni
  `#print`, ni `#reduce` (recherche textuelle).
- **Notations locales** : `local notation "ℝ³"` et `"ℝ⁴"` (`R1Coupled`, l. 70–71) engendrent
  6 constantes privées internes (2 nœuds de syntaxe `«termℝ³»`, `«termℝ⁴»`, 2 règles de macro, 2 désassembleurs `_unexpand_EuclideanSpace`),
  classées **engendrées**, non écrites (`E4_certification.md` § 4.3 c).

### 3.11 Contrôle de couverture

Les 346 noms marqués `[écrite]` dans `audits/AuditECertification-lean-4.36.0.txt` ont été
extraits et confrontés aux tables 3.1 à 3.9 : **346 rattachés, 0 manquant, 0 surnuméraire**
(contrôle mécanique hors dépôt). Répartition : 60 + 39 + 5 + 73 + 62 + 15 + 38 + 13 + 41 = 346.

## 4. Écarts avec la table E0 et points signalés

1. **Entrée 22 (`annexe-r2-quasi-statique`) — arbitrée.** E0 retenait l'identité
   `θ_ign = τ_ign/√2` « par réutilisation de C », avec le jalon E2b entre parenthèses. **Aucune
   déclaration de E ne l'énonce.**
   - Dans C, `τ_ign` est un seuil de la variable scalaire `r` ; avec la réduction diagonale
     `r* = √2 θ*`, l'identité est un **changement de variable exact**, et non une approximation.
     Elle est portée par la **paramétrisation** de E3b : frottement et raideur évalués en `c θ`
     (`friction`, `linBlock`), `c = √2` étant l'hypothèse `hc` de
     `det_monodromy_exact_of_isCycle`.
   - Son **utilisation** dans l'approximation quasi-statique du seuil de Floquet (`g_F^{qs}`,
     écart de 0,4 % avec `g_F`), objet de la section, relève de l'approximation et du numérique.
   - **Arbitrage** (validation de E4) : entrée reclassée **hors périmètre** de la certification
     E ; aucun théorème supplémentaire.
2. **Entrée 19 : outils génériques.** E0 répartissait l'entrée entre E3a et E3b ; E3a a été
   scindé en E3a.1 (`LinearImpulsive`) et E3a.2 (`Schur2`), deux modules génériques de
   `IWS/Analysis`. Écart déjà validé.
3. **Entrée 6 : outil générique.** `BlockTriangular` (E1b) remplace les outils de blocs
   diagonaux annoncés en E0 (écart E0-1 de E1b, validé).
4. **Entrée 19 : notation `𝓜_g`.** La notation du manuscrit présuppose un cycle par `g`. La
   formalisation lit `𝓜_g` comme `𝓜(Δ, χ*⁻(Δ))` pour **un** cycle de paramètre `g` choisi
   (précision PD-E-𝓜, `E4_propositions.md`).
5. **Entrées 13 et 15 : D non réutilisé en E3b.** Validé en E3b ; sans effet sur la table.
