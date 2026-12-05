# Annexe B — B4 : correspondance exhaustive manuscrit ↔ Lean

- **Statut** : **validé** (message « Annexe B — Validation définitive de B4 et publication »).
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_B.tex` du dépôt IWS au tag `iws-notations-v1.0`
  (`6ec4905`). Le `HEAD` du dépôt IWS (`a129eb6`) a `IWS_ANNEXE_B.tex` identique au tag.
- **Modules** : `IWS.AnnexB.Constants` et `IWS.AnnexB.Functionals` (B1), `IWS.AnnexB.FlowEstimate`
  (B2), `IWS.AnnexB.Dwell` (B3a), `IWS.AnnexB.Boundedness` (B3b). Espace de noms `IWS.AnnexB` sauf
  mention ; `EnergyParams.x` et `EnergyHyp.x` sont abrégés `P.x` et `h.x` quand il n'y a pas
  d'ambiguïté.
- **Aucun manuscrit n'est modifié.** Les codes CN, PD, PR et E renvoient à `B4_propositions.md`.

**Statuts.**

| Statut | Sens |
|---|---|
| **certifié** | énoncé du manuscrit démontré tel quel (au plus à notation près) |
| **certifié, corrigé** | démontré sous une correction nécessaire (CN) |
| **certifié, précisé** | démontré sous une formulation précisée (PD, PR) |
| **enrichi** | résultat supplémentaire certifié, distinct de l'énoncé du manuscrit (E) |
| **rappel de A** | objet certifié de l'annexe A, réutilisé sans modification |
| **non formalisé** | portée, interprétation ou résultat numérique ; hors du périmètre |

## 1. `annexe-energie-but`

| Élément | Lean | Statut |
|---|---|---|
| Deux fonctionnelles `E`, `ℒ` ; condition suffisante de bornitude | § 3, § 12 | portée respectée |
| L'annexe ne couvre pas le régime principal `λ = 2` | aucun énoncé Lean sur `λ = 2` | **non formalisé** ; question ouverte préservée |

## 2. `annexe-energie-hypotheses`

| Élément du manuscrit | Lean | Statut |
|---|---|---|
| Dynamique de flot de A, `f_i = ζ tanh((ÃH)_i) + u_i` | `F_A_H`, `F_A_V` (A) ; `forcing`, `F_A_V_eq_forcing` | rappel de A ; réécriture certifiée |
| Paramètres `λ, γ₀, γ₁, α, β, ζ, u_max, κ₁, κ₂, Θ, r_P, τ̄, ε` | structure `EnergyParams` ; hypothèses `EnergyHyp` | certifié |
| `B := ζ√d + u_max`, `‖f_i‖ ≤ B` | `P.B`, `P.B_nonneg`, `P.norm_forcing_le` (sous `0 ≤ ζ`) ; `norm_forcing_le_abs` (sans signe) | **certifié, corrigé** (CN-B-ζ) |
| `m₀ I ⪯ M(τ) ⪯ I`, `m₀ = 1/(1+λ)` | `Mmat_loewner_bounds` (A) ; `P.m0`, `P.m0_pos`, `P.m0_le_one` ; `inner_Mmat_apply_self`, `P.quadM_bounds` | rappel de A ; certifié pour **tout** `τ` (PR-B-trace) |
| `γ₀ ≤ Γ(τ_i) ≤ Γ̄ = γ₀ + γ₁τ̄` | `Gamma_ge`, `Gamma_le`, `P.Gbar`, `P.gamma0_le_Gbar` ; `Gamma_le_hybridDomain` | certifié ; propagation sur le domaine hybride (PR-B-trace) |
| Borne de trace `‖τ_i‖ ≤ τ̄` | `taubarOf`, `le_taubarOf`, `norm_le_taubarOf` ; `norm_F_A_tau_le`, `norm_tau_le_segment`, `norm_tau_le_segStart`, `norm_tau_le_hybridDomain`, `norm_tau_le_taubarOf_hybridDomain`, `norm_tau_le_taubar_hybridDomain`, `tau_after_jump` | **certifié, précisé** (PR-B-trace) : hypothèse initiale `‖τ_i(x₀)‖ ≤ τ̄` et `α√d/β ≤ τ̄` |
| `‖Ṁ(τ_i)‖ ≤ μ = L_M(λ)(α√d + βτ̄)` | `L_M` (A), `P.L_M_nonneg`, `P.mu`, `P.mu_nonneg` ; `DMvec`, `DMvec_eq`, `inner_DMvec_le`, `norm_DMvec_le_hybridDomain` | certifié |

## 3. `annexe-energie-deux-fonctionnelles`

| Élément | Lean | Statut |
|---|---|---|
| `E = ½ Σ ⟨H_i, M H_i⟩ + ½ Σ ‖V_i‖²` | `energyE`, `energyE_eq`, `energyE_congr`, `quadM`, `sqH`, `sqV`, `sqH_nonneg`, `sqV_nonneg` | certifié |
| `ℒ = E + ε Σ H_i·V_i` | `lyapL`, `lyapL_congr`, `cross`, `abs_cross_le` | certifié |
| Positivité, bornes par `E` | `P.energyE_nonneg`, `P.energyE_lower`, `P.energyE_upper`, `P.sqH_le_energyE`, `P.sqV_le_energyE`, `P.norm_H_le_energyE`, `P.norm_V_le_energyE`, `quad_node_bounds`, `norm_H_sq_le_sqH`, `norm_V_sq_le_sqV` | certifié |

## 4. `annexe-energie-equivalence`

| Élément | Lean | Statut |
|---|---|---|
| `c⁻E ≤ ℒ ≤ c⁺E`, `c± = 1 ± 2ε/√m₀`, si `0 < ε < √m₀/2` | `equiv_bounds` (scalaire) ; `P.lyapL_equiv`, `h.lyapL_equiv` ; `P.cminus`, `P.cplus`, `h.cminus_pos`, `h.cminus_le_one`, `h.cplus_pos`, `h.one_le_cplus` | certifié |
| Conséquences `ℒ ≥ 0`, `E ≤ ℒ/c⁻`, `‖H‖²`, `‖V‖²` bornés par `ℒ` | `h.lyapL_nonneg`, `h.energyE_le_lyapL`, `h.sqH_le_lyapL`, `h.sqV_le_lyapL`, `h.norm_H_le_lyapL`, `h.norm_V_le_lyapL`, `h.lyapL_le_half_cplus` | certifié |
| Constantes plus fines `c± = 1 ± ε/√m₀` | `equiv_bounds_sharp`, `P.lyapL_equiv_sharp` | **enrichi** (E-B-c±) |

## 5. `annexe-energie-derivee-flot`

| Élément | Lean | Statut |
|---|---|---|
| Expression de `ℒ̇` le long du flot (termes mixtes annulés par symétrie de `M`) | `formalDerivL`, `formalDerivL_eq`, `inner_Mmat_apply_comm`, `Mmat_apply_eq`, `inner_Mmat_apply_self_eq` | certifié (dérivée **formelle**) |
| Dérivabilité effective le long d'un segment | `hasDerivAt_lyapL_comp`, `hasDerivAt_Mmat_apply_comp`, `projH`, `projV`, `projTau`, `aM` ; continuité absolue `ac_*` (`ac_const`, `ac_finset_sum`, `ac_inner`, `ac_inv_of_one_le`, `ac_lyapL_comp`, `ac_norm`, `ac_norm_sq`), `lipschitzOnWith_inv_Ici_one`, `exists_lipschitzOnWith_segment`, `segment_clamp` | **certifié, précisé** : dérivée presque partout (entrée seulement mesurable) |

## 6. `annexe-energie-partie-quadratique`

| Élément | Lean | Statut |
|---|---|---|
| `ℒ̇ ≤ -A_V‖V‖² - A_H‖H‖² + termes de forçage` | `quadratic_part` (scalaire) ; `formalDerivL_le_quadratic`, `h.formalDerivL_le` | certifié |
| `A_V`, `A_H`, `A_V ≥ γ₀/2` | `P.AV`, `P.AH`, `h.AV_pos`, `h.AH_pos`, `h.AV_ge_half` | certifié |
| Intervalle admissible de `ε` | `P.EpsAdm`, `h.eps_pos`, `h.d0_pos`, `h.denom_pos`, `P.d0` | certifié |
| Condition `(S)` | `P.SCond`, `h.SCond` | certifié |
| `(S)` ⇔ existence d'un `ε` admissible | `exists_eps_of_S`, `S_of_eps`, `P.exists_eps`, `P.SCond_of_EpsAdm` | **enrichi** (E-B-S), portée **algébrique**, sous `m₀ > 0` |
| `ε < √m₀/2` | `h.eps_lt_sqrt` | **enrichi** (E-B-ε) : clause impliquée par l'intervalle de `ε` |

## 7. `annexe-energie-entree-bornee`

| Élément | Lean | Statut |
|---|---|---|
| Young par nœud, `ℒ̇ ≤ -2aℒ + b` | `young_node`, `to_linear_form` ; `h.formalDerivL_le_absorbed` ; `P.a`, `P.b`, `h.a_pos`, `h.b_nonneg` | certifié (sous `0 ≤ ζ`, CN-B-ζ) |
| Estimation de flot `ℒ(t+T) ≤ e^{-2aT}ℒ(t) + b/(2a)(1 - e^{-2aT})` | `le_of_ae_hasDerivAt_le_linear` (comparaison p.p.) ; `lyapL_le_segment`, `lyapL_le_step`, `lyapL_le_finalFlow` | **certifié, précisé** : sur tout sous-segment `[t₁,t₂]` d'un pas ou du flot final ; entrée mesurable bornée conservée |
| Forme affaiblie `… + b/(2a)` | `flowBound_le` (B2), `flowBound_le_weak` (B3b) | certifié |
| Facteur `(1 - e^{-2aT})` conservé | `flow_then_jump`, `flowBound` (B3b) | **enrichi** (E-B-comb) |

## 8. `annexe-energie-effet-saut`

| Élément | Lean | Statut |
|---|---|---|
| Un saut ne modifie ni `H` ni `τ` ; seul `V_{i*}` est multiplié par `r_V` | `jumpStep_H_eq`, `jumpStep_V_eq`, `jumpStep_tau_eq`, `jumpStepV_H_eq`, `jumpStepV_tau_eq`, `fullJumpStep_V_jumpNode`, `fullJumpStep_V_ne`, `fullJumpStep_eq_self_of_not` | certifié |
| `E⁺ ≤ E⁻` (exact) | `energyE_jumpStep`, `energyE_jumpStepV`, `energyE_sub_of_single`, `energyE_fullJumpStep`, `energyE_fullJumpStep_le` | certifié (effet énergétique **exact**) |
| `ℒ⁺ ≤ (1+q)ℒ⁻`, `q = ε²/(c⁻m₀)` | `jump_increment`, `jump_mult` (scalaires) ; `lyapL_jumpStep`, `lyapL_jumpStepV`, `cross_sub_of_single`, `lyapL_fullJumpStep_sub`, `lyapL_fullJumpStep_sub_le`, `lyapL_fullJumpStep_sub_le_sqH`, `h.lyapL_fullJumpStep_le` ; `P.q`, `h.q_nonneg` | certifié |
| Borne plus précise avec `(1-r_V)/(1+r_V)` (remarque) | `jump_increment_sharp`, `lyapL_fullJumpStep_sub_le_sharp` | **enrichi** (E-B-saut) |

## 9. `annexe-energie-temps-sejour`

| Élément | Lean | Statut |
|---|---|---|
| `ℒ ≤ K ⇒ ‖H_i‖ ≤ √(2K/(c⁻m₀))`, `‖V_i‖ ≤ √(2K/c⁻)` | `norm_H_le_of_lyapL_le`, `norm_V_le_of_lyapL_le` | certifié |
| `Ṗ_i ≤ ν(K)` | `F_A_P_le_nu` ; `P.nu`, `P.nu_nonneg` ; `P_le_add_segment`, `P_le_accum` | certifié |
| Pressions positives, `P⁺ = r_PΘ` au nœud sauteur | `P_nonneg_segStart`, `P_nonneg_step`, `fullJumpStep_P_jumpNode`, `fullJumpStep_P_of_ne`, `fullJumpStep_P_le`, `fullJumpStep_P_nonneg`, `P_after_own_jump`, `P_after_jump_of_ne`, `P_after_jump_le` ; `JumpsAt`, `JumpsAt.P_before`, `JumpsAt.unique`, `exists_jumpsAt`, `stateAfterJump` | certifié |
| `δ(K) = (1-r_P)Θ/ν(K)` | `dwell_le` (sans division) ; `delta_le_dwell` (`ν(K) > 0`) ; `not_two_jumps_of_nu_eq_zero` (`ν(K) = 0`) ; `P.delta`, `P.delta_pos`, `P.delta_mul_nu` | **certifié, précisé** (PD-B-ν) |
| Au plus un saut par nœud dans `[t, t+δ)` | `card_jumpsOf_window_le_one`, `eq_of_jumpsAt_window`, `not_two_jumps_same_time` (pas de répétition en cascade) | **certifié, précisé** (PD-B-ν : fenêtre `T > 0`, `Tν(K) ≤ (1-r_P)Θ`) |
| Au plus `N` sauts par fenêtre | `card_jumps_window_le`, `jumps_window_finite_ncard_le` | certifié, **conditionnel** à l'enveloppe sur les segments pré-saut |

## 10. `annexe-energie-combinaison`

| Élément | Lean | Statut |
|---|---|---|
| `ℒ_fin ≤ (1+q)^k [e^{-2aT}ℒ_début + b/(2a)]` | `flow_then_jump` (un pas) ; `lyapL_le_prefix` (facteur exact `(1+q)^{j₂-j₁} F_{t₂-t₁}`) ; `lyapL_le_prefix_weak` (forme du manuscrit) | certifié ; **enrichi** (E-B-comb) |
| Majorant affine `F_T` : composition, monotonie, `max`, `F_T(Jx) ≤ J F_T(x)` | `flowBound`, `flowBound_eq`, `flowBound_zero`, `flowBound_comp`, `flowBound_mono`, `flowBound_le_max`, `flowBound_mul_le`, `flowBound_nonneg`, `flowBound_le_self`, `exp_neg_two_a_le_one` | certifié |
| `r_J = (1+q)^N`, `R_∞ = b/(2a)`, `R̂ = r_J(R + R_∞)` | `P.rJ`, `P.Rinf`, `P.Rhat`, `h.one_le_rJ`, `h.rJ_pos`, `h.Rinf_nonneg`, `h.Rhat_nonneg`, `h.le_Rhat`, `pow_one_add_q_le_rJ`, `one_le_pow_one_add_q` | certifié |
| Fenêtres successives | `winStart`, `winStart_eq`, `winStart_le`, `lt_winStart_add`, `le_winStart`, `winStart_eq_of_le` | **certifié, précisé** : fenêtres semi-ouvertes `[t₀+nT, t₀+(n+1)T)` |
| « Tant que `ℒ ≤ R̂`, au plus `N` sauts » ; argument de premier franchissement | `jumpsInWindow`, `EnvInv`, `EnvInv.le_Rhat`, `envInv_start`, `envInv_after_jump`, `envInv_segment`, `envInv_steps`, `envInv_segStart`, `envInv_of_mem`, `segment_window`, `t0_le_segStart` | **certifié, précisé** (PR-B-franch) : récurrence sur l'indice hybride |
| Fin de fenêtre `ℒ_suivante ≤ r_J[e^{-2aδ(R̂)}R + R_∞]` ; retour sous `R` | `window_step`, `pow_mul_flowBound_le`, `lyapL_le_R_at_window_start` | certifié |
| Conditions `r_J e^{-2aδ(R̂)} ≤ 1/2` et `R ≥ 2r_J C` | `P.ZRsharp` (conjonction), `P.ZRwin` (forme fenêtre), `P.ZRwin_of_ZRsharp`, `P.two_rJ_Rinf_eq` | **certifié, corrigé** (CN-B-ZR) ; notation `C` → `R_∞` (PD-B-C) |

## 11. `annexe-energie-resultat-final` — `prop:B-bornitude-conditionnelle`

| Élément | Lean | Statut |
|---|---|---|
| Hypothèses : `(S)`, `ε` admissible, `ℒ(0) ≤ R`, `(Z_R^♯)` | `BoundednessHyp` (`EnergyHyp`, `0 ≤ ζ`, `FlowHyp`, paramètres de saut, état initial) ; `ZRwin` ou `ZRsharp` ; `BoundednessHyp.R_nonneg` | **certifié, corrigé et précisé** (CN-B-ZR, CN-B-ζ, PR-B-A, PR-B-trace) |
| `ℒ(t) ≤ R̂` pour tout temps continu `t` | `lyapL_le_Rhat` (tout point du domaine hybride de toute exécution de Carathéodory) ; `lyapL_le_Rhat_of_ZRsharp` (`ν(R̂) > 0`) | **certifié, corrigé et précisé** |
| Le long de toute l'exécution hybride (existence) | `exists_execution_lyapL_le_Rhat` (avec `exists_unique_caratheodoryExecution` de A) ; `t0_le_of_mem`, `not_step_and_finalFlow`, `lyapL_le_flow_of_mem` | certifié (PR-B-A) |
| `‖H_i‖ ≤ √(2R̂/(c⁻m₀))`, `‖V_i‖ ≤ √(2R̂/c⁻)` | `norm_H_le_of_mem`, `norm_V_le_of_mem` | certifié |
| « La preuve donne une borne explicite, mais conservative » | — | portée ; **non formalisé** (aucune optimisation) |

## 12. `annexe-energie-correction-formulation`

| Élément | Lean | Statut |
|---|---|---|
| `R` borne aux extrémités, `R̂` borne globale | `lyapL_le_R_at_window_start` (`≤ R` à l'état pré-saut de chaque frontière) ; `lyapL_le_Rhat` (`≤ R̂` partout) | certifié |
| Un saut peut augmenter `ℒ` avant que le flot ne compense | `h.lyapL_fullJumpStep_le` ; `EnvInv` (facteur `(1+q)^c`) | certifié |

## 13. `annexe-energie-limites`

| Élément | Lean | Statut |
|---|---|---|
| Deux conditions suffisantes `(S)` et `(Z_R^♯)` | `SCond`, `ZRsharp` (conjonction corrigée) | certifié, corrigé (CN-B-ZR) ; **suffisantes seulement** |
| Six sources de conservatisme | — | **non formalisé** (interprétatif) |
| `(S)` non satisfaite pour `λ = 2` ; déficits `5,5·10³`, `2,2·10³`, `1,027`, `1,12` | — | **non formalisé** (`[PROP-NUM]`) |
| Simulations bornées | — | **non formalisé** (numérique) |
| « question ouverte dans le régime principal » | aucun énoncé | **préservée** |

## 14. Témoin de non-vacuité (hors manuscrit)

| Élément | Lean | Statut |
|---|---|---|
| Satisfaction conjointe de toutes les hypothèses finales, paramètres admissibles de A, sans forçage | `witnessParams`, `witness_energyHyp`, `witness_Rinf`, `exists_witness` | **enrichi** (E-B-nonvac) ; `λ = 0`, `B = 0` seulement |

## 15. Déclarations sans contrepartie textuelle directe

Lemmes techniques d'interface, tous certifiés : `EnergyHyp` et ses projections, `h.gamma0_pos`,
`h.m0_pos`, `h.mu_nonneg`, `P.m0_pos`, `P.mu_nonneg`, `P.nu_nonneg`, `P.delta_pos`,
`P.two_rJ_Rinf_eq`, `taubarOf_nonneg`, `flowBound_eq`, `BoundednessHyp` (structure et
projections). Chaque déclaration écrite de B figure dans l'une des tables ci-dessus ou dans ce
paragraphe ; l'inventaire nominatif complet est `audits/AuditBCertification-lean-4.36.0.txt`.
