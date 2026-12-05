# Annexe B — B4 : dossier consolidé des corrections, précisions et enrichissements

- **Statut** : **validé** (message « Annexe B — Validation définitive de B4 et publication ») :
  treize points consolidés ; PR-B-franch clos comme point de vigilance et conservé comme précision
  de démonstration. Il consolide `B0_propositions.md` après les jalons B1 à B3b, sans le modifier.
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_B.tex` au tag `iws-notations-v1.0` (`6ec4905`).
- **Aucun manuscrit n'est modifié**, ni aucune copie `tex/`. La consolidation scientifique et
  éditoriale du volume I est une opération distincte.
- Sont préservés, distincts et inchangés : les dossiers S1/N5, G11a, G11b, HK5, L4 ; les obligations
  ouvertes K3, OI-K1, OI-K2, R-G0-17.

## 1. Classement

| Code | Classe | Lieu principal | État certifié |
|---|---|---|---|
| CN-B-ZR | correction nécessaire | `prop:B-bornitude-conditionnelle`, `annexe-energie-combinaison`, `annexe-energie-limites` | appliquée dans les énoncés Lean (B1, B3b) |
| CN-B-ζ | correction nécessaire | `annexe-energie-hypotheses`, `IWS_PART_I.tex` | appliquée sous la forme `0 ≤ ζ` (B1–B3b) |
| PD-B-C | précision de notation | `annexe-energie-combinaison`, `IWS_PART_I.tex` | vérifiée au tag ; `R_∞` utilisé partout |
| PD-B-ν | précision de formulation | `annexe-energie-temps-sejour` | appliquée (B1, B3a, B3b) |
| PR-B-A | précision de portée | `prop:B-bornitude-conditionnelle` | appliquée (B3b) |
| PR-B-franch | précision de démonstration | `annexe-energie-combinaison` | démonstration certifiée (B3b) ; vigilance **levée** |
| PR-B-trace | précision de rédaction | `annexe-energie-hypotheses` | appliquée (B2) |
| E-B-ε | enrichissement | `annexe-energie-partie-quadratique` | certifié (B1) |
| E-B-c± | enrichissement | `annexe-energie-equivalence` | certifié (B1) |
| E-B-saut | enrichissement | `annexe-energie-effet-saut` | certifié (B1) |
| E-B-comb | enrichissement | `annexe-energie-combinaison` | certifié (B1, B3b) |
| E-B-S | enrichissement | `annexe-energie-partie-quadratique` | certifié (B1) |
| E-B-nonvac | enrichissement | hors manuscrit | certifié (B3b), `λ = 0`, `B = 0` |

## 2. Corrections nécessaires

### CN-B-ZR — conditions de combinaison

- **Constat** : la proposition cite `(S)` et `(Z_R^♯)`, mais sa preuve utilise **deux** conditions
  encadrées : `r_J e^{-2aδ(R̂)} ≤ 1/2` et `R ≥ 2r_J C`. Seule la seconde porte l'étiquette
  `(Z_R^♯)`.
- **Correction retenue** (A-B2) : `(Z_R^♯) := [r_J e^{-2aδ(R̂)} ≤ 1/2] ∧ [R ≥ 2r_J R_∞]`.
- **Formalisation** :
  - `EnergyParams.ZRsharp` (forme `δ(R̂)`) ;
  - `EnergyParams.ZRwin R T` (forme principale, fenêtre `T > 0` avec `T·ν(R̂) ≤ (1-r_P)Θ`) ;
  - `ZRwin_of_ZRsharp` (`ν(R̂) > 0`) ; `window_step` (les deux conditions sont utilisées).
- **Résultat** : `lyapL_le_Rhat` (sous `ZRwin`), `lyapL_le_Rhat_of_ZRsharp` (sous `ZRsharp`).
- **Portée** : conditions **suffisantes** ; il n'est pas prétendu qu'elles soient nécessaires.

### CN-B-ζ — signe de `ζ` dans `B`

- **Constat** : `‖f_i‖ ≤ B = ζ√d + u_max` suppose `ζ ≥ 0`, que ni le manuscrit ni A n'imposent.
- **Formalisation** : hypothèse `0 ≤ ζ` (`BoundednessHyp.hzeta`, et en B2 pour l'estimation de
  flot) ; `EnergyParams.norm_forcing_le` (sous `0 ≤ ζ`) ; `norm_forcing_le_abs` (forme générale,
  avec `|ζ|`).
- **Préférence pour une révision future** : remplacer `ζ` par `|ζ|` dans `B`. Non appliquée : la
  chaîne des constantes n'est pas recalculée.
- **Indépendance** : le comptage des sauts (B3a) ne dépend pas du signe de `ζ`.

## 3. Précisions

### PD-B-C — notation `C`

- **Statut documentaire vérifié** (B0, confirmé à la validation de B3a) : au tag, l'annexe B
  définit `R_∞ = b/(2a)` (l. 815) mais écrit encore `2r_J C` et `r_J C` (l. 883, 897) ;
  `IWS_PART_I.tex` aussi (l. 1153, 1165). `C = b/(2a)` n'est défini que dans l'instantané anglais
  `tex/IWS_ANNEXE_B.tex` (l. 812).
- **Nature** : harmonisation de notation ; `C` est l'ancien nom de `R_∞`.
- **Formalisation** : seul `EnergyParams.Rinf` existe ; `two_rJ_Rinf_eq` donne
  `2 r_J R_∞ = r_J b/a`.

### PD-B-ν — temps de séjour

- **Constat** : `δ(K) = (1-r_P)Θ/ν(K)` suppose `ν(K) > 0` ; A admet `κ₁ = κ₂ = 0`.
- **Formulation certifiée** : pour toute fenêtre `T > 0` avec `T·ν(K) ≤ (1-r_P)Θ`, au plus un saut
  par nœud (`card_jumpsOf_window_le_one`), au plus `N` sauts (`card_jumps_window_le`). Inégalité
  sans division `(1-r_P)Θ ≤ ν(K)(t_k - t_j)` (`dwell_le`) ; `δ(K)` retrouvé si `ν(K) > 0`
  (`delta_le_dwell`) ; aucun ressaut si `ν(K) = 0` (`not_two_jumps_of_nu_eq_zero`).
- **`ν = 0` n'est pas exclu** des résultats finaux.

### PR-B-A — cadre de la proposition

- Exécution hybride de Carathéodory de A ; hypothèses de A (`Θ > 0`, `0 ≤ r_P < 1`,
  `0 ≤ r_V ≤ 1`, `FlowHyp`), admissibilité initiale `0 ≤ P_i ≤ Θ` pour l'existence ; temps
  `t ≥ t₀` et **points `(t,j)` du domaine hybride**, états intermédiaires de cascade compris ;
  `ℒ(x₀) ≤ R`.
- **Formalisation** : `BoundednessHyp`, `lyapL_le_Rhat`, `exists_execution_lyapL_le_Rhat`.

### PR-B-franch — argument de premier franchissement

- **Constat** : l'argument du manuscrit est esquissé ; lu tel quel (« tant que `ℒ ≤ R̂`, au plus
  `N` sauts »), il est circulaire.
- **Démonstration certifiée** (B3b) :
  - **récurrence sur l'indice hybride** `k ∈ ℕ` (`envInv_steps`), et non sur un premier instant
    réel de franchissement ;
  - **invariant compté** `EnvInv` : `ℒ(t,j) ≤ (1+q)^c F_{t-w(t)}(R)`, `c ≤ N`, où `c` est le nombre
    **exact** de sauts déjà effectués dans la fenêtre courante (`jumpsInWindow`) ;
  - **conventions aux frontières** : fenêtres semi-ouvertes `[t₀+nT, t₀+(n+1)T)` ; un saut au
    temps `t₀+nT` appartient à la fenêtre qui commence ; référence à l'état pré-saut ; ni perte ni
    double comptage ;
  - **saut critique** : compté par B3a avec la seule enveloppe sur les segments `m ≤ j` (états
    pré-saut) ; borne de saut lue sur l'état pré-saut ; **aucune hypothèse énergétique sur l'état
    résultant** ;
  - segments coupés par une frontière (`segment_window`), segments de durée nulle, cascades, flot
    final.
- **Non-circularité** : l'invariant au point `(segStart(j+1), j+1)` est déduit de `D(j)` seul ; la
  récurrence est bien fondée sur `ℕ`.
- **Non-Zénonicité** : **non utilisée** dans la preuve de bornitude (`lyapL_le_Rhat`) ; elle
  n'intervient, par A, que pour la couverture de `[t₀, ∞)` dans `exists_execution_lyapL_le_Rhat`.
  **Aucune généralisation aux exécutions zénoniques** n'est revendiquée.
- **Statut** : point de vigilance **levé** à la validation de B3b ; conservé comme **précision**
  relative à la démonstration du manuscrit.

### PR-B-trace — origine des bornes

- `m₀I ⪯ M(τ) ⪯ I` vaut pour **tout** `τ` (A) ; seules `Γ̄` et `μ` dépendent de `τ̄`.
- La borne de trace se propage à tout le domaine hybride (`τ` inchangé aux sauts) :
  `norm_tau_le_taubar_hybridDomain`, `Gamma_le_hybridDomain`, `norm_DMvec_le_hybridDomain`.
- Hypothèses initiales explicites : `‖τ_i(x₀)‖ ≤ τ̄` et `α√d/β ≤ τ̄`.
- **Indépendance** : la borne de trace ne dépend pas de la bornitude énergétique (B2, § 10).

## 4. Enrichissements

| Code | Énoncé certifié | Déclarations | Limite |
|---|---|---|---|
| E-B-ε | `ε < γ₀/(2(1+Γ̄²/m₀))` et `0 < γ₀ ≤ Γ̄` impliquent `ε < √m₀/2` | `EnergyHyp.eps_lt_sqrt` | la clause du manuscrit est redondante mais correcte |
| E-B-c± | `\|Σ H_i·V_i\| ≤ E/√m₀`, d'où `c± = 1 ± ε/√m₀` | `equiv_bounds_sharp`, `EnergyParams.lyapL_equiv_sharp` | les constantes du manuscrit restent celles des énoncés principaux |
| E-B-saut | `Δℒ ≤ (1-r_V)ε²‖H_{i*}‖²/(2(1+r_V))` | `jump_increment_sharp`, `lyapL_fullJumpStep_sub_le_sharp` | non utilisé dans la bornitude |
| E-B-comb | facteur `(1 - e^{-2aT})` devant `b/(2a)` ; combinaison à facteur exact sur tout préfixe hybride | `flow_then_jump`, `flowBound`, `lyapL_le_prefix` (forme du manuscrit : `lyapL_le_prefix_weak`) | aucune optimisation des constantes |
| E-B-S | `(S)` ⇔ existence d'un `ε` admissible, sous `m₀ > 0` | `exists_eps_of_S`, `S_of_eps`, `EnergyParams.exists_eps`, `EnergyParams.SCond_of_EpsAdm` | équivalence **algébrique** ; `(S)` n'est pas présentée comme nécessaire à la bornitude |
| E-B-nonvac | témoin conjoint de toutes les hypothèses finales, paramètres admissibles de A | `witnessParams`, `witness_energyHyp`, `witness_Rinf`, `exists_witness` | voir § 5 |

## 5. Portée du témoin E-B-nonvac

- **Régime** : `λ = 0`, `ζ = 0`, `u_max = 0`, entrée nulle (`B = 0`, `R_∞ = 0`), `κ₁ = κ₂ = 1`,
  `κ₃ = 1`, `r_P = r_V = 1/2`, `τ̄ = √d`, `ε = 1/8`.
- **Hypothèses exactes** : trace initiale **nulle** ; pressions initiales positives ; `R = ℒ(x₀) + 1`
  (borne énergétique initiale) ; `T = log(2r_J)/(2a)` ; `Θ = 2Tν(R̂) + Σ P_i(x₀) + 1`.
- **Liberté de `H` et `V` initiaux** : sous ces conditions seulement, les paramètres `R`, `T`, `Θ`
  étant choisis **après** `x₀`.
- **Trois notions distinctes** : satisfaction des hypothèses (établie) ; existence d'une exécution
  bornée (établie) ; occurrence effective de sauts, Kairos (**non établie**).
- **Non revendiqué** : `B > 0`, `λ = 2`. Aucun témoin supplémentaire.

## 6. Éléments non formalisés

- Les six sources de conservatisme (`annexe-energie-limites`) : interprétatif.
- `(S)` non satisfaite pour `λ = 2`, déficits `5,5·10³`, `2,2·10³`, `1,027`, `1,12` :
  `[PROP-NUM]`.
- Simulations bornées : numérique.
- **Question ouverte du régime principal `λ = 2`** : préservée ; aucun énoncé Lean ne la suggère.
- Aucune nouvelle fonctionnelle de Lyapunov, aucun affaiblissement de `(S)`, aucune optimisation des
  constantes.

## 7. Divergences entre manuscrit et formalisation

| Point | Manuscrit | Lean | Code |
|---|---|---|---|
| Conditions finales | `(S)`, `(Z_R^♯)` (une seule condition encadrée nommée) | `ZRsharp` = conjonction ; `ZRwin` principale | CN-B-ZR |
| Signe de `ζ` | implicite | `0 ≤ ζ` | CN-B-ζ |
| Notation | `C` | `R_∞` | PD-B-C |
| `δ(K)` | division par `ν(K)` | fenêtre `T`, sans division ; `ν = 0` admis | PD-B-ν |
| « pour tout temps continu `t` » | `t` | points `(t,j)` du domaine hybride, `t ≥ t₀` | PR-B-A |
| Premier franchissement | esquisse | récurrence sur l'indice hybride | PR-B-franch |
| Borne de trace | implicite | hypothèses initiales explicites | PR-B-trace |

Aucune autre divergence n'est connue.
