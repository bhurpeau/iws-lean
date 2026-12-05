# Annexe B — B1 : constantes et fonctionnelles

- **Date** : 5 décembre 2026.
- **Statut** : **validé** (message « Annexe B — Validation de B1 et ouverture de B2 »),
  arbitrages intégrés au § 10. Commité sur `annexe-b/b1`.
- **Branche** : `annexe-b/b1`, ouverte sur `0e52b34` (B0 validé).
- **Autorisation** : message « Annexe B — Validation de B0 et ouverture de B1 ».
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_B.tex` au tag `iws-notations-v1.0` (`6ec4905`),
  identique à `HEAD` du dépôt IWS (`a129eb6`).

## 1. Fichiers

| Fichier | Nature |
|---|---|
| `IWS/AnnexB/Constants.lean` | nouveau : paramètres, constantes, conditions, lemmes scalaires, positivité |
| `IWS/AnnexB/Functionals.lean` | nouveau : `E`, `ℒ`, coercivité, équivalence, sauts, entrée, dérivée formelle |
| `IWS.lean` | deux lignes d'import ajoutées (`IWS.AnnexB.Constants`, `IWS.AnnexB.Functionals`) |
| `scripts/AuditB1.lean` | nouveau : audit ciblé B1 |
| `audits/AuditB1-lean-4.36.0.txt` | nouveau : sortie de l'audit ciblé |
| `docs/AnnexB/B1_rapport.md` | le présent rapport |

Aucun module de A, C, D, G, H–K ou L n'est modifié. Ni le manuscrit, ni `tex/`, ni aucun script
ou archive historique ne sont modifiés. `lakefile.toml` n'est pas modifié par B1 ; son changement
local reste non commité, et l'empreinte du diff reste `6c154e3…`.

## 2. Traduction

### 2.1 Paramètres et hypothèses

- `EnergyParams N d` regroupe les scalaires du manuscrit : `lam`, `gamma0`, `gamma1`, `alpha`,
  `beta`, `zeta`, `umax`, `kappa1`, `kappa2`, `Theta`, `rP`, `taubar`, `eps`. La structure ne
  porte **aucune** hypothèse.
- `EnergyHyp P` porte les hypothèses de signe et le choix de `ε` :
  - `0 ≤ λ`, `0 ≤ γ₁`, `0 ≤ α`, `0 ≤ β`, `0 ≤ τ̄` ;
  - `P.EpsAdm`.

  `γ₀ > 0` n'est pas supposé : il est **déduit** de `EpsAdm` (`EnergyHyp.gamma0_pos`). Les
  hypothèses de signe sont celles de `FlowHyp` (A), affaiblies quand c'est possible (`0 ≤ β` au
  lieu de `0 < β`).
- `τ̄` est un **paramètre**. `taubarOf α β τ₀` donne la valeur du manuscrit
  `max_i max{‖τ_i(t₀)‖, α√d/β}`, avec `norm_le_taubarOf` et `le_taubarOf`. Pour `N = 0`, la valeur
  est `α√d/β`. La propagation de la borne le long d'une exécution relève de B2.

### 2.2 Constantes

Elles sont formalisées **telles que le manuscrit les écrit**, sans recalcul de la chaîne :

| Constante | Lean | Constante | Lean |
|---|---|---|---|
| `m₀ = 1/(1+λ)` | `m0` | `b = (NB²/2)(1/A_V + ε²/A_H)` | `b` |
| `Γ̄ = γ₀ + γ₁τ̄` | `Gbar` | `d₀ = min(A_V, A_H)` | `d0` |
| `μ = L_M(λ)(α√d + βτ̄)` | `mu` | `a = d₀/(2c⁺)` | `a` |
| `B = ζ√d + u_max` | `B` | `q = ε²/(c⁻m₀)` | `q` |
| `c± = 1 ± 2ε/√m₀` | `cplus`, `cminus` | `r_J = (1+q)^N` | `rJ` |
| `A_V = γ₀ - ε(1+Γ̄²/m₀)` | `AV` | `R_∞ = b/(2a)` | `Rinf` |
| `A_H = 3εm₀/4 - μ/2` | `AH` | `R̂ = r_J(R + R_∞)` | `Rhat R` |
| `ν(K) = κ₁√(2K/(c⁻m₀)) + κ₂√(2K/c⁻)` | `nu K` | `δ(K) = (1-r_P)Θ/ν(K)` | `delta K` |

`L_M` est celle de A (`IWS.L_M`), réutilisée sans redéfinition.

### 2.3 Conditions

- `SCond` : `(S)`, `μ < 3m₀γ₀/(4(1+Γ̄²/m₀))`.
- `EpsAdm` : `2μ/(3m₀) < ε < γ₀/(2(1+Γ̄²/m₀))`.
- `ZRsharp R` : **forme corrigée CN-B-ZR**, conjonction de `r_J e^{-2aδ(R̂)} ≤ 1/2` et de
  `2r_J R_∞ ≤ R`. Conditions suffisantes seulement.
- `ZRwin R T` : **forme à fenêtre finie PD-B-ν**. Elle demande :
  - `0 < T` ;
  - `T·ν(R̂) ≤ (1-r_P)Θ` ;
  - `r_J e^{-2aT} ≤ 1/2` ;
  - `2r_J R_∞ ≤ R`.

  Elle n'exclut pas `ν(R̂) = 0`.

**Convention sur `δ`.** En Lean, `x/0 = 0`. Si `ν(K) = 0`, `δ(K) = 0` et la première clause de
`ZRsharp` se réduit à `r_J ≤ 1/2`, fausse puisque `r_J ≥ 1`. `ZRsharp` n'a donc de sens que pour
`ν(R̂) > 0`. `ZRwin_of_ZRsharp` en déduit `ZRwin` avec `T = δ(R̂)`, sous `ν(R̂) > 0`, `r_P < 1` et
`Θ > 0`. B3a et B3b raisonneront sur `ZRwin`, conformément à A-B4.

### 2.4 Fonctionnelles

- `‖H‖² = Σ_i ‖H_i‖²` est noté `sqH z`, et de même `sqV z`. La norme Lean de
  `Fin N → InternalVec d` est la norme sup ; elle n'est pas utilisée.
- `energyE lam z = Σ_i [½‖V_i‖² + ½⟪H_i, M(τ_i)H_i⟫]`.
- `lyapL lam eps z = energyE lam z + eps · Σ_i ⟪H_i, V_i⟫`.
- Les deux ne dépendent que de `H`, `V`, `τ` (`energyE_congr`, `lyapL_congr`).

### 2.5 Sauts

Le saut effectif de l'exécution hybride de A est `fullJumpStep`
(`IWS/Core/NonExplosion/HybridContinuation.lean`). Il multiplie `V_{i*}` par `r_V`, remet
`P_{i*}` à `r_PΘ`, et laisse `H`, `τ` et les autres nœuds inchangés.

Les résultats sont énoncés pour `fullJumpStep`, puis transférés à ses composantes :
- `jumpStepV` a le même effet sur `E` et `ℒ` ;
- `jumpStep` ne change ni `E` ni `ℒ`.

### 2.6 Dérivée formelle

`formalDerivL P G u t z` est l'évaluation, en un état `z` et à un instant `t`, de la
différentielle de `ℒ` sur le champ `F_A` de A :
- `F_A_H` pour `Ḣ`, `F_A_V` pour `V̇`, `F_A_tau` pour `τ̇` ;
- règle du produit écrite terme à terme, sans utiliser la symétrie dans la définition ;
- `Ṁ_i H_i` remplacé par `DM(τ_i)[τ̇_i] H_i`, via `DMmat` (A).

C'est une **fonction de l'état**. Aucun énoncé de B1 n'affirme que `ℒ` est dérivable le long
d'une trajectoire, ni que sa dérivée vaut `formalDerivL`. Le passage à une estimation le long d'un
segment de Carathéodory est reporté à B2. Ce passage demande l'entrée mesurable bornée, sans
continuité de `u` ni dérivabilité classique, et passera par Dini, l'intégrale ou la continuité
absolue.

## 3. Résultats démontrés (signatures exactes, sélection)

Notations : `P : EnergyParams N d`, `h : EnergyHyp P`, `z : ContinuousState N d`,
`G : Graph N`, `u : ℝ → Fin N → InternalVec d`.

### 3.1 Constantes (`Constants.lean`)

- `EnergyParams.exists_eps (hlam : 0 ≤ P.lam) (hS : P.SCond) : ∃ ε, 2 * P.mu / (3 * P.m0) < ε ∧ ε < P.gamma0 / (2 * (1 + P.Gbar ^ 2 / P.m0))`
- `EnergyParams.SCond_of_EpsAdm (hlam : 0 ≤ P.lam) (h : P.EpsAdm) : P.SCond`. C'est la
  réciproque, qui fait de `(S)` une condition exacte d'existence d'un `ε` admissible.
- Sous `h : EnergyHyp P` :

  | Énoncé | Énoncé |
  |---|---|
  | `eps_pos : 0 < P.eps` | `AH_pos : 0 < P.AH` |
  | `gamma0_pos : 0 < P.gamma0` | `d0_pos`, `a_pos` |
  | `AV_ge_half : P.gamma0 / 2 ≤ P.AV` | `cminus_pos : 0 < P.cminus` |
  | `AV_pos : 0 < P.AV` | `cminus_le_one`, `one_le_cplus`, `cplus_pos` |
  | `b_nonneg`, `q_nonneg` | `one_le_rJ`, `rJ_pos` |
  | `Rinf_nonneg` | `Rhat_nonneg (hR : 0 ≤ R)`, `le_Rhat (hR : 0 ≤ R) : R ≤ P.Rhat R` |

  Ainsi que `EnergyHyp.SCond : P.SCond`.
- `EnergyHyp.eps_lt_sqrt : P.eps < √P.m0 / 2` (**E-B-ε**). La clause `ε < √m₀/2` du
  manuscrit est redondante.
- `EnergyParams.nu_nonneg`, `delta_mul_nu`, `delta_pos`, `ZRwin_of_ZRsharp`, `two_rJ_Rinf_eq`.
- Lemmes scalaires du prototype, **certifiés** :
  - `equiv_bounds`, `exists_eps_of_S`, `S_of_eps` (nouveau) ;
  - `jump_increment`, `jump_mult`, `young_node`, `quadratic_part`, `to_linear_form` ;
  - `window_step`, `flow_then_jump`.
- Enrichissements, section `Sharp` : `equiv_bounds_sharp` (**E-B-c±**) et
  `jump_increment_sharp` (**E-B-saut**, nouveau en forme scalaire).

### 3.2 Coercivité et équivalence (`Functionals.lean`)

- `quad_node_bounds (hlam : 0 ≤ lam) (tau y) : 1 / (1 + lam) * ‖y‖ ^ 2 ≤ ⟪y, Mmat_apply lam tau y⟫ ∧ ⟪y, Mmat_apply lam tau y⟫ ≤ ‖y‖ ^ 2`.
  Valable pour **tout** `τ` (PR-B-trace).
- `inner_Mmat_apply_comm : ⟪x, Mmat_apply lam tau y⟫ = ⟪Mmat_apply lam tau x, y⟫`.
- Bornes de `E` :
  - `EnergyParams.energyE_lower (hlam) z : sqV z / 2 + P.m0 / 2 * sqH z ≤ energyE P.lam z` ;
  - `energyE_upper : energyE P.lam z ≤ (sqV z + sqH z) / 2`, puis `energyE_nonneg` ;
  - `sqV_le_energyE`, `sqH_le_energyE` ;
  - `norm_V_le_energyE : ‖z.V i‖ ≤ √(2 * energyE P.lam z)` ;
  - `norm_H_le_energyE : ‖z.H i‖ ≤ √(2 * energyE P.lam z / P.m0)`.
- `abs_cross_le z : |cross z| ≤ √(sqH z) * √(sqV z)`.
- **Équivalence** :
  `EnergyParams.lyapL_equiv (hlam : 0 ≤ P.lam) (heps : 0 ≤ P.eps) z : P.cminus * energyE P.lam z ≤ lyapL P.lam P.eps z ∧ lyapL P.lam P.eps z ≤ P.cplus * energyE P.lam z`.
- **E-B-c±**, séparé : `EnergyParams.lyapL_equiv_sharp`.
- Sous `h` :
  - `lyapL_nonneg`, `energyE_le_lyapL` ;
  - `sqH_le_lyapL : sqH z ≤ 2 * lyapL P.lam P.eps z / (P.cminus * P.m0)` ;
  - `sqV_le_lyapL : sqV z ≤ 2 * lyapL P.lam P.eps z / P.cminus` ;
  - `norm_H_le_lyapL`, `norm_V_le_lyapL` (bornes nodales utilisées par `ν`) ;
  - `lyapL_le_half_cplus : lyapL P.lam P.eps z ≤ P.cplus / 2 * (sqV z + sqH z)`.

### 3.3 Sauts

Sous le garde `hg : ∃ i, z.P i = Θ`, on note `i* = jumpNode z Θ hg`.

- **Effet exact sur `E`** :
  `energyE_fullJumpStep lam z Θ rP rV hg : energyE lam (fullJumpStep z Θ rP rV) = energyE lam z - 1 / 2 * (1 - rV ^ 2) * ‖z.V i*‖ ^ 2`.
- `energyE_fullJumpStep_le (hrV : rV ^ 2 ≤ 1) : energyE lam (fullJumpStep z Θ rP rV) ≤ energyE lam z`.
  Vaut pour tout état, garde actif ou non.
- **Effet exact sur `ℒ`** :
  `lyapL_fullJumpStep_sub … hg : lyapL lam eps (fullJumpStep z Θ rP rV) - lyapL lam eps z = -(1 / 2) * (1 - rV) * (1 + rV) * ‖z.V i*‖ ^ 2 - eps * (1 - rV) * ⟪z.H i*, z.V i*⟫`.
- **Forme additive** :
  `lyapL_fullJumpStep_sub_le (heps : 0 ≤ eps) … (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1) hg : … ≤ eps ^ 2 / 2 * ‖z.H i*‖ ^ 2`.
  Pour tout état : `lyapL_fullJumpStep_sub_le_sqH : … ≤ eps ^ 2 / 2 * sqH z`.
- **Forme multiplicative** :
  `EnergyHyp.lyapL_fullJumpStep_le h z Θ rP rV hrV0 hrV1 : lyapL P.lam P.eps (fullJumpStep z Θ rP rV) ≤ (1 + P.q) * lyapL P.lam P.eps z`.
- **E-B-saut**, séparé : `lyapL_fullJumpStep_sub_le_sharp : … ≤ (1 - rV) / (2 * (1 + rV)) * eps ^ 2 * ‖z.H i*‖ ^ 2`.
- Composantes :
  - `lyapL_jumpStepV`, `energyE_jumpStepV` : même effet que `fullJumpStep` ;
  - `lyapL_jumpStep`, `energyE_jumpStep` : invariance.

### 3.4 Entrée bornée

- `forcing G zeta u t z i = zeta • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i) + u t i`.
- `F_A_V_eq_forcing : F_A_V G lam γ₀ γ₁ ζ u t z i = -(Gamma γ₀ γ₁ (z.tau i)) • z.V i - Mmat_apply lam (z.tau i) (z.H i) + forcing G ζ u t z i`.
- `EnergyParams.norm_forcing_le P G u t z i (hzeta : 0 ≤ P.zeta) (hu : ‖u t i‖ ≤ P.umax) : ‖forcing G P.zeta u t z i‖ ≤ P.B`.
- `norm_forcing_le_abs` : la borne vaut avec `|ζ|` sans hypothèse de signe. C'est une
  généralisation hors manuscrit.

### 3.5 Dérivée formelle

- **Identité « en additionnant »** : `formalDerivL_eq P G u t z : formalDerivL P G u t z = ∑ i, (-(Γ_i - ε)‖V_i‖² - ε⟪H_i, M_iH_i⟫ - ε(Γ_i⟪H_i, V_i⟫) + ½⟪H_i, DM(τ_i)[τ̇_i]H_i⟫ + ⟪V_i, f_i⟫ + ε⟪H_i, f_i⟫)`.
  Elle établit l'annulation des termes mixtes `V_iᵀM_iH_i`, par symétrie de `M`.
- Bornes nodales :
  - `Gamma_ge`, `Gamma_le (hτ : ‖z.tau i‖ ≤ P.taubar)` ;
  - `norm_F_A_tau_le : ‖F_A_tau G P.alpha P.beta z i‖ ≤ P.alpha * √d + P.beta * P.taubar` ;
  - `inner_DMvec_le : ⟪z.H i, DMvec …⟫ ≤ P.mu * ‖z.H i‖ ^ 2`.
- **Partie quadratique** : `formalDerivL_le_quadratic`.
  - Hypothèses : `hlam`, `hgamma0 : 0 ≤ γ₀`, `hgamma1`, `halpha`, `hbeta`, `htaubar`,
    `heps : 0 ≤ ε`, `hτ : ∀ i, ‖z.tau i‖ ≤ P.taubar`.
  - Conclusion : `formalDerivL P G u t z ≤ -P.AV * sqV z - P.AH * sqH z + ∑ i, ⟪z.V i, f_i⟫ + P.eps * ∑ i, ⟪z.H i, f_i⟫`.
- **Absorption** : `EnergyHyp.formalDerivL_le_absorbed h (hzeta : 0 ≤ P.zeta) (hu : ∀ i, ‖u t i‖ ≤ P.umax) (hτ) : formalDerivL P G u t z ≤ -(P.AV / 2) * sqV z - P.AH / 2 * sqH z + P.b`.
- **Forme linéaire** : `EnergyHyp.formalDerivL_le h hzeta hu hτ : formalDerivL P G u t z ≤ -2 * P.a * lyapL P.lam P.eps z + P.b`.

Ces trois majorations sont **ponctuelles**, en un état et un instant. Elles ne portent sur aucune
trajectoire.

## 4. Résultats de A réutilisés (sans modification)

| Résultat | Module | Usage |
|---|---|---|
| `Mmat_apply`, `Mmat_quadratic_bounds`, `Mmat_isSymm` | `Core/Preconditioner` | `E`, coercivité, symétrie |
| `DMmat`, `DMmat_mulVec_norm_le_of_le`, `L_M`, `Gamma` | `Core/Preconditioner` | `μ`, `Ṁ`, `Γ` |
| `blockTanh`, `matMul`, `normalizedAdjacencyMatrix`, `norm_blockTanh_le_sqrt` | `Core/Relational` | entrée, `τ̇` |
| `F_A_H`, `F_A_V`, `F_A_tau` | `Core/VectorField` | dérivée formelle |
| `jumpNode`, `jumpStep`, `jumpStepV` et leurs lemmes | `Core/NonExplosion/JumpMechanics` | sauts |
| `fullJumpStep`, `fullJumpStep_H`, `fullJumpStep_tau`, `fullJumpStep_V_eq_jumpStepV_V` | `Core/NonExplosion/HybridContinuation` | saut effectif |

## 5. Écarts par rapport à B0

1. **Saut effectif.** B0 prévoyait `jumpStepV` et `jumpStep`, avec les imports `JumpMechanics` et
   `VectorField`. Le saut de l'exécution hybride de A est `fullJumpStep`. `Functionals.lean`
   importe donc `IWS.Core.NonExplosion.HybridContinuation`, et les composantes sont traitées comme
   corollaires.
2. **Regroupement des paramètres** dans `EnergyParams` et des hypothèses dans `EnergyHyp`.
   L'objectif est d'alléger les énoncés de B2 à B3b. Ce regroupement est un choix
   d'architecture : il n'introduit aucune hypothèse.
3. **`τ̄` paramètre**, avec `taubarOf` pour la valeur du manuscrit.
4. **`ZRwin`** est ajouté à côté de `ZRsharp`, conformément à A-B4 (PD-B-ν).
5. **Nouveaux lemmes scalaires** : `S_of_eps` (réciproque de `exists_eps_of_S`) et
   `jump_increment_sharp` (forme scalaire de E-B-saut). Aucun lemme du prototype n'a été modifié
   dans son énoncé.
6. **Hypothèse `ζ ≥ 0`** signalée ; voir § 6.
7. Le prototype `docs/AnnexB/prototype/B0Proto.lean.txt` n'est pas modifié et reste hors build.

## 6. Difficultés mathématiques

- **Signe de `ζ` (requalifié en correction nécessaire **CN-B-ζ**, § 10).** La borne `‖f_i‖ ≤ B := ζ√d + u_max` suppose
  `ζ ≥ 0`. Ni le manuscrit (annexe B, partie I, annexe A) ni `FlowHyp` ne l'énoncent.
  - Si `ζ < 0`, `B` peut être inférieur à `‖f_i‖`, voire négatif.
  - B1 prend `0 ≤ ζ` comme hypothèse explicite, uniquement là où elle sert (`norm_forcing_le` et
    ses conséquences).
  - Deux options sont soumises à arbitrage :
    - **(a)** ajouter `ζ ≥ 0` aux hypothèses de la proposition B ;
    - **(b)** remplacer `ζ` par `|ζ|` dans `B` (forme `norm_forcing_le_abs`).

  Aucune décision n'est prise dans le code au-delà de l'hypothèse explicite.
- **`δ(K)` pour `ν(K) = 0`** : voir § 2.3. La forme du manuscrit est dégénérée en Lean. `ZRwin` est
  la forme de travail.
- **`r_V`.** Le manuscrit pose `0 ≤ r_V < 1`. Les sauts sont démontrés sous `0 ≤ r_V ≤ 1`, et
  `E⁺ ≤ E⁻` sous `r_V² ≤ 1`. Ce sont des hypothèses minimales.
- Aucune autre insuffisance du manuscrit n'a été rencontrée en B1. Les calculs des sections
  traitées sont exacts.

## 7. Difficultés techniques

- Le passage `⟪·,·⟫` ↔ sommes de coordonnées, et la symétrie de `M` via `Mmat_isSymm`, se font par
  `PiLp.inner_apply` et `Matrix.dotProduct_mulVec`.
- **Attribution partagée de lemmes engendrés.** `IWS.F_A_H.eq_1` existait déjà dans
  `IWS.AnnexC.Homogeneous`, et `IWS.jumpNode.congr_simp` dans `IWS.Core.Hybrid.WellPosedness`.
  Ces lemmes sont réengendrés dans `Functionals.lean`. Dans l'environnement complet, ils sont
  attribués à B ; l'audit ciblé les liste donc sous B. Les audits historiques n'en sont pas
  affectés (§ 8.3).
- Aucune augmentation de `maxHeartbeats` ni de `maxRecDepth`. Aucun `sorry`, `admit`, `axiom` ni
  `native_decide`.

## 8. Compilation et audits

### 8.1 Compilation

- `lake env lean` : `Constants.lean` et `Functionals.lean` compilent **sans erreur ni
  avertissement**.
- `lake build` intégral : succès, **6754 tâches**, contre 6750 avant B1. Aucun avertissement dans
  les modules B ; les avertissements de dépréciation de A sont préexistants.

### 8.2 Audit ciblé (`scripts/AuditB1.lean`, archive `audits/AuditB1-lean-4.36.0.txt`)

- **183** constantes non internes, réparties ainsi :
  - **145 écrites** : 112 théorèmes, 31 définitions, 2 structures ;
  - **38 engendrées** : projections et champs des structures, `rec`, `casesOn`, `noConfusion`,
    `mk.inj`, `eq_1`, `congr_simp`.
- Toutes dépendent exactement de `[Classical.choice, Quot.sound, propext]`.
- Axiomes hors liste autorisée : **aucun**.

### 8.3 Audit global et non-régression

- `AuditAxioms` : **1893** théorèmes, axiomes `[Quot.sound, Classical.choice, propext]`, aucun
  `sorryAx`.
  - Le même audit, rejoué **sans** les imports B, donne **1770**, chiffre inchangé.
  - B1 ajoute donc 123 noms de théorèmes : 125 théorèmes ciblés, moins les 2 lemmes engendrés
    partagés (§ 7).
- 25 lignes historiques `#print axioms` (A, C, D) : identiques.
- Comparaisons normalisées (`compare_audit_inventory.py`, `compare_abstract_audit.py`) :

| Audit | Résultat |
|---|---|
| `AuditL1`, `AuditL2`, `AuditL3`, `AuditHK1a`, `AuditHK1b`, `AuditLeanForControl` | identiques octet pour octet |
| `AuditLCertification`, `AuditHK2` à `AuditHK4`, `AuditHKAttribution`, `AuditHKEquations`, `AuditScalarInstance` | identiques en contenu |
| `AuditAnnexG` (G11a) | identique en contenu (353 = 242 + 111 ; couche réponse 141) ; écarts de format F1, F2 historiques |
| `AuditScalarCertification` (G11b) | identique hors ligne `CHOICE`, écart de format historique validé |
| `AuditHKCertification` (HK5) | identique hors ligne `CIRC`, écart validé en L4 (importateur L → K) ; B n'importe aucun module H–K |

### 8.4 Intégrité

- `lean-toolchain`, `lake-manifest.json` et `tex/` sont inchangés.
- `IWS_ANNEXE_B.tex` est identique au tag ; le dépôt IWS est propre.
- 7 tags locaux, objets inchangés. `annex-a-certified-v4.33.1` reste non publié.

## 9. Prochain objectif

Après validation de B1, et sur autorisation :
1. commit de B1 sur `annexe-b/b1`, sans `lakefile.toml` ;
2. ouverture de B2 (`FlowEstimate.lean`) :
   - propagation de la borne de trace le long de l'exécution ;
   - estimation de flot `ℒ(t+T) ≤ e^{-2aT}ℒ(t) + R_∞(1-e^{-2aT})` le long d'un segment de
     Carathéodory, avec entrée mesurable bornée, par réutilisation des techniques intégrales et de
     Dini de A.

**Points soumis à arbitrage** :
- PD-B-ζ, options (a) ou (b) ;
- validation de l'architecture `EnergyParams` / `EnergyHyp` ;
- validation de l'import de `HybridContinuation` dans `Functionals.lean`.

## 10. Arbitrages intégrés (message « Annexe B — Validation de B1 et ouverture de B2 »)

- **Validation** :
  - `Constants.lean`, `Functionals.lean`, ce rapport et les éléments d'audit associés ;
  - les 145 déclarations écrites ;
  - `EnergyParams` et `EnergyHyp` ;
  - l'import de `HybridContinuation` ;
  - la paramétrisation par `taubar` avec `taubarOf` ;
  - les résultats sur `fullJumpStep` et leurs transferts.

  Aucune reprise de preuve n'est demandée. E-B-ε, E-B-c± et E-B-saut restent séparés.
- **CN-B-ζ** : PD-B-ζ devient une correction nécessaire de la majoration du forçage. Le détail est
  dans `B0_propositions.md` § 1.
  - Les constantes du manuscrit restent formalisées sous `ζ ≥ 0` explicite.
  - La majoration générale en `|ζ|` (`norm_forcing_le_abs`) est conservée.
  - **Propagation vérifiée** : l'hypothèse `hzeta : 0 ≤ P.zeta` n'intervient que dans
    `EnergyParams.norm_forcing_le` et, par lui, dans `EnergyHyp.formalDerivL_le_absorbed` et
    `EnergyHyp.formalDerivL_le`. C'est exactement l'ensemble des résultats qui majorent `‖f_i‖`
    par `B`.
  - Les autres résultats où `B` figure n'utilisent pas de signe de `ζ`, car `B` n'y entre que par
    `B²` : `b`, `b_nonneg`, `Rinf`, `Rinf_nonneg`.
  - `B_nonneg` suppose `ζ ≥ 0`, mais aucun résultat ne l'utilise.
- **E-B-S** est recensé (`B0_propositions.md` § 3) : `(S)` équivaut à l'existence d'un `ε`
  admissible (`exists_eps_of_S`, `S_of_eps`). Cette équivalence vaut **sous `m₀ > 0`**, seule
  hypothèse algébrique de ces deux lemmes. `(S)` n'est présentée ni comme nécessaire à la
  bornitude, ni comme nécessaire à toute estimation dissipative. La question ouverte du régime
  principal `λ = 2` est préservée.
- **Temps de séjour** :
  - `ZRsharp`, `ZRwin` et `ZRwin_of_ZRsharp` sont validés ;
  - **`ZRwin` est la formulation principale de B3a et B3b** ;
  - lire `δ(K)` comme un temps de séjour exige `ν(K) > 0` ;
  - la valeur `δ = 0` produite par la division par zéro en Lean n'est pas une durée physique ;
  - `ν = 0` n'est pas exclu du résultat final.
- **Décomptes retenus provisoirement** :
  - 145 déclarations écrites (112 théorèmes, 31 définitions, 2 structures) ;
  - 183 constantes à l'audit ciblé ;
  - 123 théorèmes supplémentaires au critère global ;
  - 1893 théorèmes à l'audit global IWS.

  Les déplacements d'attribution de `F_A_H.eq_1` et `jumpNode.congr_simp` sont documentés au § 7.
  En B4, on distinguera trois choses :
  - la provenance définitionnelle ;
  - l'attribution technique ;
  - les nouvelles constantes.
- **Versionnement** : commit et push de B1 autorisés. `main`, les tags, les scripts et
  inventaires historiques, et la modification locale de `lakefile.toml` sont préservés.
- **B2** est autorisé sur `annexe-b/b2`.
