# Annexe B — B2 : estimation de flot (`FlowEstimate.lean`)

- **Statut** : **validé** (message « Annexe B — Validation de B2 et ouverture de B3a »), commité
  sur `annexe-b/b2` (issue de `6b78ec9`). Les 32 déclarations écrites, l'approche par absolue
  continuité et dérivée presque partout, et les audits sont validés. Aucune preuve n'est à refaire.
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_B.tex` au tag `iws-notations-v1.0` (`6ec4905`),
  sections :
  - `annexe-energie-hypotheses` (borne de trace, `Γ̄`, `μ`) ;
  - `annexe-energie-derivee-flot` ;
  - `annexe-energie-entree-bornee`, avec l'estimation encadrée
    `ℒ(t+T) ≤ e^{-2aT}ℒ(t) + b/(2a)(1-e^{-2aT})`.
- **Dossiers** : `B0_conception.md`, `B0_propositions.md` (amendés), `B1_rapport.md`.
- **Aucun manuscrit** n'est modifié, ni aucun module certifié, script historique ou copie `tex/`.

## 1. Résultats démontrés

Module : `IWS/AnnexB/FlowEstimate.lean`, 624 lignes, espace `IWS.AnnexB`.

**32 déclarations écrites** : 28 théorèmes et 4 définitions.

### 1.1 Lemmes génériques (section `Generic`)

| Nom | Énoncé |
|---|---|
| `le_of_ae_hasDerivAt_le_linear` | lemme de comparaison, forme presque partout (voir § 3) |
| `ac_const`, `ac_norm`, `ac_norm_sq`, `ac_inner`, `ac_inv_of_one_le`, `ac_finset_sum` | stabilité de l'absolue continuité sur un intervalle : constantes, norme, carré de la norme, produit scalaire (par polarisation), inverse d'une fonction `≥ 1`, sommes finies |
| `lipschitzOnWith_inv_Ici_one` | `x ↦ x⁻¹` est 1-lipschitzienne sur `[1,+∞)` |

### 1.2 Forme explicite de `M` (section `Precond`)

| Nom | Énoncé |
|---|---|
| `aM` (déf.) | `a(τ) = λ/(1+(1+λ)‖τ‖²)` |
| `Mmat_apply_eq` | `M(τ)y = y - a(τ)(τ·y)τ` |
| `DMvec_eq` | forme explicite de `DM(τ)[h]y` |
| `hasDerivAt_Mmat_apply_comp` | règle de chaîne : `d/dt M(τ(t))H(t) = DM(τ)[τ']H + M(τ)H'` (sous `0 ≤ λ`) |

### 1.3 Dérivée et absolue continuité de `ℒ` le long d'une courbe (section `Curve`)

| Nom | Énoncé |
|---|---|
| `hasDerivAt_lyapL_comp` | si `H_i`, `V_i`, `τ_i` sont dérivables en `t`, alors `ℒ∘z` l'est, de dérivée égale, terme à terme, au corps de `formalDerivL` (B1) |
| `inner_Mmat_apply_self_eq` | `yᵀM(τ)y = ‖y‖² - a(τ)(τ·y)²` |
| `ac_lyapL_comp` | composantes absolument continues ⇒ `ℒ∘z` absolument continue |

### 1.4 Segments de Carathéodory (section `Segment`)

| Nom | Énoncé |
|---|---|
| `segment_clamp` | prolongement continu par troncature, de champ uniformément borné ; même construction que `segment_facts` (A) |
| `exists_lipschitzOnWith_segment` | l'état est lipschitzien sur le segment |
| `norm_tau_le_segment` | `‖τ_i(t)‖ ≤ max(‖τ_i(a)‖, α√d/β)` |
| `projH`, `projV`, `projTau` (déf.) | projections continues linéaires de `StateVec N d` |
| **`lyapL_le_segment`** | **estimation de flot effective sur un segment** |

### 1.5 Exécution hybride (sections `Hybrid`, `HybridEnergy`)

| Nom | Énoncé |
|---|---|
| `tau_after_jump` | invariance de la trace au saut |
| `norm_tau_le_segStart` | borne de trace aux débuts de segment, par récurrence |
| **`norm_tau_le_hybridDomain`** | `‖τ_i(t,j)‖ ≤ max(‖τ_i(t₀)‖, α√d/β)` sur tout le domaine hybride |
| `norm_tau_le_taubar_hybridDomain` | forme `τ̄` |
| `norm_tau_le_taubarOf_hybridDomain` | la valeur du manuscrit `taubarOf` (B1) convient |
| **`Gamma_le_hybridDomain`** | `Γ(τ_i) ≤ Γ̄` sur le domaine |
| **`norm_DMvec_le_hybridDomain`** | `‖DM(τ_i)[τ̇_i]y‖ ≤ μ‖y‖` sur le domaine |
| **`lyapL_le_step`** | estimation de flot sur tout sous-segment d'un pas |
| **`lyapL_le_finalFlow`** | estimation de flot sur tout sous-segment du flot final |
| `flowBound_le` | forme affaiblie du manuscrit, `… ≤ e^{-2aT}ℒ + b/(2a)` |

## 2. Signatures exactes des résultats principaux

Abréviations du rapport, et non du code :
- `S(w) := stateVecToContinuousState w` ;
- `F := F_A_bundle G P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 u`.

```lean
theorem le_of_ae_hasDerivAt_le_linear {f : ℝ → ℝ} {t1 t2 a b : ℝ} (ha : 0 < a) (h12 : t1 ≤ t2)
    (hAC : AbsolutelyContinuousOnInterval f t1 t2)
    (hD : ∀ᵐ t ∂volume.restrict (Icc t1 t2), ∃ D, HasDerivAt f D t ∧ D ≤ -2 * a * f t + b) :
    f t2 ≤ Real.exp (-2 * a * (t2 - t1)) * f t1
      + b / (2 * a) * (1 - Real.exp (-2 * a * (t2 - t1)))

theorem norm_tau_le_segment
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → StateVec N d} (hc : ContinuousOn γ (Icc a b))
    (hs : IsCaratheodorySolutionOn γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) a (γ a) (Icc a b))
    (i : Fin N) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖(S (γ t)).tau i‖ ≤ max ‖(S (γ a)).tau i‖ (alpha * Real.sqrt d / beta)

theorem lyapL_le_segment [NeZero N] {P : EnergyParams N d} (h : EnergyHyp P)
    (hzeta : 0 ≤ P.zeta) {kappa3 : ℝ}
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → StateVec N d} (hc : ContinuousOn γ (Icc a b))
    (hs : IsCaratheodorySolutionOn γ F a (γ a) (Icc a b))
    (htr : ∀ t ∈ Icc a b, ∀ i, ‖(S (γ t)).tau i‖ ≤ P.taubar)
    {t1 t2 : ℝ} (ha1 : a ≤ t1) (h12 : t1 ≤ t2) (h2b : t2 ≤ b) :
    lyapL P.lam P.eps (S (γ t2))
      ≤ Real.exp (-2 * P.a * (t2 - t1)) * lyapL P.lam P.eps (S (γ t1))
        + P.b / (2 * P.a) * (1 - Real.exp (-2 * P.a * (t2 - t1)))

theorem tau_after_jump {e : HybridExecution G0 lam … u Theta rP rV t0 x0} {j : ℕ}
    (hj : IsEnabledJump e j) :
    (S (e.state (j + 1) (e.segStart (j + 1)))).tau = (S (e.state j (e.segStart (j + 1)))).tau

theorem norm_tau_le_hybridDomain
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (e : HybridExecution G0 lam … u Theta rP rV t0 x0) {p : ℝ × ℕ} (hpD : p ∈ hybridDomain e)
    (i : Fin N) :
    ‖(S (e.state p.2 p.1)).tau i‖ ≤ max ‖(S x0).tau i‖ (alpha * Real.sqrt d / beta)

theorem Gamma_le_hybridDomain (hgamma1 : 0 ≤ P.gamma1) (hp : FlowHyp P.lam … kappa3 P.umax u)
    (e : HybridExecution G0 P.lam … kappa3 u Theta rP rV t0 x0)
    (h0 : ∀ i, ‖(S x0).tau i‖ ≤ P.taubar) (hα : P.alpha * Real.sqrt d / P.beta ≤ P.taubar)
    {p : ℝ × ℕ} (hpD : p ∈ hybridDomain e) (i : Fin N) :
    Gamma P.gamma0 P.gamma1 ((S (e.state p.2 p.1)).tau i) ≤ P.Gbar

theorem norm_DMvec_le_hybridDomain (h : EnergyHyp P) (hp : …) (e : …) (h0 : …) (hα : …)
    {p : ℝ × ℕ} (hpD : p ∈ hybridDomain e) (i : Fin N) (y : InternalVec d) :
    ‖DMvec P.lam ((S (e.state p.2 p.1)).tau i)
        (F_A_tau (e.graph p.2) P.alpha P.beta (S (e.state p.2 p.1)) i) y‖ ≤ P.mu * ‖y‖

theorem lyapL_le_step [NeZero N] (h : EnergyHyp P) (hzeta : 0 ≤ P.zeta) (hp : …) (e : …)
    (h0 : ∀ i, ‖(S x0).tau i‖ ≤ P.taubar) (hα : P.alpha * Real.sqrt d / P.beta ≤ P.taubar)
    {j : ℕ} (hprev : ∀ k < j, IsCaratheodoryStep e k) (hj : IsCaratheodoryStep e j)
    {t1 t2 : ℝ} (h1 : e.segStart j ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 ≤ e.segStart (j + 1)) :
    lyapL P.lam P.eps (S (e.state j t2))
      ≤ Real.exp (-2 * P.a * (t2 - t1)) * lyapL P.lam P.eps (S (e.state j t1))
        + P.b / (2 * P.a) * (1 - Real.exp (-2 * P.a * (t2 - t1)))

theorem lyapL_le_finalFlow [NeZero N] (h) (hzeta) (hp) (e) (h0) (hα) {j : ℕ}
    (hprev : ∀ k < j, IsCaratheodoryStep e k) (hj : IsCaratheodoryFinalFlow e j)
    {t1 t2 : ℝ} (h1 : e.segStart j ≤ t1) (h12 : t1 ≤ t2) : -- même conclusion
```

L'origine des temps `t₁` est quelconque dans le segment. La durée est `T = t₂ - t₁`, et tout
sous-segment admissible est couvert, y compris `T = 0`.

## 3. Méthode analytique

C'est l'approche **presque partout, par absolue continuité**, celle de `gronwall_Y` dans A. B0
amendé l'autorise : « ou passe par l'absolue continuité ».

1. **Régularité de l'état.** `γ(x) - γ(y) = ∫_y^x F(r, γ_c(r)) dr`, où `γ_c` est le prolongement
   tronqué.
   - Le champ est borné le long de `γ_c` (`norm_F_A_bundle_le`, `boundL`, A).
   - L'intégrabilité vient de la propriété de Carathéodory de `F_A_bundle`
     (`isCaratheodory_F_A_bundle`, `IsCaratheodory.comp_intervalIntegrable`, A).
   - Donc `γ` est lipschitzien sur `[a,b]`.
   - **Aucune continuité de `u`** n'est utilisée. `u` reste mesurable et bornée (`FlowHyp.hu`,
     `hu_umax`).
2. **Régularité de `H`, `V`, `τ`, `M`, `ℒ`.**
   - `H_i`, `V_i`, `τ_i` sont lipschitziennes, comme composées de `γ` par des projections
     linéaires continues, donc absolument continues.
   - `M(τ)H` est explicite : `H - a(τ)(τ·H)τ`, avec `a(τ) = λ·(1+(1+λ)‖τ‖²)⁻¹`. Le
     dénominateur est `≥ 1`, donc son inverse est absolument continu (`ac_inv_of_one_le`).
   - `ℒ∘γ` est absolument continue par produits, sommes et produits scalaires
     (`ac_lyapL_comp`).
   - **`V` n'est pas supposée classiquement dérivable.**
3. **Dérivée presque partout.**
   - `segment_facts` (A) fournit, presque partout sur `[a,b]`, `HasDerivWithinAt γ (F t (γ t))`.
   - Aux points intérieurs, c'est-à-dire presque partout, puisque `Ioo =ᵐ Icc`, on obtient
     `HasDerivAt`.
   - En ces points, la règle de chaîne (`hasDerivAt_lyapL_comp`, `hasDerivAt_Mmat_apply_comp`)
     donne pour dérivée de `ℒ∘γ` **exactement** `formalDerivL P G u t (γ t)` de B1.
4. **Majoration.**
   - En ces seuls points, `EnergyHyp.formalDerivL_le` (B1) donne `D ≤ -2aℒ + b`.
   - Elle requiert `‖u(t)‖ ≤ u_max`, qui vaut pour tout `t` (`hu_umax`), et la borne de trace au
     point.
   - **La majoration de la dérivée formelle n'est jamais utilisée comme substitut** : elle n'est
     invoquée qu'en un point où elle est la dérivée effective.
5. **Intégration.**
   - `g = e^{2a(t-t₁)}ℒ` est absolument continue, et `g' ≤ e^{2a(t-t₁)}b` presque partout.
   - Le théorème fondamental pour les fonctions absolument continues
     (`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, Mathlib) puis
     `integral_mono_ae_restrict` donnent l'estimation exponentielle avec le facteur
     `(1 - e^{-2aT})`.

**Borne de trace.**
- Elle vient de `norm_tau_le_max_on` (A, variation de la constante pour
  `τ̇ = α tanh(·) - βτ`).
- Elle ne dépend que de l'équation de `τ` et de `‖tanh‖ ≤ √d` : **aucune borne énergétique**.
- Elle se propage aux sauts par `fullJumpStep_tau` et
  `stateVecToContinuousState_continuousStateToStateVec` (A).
- Elle se propage à tout le domaine hybride par récurrence sur `j` : pas et flot final.

## 4. Hypothèses utilisées

- `EnergyHyp P` (B1) :
  - `hlam`, pour la règle de chaîne, l'absolue continuité de `a(τ)` et la majoration ;
  - les autres champs uniquement via `formalDerivL_le` et ses constantes (`a > 0`, `b ≥ 0`).
- `hzeta : 0 ≤ P.zeta` : **uniquement** via `formalDerivL_le` (CN-B-ζ, forme du manuscrit). La
  borne de trace, `Γ̄`, `μ` et la régularité n'en dépendent pas.
- `FlowHyp` (A) :
  - mesurabilité et borne de `u` ;
  - signes des paramètres ;
  - `β > 0`.

  Elle est utilisée par `segment_facts`, `segment_clamp` et `norm_tau_le_max_on`.
- `[NeZero N]` : imposé par `segment_facts` (A), seulement dans les trois estimations de flot.
- Segment : `ContinuousOn` et solution de Carathéodory, exactement les deux premières clauses de
  `IsCaratheodoryFlowSegment`. La clause de garde **n'est pas utilisée**.
- Trace : `∀ i, ‖τ_i(x₀)‖ ≤ τ̄` et `α√d/β ≤ τ̄`, satisfaites par `τ̄ = taubarOf …` (B1). Sur un
  segment isolé, l'hypothèse est la borne `≤ τ̄` le long du segment.
- `Θ`, `r_P`, `r_V` restent quelconques : l'estimation de flot ne dépend pas du saut.

## 5. Résultats de A et de B1 réutilisés (non modifiés)

- **A** :
  - `segment_facts` ;
  - `isCaratheodory_F_A_bundle`, `IsCaratheodory.comp_intervalIntegrable` ;
  - `boundL`, `boundL_pos`, `boundL_ge_term{H,V,Tau,P}`, `norm_F_A_bundle_le` ;
  - `clampIcc`, `continuous_clampIcc`, `clampIcc_eqOn`, `clampIcc_mem`, `solOn_congr`,
    `Icc_star` ;
  - `norm_tau_le_max_on`, `volterra_tau_of_bundle`, `continuousOn_H_of_bundle`,
    `continuousOn_tau_of_bundle` ;
  - `fullJumpStep_tau`, `stateVecToContinuousState_continuousStateToStateVec` ;
  - `DMmat_mulVec_norm_le_of_le`, `Mmat`, `DMmat`, `Mmat_apply` ;
  - `HybridExecution`, `IsCaratheodoryStep`, `IsCaratheodoryFinalFlow`, `IsEnabledJump`,
    `hybridDomain`.
- **B1** :
  - `EnergyHyp.formalDerivL_le` ;
  - `formalDerivL`, `lyapL`, `energyE`, `cross`, `DMvec` ;
  - `Gamma_le`, `norm_F_A_tau_le` ;
  - `taubarOf`, `norm_le_taubarOf`, `le_taubarOf` ;
  - `EnergyHyp.a_pos`, `EnergyHyp.b_nonneg`.

## 6. Écarts par rapport à B0

| Point | B0 | B2 | Nature |
|---|---|---|---|
| Méthode (V-B8) | Dini par la moyenne de `f` (`DiniBounds.lean`), ou absolue continuité | absolue continuité et dérivée presque partout | alternative prévue par B0 amendé ; le passage par une majoration « pour tout vecteur de norme `≤ B` » est inutile, car `‖u(t)‖ ≤ u_max` vaut partout |
| `ζ ≥ 0` | CN-B-ζ | conservé dans les seules estimations de flot, via `formalDerivL_le` | propagation conforme à l'arbitrage ; aucune constante recalculée |
| `Γ̄`, `μ` | lemmes de B2 | B1 les donnait ponctuellement sous `‖τ_i‖ ≤ τ̄` ; B2 les propage au domaine hybride | répartition |
| Estimation | « intervalle de flot de durée `T` » | tout sous-segment `[t₁,t₂]` d'un pas ou du flot final | formulation précise ; forme affaiblie `+ b/(2a)` fournie (`flowBound_le`) |

**Aucune divergence mathématique avec le manuscrit** n'a été rencontrée en B2.

## 7. Difficultés

- **Mathématiques** : aucune. L'argument du manuscrit (dérivée classique de `ℒ`) ne vaut que
  presque partout avec une entrée mesurable. La formalisation le justifie, sans hypothèse
  supplémentaire, par l'absolue continuité (§ 3).
- **Techniques, résolues** :
  1. Les noms `AbsolutelyContinuousOnInterval.norm'`, etc., déclarés dans `IWS.AnnexB`, ne sont
     pas atteints par la notation pointée. Ils sont renommés `ac_*`.
  2. Délai d'élaboration (unification d'ordre supérieur sur `f`) dans l'appel final du lemme de
     comparaison. Il est résolu en explicitant `(f := …)`.
  3. Aucune augmentation de `maxHeartbeats`.

## 8. Compilation et audits

### 8.1 Compilation

- `lake env lean IWS/AnnexB/FlowEstimate.lean` : aucun avertissement.
- `lake build` : **succès, 6756 jobs**.
- `IWS.lean` : une ligne ajoutée, `import IWS.AnnexB.FlowEstimate`, après `Functionals`.

### 8.2 Audit ciblé (`scripts/AuditB2.lean`, archive `audits/AuditB2-lean-4.36.0.txt`)

- **42** constantes non internes :
  - **32 écrites** : 28 théorèmes et 4 définitions ;
  - **10 engendrées** :
    - `match_1_1` de `le_of_ae_hasDerivAt_le_linear` et de `norm_tau_le_segStart` ;
    - `eq_1` de `aM`, `DMvec`, `cross`, `energyE`, `lyapL` ;
    - `eq_1` de `IWS.Mmat`, `IWS.DMmat`, `IWS.Mmat_apply`.
- Toutes dépendent exactement de `[Classical.choice, Quot.sound, propext]`.
- Axiomes hors liste autorisée : **aucun**.
- Aucun `sorry`, `admit` ni `axiom`.

**Attribution des lemmes engendrés (pour B4).**

| Lemme engendré | Provenance définitionnelle | Attribution technique |
|---|---|---|
| `IWS.Mmat.eq_1`, `IWS.DMmat.eq_1` | A (`Preconditioner`) | B2 ; ils n'existaient nulle part auparavant |
| `IWS.Mmat_apply.eq_1` | A | **déplacé** de `IWS.AnnexC.Reduction` vers `IWS.AnnexB.FlowEstimate`, même phénomène que `F_A_H.eq_1` et `jumpNode.congr_simp` en B1 |

Il s'agit d'attributions techniques de lemmes d'équation, non de nouvelles constantes
mathématiques.

### 8.3 Audit global et non-régression

- `AuditAxioms` :
  - **1928** théorèmes, axiomes `[Quot.sound, Classical.choice, propext]`, aucun `sorryAx` ;
  - B1 en comptait 1893, soit **+35** = 36 théorèmes ciblés moins 1 lemme déplacé.
- 25 lignes historiques `#print axioms` (A, C, D) : identiques.
- Rejeu de tous les audits archivés :

| Audit | Résultat |
|---|---|
| `AuditB1`, `AuditL1`, `AuditL2`, `AuditL3`, `AuditHK1a`, `AuditHK1b`, `AuditLeanForControl` | identiques octet pour octet |
| `AuditLCertification`, `AuditHK2`, `AuditHK3a`, `AuditHK3b`, `AuditHK4`, `AuditHKAttribution`, `AuditHKEquations`, `AuditScalarInstance` | identiques en contenu (`compare_audit_inventory.py`) |
| `AuditAnnexG` (G11a) | identique en contenu (353 = 242 + 111 ; couche réponse 141), d'après `compare_abstract_audit.py` |
| `AuditScalarCertification` (G11b) | identique hors ligne `CHOICE`, écart de format historique validé |
| `AuditHKCertification` (HK5) | identique hors ligne `CIRC`, écart validé en L4 |

`AuditB1` est identique octet pour octet : le déplacement de `IWS.Mmat_apply.eq_1` n'affecte pas
l'inventaire de B1.

### 8.4 Intégrité

- `lean-toolchain`, `lake-manifest.json` et `tex/` sont inchangés.
- `lakefile.toml` : modification locale préservée, non indexée (SHA-1 du diff `6c154e3c…`).
- `IWS_ANNEXE_B.tex` est identique au tag ; le dépôt IWS est propre.
- 7 tags locaux, inchangés.

### 8.5 Fichiers

| Fichier | État |
|---|---|
| `IWS/AnnexB/FlowEstimate.lean` | créé |
| `IWS.lean` | modifié (+1 import) |
| `scripts/AuditB2.lean` | créé |
| `audits/AuditB2-lean-4.36.0.txt` | créé |
| `docs/AnnexB/B2_rapport.md` | créé |

## 9. Périmètre préservé

- Aucune nouvelle fonctionnelle de Lyapunov.
- `(S)` n'est pas affaibli.
- Aucune constante n'est recalculée.
- Rien de numérique n'est formalisé.
- Ni B3a ni B3b n'est engagé.
- La **bornitude dans le régime principal `λ = 2` reste une question ouverte**.
- B reste une certification conditionnelle du noyau hybride concret.
- K3, OI-K1, OI-K2, R-G0-17, S1/N5 : inchangés.

## 10. Précisions scientifiques (arbitrages de validation)

- **Indépendance de la borne de trace.** `norm_tau_le_segment`, `tau_after_jump`,
  `norm_tau_le_hybridDomain` et leurs formes `τ̄` n'utilisent ni `EnergyHyp`, ni `ℒ`, ni aucune
  enveloppe énergétique : seulement `FlowHyp` (équation de `τ`, `‖tanh‖ ≤ √d`, `β > 0`) et la
  structure de l'exécution. La borne de trace est donc **indépendante de la bornitude
  énergétique finale**, qu'elle précède logiquement.
- **Chaîne de dépendances conservée** :
  1. trace (`norm_tau_le_hybridDomain`) ;
  2. coefficients (`Gamma_le_hybridDomain`, `norm_DMvec_le_hybridDomain`, et `formalDerivL_le`
     de B1 sous la borne de trace) ;
  3. estimation effective de flot (`lyapL_le_segment`, `lyapL_le_step`, `lyapL_le_finalFlow`) ;
  4. bornitude hybride (B3b, non engagée).
- **`[NeZero N]`** : hypothèse **héritée de l'interface de A** (`segment_facts`), sans contenu
  mathématique propre à B ; elle n'apparaît que dans les trois estimations de flot.
- **CN-B-ζ** : l'hypothèse `ζ ≥ 0` est propagée dans toutes les estimations qui utilisent les
  constantes du manuscrit (`b` via `B`), et seulement là.
- **Régularité de l'entrée** : non renforcée (mesurable, bornée).
- **Forme exacte** : l'estimation est conservée avec le facteur `(1 - e^{-2aT})` ; la forme
  affaiblie n'est qu'un corollaire.
- **B3b** pourra réutiliser les propriétés élémentaires (composition, monotonie, majoration) de
  l'application affine `x ↦ e^{-2aT}x + b/(2a)(1-e^{-2aT})`, sans théorie générale des
  semi-groupes.

## 11. Comptes provisoires retenus

| Jalon | Déclarations écrites | Constantes ciblées |
|---|---|---|
| B1 | 145 | 183 |
| B2 | 32 | 42 |
| **Cumul B** | **177** | **225** |

- Contribution globale de B : **158** théorèmes (123 + 35).
- Audit global IWS : **1928** théorèmes.
- Déplacements d'attribution recensés, conservés pour réconciliation individuelle en B4 :
  1. `IWS.F_A_H.eq_1` (`AnnexC.Homogeneous` → `AnnexB.Functionals`, B1) ;
  2. `IWS.jumpNode.congr_simp` (`Core.Hybrid.WellPosedness` → `AnnexB.Functionals`, B1) ;
  3. `IWS.Mmat_apply.eq_1` (`AnnexC.Reduction` → `AnnexB.FlowEstimate`, B2).

## 12. Prochain objectif

Après validation de B2, et sur autorisation :
1. commit de B2 sur `annexe-b/b2`, sans `lakefile.toml` ;
2. ouverture de B3a (`Dwell.lean`) :
   - temps de séjour, en formulation `ZRwin` ;
   - `δ` comme durée seulement si `ν > 0`, sans exclure `ν = 0`.

   Les estimations `lyapL_le_step` et `lyapL_le_finalFlow` en sont les entrées.
