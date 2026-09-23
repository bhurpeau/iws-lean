import IWS.Core.State
import IWS.Core.Relational
import IWS.Core.Preconditioner
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
set_option linter.style.header false

namespace IWS

open scoped Matrix

variable {N d : ℕ}

/-! ## Champ de vecteurs pour un graphe fixé (Annexe A, §annexe-existence-champ)

Pour un graphe `A` fixé, la dynamique continue s'écrit `ż=F_A(t,z)` (PART_I.tex, §« Équations ») :

```
Ḣ_i = V_i
V̇_i = -Γ(τ_i)V_i - M(τ_i)H_i + ζ tanh((ÃH)_i) + u_i(t)
τ̇_i = α tanh((ÃH)_i) - βτ_i
Ṗ_i = κ₁‖H_i‖ + κ₂‖V_i‖ - κ₃P_i
```

`F_A` est représenté composante par composante (`F_A_H`, `F_A_V`, `F_A_tau`, `F_A_P`), plutôt que
comme une unique fonction `ℝ → ContinuousState N d → ContinuousState N d` : `ContinuousState N d`
n'a pas d'instance `MeasurableSpace` dédiée dans ce codebase, et énoncer mesurabilité /
lipschitzianité composante par composante est à la fois fidèle au contenu mathématique du .tex
(un « vecteur » est mesurable/lipschitzien ssi chacune de ses composantes l'est) et évite d'avoir
à construire cette instance. -/

/-- `Ḣ_i = V_i`. -/
noncomputable def F_A_H (z : ContinuousState N d) (i : Fin N) : InternalVec d :=
  z.V i

/-- `V̇_i = -Γ(τ_i)V_i - M(τ_i)H_i + ζ tanh((ÃH)_i) + u_i(t)`. Seul ce terme dépend explicitement
de `t`, via l'entrée exogène `u`. -/
noncomputable def F_A_V (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (z : ContinuousState N d) (i : Fin N) :
    InternalVec d :=
  -(Gamma gamma0 gamma1 (z.tau i)) • z.V i
    - Mmat_apply lam (z.tau i) (z.H i)
    + zeta • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)
    + u t i

/-- `τ̇_i = α tanh((ÃH)_i) - βτ_i`. -/
noncomputable def F_A_tau (G : Graph N) (alpha beta : ℝ) (z : ContinuousState N d) (i : Fin N) :
    InternalVec d :=
  alpha • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i) - beta • z.tau i

/-- `Ṗ_i = κ₁‖H_i‖ + κ₂‖V_i‖ - κ₃P_i`. -/
noncomputable def F_A_P (kappa1 kappa2 kappa3 : ℝ) (z : ContinuousState N d) (i : Fin N) : ℝ :=
  kappa1 * ‖z.H i‖ + kappa2 * ‖z.V i‖ - kappa3 * z.P i

/-! ## Mesurabilité en temps (§annexe-existence-mesurabilite)

« Pour tout état `z` fixé, les termes internes sont constants en `t` : `M(τ)`, `Γ(τ)` et
`tanh(ÃH)` sont des fonctions de l'état seul. La dépendance temporelle explicite est entièrement
portée par l'entrée mesurable `u(t)`. La fonction `t⟼F_A(t,z)` est donc mesurable. » -/

/-- `t ↦ Ḣ_i` est constante (à `z` fixé), donc mesurable. -/
theorem measurable_F_A_H (z : ContinuousState N d) (i : Fin N) :
    Measurable (fun _t : ℝ => F_A_H z i) :=
  measurable_const

/-- `t ↦ τ̇_i` est constante (à `z` fixé), donc mesurable. -/
theorem measurable_F_A_tau (G : Graph N) (alpha beta : ℝ) (z : ContinuousState N d) (i : Fin N) :
    Measurable (fun _t : ℝ => F_A_tau G alpha beta z i) :=
  measurable_const

/-- `t ↦ Ṗ_i` est constante (à `z` fixé), donc mesurable. -/
theorem measurable_F_A_P (kappa1 kappa2 kappa3 : ℝ) (z : ContinuousState N d) (i : Fin N) :
    Measurable (fun _t : ℝ => F_A_P kappa1 kappa2 kappa3 z i) :=
  measurable_const

/-- `t ↦ V̇_i(t)` est (terme constant en `t`) `+ u_i(t)` : mesurable dès que `u_i` l'est. C'est
la seule composante de `F_A` dont la mesurabilité en `t` n'est pas triviale, exactement comme le
signale le .tex. -/
theorem measurable_F_A_V (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (z : ContinuousState N d) (i : Fin N)
    (hu : Measurable (fun t => u t i)) :
    Measurable (fun t => F_A_V G lam gamma0 gamma1 zeta u t z i) := by
  show Measurable (fun t =>
    (-(Gamma gamma0 gamma1 (z.tau i)) • z.V i - Mmat_apply lam (z.tau i) (z.H i)
      + zeta • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)) + u t i)
  exact measurable_const.add hu

/-- **§annexe-existence-mesurabilite**, bilan : à `z` fixé et `u` mesurable, les quatre
composantes de `t ↦ F_A(t,z)` sont mesurables. -/
theorem measurable_F_A (G : Graph N) (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (z : ContinuousState N d) (i : Fin N)
    (hu : Measurable (fun t => u t i)) :
    Measurable (fun _t : ℝ => F_A_H z i)
      ∧ Measurable (fun t => F_A_V G lam gamma0 gamma1 zeta u t z i)
      ∧ Measurable (fun _t : ℝ => F_A_tau G alpha beta z i)
      ∧ Measurable (fun _t : ℝ => F_A_P kappa1 kappa2 kappa3 z i) :=
  ⟨measurable_F_A_H z i, measurable_F_A_V G lam gamma0 gamma1 zeta u z i hu,
    measurable_F_A_tau G alpha beta z i, measurable_F_A_P kappa1 kappa2 kappa3 z i⟩

/-! ## Continuité et caractère localement lipschitzien (§annexe-existence-lipschitz)

« Pour presque tout `t`, les termes suivants sont localement lipschitziens en `z` :
- `V↦V` ;
- `H↦tanh(ÃH)`, qui est même globalement lipschitzien ;
- `(τ,V)↦Γ(τ)V` ;
- `(τ,H)↦M(τ)H` ;
- `(H,V,P)↦κ₁‖H_i‖+κ₂‖V_i‖-κ₃P_i`. »

Cinq termes, formalisés un par un, exactement comme le .tex les liste :

1. `V↦V` : l'identité, trivialement 1-lipschitzienne (`‖V-W‖≤‖V-W‖`) — pas de lemme dédié.
2. `H↦tanh(ÃH)` : déjà établi, globalement, par `norm_tanh_matMul_sub_le`
   (`IWS/Core/Relational.lean`).
3. `(τ,V)↦Γ(τ)V` : `norm_Gamma_smul_sub_le` ci-dessous, reprenant l'exemple chiffré du .tex.
4. `(τ,H)↦M(τ)H` : `norm_Mmat_apply_sub_le` ci-dessous, idem.
5. `(H,V,P)↦κ₁‖H_i‖+κ₂‖V_i‖-κ₃P_i` : `abs_F_A_P_sub_le` ci-dessous (globalement lipschitzien,
   par l'inégalité triangulaire inverse appliquée deux fois). -/

/-- **§annexe-existence-lipschitz, exemple `(τ,V)↦Γ(τ)V`** : sur un compact où `‖V‖≤R_V` et
`‖τ‖,‖σ‖≤R_τ`, `‖Γ(τ)V-Γ(σ)W‖ ≤ Γ_max‖V-W‖+γ₁R_V‖τ-σ‖` avec `Γ_max=γ₀+γ₁R_τ`. Décomposition
`Γ(τ)V-Γ(σ)W=(Γ(τ)-Γ(σ))V+Γ(σ)(V-W)`, bornée terme à terme via `abs_Gamma_sub_le` (A.8).

`Γ_max` est ici calculé via `Gamma gamma0 gamma1 sigma` (borné par `hsigma`) : la preuve de
CETTE direction précise de l'inégalité n'a donc pas besoin de `‖τ‖≤R_τ`. On garde néanmoins
`_htau` dans la signature, fidèle à l'hypothèse symétrique du .tex sur le compact
(`‖τ‖,‖σ‖≤R_τ`), plutôt que de l'amputer pour faire taire le lint « variable inutilisée ». -/
theorem norm_Gamma_smul_sub_le (gamma0 gamma1 : ℝ) (tau sigma V W : InternalVec d)
    (Rtau RV : ℝ) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (_htau : ‖tau‖ ≤ Rtau) (hsigma : ‖sigma‖ ≤ Rtau) (hV : ‖V‖ ≤ RV) :
    ‖Gamma gamma0 gamma1 tau • V - Gamma gamma0 gamma1 sigma • W‖
      ≤ (gamma0 + gamma1 * Rtau) * ‖V - W‖ + gamma1 * RV * ‖tau - sigma‖ := by
  have hdecomp : Gamma gamma0 gamma1 tau • V - Gamma gamma0 gamma1 sigma • W
      = (Gamma gamma0 gamma1 tau - Gamma gamma0 gamma1 sigma) • V
        + Gamma gamma0 gamma1 sigma • (V - W) := by
    rw [sub_smul, smul_sub]
    abel
  rw [hdecomp]
  have hΓsigma_nonneg : 0 ≤ Gamma gamma0 gamma1 sigma := by
    show 0 ≤ gamma0 + gamma1 * ‖sigma‖
    positivity
  have hΓsigma_le : Gamma gamma0 gamma1 sigma ≤ gamma0 + gamma1 * Rtau := by
    show gamma0 + gamma1 * ‖sigma‖ ≤ gamma0 + gamma1 * Rtau
    have hm := mul_le_mul_of_nonneg_left hsigma hgamma1
    linarith
  have h1 : ‖(Gamma gamma0 gamma1 tau - Gamma gamma0 gamma1 sigma) • V‖
      ≤ gamma1 * ‖tau - sigma‖ * RV := by
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |Gamma gamma0 gamma1 tau - Gamma gamma0 gamma1 sigma| ≤ gamma1 * ‖tau - sigma‖ :=
      abs_Gamma_sub_le gamma0 gamma1 tau sigma hgamma1
    exact mul_le_mul habs hV (norm_nonneg _) (mul_nonneg hgamma1 (norm_nonneg _))
  have h2 : ‖Gamma gamma0 gamma1 sigma • (V - W)‖ ≤ (gamma0 + gamma1 * Rtau) * ‖V - W‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hΓsigma_nonneg]
    exact mul_le_mul_of_nonneg_right hΓsigma_le (norm_nonneg _)
  calc ‖(Gamma gamma0 gamma1 tau - Gamma gamma0 gamma1 sigma) • V
      + Gamma gamma0 gamma1 sigma • (V - W)‖
      ≤ ‖(Gamma gamma0 gamma1 tau - Gamma gamma0 gamma1 sigma) • V‖
        + ‖Gamma gamma0 gamma1 sigma • (V - W)‖ := norm_add_le _ _
    _ ≤ gamma1 * ‖tau - sigma‖ * RV + (gamma0 + gamma1 * Rtau) * ‖V - W‖ := add_le_add h1 h2
    _ = (gamma0 + gamma1 * Rtau) * ‖V - W‖ + gamma1 * RV * ‖tau - sigma‖ := by ring

/-- **§annexe-existence-lipschitz, exemple `(τ,H)↦M(τ)H`** : sur un compact où `‖K‖≤R_H`,
`‖M(τ)H-M(σ)K‖ ≤ ‖H-K‖+L_M(λ)R_H‖τ-σ‖`. Décomposition `M(τ)H-M(σ)K=M(τ)(H-K)+(M(τ)K-M(σ)K)`,
bornée via `Mmat_mulVec_norm_le` (`‖M(τ)‖_op≤1`, Annexe A) et `Mmat_mulVec_sub_norm_le`
(Incrément 3, `M` globalement lipschitzienne). -/
theorem norm_Mmat_apply_sub_le (lam : ℝ) (tau sigma H K : InternalVec d) (RH : ℝ)
    (hlam : 0 ≤ lam) (hK : ‖K‖ ≤ RH) :
    ‖Mmat_apply lam tau H - Mmat_apply lam sigma K‖
      ≤ ‖H - K‖ + L_M lam * RH * ‖tau - sigma‖ := by
  have hdecomp : Mmat_apply lam tau H - Mmat_apply lam sigma K
      = Mmat_apply lam tau (H - K) + (Mmat_apply lam tau K - Mmat_apply lam sigma K) := by
    rw [← Mmat_apply_sub]
    abel
  rw [hdecomp]
  have h1 : ‖Mmat_apply lam tau (H - K)‖ ≤ ‖H - K‖ :=
    Mmat_mulVec_norm_le lam tau (H - K) hlam
  have h2 : ‖Mmat_apply lam tau K - Mmat_apply lam sigma K‖ ≤ L_M lam * RH * ‖tau - sigma‖ := by
    have hbase : ‖Mmat_apply lam tau K - Mmat_apply lam sigma K‖
        ≤ L_M lam * ‖tau - sigma‖ * ‖K‖ := Mmat_mulVec_sub_norm_le lam tau sigma K hlam
    have hLM : 0 ≤ L_M lam := by
      have h1' : 0 ≤ Real.sqrt (1 + lam) := Real.sqrt_nonneg _
      have h3' : 0 ≤ lam / Real.sqrt (1 + lam) := div_nonneg hlam h1'
      have h2' : (0:ℝ) ≤ 1 + 3 * Real.sqrt 3 / 8 := by positivity
      show 0 ≤ (lam / Real.sqrt (1 + lam)) * (1 + 3 * Real.sqrt 3 / 8)
      exact mul_nonneg h3' h2'
    calc ‖Mmat_apply lam tau K - Mmat_apply lam sigma K‖
        ≤ L_M lam * ‖tau - sigma‖ * ‖K‖ := hbase
      _ ≤ L_M lam * ‖tau - sigma‖ * RH :=
          mul_le_mul_of_nonneg_left hK (mul_nonneg hLM (norm_nonneg _))
      _ = L_M lam * RH * ‖tau - sigma‖ := by ring
  calc ‖Mmat_apply lam tau (H - K) + (Mmat_apply lam tau K - Mmat_apply lam sigma K)‖
      ≤ ‖Mmat_apply lam tau (H - K)‖ + ‖Mmat_apply lam tau K - Mmat_apply lam sigma K‖ :=
        norm_add_le _ _
    _ ≤ ‖H - K‖ + L_M lam * RH * ‖tau - sigma‖ := add_le_add h1 h2

/-- **§annexe-existence-lipschitz, terme `(H,V,P)↦κ₁‖H_i‖+κ₂‖V_i‖-κ₃P_i`** : globalement
lipschitzien, par l'inégalité triangulaire inverse (`abs_norm_sub_norm_le`, comme pour `Γ` en
A.8) appliquée à `H` et à `V`, plus le terme linéaire en `P`. -/
theorem abs_F_A_P_sub_le (kappa1 kappa2 kappa3 : ℝ) (H K V W : InternalVec d) (P Q : ℝ)
    (hk1 : 0 ≤ kappa1) (hk2 : 0 ≤ kappa2) (hk3 : 0 ≤ kappa3) :
    |(kappa1 * ‖H‖ + kappa2 * ‖V‖ - kappa3 * P) - (kappa1 * ‖K‖ + kappa2 * ‖W‖ - kappa3 * Q)|
      ≤ kappa1 * ‖H - K‖ + kappa2 * ‖V - W‖ + kappa3 * |P - Q| := by
  have h1 := abs_le.mp (abs_norm_sub_norm_le H K)
  have h2 := abs_le.mp (abs_norm_sub_norm_le V W)
  have h3a : -|P - Q| ≤ P - Q := neg_abs_le (P - Q)
  have h3b : P - Q ≤ |P - Q| := le_abs_self (P - Q)
  have m1a := mul_le_mul_of_nonneg_left h1.1 hk1
  have m1b := mul_le_mul_of_nonneg_left h1.2 hk1
  have m2a := mul_le_mul_of_nonneg_left h2.1 hk2
  have m2b := mul_le_mul_of_nonneg_left h2.2 hk2
  have m3a := mul_le_mul_of_nonneg_left h3a hk3
  have m3b := mul_le_mul_of_nonneg_left h3b hk3
  rw [mul_neg] at m1a m2a m3a
  have heq : (kappa1 * ‖H‖ + kappa2 * ‖V‖ - kappa3 * P) - (kappa1 * ‖K‖ + kappa2 * ‖W‖ - kappa3 * Q)
      = kappa1 * (‖H‖ - ‖K‖) + kappa2 * (‖V‖ - ‖W‖) - kappa3 * (P - Q) := by ring
  rw [heq, abs_le]
  constructor <;> linarith [m1a, m1b, m2a, m2b, m3a, m3b]

/-! ### Composition par composante des points 2-4 pour `τ̇` et `V̇`

Le point 1 (`V↦V`) reste sans lemme dédié, fidèlement au .tex (« pas de lemme dédié »). Le point
5 (`P`) est directement `abs_F_A_P_sub_le` ci-dessus, déjà énoncé à l'échelle voulue. Il manque
donc les versions composées, à l'échelle de `F_A_tau`/`F_A_V` eux-mêmes plutôt que de leurs seuls
ingrédients (`norm_Gamma_smul_sub_le`, `norm_Mmat_apply_sub_le`), pour permettre le regroupement
à l'échelle `StateVec N d` dans `VectorFieldBundle.lean`. -/

/-- **§annexe-existence-lipschitz, `τ̇`** : combine le point 2 (`H↦tanh(ÃH)`, globalement
lipschitzien via `norm_blockTanh_sub_le`/`normalizedAdjacencyMatrix_lipschitz`,
`IWS/Core/Relational.lean`) et le terme linéaire en `τ`. -/
theorem norm_F_A_tau_sub_le (G : Graph N) (alpha beta : ℝ) (z z' : ContinuousState N d)
    (i : Fin N) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) :
    ‖F_A_tau G alpha beta z i - F_A_tau G alpha beta z' i‖
      ≤ alpha * ‖z.H - z'.H‖ + beta * ‖z.tau i - z'.tau i‖ := by
  have hrw : F_A_tau G alpha beta z i - F_A_tau G alpha beta z' i
      = alpha • (blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)
          - blockTanh ((matMul (normalizedAdjacencyMatrix G) z'.H) i))
        - beta • (z.tau i - z'.tau i) := by
    show (alpha • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i) - beta • z.tau i)
        - (alpha • blockTanh ((matMul (normalizedAdjacencyMatrix G) z'.H) i) - beta • z'.tau i)
      = alpha • (blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)
          - blockTanh ((matMul (normalizedAdjacencyMatrix G) z'.H) i))
        - beta • (z.tau i - z'.tau i)
    rw [smul_sub, smul_sub]
    abel
  rw [hrw]
  have e1 : ‖alpha • (blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)
      - blockTanh ((matMul (normalizedAdjacencyMatrix G) z'.H) i))‖ ≤ alpha * ‖z.H - z'.H‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg halpha]
    have h_sub : matMul (normalizedAdjacencyMatrix G) z.H i
        - matMul (normalizedAdjacencyMatrix G) z'.H i
        = (matMul (normalizedAdjacencyMatrix G) z.H - matMul (normalizedAdjacencyMatrix G) z'.H)
          i := rfl
    have h_matrix : ‖matMul (normalizedAdjacencyMatrix G) z.H i
        - matMul (normalizedAdjacencyMatrix G) z'.H i‖ ≤ ‖z.H - z'.H‖ := by
      rw [h_sub]
      exact (norm_le_pi_norm _ i).trans (normalizedAdjacencyMatrix_lipschitz G z.H z'.H)
    exact mul_le_mul_of_nonneg_left ((norm_blockTanh_sub_le _ _).trans h_matrix) halpha
  have e2 : ‖beta • (z.tau i - z'.tau i)‖ ≤ beta * ‖z.tau i - z'.tau i‖ :=
    le_of_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hbeta])
  calc ‖alpha • (blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)
        - blockTanh ((matMul (normalizedAdjacencyMatrix G) z'.H) i))
      - beta • (z.tau i - z'.tau i)‖
      ≤ ‖alpha • (blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)
          - blockTanh ((matMul (normalizedAdjacencyMatrix G) z'.H) i))‖
        + ‖beta • (z.tau i - z'.tau i)‖ := norm_sub_le _ _
    _ ≤ alpha * ‖z.H - z'.H‖ + beta * ‖z.tau i - z'.tau i‖ := add_le_add e1 e2

/-- **§annexe-existence-lipschitz, `V̇`** : combine les points 2 (`H↦tanh(ÃH)`), 3
(`(τ,V)↦Γ(τ)V`, `norm_Gamma_smul_sub_le`) et 4 (`(τ,H)↦M(τ)H`, `norm_Mmat_apply_sub_le`). Le
terme d'entrée `u_i(t)` s'annule : il est évalué au MÊME `t` pour `z` et `z'`. -/
theorem norm_F_A_V_sub_le (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (z z' : ContinuousState N d) (i : Fin N)
    (Rtau RV RH : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (_htau : ‖z.tau i‖ ≤ Rtau) (hsigma : ‖z'.tau i‖ ≤ Rtau) (hV : ‖z.V i‖ ≤ RV)
    (hK : ‖z'.H i‖ ≤ RH) :
    ‖F_A_V G lam gamma0 gamma1 zeta u t z i - F_A_V G lam gamma0 gamma1 zeta u t z' i‖
      ≤ (gamma0 + gamma1 * Rtau) * ‖z.V i - z'.V i‖ + gamma1 * RV * ‖z.tau i - z'.tau i‖
        + (‖z.H i - z'.H i‖ + L_M lam * RH * ‖z.tau i - z'.tau i‖)
        + |zeta| * ‖z.H - z'.H‖ := by
  have hrw : F_A_V G lam gamma0 gamma1 zeta u t z i - F_A_V G lam gamma0 gamma1 zeta u t z' i
      = (-(Gamma gamma0 gamma1 (z.tau i) • z.V i - Gamma gamma0 gamma1 (z'.tau i) • z'.V i))
        + (-(Mmat_apply lam (z.tau i) (z.H i) - Mmat_apply lam (z'.tau i) (z'.H i)))
        + zeta • (blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)
            - blockTanh ((matMul (normalizedAdjacencyMatrix G) z'.H) i)) := by
    show (-(Gamma gamma0 gamma1 (z.tau i)) • z.V i - Mmat_apply lam (z.tau i) (z.H i)
        + zeta • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i) + u t i)
      - (-(Gamma gamma0 gamma1 (z'.tau i)) • z'.V i - Mmat_apply lam (z'.tau i) (z'.H i)
        + zeta • blockTanh ((matMul (normalizedAdjacencyMatrix G) z'.H) i) + u t i)
      = (-(Gamma gamma0 gamma1 (z.tau i) • z.V i - Gamma gamma0 gamma1 (z'.tau i) • z'.V i))
        + (-(Mmat_apply lam (z.tau i) (z.H i) - Mmat_apply lam (z'.tau i) (z'.H i)))
        + zeta • (blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)
            - blockTanh ((matMul (normalizedAdjacencyMatrix G) z'.H) i))
    simp only [neg_smul, smul_sub]
    abel
  rw [hrw]
  have e1 : ‖-(Gamma gamma0 gamma1 (z.tau i) • z.V i - Gamma gamma0 gamma1 (z'.tau i) • z'.V i)‖
      ≤ (gamma0 + gamma1 * Rtau) * ‖z.V i - z'.V i‖ + gamma1 * RV * ‖z.tau i - z'.tau i‖ := by
    rw [norm_neg]
    exact norm_Gamma_smul_sub_le gamma0 gamma1 (z.tau i) (z'.tau i) (z.V i) (z'.V i) Rtau RV
      hgamma0 hgamma1 _htau hsigma hV
  have e2 : ‖-(Mmat_apply lam (z.tau i) (z.H i) - Mmat_apply lam (z'.tau i) (z'.H i))‖
      ≤ ‖z.H i - z'.H i‖ + L_M lam * RH * ‖z.tau i - z'.tau i‖ := by
    rw [norm_neg]
    exact norm_Mmat_apply_sub_le lam (z.tau i) (z'.tau i) (z.H i) (z'.H i) RH hlam hK
  have e3 : ‖zeta • (blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)
      - blockTanh ((matMul (normalizedAdjacencyMatrix G) z'.H) i))‖ ≤ |zeta| * ‖z.H - z'.H‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have h_sub : matMul (normalizedAdjacencyMatrix G) z.H i
        - matMul (normalizedAdjacencyMatrix G) z'.H i
        = (matMul (normalizedAdjacencyMatrix G) z.H - matMul (normalizedAdjacencyMatrix G) z'.H)
          i := rfl
    have h_matrix : ‖matMul (normalizedAdjacencyMatrix G) z.H i
        - matMul (normalizedAdjacencyMatrix G) z'.H i‖ ≤ ‖z.H - z'.H‖ := by
      rw [h_sub]
      exact (norm_le_pi_norm _ i).trans (normalizedAdjacencyMatrix_lipschitz G z.H z'.H)
    exact mul_le_mul_of_nonneg_left ((norm_blockTanh_sub_le _ _).trans h_matrix) (abs_nonneg _)
  calc ‖-(Gamma gamma0 gamma1 (z.tau i) • z.V i - Gamma gamma0 gamma1 (z'.tau i) • z'.V i)
      + (-(Mmat_apply lam (z.tau i) (z.H i) - Mmat_apply lam (z'.tau i) (z'.H i)))
      + zeta • (blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)
          - blockTanh ((matMul (normalizedAdjacencyMatrix G) z'.H) i))‖
      ≤ ‖-(Gamma gamma0 gamma1 (z.tau i) • z.V i - Gamma gamma0 gamma1 (z'.tau i) • z'.V i)‖
        + ‖-(Mmat_apply lam (z.tau i) (z.H i) - Mmat_apply lam (z'.tau i) (z'.H i))‖
        + ‖zeta • (blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)
            - blockTanh ((matMul (normalizedAdjacencyMatrix G) z'.H) i))‖ := norm_add₃_le
    _ ≤ (gamma0 + gamma1 * Rtau) * ‖z.V i - z'.V i‖ + gamma1 * RV * ‖z.tau i - z'.tau i‖
        + (‖z.H i - z'.H i‖ + L_M lam * RH * ‖z.tau i - z'.tau i‖)
        + |zeta| * ‖z.H - z'.H‖ := add_le_add (add_le_add e1 e2) e3

/-! ## Majoration sur les compacts (§annexe-existence-majoration-compacte)

« Sur tout compact de l'espace des états, les variables `H`, `V`, `τ` et `P` sont bornées. Les
fonctions `tanh`, `M` et `Γ` y sont bornées. L'entrée `u(t)` est essentiellement bornée. Il existe
donc une fonction intégrable `m_K(t)`, que l'on peut ici choisir constante, telle que
`‖F_A(t,z)‖≤m_K(t)`. » Formalisé composante par composante, comme les deux subsections
précédentes : chaque composante de `F_A` admet une borne explicite sur un compact
`‖H_i‖≤R_H, ‖V_i‖≤R_V, ‖τ_i‖≤R_τ, |P_i|≤R_P, ‖u_i(t)‖≤u_{max}`. -/

/-- `‖Ḣ_i‖≤R_V` (trivial : `Ḣ_i=V_i`). -/
theorem norm_F_A_H_le (z : ContinuousState N d) (i : Fin N) (RV : ℝ) (hV : ‖z.V i‖ ≤ RV) :
    ‖F_A_H z i‖ ≤ RV :=
  hV

/-- `‖τ̇_i‖≤α√d+βR_τ`. -/
theorem norm_F_A_tau_le (G : Graph N) (alpha beta : ℝ) (z : ContinuousState N d) (i : Fin N)
    (Rtau : ℝ) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (htau : ‖z.tau i‖ ≤ Rtau) :
    ‖F_A_tau G alpha beta z i‖ ≤ alpha * Real.sqrt d + beta * Rtau := by
  show ‖alpha • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i) - beta • z.tau i‖
      ≤ alpha * Real.sqrt d + beta * Rtau
  have e1 : ‖alpha • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)‖
      ≤ alpha * Real.sqrt d := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg halpha]
    exact mul_le_mul_of_nonneg_left (norm_blockTanh_le_sqrt _) halpha
  have e2 : ‖beta • z.tau i‖ ≤ beta * Rtau := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hbeta]
    exact mul_le_mul_of_nonneg_left htau hbeta
  calc ‖alpha • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i) - beta • z.tau i‖
      ≤ ‖alpha • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)‖ + ‖beta • z.tau i‖ :=
        norm_sub_le _ _
    _ ≤ alpha * Real.sqrt d + beta * Rtau := add_le_add e1 e2

/-- `|Ṗ_i|≤κ₁R_H+κ₂R_V+κ₃R_P`. -/
theorem abs_F_A_P_le (kappa1 kappa2 kappa3 : ℝ) (z : ContinuousState N d) (i : Fin N)
    (RH RV RP : ℝ) (hk1 : 0 ≤ kappa1) (hk2 : 0 ≤ kappa2) (hk3 : 0 ≤ kappa3)
    (hH : ‖z.H i‖ ≤ RH) (hV : ‖z.V i‖ ≤ RV) (hP : |z.P i| ≤ RP) :
    |F_A_P kappa1 kappa2 kappa3 z i| ≤ kappa1 * RH + kappa2 * RV + kappa3 * RP := by
  show |kappa1 * ‖z.H i‖ + kappa2 * ‖z.V i‖ - kappa3 * z.P i|
      ≤ kappa1 * RH + kappa2 * RV + kappa3 * RP
  have e1 : kappa1 * ‖z.H i‖ ≤ kappa1 * RH := mul_le_mul_of_nonneg_left hH hk1
  have e1' : 0 ≤ kappa1 * ‖z.H i‖ := mul_nonneg hk1 (norm_nonneg _)
  have e1'' : 0 ≤ kappa1 * RH := mul_nonneg hk1 (le_trans (norm_nonneg _) hH)
  have e2 : kappa2 * ‖z.V i‖ ≤ kappa2 * RV := mul_le_mul_of_nonneg_left hV hk2
  have e2' : 0 ≤ kappa2 * ‖z.V i‖ := mul_nonneg hk2 (norm_nonneg _)
  have e2'' : 0 ≤ kappa2 * RV := mul_nonneg hk2 (le_trans (norm_nonneg _) hV)
  have h3 := abs_le.mp hP
  have m3a : -(kappa3 * RP) ≤ kappa3 * z.P i := by
    have hm := mul_le_mul_of_nonneg_left h3.1 hk3
    rw [mul_neg] at hm
    linarith
  have m3b : kappa3 * z.P i ≤ kappa3 * RP := mul_le_mul_of_nonneg_left h3.2 hk3
  rw [abs_le]
  constructor <;> linarith [e1, e1', e1'', e2, e2', e2'', m3a, m3b]

/-- `‖V̇_i‖≤(γ₀+γ₁R_τ)R_V+R_H+|ζ|√d+u_{max}` : la composante non triviale, combinant les bornes
`‖M(τ)‖_op≤1` (Annexe A), `‖blockTanh‖≤√d` (`norm_blockTanh_le_sqrt`, `Relational.lean`) et
`‖u_i(t)‖≤u_{max}`. -/
theorem norm_F_A_V_le (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (z : ContinuousState N d) (i : Fin N)
    (Rtau RV RH umax : ℝ)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (htau : ‖z.tau i‖ ≤ Rtau) (hV : ‖z.V i‖ ≤ RV) (hH : ‖z.H i‖ ≤ RH)
    (hu : ‖u t i‖ ≤ umax) :
    ‖F_A_V G lam gamma0 gamma1 zeta u t z i‖
      ≤ (gamma0 + gamma1 * Rtau) * RV + RH + |zeta| * Real.sqrt d + umax := by
  have hrw : F_A_V G lam gamma0 gamma1 zeta u t z i
      = (-(Gamma gamma0 gamma1 (z.tau i)) • z.V i)
        + (-(Mmat_apply lam (z.tau i) (z.H i)))
        + (zeta • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i))
        + (u t i) := by
    show -(Gamma gamma0 gamma1 (z.tau i)) • z.V i - Mmat_apply lam (z.tau i) (z.H i)
        + zeta • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i) + u t i
      = (-(Gamma gamma0 gamma1 (z.tau i)) • z.V i)
        + (-(Mmat_apply lam (z.tau i) (z.H i)))
        + (zeta • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i))
        + (u t i)
    abel
  rw [hrw]
  have hΓnonneg : 0 ≤ Gamma gamma0 gamma1 (z.tau i) := by
    show 0 ≤ gamma0 + gamma1 * ‖z.tau i‖
    positivity
  have hΓle : Gamma gamma0 gamma1 (z.tau i) ≤ gamma0 + gamma1 * Rtau := by
    show gamma0 + gamma1 * ‖z.tau i‖ ≤ gamma0 + gamma1 * Rtau
    have hm := mul_le_mul_of_nonneg_left htau hgamma1
    linarith
  have e1 : ‖-(Gamma gamma0 gamma1 (z.tau i)) • z.V i‖ ≤ (gamma0 + gamma1 * Rtau) * RV := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hΓnonneg]
    exact mul_le_mul hΓle hV (norm_nonneg _) (hΓnonneg.trans hΓle)
  have e2 : ‖-(Mmat_apply lam (z.tau i) (z.H i))‖ ≤ RH := by
    rw [norm_neg]
    exact le_trans (Mmat_mulVec_norm_le lam (z.tau i) (z.H i) hlam) hH
  have e3 : ‖zeta • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)‖
      ≤ |zeta| * Real.sqrt d := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_blockTanh_le_sqrt _) (abs_nonneg _)
  have e4 : ‖u t i‖ ≤ umax := hu
  calc ‖(-(Gamma gamma0 gamma1 (z.tau i)) • z.V i)
        + (-(Mmat_apply lam (z.tau i) (z.H i)))
        + (zeta • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i))
        + (u t i)‖
      ≤ ‖-(Gamma gamma0 gamma1 (z.tau i)) • z.V i‖
        + ‖-(Mmat_apply lam (z.tau i) (z.H i))‖
        + ‖zeta • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)‖
        + ‖u t i‖ := norm_add₄_le
    _ ≤ (gamma0 + gamma1 * Rtau) * RV + RH + |zeta| * Real.sqrt d + umax :=
        add_le_add (add_le_add (add_le_add e1 e2) e3) e4

end IWS
