import IWS.AnnexC.Equilibria
import IWS.Interop.LeanForControl
import LeanForControl.Stability.Continuous.LaSalle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Annexe C, C5 : extinction globale quand la trace n'agit pas sur le rappel (`λ = 0`)

Pour `λ = 0`, on a `M(θ) = I` quelle que soit la trace (§ « Extinction globale quand la trace
n'agit pas sur le terme de rappel »). Le sous-système structurel est

  `ḣ = v`,  `v̇ = -Γ(θ) v - h + ζ tanh h`,  `θ̇ = α tanh h - β θ`.

## Résultat principal

`tendsto_zero_of_lam_zero_of_zeta_lt_one` : pour `λ = 0`, `γ₀ > 0`, `γ₁ ≥ 0`, `α ≥ 0`, `β > 0` et
`ζ < 1` (hypothèse du manuscrit), **toute** trajectoire `(h, v, θ)` converge vers l'origine. Le
théorème historique `tendsto_zero_of_lam_zero`, qui suppose en plus `ζ ≥ 0`, en est un cas
particulier, conservé avec sa signature. C'est une extinction **dynamique**,
plus forte que l'extinction structurelle de C2, qui ne disait rien des trajectoires.

## Architecture de la preuve

1. **Lyapunov** : `𝒱(h, v) = ½‖v‖² + ½‖h‖² - ζ Σₖ log cosh hₖ`, avec la dérivée exacte
   `D𝒱 · f = -Γ(θ)‖v‖²` (`lie_Vext`). `𝒱` est coercive en `(h, v)` (`Vext_lower`), mais elle ne
   dépend pas de `θ`.
2. **Compact invariant** : `Ω = {𝒱 ≤ c} ∩ {‖θ‖ ≤ ρ}`, avec `ρ > α√d/β`. Il est compact
   (`isCompact_OmegaSet`) et positivement invariant (`isForwardInvariant_OmegaSet`). La borne
   sur `θ` est une barrière stricte.
3. **Troncature puis LaSalle** (cœur privé `tendsto_hv_zero_of_coercive`, qui ne reçoit du
   potentiel qu'une coercivité `𝒱 ≥ ½‖v‖² + κ‖h‖²`, `κ > 0`). L'ancienne borne `Vext_lower`
   (`κ = (1-ζ)/2`, pour `ζ ≥ 0`) donne `tendsto_hv_zero`. La borne `Vext_lower_max`
   (`κ = (1 - max(ζ, 0))/2`) donne `tendsto_hv_zero_of_zeta_lt_one`. Le LaSalle de LeanForControl exige un champ
   globalement lipschitzien. On multiplie donc `fExt` par une fonction plateau égale à `1` sur
   une boule contenant `Ω`, et l'on démontre que les trajectoires du champ tronqué issues de
   `Ω` sont celles du vrai champ. Ce LaSalle ne fournit que l'invariance **positive** :
   l'ensemble limite est `{h = 0, v = 0}`, et `θ` n'est pas contrôlé à ce stade.
4. **Extinction de la trace** (`tendsto_zero_of_stable_filter`, lemme générique) : un filtre
   `θ' = w - βθ` avec `w → 0` vérifie `θ → 0`. La preuve passe par une barrière exponentielle.
-/

open Real Set Filter Topology

namespace IWS.AnnexC

variable {d : ℕ}

/-- L'état structurel `(h, v, θ)`. -/
abbrev StructState (d : ℕ) := InternalVec d × InternalVec d × InternalVec d

/-- Paramètres du sous-système structurel pour `λ = 0`. -/
structure ExtParams where
  γ₀ : ℝ
  γ₁ : ℝ
  α : ℝ
  β : ℝ
  ζ : ℝ

/-- Le champ du sous-système structurel pour `λ = 0` (`M(θ) = I`). -/
noncomputable def fExt (p : ExtParams) (x : StructState d) : StructState d :=
  (x.2.1, -(Gamma p.γ₀ p.γ₁ x.2.2) • x.2.1 - x.1 + p.ζ • blockTanh x.1,
    p.α • blockTanh x.1 - p.β • x.2.2)

/-- Pour `λ = 0`, `M(θ) = I`. -/
lemma Mmat_apply_lam_zero (θ h : InternalVec d) : Mmat_apply 0 θ h = h := by
  ext i
  rw [Mmat_apply_apply, Mmat_mulVec]
  simp

/-- **Fidélité.** `fExt` est la partie structurelle du champ réduit sur `Δ` (réseau à un nœud,
sans entrée), avec `λ = 0`. -/
theorem fExt_eq_structural (p : ExtParams) (x : StructState d) :
    fExt p x = (x.2.1, -(Gamma p.γ₀ p.γ₁ x.2.2) • x.2.1 - Mmat_apply 0 x.2.2 x.1
      + p.ζ • blockTanh x.1, p.α • blockTanh x.1 - p.β • x.2.2) := by
  rw [Mmat_apply_lam_zero]; rfl

/-! ## La fonction de Lyapunov -/

/-- `𝒱(h, v) = ½‖v‖² + ½‖h‖² - ζ Σₖ log cosh hₖ`. -/
noncomputable def Vext (ζ : ℝ) (x : StructState d) : ℝ :=
  ‖x.2.1‖ ^ 2 / 2 + ‖x.1‖ ^ 2 / 2 - ζ * ∑ k, Real.log (Real.cosh (x.1 k))

/-- `(log cosh)' = tanh`. -/
lemma hasDerivAt_log_cosh (y : ℝ) : HasDerivAt (fun y => Real.log (Real.cosh y)) (tanh y) y := by
  have h := (Real.hasDerivAt_cosh y).log (Real.cosh_pos y).ne'
  rwa [← Real.tanh_eq_sinh_div_cosh] at h

private noncomputable def hL : StructState d →L[ℝ] InternalVec d := ContinuousLinearMap.fst ℝ _ _
private noncomputable def vL : StructState d →L[ℝ] InternalVec d :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

/-- La différentielle de `𝒱`. -/
noncomputable def DVext (ζ : ℝ) (x : StructState d) : StructState d →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (2 • (innerSL ℝ x.2.1).comp vL) + (1 / 2 : ℝ) • (2 • (innerSL ℝ x.1).comp hL)
    - ζ • ∑ k, tanh (x.1 k) • ((EuclideanSpace.proj k : InternalVec d →L[ℝ] ℝ).comp hL)

theorem hasFDerivAt_Vext (ζ : ℝ) (x : StructState d) :
    HasFDerivAt (Vext ζ) (DVext ζ x) x := by
  have hv : HasFDerivAt (fun x : StructState d => ‖x.2.1‖ ^ 2) (2 • (innerSL ℝ x.2.1).comp vL) x :=
    (vL.hasFDerivAt (x := x)).norm_sq
  have hh : HasFDerivAt (fun x : StructState d => ‖x.1‖ ^ 2) (2 • (innerSL ℝ x.1).comp hL) x :=
    (hL.hasFDerivAt (x := x)).norm_sq
  have hk : ∀ k : Fin d, HasFDerivAt (fun x : StructState d => Real.log (Real.cosh (x.1 k)))
      (tanh (x.1 k) • ((EuclideanSpace.proj k : InternalVec d →L[ℝ] ℝ).comp hL)) x := fun k =>
    (hasDerivAt_log_cosh (x.1 k)).comp_hasFDerivAt (f := fun y : StructState d => y.1 k) x
      (by exact ((EuclideanSpace.proj k : InternalVec d →L[ℝ] ℝ).comp hL).hasFDerivAt)
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ => hk k)
  exact ((hv.const_mul (1 / 2)).add (hh.const_mul (1 / 2))).sub (hs.const_mul ζ) |>.congr_of_eventuallyEq
    (Eventually.of_forall fun y => by simp [Vext, div_eq_mul_inv]; ring)

private lemma inner_eq_sum (a b : InternalVec d) : inner ℝ a b = ∑ k, a k * b k := by
  simp [PiLp.inner_apply, mul_comm]

/-- **Dérivée de `𝒱` le long du champ** : `D𝒱 · f = -Γ(θ) ‖v‖²`. -/
theorem lie_Vext (p : ExtParams) (x : StructState d) :
    fderiv ℝ (Vext p.ζ) x (fExt p x) = -(Gamma p.γ₀ p.γ₁ x.2.2) * ‖x.2.1‖ ^ 2 := by
  rw [(hasFDerivAt_Vext p.ζ x).fderiv]
  simp only [DVext, fExt, hL, vL, sub_apply, add_apply,
    smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, smul_eq_mul]
  rw [inner_eq_sum, inner_eq_sum]
  have hn : ‖x.2.1‖ ^ 2 = ∑ k, x.2.1 k * x.2.1 k := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun k _ => by ring
  have hp : ∀ c, (EuclideanSpace.proj c : InternalVec d →L[ℝ] ℝ) x.2.1 = x.2.1 c := fun c => rfl
  rw [hn]
  simp only [hp, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    blockTanh_apply, nsmul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-- `D𝒱 · f ≤ 0` dès que `γ₀, γ₁ ≥ 0`. -/
theorem lie_Vext_nonpos (p : ExtParams) (hγ₀ : 0 ≤ p.γ₀) (hγ₁ : 0 ≤ p.γ₁) (x : StructState d) :
    fderiv ℝ (Vext p.ζ) x (fExt p x) ≤ 0 := by
  rw [lie_Vext]
  have : 0 ≤ Gamma p.γ₀ p.γ₁ x.2.2 := by unfold Gamma; positivity
  nlinarith [sq_nonneg ‖x.2.1‖]

/-! ## Coercivité -/

/-- `log cosh y ≤ y²/2`. -/
lemma log_cosh_le_half_sq (y : ℝ) : Real.log (Real.cosh y) ≤ y ^ 2 / 2 := by
  rw [Real.log_le_iff_le_exp (Real.cosh_pos y)]
  exact Real.cosh_le_exp_half_sq y

lemma log_cosh_nonneg (y : ℝ) : 0 ≤ Real.log (Real.cosh y) :=
  Real.log_nonneg (Real.one_le_cosh y)

/-- **Coercivité** : `𝒱 ≥ ½‖v‖² + ½(1 - ζ)‖h‖²` pour `ζ ≥ 0`. -/
theorem Vext_lower {ζ : ℝ} (hζ : 0 ≤ ζ) (x : StructState d) :
    ‖x.2.1‖ ^ 2 / 2 + (1 - ζ) * ‖x.1‖ ^ 2 / 2 ≤ Vext ζ x := by
  have hsum : ∑ k, Real.log (Real.cosh (x.1 k)) ≤ ‖x.1‖ ^ 2 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
    exact Finset.sum_le_sum fun k _ => by simpa using log_cosh_le_half_sq (x.1 k)
  unfold Vext
  nlinarith

/-! ## L'ensemble où `𝒱̇ = 0` -/

/-- **`v = 0` et `v̇ = 0` forcent `h = 0`** pour `ζ < 1` : `h = ζ tanh h` n'a que la solution
nulle. -/
theorem h_eq_zero_of_velocity_eq_zero {ζ : ℝ} (hζ : ζ < 1) {h : InternalVec d}
    (hfix : -h + ζ • blockTanh h = 0) : h = 0 := by
  ext k
  have hk := congrArg (fun y : InternalVec d => y k) hfix
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, blockTanh_apply,
    PiLp.zero_apply] at hk
  simp only [PiLp.zero_apply]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have ht := Real.tanh_lt_self (neg_pos.mpr hneg)
    rw [Real.tanh_neg] at ht
    have htn : tanh (h k) < 0 := by
      have := Real.tanh_pos_of_pos (neg_pos.mpr hneg); rw [Real.tanh_neg] at this; linarith
    nlinarith
  · have ht := Real.tanh_lt_self hpos
    have htp := Real.tanh_pos_of_pos hpos
    nlinarith

/-! ## Étape 2 : le compact positivement invariant `Ω` -/

/-- `Ω = {𝒱 ≤ c} ∩ {‖θ‖ ≤ ρ}`. -/
def OmegaSet (ζ c ρ : ℝ) : Set (StructState d) := {x | Vext ζ x ≤ c ∧ ‖x.2.2‖ ≤ ρ}

theorem continuous_Vext (ζ : ℝ) : Continuous (Vext (d := d) ζ) :=
  continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_Vext ζ x).continuousAt

/-- Rayon d'une boule contenant `Ω`. -/
noncomputable def omegaRadius (ζ c ρ : ℝ) : ℝ := √(2 * c / (1 - ζ)) + √(2 * c) + |ρ|

lemma norm_le_omegaRadius {ζ c ρ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) {x : StructState d}
    (hx : x ∈ OmegaSet ζ c ρ) : ‖x‖ ≤ omegaRadius ζ c ρ := by
  obtain ⟨hV, hθ⟩ := hx
  have hlow := Vext_lower hζ0 x
  have h1ζ : 0 < 1 - ζ := by linarith
  have hv : ‖x.2.1‖ ≤ √(2 * c) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg ‖x.1‖, mul_nonneg h1ζ.le (sq_nonneg ‖x.1‖)]
  have hh : ‖x.1‖ ≤ √(2 * c / (1 - ζ)) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ h1ζ]
    nlinarith [sq_nonneg ‖x.2.1‖]
  have h0a := Real.sqrt_nonneg (2 * c / (1 - ζ))
  have h0b := Real.sqrt_nonneg (2 * c)
  have h0c := abs_nonneg ρ
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le (by unfold omegaRadius; linarith) (max_le ?_ ?_)
  · unfold omegaRadius; linarith
  · unfold omegaRadius; linarith [le_abs_self ρ]

/-- `Ω` est compact pour `0 ≤ ζ < 1`. -/
theorem isCompact_OmegaSet {ζ c ρ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    IsCompact (OmegaSet (d := d) ζ c ρ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le (continuous_Vext ζ) continuous_const).inter
      (isClosed_le (continuous_snd.comp continuous_snd).norm continuous_const)
  · rw [isBounded_iff_forall_norm_le]
    exact ⟨_, fun x hx => norm_le_omegaRadius hζ0 hζ1 hx⟩

/-- **Coercivité sans hypothèse de signe sur `ζ`** :
`𝒱 ≥ ½‖v‖² + ½(1 - max(ζ, 0))‖h‖²`. Pour `ζ ≥ 0`, c'est `Vext_lower`. Pour `ζ < 0`, le terme
`-ζ Σ log cosh hₖ` est positif, et l'on garde seulement `½‖h‖²`. -/
theorem Vext_lower_max (ζ : ℝ) (x : StructState d) :
    ‖x.2.1‖ ^ 2 / 2 + (1 - max ζ 0) * ‖x.1‖ ^ 2 / 2 ≤ Vext ζ x := by
  rcases le_or_gt 0 ζ with hζ | hζ
  · rw [max_eq_left hζ]; exact Vext_lower hζ x
  · rw [max_eq_right hζ.le]
    have hsum : 0 ≤ ∑ k, Real.log (Real.cosh (x.1 k)) :=
      Finset.sum_nonneg fun k _ => log_cosh_nonneg _
    unfold Vext
    nlinarith

/-- Rayon d'une boule contenant `Ω`, sous une coercivité `𝒱 ≥ ½‖v‖² + κ‖h‖²`. -/
noncomputable def coerciveRadius (κ c ρ : ℝ) : ℝ := √(c / κ) + √(2 * c) + |ρ|

/-- **`Ω` est borné sous une hypothèse de coercivité** `𝒱 ≥ ½‖v‖² + κ‖h‖²`, `κ > 0`. Aucune
hypothèse de signe sur `ζ`. -/
lemma norm_le_coerciveRadius {ζ c ρ κ : ℝ} (hκ : 0 < κ)
    (hcoer : ∀ x : StructState d, ‖x.2.1‖ ^ 2 / 2 + κ * ‖x.1‖ ^ 2 ≤ Vext ζ x)
    {x : StructState d} (hx : x ∈ OmegaSet ζ c ρ) : ‖x‖ ≤ coerciveRadius κ c ρ := by
  obtain ⟨hV, hθ⟩ := hx
  have hlow := hcoer x
  have hv : ‖x.2.1‖ ≤ √(2 * c) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hκ.le (sq_nonneg ‖x.1‖)]
  have hh : ‖x.1‖ ≤ √(c / κ) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hκ]
    nlinarith [sq_nonneg ‖x.2.1‖]
  have h0a := Real.sqrt_nonneg (c / κ)
  have h0b := Real.sqrt_nonneg (2 * c)
  have h0c := abs_nonneg ρ
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le (by unfold coerciveRadius; linarith) (max_le ?_ ?_)
  · unfold coerciveRadius; linarith
  · unfold coerciveRadius; linarith [le_abs_self ρ]

/-- **`Ω` est compact sous une hypothèse de coercivité.** -/
theorem isCompact_OmegaSet_of_coercive {ζ c ρ κ : ℝ} (hκ : 0 < κ)
    (hcoer : ∀ x : StructState d, ‖x.2.1‖ ^ 2 / 2 + κ * ‖x.1‖ ^ 2 ≤ Vext ζ x) :
    IsCompact (OmegaSet (d := d) ζ c ρ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le (continuous_Vext ζ) continuous_const).inter
      (isClosed_le (continuous_snd.comp continuous_snd).norm continuous_const)
  · rw [isBounded_iff_forall_norm_le]
    exact ⟨_, fun x hx => norm_le_coerciveRadius hκ hcoer hx⟩

/-- Le long d'une trajectoire, la composante `θ` a pour dérivée `α tanh h - βθ`. -/
private lemma hasDerivWithinAt_theta {Y : Type*} {p : ExtParams}
    {sys : ContinuousSystem (StructState d) Unit Y} (hF : ∀ t x, sys.F t x () = fExt p x)
    {φ : ℝ → StructState d} {I : Set ℝ} (hφ : sys.IsTrajectoryOn (fun _ => ()) φ I) {t : ℝ}
    (ht : t ∈ I) :
    HasDerivWithinAt (fun s => (φ s).2.2)
      (p.α • blockTanh (φ t).1 - p.β • (φ t).2.2) I t := by
  have h := hφ t ht
  simp only [ContinuousSystem.vectorField, hF] at h
  have hc := ((ContinuousLinearMap.snd ℝ (InternalVec d) (InternalVec d)).comp
    (ContinuousLinearMap.snd ℝ (InternalVec d) _)).hasFDerivAt.comp_hasDerivWithinAt t h
  exact hc

/-- **Invariance positive de `Ω`.** Pour `γ₀, γ₁, α ≥ 0`, `β > 0`, `0 ≤ ζ < 1` et
`ρ > α√d/β`, toute trajectoire du sous-système structurel issue de `Ω` y reste.
* `𝒱` décroît, puisque `D𝒱 · f = -Γ‖v‖² ≤ 0`.
* `‖θ‖² ` ne peut pas franchir `ρ²` : au bord, `d/dt ‖θ‖² ≤ 2ρ(α√d - βρ) < 0`. C'est une
  barrière stricte. -/
theorem isForwardInvariant_OmegaSet {Y : Type*} (p : ExtParams)
    {sys : ContinuousSystem (StructState d) Unit Y} (hF : ∀ t x, sys.F t x () = fExt p x)
    (hγ₀ : 0 ≤ p.γ₀) (hγ₁ : 0 ≤ p.γ₁) (hα : 0 ≤ p.α) (hβ : 0 < p.β) {c ρ : ℝ}
    (hρ : p.α * √d / p.β < ρ) :
    sys.IsForwardInvariant (fun _ => ()) (OmegaSet p.ζ c ρ) := by
  intro t₀ t₁ φ hφ h0 t ht
  -- 𝒱 décroît
  have hanti := hφ.antitoneOn_of_lieDerivative_nonpos (V := fun _ => Vext p.ζ) (convex_Icc t₀ t₁)
    (fun τ _ => ((hasFDerivAt_Vext p.ζ (φ τ)).differentiableAt).comp (τ, φ τ) differentiableAt_snd)
    (fun τ _ => by
      rw [lieDerivative_const (hasFDerivAt_Vext p.ζ (φ τ)).differentiableAt]
      simp only [ContinuousSystem.vectorField, hF]
      exact lie_Vext_nonpos p hγ₀ hγ₁ (φ τ))
  have hV : Vext p.ζ (φ t) ≤ c :=
    (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1).trans h0.1
  -- barrière sur ‖θ‖²
  have hρ0 : 0 < ρ := lt_of_le_of_lt (by positivity) hρ
  have hcont : ContinuousOn (fun s => ‖(φ s).2.2‖ ^ 2) (Icc t₀ t₁) :=
    ((continuous_snd.comp continuous_snd).comp_continuousOn hφ.continuousOn).norm.pow 2
  have hbar := image_le_of_deriv_right_lt_deriv_boundary hcont
    (f' := fun s => 2 * inner ℝ (φ s).2.2 (p.α • blockTanh (φ s).1 - p.β • (φ s).2.2))
    (fun s hs => by
      have hd := (hasDerivWithinAt_theta hF hφ (Ico_subset_Icc_self hs)).norm_sq
      exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (B := fun _ => ρ ^ 2) (B' := fun _ => 0) (by simpa using pow_le_pow_left₀ (norm_nonneg _) h0.2 2)
    (fun _ => hasDerivAt_const _ _)
    (fun s _ hs => by
      have hn : ‖(φ s).2.2‖ = ρ := by
        have := congrArg Real.sqrt hs
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hρ0.le] at this
      have hcs : inner ℝ (φ s).2.2 (blockTanh (φ s).1) ≤ ρ * √d := by
        have h1 := real_inner_le_norm (φ s).2.2 (blockTanh (φ s).1)
        have h2 := norm_blockTanh_le_sqrt (φ s).1
        rw [hn] at h1
        nlinarith
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hn]
      have hαρ : p.α * √d < p.β * ρ := by rwa [div_lt_iff₀ hβ, mul_comm ρ] at hρ
      nlinarith [mul_le_mul_of_nonneg_left hcs hα])
  have hθ2 : ‖(φ t).2.2‖ ^ 2 ≤ ρ ^ 2 := hbar ht
  exact ⟨hV, (pow_le_pow_iff_left₀ (norm_nonneg _) hρ0.le two_ne_zero).mp hθ2⟩

/-! ## Étape 3 : troncature du champ et LaSalle -/

theorem continuous_fExt (p : ExtParams) : Continuous (fExt (d := d) p) := by
  have hh : Continuous (fun x : StructState d => x.1) := continuous_fst
  have hv : Continuous (fun x : StructState d => x.2.1) := continuous_fst.comp continuous_snd
  have hθ : Continuous (fun x : StructState d => x.2.2) := continuous_snd.comp continuous_snd
  have hΓ : Continuous (fun x : StructState d => Gamma p.γ₀ p.γ₁ x.2.2) := by
    unfold Gamma; exact continuous_const.add (continuous_const.mul hθ.norm)
  have ht : Continuous (fun x : StructState d => blockTanh x.1) := continuous_blockTanh.comp hh
  have cζ : Continuous fun _ : StructState d => p.ζ := continuous_const
  have cα : Continuous fun _ : StructState d => p.α := continuous_const
  have cβ : Continuous fun _ : StructState d => p.β := continuous_const
  have h2 : Continuous fun x : StructState d =>
      -(Gamma p.γ₀ p.γ₁ x.2.2) • x.2.1 - x.1 + p.ζ • blockTanh x.1 :=
    ((hΓ.neg.smul hv).sub hh).add (cζ.smul ht)
  have h3 : Continuous fun x : StructState d => p.α • blockTanh x.1 - p.β • x.2.2 :=
    (cα.smul ht).sub (cβ.smul hθ)
  exact hv.prodMk (h2.prodMk h3)

/-- `fExt` est lipschitzien sur toute boule fermée centrée à l'origine. -/
theorem lipschitzOnWith_fExt (p : ExtParams) (hγ₀ : 0 ≤ p.γ₀) (hγ₁ : 0 ≤ p.γ₁) {r : ℝ}
    (hr : 0 ≤ r) :
    LipschitzOnWith (Real.toNNReal (3 + p.γ₀ + 2 * p.γ₁ * r + |p.ζ| + |p.α| + |p.β|)) (fExt p)
      (Metric.closedBall (0 : StructState d) r) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  rw [dist_eq_norm, dist_eq_norm]
  set D := ‖x - y‖
  have h1 : ‖x.1 - y.1‖ ≤ D := norm_fst_le (x - y)
  have h2 : ‖x.2.1 - y.2.1‖ ≤ D := (norm_fst_le (x - y).2).trans (norm_snd_le (x - y))
  have h3 : ‖x.2.2 - y.2.2‖ ≤ D := (norm_snd_le (x - y).2).trans (norm_snd_le (x - y))
  have hxθ : ‖x.2.2‖ ≤ r := ((norm_snd_le x.2).trans (norm_snd_le x)).trans hx
  have hyθ : ‖y.2.2‖ ≤ r := ((norm_snd_le y.2).trans (norm_snd_le y)).trans hy
  have hxv : ‖x.2.1‖ ≤ r := ((norm_fst_le x.2).trans (norm_snd_le x)).trans hx
  have hΓ := norm_Gamma_smul_sub_le p.γ₀ p.γ₁ x.2.2 y.2.2 x.2.1 y.2.1 r r hγ₀ hγ₁ hxθ hyθ hxv
  have htanh := norm_blockTanh_sub_le x.1 y.1
  have hD : 0 ≤ D := norm_nonneg _
  have hK : (0 : ℝ) ≤ 3 + p.γ₀ + 2 * p.γ₁ * r + |p.ζ| + |p.α| + |p.β| := by positivity
  rw [Real.coe_toNNReal _ hK]
  have c1 : ‖(fExt p x - fExt p y).1‖ ≤ D := by simpa [fExt] using h2
  have c2 : ‖(fExt p x - fExt p y).2.1‖ ≤ (2 + p.γ₀ + 2 * p.γ₁ * r + |p.ζ|) * D := by
    have e : (fExt p x - fExt p y).2.1 =
        -(Gamma p.γ₀ p.γ₁ x.2.2 • x.2.1 - Gamma p.γ₀ p.γ₁ y.2.2 • y.2.1) - (x.1 - y.1)
          + p.ζ • (blockTanh x.1 - blockTanh y.1) := by
      simp only [fExt, Prod.snd_sub, Prod.fst_sub, smul_sub, neg_smul]; abel
    rw [e]
    calc _ ≤ ‖Gamma p.γ₀ p.γ₁ x.2.2 • x.2.1 - Gamma p.γ₀ p.γ₁ y.2.2 • y.2.1‖ + ‖x.1 - y.1‖
          + |p.ζ| * ‖blockTanh x.1 - blockTanh y.1‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          exact (norm_sub_le _ _).trans (by rw [norm_neg])
      _ ≤ ((p.γ₀ + p.γ₁ * r) * D + p.γ₁ * r * D) + D + |p.ζ| * D := by
          gcongr
          · exact hΓ.trans (by gcongr)
          · exact htanh.trans h1
      _ ≤ (2 + p.γ₀ + 2 * p.γ₁ * r + |p.ζ|) * D := by nlinarith
  have c3 : ‖(fExt p x - fExt p y).2.2‖ ≤ (|p.α| + |p.β|) * D := by
    have e : (fExt p x - fExt p y).2.2 =
        p.α • (blockTanh x.1 - blockTanh y.1) - p.β • (x.2.2 - y.2.2) := by
      simp only [fExt, Prod.snd_sub, smul_sub]; abel
    rw [e]
    calc _ ≤ |p.α| * ‖blockTanh x.1 - blockTanh y.1‖ + |p.β| * ‖x.2.2 - y.2.2‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |p.α| * D + |p.β| * D := by gcongr; exact htanh.trans h1
      _ = (|p.α| + |p.β|) * D := by ring
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le (c1.trans ?_) (max_le (c2.trans ?_) (c3.trans ?_)) <;>
    nlinarith [abs_nonneg p.ζ, abs_nonneg p.α, abs_nonneg p.β, mul_nonneg hγ₁ hr]

theorem contDiff_Vext (ζ : ℝ) : ContDiff ℝ 1 (Vext (d := d) ζ) := by
  have hv : ContDiff ℝ 1 (fun x : StructState d => ‖x.2.1‖ ^ 2) :=
    contDiff_norm_sq ℝ |>.comp (contDiff_fst.comp contDiff_snd)
  have hh : ContDiff ℝ 1 (fun x : StructState d => ‖x.1‖ ^ 2) := contDiff_norm_sq ℝ |>.comp contDiff_fst
  have hk : ∀ k : Fin d, ContDiff ℝ 1 (fun x : StructState d => Real.log (Real.cosh (x.1 k))) :=
    fun k => (Real.contDiff_cosh.comp
      ((EuclideanSpace.proj k : InternalVec d →L[ℝ] ℝ).contDiff.comp contDiff_fst)).log
      (fun x => (Real.cosh_pos _).ne')
  unfold Vext
  exact ((hv.div_const 2).add (hh.div_const 2)).sub
    (contDiff_const.mul (ContDiff.sum fun k _ => hk k))

/-- **Cœur analytique de l'extinction** : compact invariant, troncature, dissipation, LaSalle et
identification de l'équilibre mécanique. La seule information utilisée sur le potentiel est
la coercivité `𝒱 ≥ ½‖v‖² + κ‖h‖²` avec `κ > 0`. L'identification `v = 0, v̇ = 0 ⇒ h = 0` n'utilise
que `ζ < 1`. -/
private theorem tendsto_hv_zero_of_coercive {Y : Type*} (p : ExtParams)
    {sys : ContinuousSystem (StructState d) Unit Y} (hF : ∀ t x, sys.F t x () = fExt p x)
    (hγ₀ : 0 < p.γ₀) (hγ₁ : 0 ≤ p.γ₁) (hα : 0 ≤ p.α) (hβ : 0 < p.β)
    (hζ1 : p.ζ < 1) {κ : ℝ} (hκ : 0 < κ)
    (hcoer : ∀ x : StructState d, ‖x.2.1‖ ^ 2 / 2 + κ * ‖x.1‖ ^ 2 ≤ Vext p.ζ x)
    {t₀ : ℝ} {φ : ℝ → StructState d}
    (hφ : sys.IsTrajectoryOn (fun _ => ()) φ (Ici t₀)) :
    Tendsto (fun t => ((φ t).1, (φ t).2.1)) atTop (𝓝 0) := by
  -- la région Ω
  set c := Vext p.ζ (φ t₀)
  set ρ := max ‖(φ t₀).2.2‖ (p.α * √d / p.β) + 1
  have hρ : p.α * √d / p.β < ρ := by have := le_max_right ‖(φ t₀).2.2‖ (p.α * √d / p.β); linarith
  set Ω := OmegaSet (d := d) p.ζ c ρ
  have hΩ0 : φ t₀ ∈ Ω := ⟨le_rfl, by have := le_max_left ‖(φ t₀).2.2‖ (p.α * √d / p.β); linarith⟩
  have hinv := isForwardInvariant_OmegaSet p hF hγ₀.le hγ₁ hα hβ (c := c) hρ
  have hstay : ∀ t ≥ t₀, φ t ∈ Ω := fun t ht =>
    hinv t₀ t φ (hφ.mono Icc_subset_Ici_self) hΩ0 t ⟨ht, le_rfl⟩
  -- une boule contenant Ω
  set R := coerciveRadius κ c ρ + 1
  have hR0 : 0 < R := by
    have : 0 ≤ coerciveRadius κ c ρ := by unfold coerciveRadius; positivity
    linarith
  have hΩR : ∀ x ∈ Ω, ‖x‖ ≤ R - 1 := fun x hx => by
    have := norm_le_coerciveRadius hκ hcoer hx; linarith
  -- le champ tronqué
  let χ : ContDiffBump (0 : StructState d) := ⟨R, 2 * R, hR0, by linarith⟩
  let g : StructState d → StructState d := fun x => χ x • fExt p x
  have hgf : ∀ x, ‖x‖ ≤ R → g x = fExt p x := fun x hx => by
    have : χ x = 1 := χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx)
    simp [g, this]
  obtain ⟨M, hM⟩ := (χ.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport χ.hasCompactSupport
    (by norm_num)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : StructState d) (2 * R)).exists_bound_of_continuousOn
    (continuous_fExt p).continuousOn
  have hB' : ∀ y ∈ Metric.closedBall (0 : StructState d) (2 * R), ‖fExt p y‖ ≤ (B.toNNReal : ℝ) :=
    fun y hy => (hB y hy).trans (Real.le_coe_toNNReal B)
  have hχ_le : ∀ y, |χ y| ≤ 1 := fun y => abs_le.mpr ⟨by linarith [χ.nonneg (x := y)], χ.le_one⟩
  have hχ_zero : ∀ y ∉ Metric.closedBall (0 : StructState d) (2 * R), χ y = 0 := by
    intro y hy
    apply Function.notMem_support.mp
    rw [χ.support_eq]
    exact fun h => hy (Metric.ball_subset_closedBall h)
  have hg := lipschitzWith_smul_of_lipschitzOnWith hM hχ_le hχ_zero
    (lipschitzOnWith_fExt p hγ₀.le hγ₁ (by linarith : (0 : ℝ) ≤ 2 * R)) hB'
  let s' : ContinuousSystem (StructState d) Unit Unit :=
    ContinuousSystem.autonomous (fun _ x => g x) fun _ _ => ()
  -- une trajectoire du champ tronqué issue de Ω est une trajectoire du vrai champ
  have hinv' : s'.IsForwardInvariant (fun _ => ()) Ω := by
    intro a b ψ hψ h0 t ht
    have hin : ∀ u ∈ Icc a b, ‖ψ u‖ < R := by
      by_contra hcon
      push Not at hcon
      obtain ⟨u, hu, hfar⟩ := hcon
      have h0R : ‖ψ a - 0‖ < R := by rw [sub_zero]; have := hΩR _ h0; linarith
      obtain ⟨τ, hτ, hτeq, hle⟩ := exists_first_sphere_hit hψ.continuousOn h0R hu
        (by rwa [sub_zero])
      have htraj : sys.IsTrajectoryOn (fun _ => ()) ψ (Icc a τ) := by
        intro w hw
        have hd := (hψ w ⟨hw.1, hw.2.trans hτ.2⟩).mono (Icc_subset_Icc_right hτ.2)
        have hgw := hgf (ψ w) (by simpa using hle w hw)
        simpa [ContinuousSystem.vectorField, hF, s', hgw] using hd
      have hτΩ := hinv a τ ψ htraj h0 τ ⟨hτ.1, le_rfl⟩
      have := hΩR _ hτΩ
      rw [sub_zero] at hτeq
      linarith
    have htraj : sys.IsTrajectoryOn (fun _ => ()) ψ (Icc a b) := by
      intro w hw
      have hgw := hgf (ψ w) (hin w hw).le
      simpa [ContinuousSystem.vectorField, hF, s', hgw] using hψ w hw
    exact hinv a b ψ htraj h0 t ht
  -- LaSalle
  have hnonpos : ∀ x ∈ Ω, fderiv ℝ (Vext p.ζ) x (g x) ≤ 0 := fun x hx => by
    rw [hgf x (by linarith [hΩR x hx])]; exact lie_Vext_nonpos p hγ₀.le hγ₁ x
  set Mset : Set (StructState d) := {x | x.1 = 0 ∧ x.2.1 = 0}
  have hMset : ∀ N ⊆ {x ∈ Ω | fderiv ℝ (Vext p.ζ) x (g x) = 0},
      s'.IsForwardInvariant (fun _ => ()) N → N ⊆ Mset := by
    intro N hN hNinv
    -- en tout point de `N`, `v = 0`
    have hv0 : ∀ y ∈ N, y.2.1 = 0 := by
      intro y hy
      obtain ⟨hyΩ, hy0⟩ := hN hy
      rw [hgf y (by linarith [hΩR y hyΩ]), lie_Vext] at hy0
      have hΓ : 0 < Gamma p.γ₀ p.γ₁ y.2.2 := by unfold Gamma; positivity
      have : ‖y.2.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y.2.1‖]
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
    intro x hx
    refine ⟨?_, hv0 x hx⟩
    -- la trajectoire issue de `x` garde `v = 0`, donc `v̇ = 0`
    obtain ⟨α, hα0, hαc⟩ := exists_isIntegralCurveOn_Icc (f := fun _ x => g x)
      (hg.continuous.comp continuous_snd) (fun _ => hg) 0 1 x
    have hαtraj : s'.IsTrajectoryOn (fun _ => ()) α (Icc 0 1) := hαc
    have hαN : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ N := hNinv 0 1 α hαtraj (by rw [hα0]; exact hx)
    have hd1 : HasDerivWithinAt (fun t => (α t).2.1) (g (α 0)).2.1 (Icc 0 1) 0 :=
      ((ContinuousLinearMap.fst ℝ (InternalVec d) (InternalVec d)).comp
        (ContinuousLinearMap.snd ℝ (InternalVec d) _)).hasFDerivAt.comp_hasDerivWithinAt 0
        (hαc 0 ⟨le_rfl, zero_le_one⟩)
    have hd0 : HasDerivWithinAt (fun t => (α t).2.1) 0 (Icc 0 1) 0 :=
      (hasDerivWithinAt_const 0 _ (0 : InternalVec d)).congr (fun t ht => hv0 _ (hαN t ht))
        (hv0 _ (hαN 0 ⟨le_rfl, zero_le_one⟩))
    have heq := (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ hd1 hd0
    rw [hα0, hgf x (by linarith [hΩR x (hN hx).1])] at heq
    simp only [fExt, hv0 x hx, smul_zero, zero_sub] at heq
    exact h_eq_zero_of_velocity_eq_zero hζ1 (by simpa using heq)
  have hφ' : s'.IsTrajectoryOn (fun _ => ()) φ (Ici t₀) := by
    intro t ht
    have hgt := hgf (φ t) (by linarith [hΩR _ (hstay t ht)])
    simpa [ContinuousSystem.vectorField, hF, s', hgt] using hφ t ht
  have hlim := ContinuousSystem.lasalle_invariance_principle (s := s') (f := g) (fun _ _ => rfl) hg
    (contDiff_Vext p.ζ) (isCompact_OmegaSet_of_coercive hκ hcoer) hinv' hnonpos hMset hφ' hΩ0
  have hπ : Continuous (fun x : StructState d => (x.1, x.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  exact (hπ.tendsto_nhdsSet_nhds (fun x hx => by
    obtain ⟨h1, h2⟩ := hx; simp [h1, h2])).comp hlim

/-- **LaSalle : `(h, v) → (0, 0)`** (Annexe C, § « Extinction globale … »). Pour `λ = 0`,
`γ₀ > 0`, `γ₁ ≥ 0`, `α ≥ 0`, `β > 0` et `0 ≤ ζ < 1`, toute trajectoire du sous-système
structurel sur `[t₀, ∞)` vérifie `(h(t), v(t)) → (0, 0)`.

Preuve.
1. `Ω = {𝒱 ≤ 𝒱(φ t₀)} ∩ {‖θ‖ ≤ ρ}` est compact, positivement invariant, et contient la
   trajectoire (étape 2).
2. Le champ est tronqué par une fonction plateau égale à `1` sur une boule contenant `Ω`. Le
   champ tronqué est globalement lipschitzien et coïncide avec `fExt` sur `Ω`. C'est une
   adaptation à l'interface du théorème, **pas une approximation** : on démontre que les
   trajectoires du champ tronqué issues de `Ω` restent dans la boule, et sont donc des
   trajectoires du vrai champ.
3. Le LaSalle de LeanForControl n'utilise que l'invariance **positive**. Tout ensemble `N`
   positivement invariant contenu dans `{𝒱̇ = 0} ∩ Ω` est contenu dans `{h = 0, v = 0}`. En
   effet, `𝒱̇ = -Γ‖v‖² = 0` force `v = 0`. Le long de la trajectoire issue d'un point de `N`,
   `v` reste nul, donc `v̇ = -h + ζ tanh h = 0`, donc `h = 0`.
4. La convergence vers `{h = 0, v = 0}` donne `(h, v) → 0`. La trace `θ` n'est pas encore
   contrôlée : c'est l'étape 4. -/
theorem tendsto_hv_zero {Y : Type*} (p : ExtParams)
    {sys : ContinuousSystem (StructState d) Unit Y} (hF : ∀ t x, sys.F t x () = fExt p x)
    (hγ₀ : 0 < p.γ₀) (hγ₁ : 0 ≤ p.γ₁) (hα : 0 ≤ p.α) (hβ : 0 < p.β) (hζ0 : 0 ≤ p.ζ)
    (hζ1 : p.ζ < 1) {t₀ : ℝ} {φ : ℝ → StructState d}
    (hφ : sys.IsTrajectoryOn (fun _ => ()) φ (Ici t₀)) :
    Tendsto (fun t => ((φ t).1, (φ t).2.1)) atTop (𝓝 0) :=
  tendsto_hv_zero_of_coercive p hF hγ₀ hγ₁ hα hβ hζ1 (κ := (1 - p.ζ) / 2) (by linarith)
    (fun x => by have := Vext_lower hζ0 x; linarith) hφ

/-- **LaSalle pour tout `ζ < 1`** (fidèle au manuscrit) : `(h, v) → (0, 0)` sans hypothèse de
signe sur `ζ`. La coercivité est fournie par `Vext_lower_max`, avec
`κ = (1 - max(ζ, 0))/2 > 0`. -/
theorem tendsto_hv_zero_of_zeta_lt_one {Y : Type*} (p : ExtParams)
    {sys : ContinuousSystem (StructState d) Unit Y} (hF : ∀ t x, sys.F t x () = fExt p x)
    (hγ₀ : 0 < p.γ₀) (hγ₁ : 0 ≤ p.γ₁) (hα : 0 ≤ p.α) (hβ : 0 < p.β)
    (hζ1 : p.ζ < 1) {t₀ : ℝ} {φ : ℝ → StructState d}
    (hφ : sys.IsTrajectoryOn (fun _ => ()) φ (Ici t₀)) :
    Tendsto (fun t => ((φ t).1, (φ t).2.1)) atTop (𝓝 0) := by
  have hmax : max p.ζ 0 < 1 := max_lt hζ1 one_pos
  exact tendsto_hv_zero_of_coercive p hF hγ₀ hγ₁ hα hβ hζ1 (κ := (1 - max p.ζ 0) / 2)
    (by linarith) (fun x => by have := Vext_lower_max p.ζ x; linarith) hφ

/-! ## Étape 4 : extinction de la trace -/

/-- **Filtre exponentiel stable à entrée évanescente.** Si `θ' = w - β θ` sur `[t₀, ∞)` avec
`β > 0` et `w(t) → 0`, alors `θ(t) → 0`.

Preuve par barrière. Soit `ε > 0`. Dès que `‖w‖ ≤ βε/4`, on a
`‖θ(t)‖² ≤ ε²/4 + ‖θ(T)‖² e^{-β(t-T)}`. En effet, sur la barrière, `‖θ‖ ≥ ε/2`, donc
`d/dt ‖θ‖² ≤ -β‖θ‖²`, ce qui est strictement inférieur à la dérivée de la barrière. -/
theorem tendsto_zero_of_stable_filter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θ w : ℝ → E} {β t₀ : ℝ} (hβ : 0 < β)
    (hθ : ∀ t ∈ Ici t₀, HasDerivWithinAt θ (w t - β • θ t) (Ici t₀) t)
    (hw : Tendsto w atTop (𝓝 0)) : Tendsto θ atTop (𝓝 0) := by
  have hcont : ContinuousOn θ (Ici t₀) := fun t ht => (hθ t ht).continuousWithinAt
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hw (β * ε / 4) (by positivity)
  set T := max T₁ t₀
  set C := ‖θ T‖ ^ 2
  have hC : 0 ≤ C := by positivity
  -- la barrière
  have hbar : ∀ t ≥ T, ‖θ t‖ ^ 2 ≤ ε ^ 2 / 4 + C * Real.exp (-β * (t - T)) := by
    intro t ht
    have hsub : Icc T t ⊆ Ici t₀ := fun s hs => (le_max_right T₁ t₀).trans hs.1
    have hfc : ContinuousOn (fun s => ‖θ s‖ ^ 2) (Icc T t) := by
      have h1 : ContinuousOn (fun s => ‖θ s‖) (Icc T t) := (hcont.mono hsub).norm
      exact h1.pow 2
    have key := image_le_of_deriv_right_lt_deriv_boundary
      (f := fun s => ‖θ s‖ ^ 2) (a := T) (b := t)
      (f' := fun s => 2 * inner ℝ (θ s) (w s - β • θ s))
      hfc
      (fun s hs => by
        have hs0 : s ∈ Ici t₀ := (le_max_right T₁ t₀).trans hs.1
        exact ((hθ s hs0).mono (Ici_subset_Ici.mpr hs0)).norm_sq)
      (B := fun s => ε ^ 2 / 4 + C * Real.exp (-β * (s - T)))
      (B' := fun s => C * (Real.exp (-β * (s - T)) * (-β)))
      (by simp [C]; positivity)
      (fun s => by
        have h1 : HasDerivAt (fun s => -β * (s - T)) (-β) s := by
          simpa using ((hasDerivAt_id s).sub_const T).const_mul (-β)
        exact ((h1.exp).const_mul C).const_add _)
      (fun s hs hfs => by
        have hs0 : T ≤ s := hs.1
        have hwz : ‖w s‖ ≤ β * ε / 4 := by
          have := hT₁ s ((le_max_left T₁ t₀).trans hs0)
          rw [dist_zero_right] at this; exact this.le
        have hexp : 0 < Real.exp (-β * (s - T)) := Real.exp_pos _
        have hge : ε ^ 2 / 4 ≤ ‖θ s‖ ^ 2 := by
          rw [hfs]; nlinarith [mul_nonneg hC hexp.le]
        have hθε : ε / 2 ≤ ‖θ s‖ := by
          have h2 : (ε / 2) ^ 2 ≤ ‖θ s‖ ^ 2 := by nlinarith
          exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h2
        have hcs : inner ℝ (θ s) (w s) ≤ ‖θ s‖ * (β * ε / 4) :=
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hwz (norm_nonneg _))
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have : 2 * (‖θ s‖ * (β * ε / 4)) ≤ β * ‖θ s‖ ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hθε (mul_nonneg hβ.le (norm_nonneg (θ s)))
          nlinarith
        nlinarith [mul_pos hβ (by positivity : (0 : ℝ) < ε ^ 2 / 4)])
    exact key ⟨ht, le_rfl⟩
  -- le terme transitoire s'éteint
  have hdecay : Tendsto (fun t => C * Real.exp (-β * (t - T))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => t - T) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-T) tendsto_id
    have h1 : Tendsto (fun t => -β * (t - T)) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) h0
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hdecay (ε ^ 2 / 4) (by positivity)
  refine ⟨max T T₂, fun t ht => ?_⟩
  rw [dist_zero_right]
  have h1 := hbar t ((le_max_left _ _).trans ht)
  have h2 := hT₂ t ((le_max_right _ _).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  have : ‖θ t‖ ^ 2 < ε ^ 2 := by nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).mp this

/-- **De `(h, v) → 0` à l'extinction complète** : la trace suit, par
`tendsto_zero_of_stable_filter`. -/
private theorem tendsto_zero_of_tendsto_hv_zero {Y : Type*} (p : ExtParams)
    {sys : ContinuousSystem (StructState d) Unit Y} (hF : ∀ t x, sys.F t x () = fExt p x)
    (hβ : 0 < p.β) {t₀ : ℝ} {φ : ℝ → StructState d}
    (hφ : sys.IsTrajectoryOn (fun _ => ()) φ (Ici t₀))
    (hhv : Tendsto (fun t => ((φ t).1, (φ t).2.1)) atTop (𝓝 0)) :
    Tendsto φ atTop (𝓝 0) := by
  have hh : Tendsto (fun t => (φ t).1) atTop (𝓝 0) :=
    ((continuous_fst.tendsto (0 : InternalVec d × InternalVec d)).comp hhv :)
  have hv : Tendsto (fun t => (φ t).2.1) atTop (𝓝 0) :=
    ((continuous_snd.tendsto (0 : InternalVec d × InternalVec d)).comp hhv :)
  have hw : Tendsto (fun t => p.α • blockTanh (φ t).1) atTop (𝓝 0) := by
    have hc : Continuous fun y : InternalVec d => p.α • blockTanh y :=
      (continuous_const : Continuous fun _ : InternalVec d => p.α).smul continuous_blockTanh
    have := (hc.tendsto (0 : InternalVec d)).comp hh
    have h0 : p.α • blockTanh (0 : InternalVec d) = 0 := by ext k; simp
    simpa [h0, Function.comp_def] using this
  have hθ : Tendsto (fun t => (φ t).2.2) atTop (𝓝 0) :=
    tendsto_zero_of_stable_filter hβ (fun t ht => hasDerivWithinAt_theta hF hφ ht) hw
  have : Tendsto (fun t => ((φ t).1, (φ t).2.1, (φ t).2.2)) atTop (𝓝 ((0 : InternalVec d), (0 : InternalVec d), (0 : InternalVec d))) :=
    hh.prodMk_nhds (hv.prodMk_nhds hθ)
  exact this

/-- **Extinction globale** (Annexe C, § « Extinction globale quand la trace n'agit pas sur le
terme de rappel »). Pour `λ = 0`, `γ₀ > 0`, `γ₁ ≥ 0`, `α ≥ 0`, `β > 0` et `0 ≤ ζ < 1`, toute
trajectoire du sous-système structurel sur `[t₀, ∞)` converge vers l'origine :

  `(h(t), v(t), θ(t)) → (0, 0, 0)`.

LaSalle donne `(h, v) → 0` (`tendsto_hv_zero`). Le LaSalle utilisé ne fournit que l'invariance
positive, et ne contrôle donc pas `θ`. On conclut par `θ' = α tanh h - βθ` avec
`α tanh h → 0`, en appliquant `tendsto_zero_of_stable_filter`. -/
theorem tendsto_zero_of_lam_zero {Y : Type*} (p : ExtParams)
    {sys : ContinuousSystem (StructState d) Unit Y} (hF : ∀ t x, sys.F t x () = fExt p x)
    (hγ₀ : 0 < p.γ₀) (hγ₁ : 0 ≤ p.γ₁) (hα : 0 ≤ p.α) (hβ : 0 < p.β) (hζ0 : 0 ≤ p.ζ)
    (hζ1 : p.ζ < 1) {t₀ : ℝ} {φ : ℝ → StructState d}
    (hφ : sys.IsTrajectoryOn (fun _ => ()) φ (Ici t₀)) :
    Tendsto φ atTop (𝓝 0) :=
  tendsto_zero_of_tendsto_hv_zero p hF hβ hφ (tendsto_hv_zero p hF hγ₀ hγ₁ hα hβ hζ0 hζ1 hφ)

/-- **Extinction globale pour tout `ζ < 1`** (fidèle au manuscrit, § « Extinction globale quand
la trace n'agit pas sur le terme de rappel »). Pour `λ = 0`, `γ₀ > 0`, `γ₁ ≥ 0`, `α ≥ 0`, `β > 0`
et `ζ < 1`, toute trajectoire converge vers l'origine. -/
theorem tendsto_zero_of_lam_zero_of_zeta_lt_one {Y : Type*} (p : ExtParams)
    {sys : ContinuousSystem (StructState d) Unit Y} (hF : ∀ t x, sys.F t x () = fExt p x)
    (hγ₀ : 0 < p.γ₀) (hγ₁ : 0 ≤ p.γ₁) (hα : 0 ≤ p.α) (hβ : 0 < p.β)
    (hζ1 : p.ζ < 1) {t₀ : ℝ} {φ : ℝ → StructState d}
    (hφ : sys.IsTrajectoryOn (fun _ => ()) φ (Ici t₀)) :
    Tendsto φ atTop (𝓝 0) :=
  tendsto_zero_of_tendsto_hv_zero p hF hβ hφ
    (tendsto_hv_zero_of_zeta_lt_one p hF hγ₀ hγ₁ hα hβ hζ1 hφ)

end IWS.AnnexC
