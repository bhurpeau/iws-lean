import IWS.AnnexC.Homogeneous
import IWS.AnnexC.PlanarSystem
import IWS.Interop.LeanForControl

/-!
# Annexe C, C1c et C1d : du réseau au système planaire, puis au système scalaire

On achève ici la chaîne de réduction de l'Annexe C :

  réseau hybride complet (Annexe A)
    →(C1a : invariance de `Δ`)→  réseau à un nœud
    →(C1c : projection structurelle, entre deux sauts)→  `field6` sur `ℝ⁶` (`d = 2`)
    →(C1d : diagonale interne `𝒟`)→  système scalaire `field` avec `c = √2`.

## C1c : raccord réseau → `field6`

`structProj` extrait d'un état à un nœud la partie structurelle `(h, v, θ) ∈ ℝ⁶`, en oubliant
la pression `p`. Sans entrée (`u = 0`) :
* `structProj_F_A_bundle` : `structProj ∘ F_A(⊥) = field6 ∘ structProj`. La pression n'agit
  donc pas sur `(h, v, θ)` entre deux sauts ;
* `isTrajectoryOn_field6_of_network` : la partie structurelle de **toute** solution continue
  du réseau complet issue de `Δ` est une trajectoire `ẋ = field6(x)` au sens de LeanForControl,
  sur l'intervalle de flot considéré. C'est ce qui permet d'appliquer les théorèmes de
  stabilité de C4 aux trajectoires du réseau.

**Périmètre.** Ces énoncés portent sur un segment de flot de Carathéodory, c'est-à-dire
**entre deux événements**. Une cascade modifie `v` (`v ↦ r_V v`, C1b) et sort donc du flot
autonome. On ne démontre **pas** que le système hybride complet est équivalent au flot
autonome global.

## C1d : réduction exacte sur la diagonale interne `𝒟`

`ιD (x, y, ϑ) = ((x, x), (y, y), (ϑ, ϑ))`. Alors :
* `field6_ιD` : `field6 ∘ ιD = ιD ∘ field(c = √2)`. Cela fixe définitivement le facteur
  `‖θ‖ = √2 |ϑ|` dans le frottement `Γ` et dans le coefficient de rappel `m` ;
* `isTrajectoryOn_field6_ιD` : toute trajectoire du système scalaire, relevée par `ιD`, est une
  trajectoire de `field6`.
-/

open Set MeasureTheory Real

namespace IWS.AnnexC

local notation "ℝ⁶" => EuclideanSpace ℝ (Fin 6)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ## C1c : projection structurelle -/

/-- La partie structurelle `(h₁, h₂, v₁, v₂, θ₁, θ₂)` d'un état à un nœud en dimension `2`. -/
noncomputable def structProj (w : StateVec 1 2) : ℝ⁶ :=
  !₂[w.1 0 0, w.1 0 1, w.2.1 0 0, w.2.1 0 1, w.2.2.1 0 0, w.2.2.1 0 1]

/-- `structProj` comme application linéaire. -/
noncomputable def structProjₗ : StateVec 1 2 →ₗ[ℝ] ℝ⁶ where
  toFun := structProj
  map_add' x y := by ext i; fin_cases i <;> simp [structProj]
  map_smul' c x := by ext i; fin_cases i <;> simp [structProj]

/-- `structProj` est continue (linéaire en dimension finie). -/
noncomputable def structProjL : StateVec 1 2 →L[ℝ] ℝ⁶ :=
  LinearMap.toContinuousLinearMap structProjₗ

@[simp] lemma structProjL_apply (w : StateVec 1 2) : structProjL w = structProj w := rfl

/-- Les paramètres du réseau, vus comme paramètres du système planaire. -/
def toPlanar (lam gamma0 gamma1 alpha beta zeta : ℝ) : PlanarParams :=
  ⟨lam, gamma0, gamma1, alpha, beta, zeta⟩

private lemma θPart_structProj (w : StateVec 1 2) : θPart (structProj w) = w.2.2.1 0 := by
  ext k; fin_cases k <;> simp [θPart, structProj]

private lemma hPart_structProj (w : StateVec 1 2) : hPart (structProj w) = w.1 0 := by
  ext k; fin_cases k <;> simp [hPart, structProj]

private lemma matMul_graph₁ (H : Fin 1 → InternalVec 2) :
    matMul (normalizedAdjacencyMatrix graph₁) H 0 = H 0 := by
  have hH : H = fun _ => H 0 := by funext i; fin_cases i; rfl
  rw [hH]
  exact matMul_normalizedAdjacencyMatrix_const graph₁ (H 0) 0

/-- **Entrelacement réseau → `field6`.** Sans entrée, la partie structurelle du champ du réseau
à un nœud est `field6` appliqué à la partie structurelle de l'état. La pression n'intervient
pas. -/
theorem structProj_F_A_bundle (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (t : ℝ) (w : StateVec 1 2) :
    structProj (F_A_bundle graph₁ lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
        (fun _ _ => 0) t w) =
      field6 (toPlanar lam gamma0 gamma1 alpha beta zeta) (structProj w) := by
  obtain ⟨hv₁, hv₂⟩ := field6_velocity_eq_annexA (toPlanar lam gamma0 gamma1 alpha beta zeta)
    (structProj w)
  rw [θPart_structProj, hPart_structProj] at hv₁ hv₂
  ext i
  fin_cases i
  · simp [structProj, field6, F_A_bundle, F_A_H_fn, F_A_H, stateVecToContinuousState]
  · simp [structProj, field6, F_A_bundle, F_A_H_fn, F_A_H, stateVecToContinuousState]
  · rw [show (2 : Fin 6) = ⟨2, by norm_num⟩ from rfl] at hv₁
    simp only [Fin.isValue] at hv₁ ⊢
    rw [hv₁]
    simp [structProj, F_A_bundle, F_A_V_fn, F_A_V, stateVecToContinuousState, matMul_graph₁,
      Mmat_apply, blockTanh, toPlanar]
  · rw [show (3 : Fin 6) = ⟨3, by norm_num⟩ from rfl] at hv₂
    simp only [Fin.isValue] at hv₂ ⊢
    rw [hv₂]
    simp [structProj, F_A_bundle, F_A_V_fn, F_A_V, stateVecToContinuousState, matMul_graph₁,
      Mmat_apply, blockTanh, toPlanar]
  · simp [structProj, field6, F_A_bundle, F_A_tau_fn, F_A_tau, stateVecToContinuousState,
      matMul_graph₁, blockTanh, toPlanar]
  · simp [structProj, field6, F_A_bundle, F_A_tau_fn, F_A_tau, stateVecToContinuousState,
      matMul_graph₁, blockTanh, toPlanar]

/-- **Transport des solutions réseau → `field6`.** Sans entrée, la partie structurelle d'une
solution de Carathéodory continue du réseau à un nœud est une solution de Carathéodory de
`ẋ = field6(x)`. -/
theorem isCaratheodorySolutionOn_structProj (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
    kappa3 : ℝ) (hlam : 0 ≤ lam) {w : ℝ → StateVec 1 2} (hwc : Continuous w) {t₀ : ℝ}
    {w₀ : StateVec 1 2} {s : Set ℝ}
    (hw : IsCaratheodorySolutionOn w
      (F_A_bundle graph₁ lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 (fun _ _ => 0))
      t₀ w₀ s) :
    IsCaratheodorySolutionOn (fun t => structProj (w t))
      (fun _ z => field6 (toPlanar lam gamma0 gamma1 alpha beta zeta) z) t₀ (structProj w₀) s := by
  intro t ht
  set F := F_A_bundle graph₁ lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
    (fun _ _ => (0 : InternalVec 2)) with hF
  -- sans entrée, le champ ne dépend pas du temps : l'intégrande est continue
  have hcont : Continuous (fun τ => F τ (w τ)) := by
    have h0 := (continuous_F_A_bundle graph₁ lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      hlam (fun _ _ => (0 : InternalVec 2)) 0).comp hwc
    exact h0
  have hint : IntervalIntegrable (fun τ => F τ (w τ)) volume t₀ t := hcont.intervalIntegrable _ _
  show structProj (w t) = _
  rw [hw t ht]
  rw [show structProj (w₀ + ∫ τ in t₀..t, F τ (w τ)) =
      structProjL (w₀ + ∫ τ in t₀..t, F τ (w τ)) from rfl, map_add,
    ← structProjL.intervalIntegral_comp_comm hint]
  simp only [structProjL_apply, hF, structProj_F_A_bundle]

/-- `field6` est continu. -/
theorem continuous_field6 (p : PlanarParams) (hlam : 0 ≤ p.lam) : Continuous (field6 p) := by
  have hc : ∀ i : Fin 6, Continuous (fun z : ℝ⁶ => z i) := fun i =>
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  have hS : Continuous (fun z : ℝ⁶ => sqθ z) := ((hc 4).pow 2).add ((hc 5).pow 2)
  have hP : Continuous (fun z : ℝ⁶ => dotθh z) := ((hc 4).mul (hc 0)).add ((hc 5).mul (hc 1))
  have hden : ∀ z : ℝ⁶, (1 : ℝ) + (1 + p.lam) * sqθ z ≠ 0 := by
    intro z
    have h0 : 0 ≤ sqθ z := by unfold sqθ; positivity
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + p.lam) h0
    exact ne_of_gt (by linarith)
  have hκ : Continuous (fun z : ℝ⁶ => kap p.lam (sqθ z)) :=
    continuous_const.div (continuous_const.add (continuous_const.mul hS)) hden
  have hN : Continuous (fun z : ℝ⁶ => √(sqθ z)) := hS.sqrt
  have ht : ∀ i : Fin 6, Continuous (fun z : ℝ⁶ => tanh (z i)) := fun i =>
    Real.continuous_tanh.comp (hc i)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hc 2
  · exact hc 3
  · exact (((continuous_const.add (continuous_const.mul hN)).neg.mul (hc 2)).sub
      ((hc 0).sub ((hκ.mul hP).mul (hc 4)))).add (continuous_const.mul (ht 0))
  · exact (((continuous_const.add (continuous_const.mul hN)).neg.mul (hc 3)).sub
      ((hc 1).sub ((hκ.mul hP).mul (hc 5)))).add (continuous_const.mul (ht 1))
  · exact (continuous_const.mul (ht 0)).sub (continuous_const.mul (hc 4))
  · exact (continuous_const.mul (ht 1)).sub (continuous_const.mul (hc 5))

/-- **Réseau complet → trajectoire de `field6`** (C1a + C1c). Soit un réseau de `N` nœuds en
dimension `2`, de graphe quelconque et sans entrée, et soit `γ` une solution continue issue de
l'état homogène `ι_Δ(w₀)` sur `[t₀, T]`. Alors la partie structurelle commune
`t ↦ structProj (projΔ (γ t))` est une trajectoire, sur `[t₀, T]`, de tout système de
LeanForControl d'équation d'état `ẋ = field6(x)`. -/
theorem isTrajectoryOn_field6_of_network {N : ℕ} [NeZero N] (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3)
    (t₀ T : ℝ) (hT : t₀ ≤ T) (w₀ : StateVec 1 2) (γ : ℝ → StateVec N 2) (hγ : Continuous γ)
    (hsol : IsCaratheodorySolutionOn γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
        (uniformInput N (fun _ _ => 0))) t₀ (liftΔ N w₀) (Icc t₀ T))
    {Y : Type*} {sys : ContinuousSystem ℝ⁶ Unit Y}
    (hF : ∀ t z, sys.F t z () = field6 (toPlanar lam gamma0 gamma1 alpha beta zeta) z) :
    sys.IsTrajectoryOn (fun _ => ()) (fun t => structProj (projΔ (γ t))) (Icc t₀ T) := by
  obtain ⟨w, hwc, -, hwsol, heq⟩ := eqOn_liftΔ_of_caratheodorySolutionOn G lam gamma0 gamma1
    alpha beta zeta kappa1 kappa2 kappa3 0 (fun _ _ => 0) (fun _ => measurable_const)
    (fun _ _ => by simp) hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 le_rfl
    t₀ T hT w₀ γ hγ hsol
  have hsol6 := isCaratheodorySolutionOn_structProj lam gamma0 gamma1 alpha beta zeta kappa1
    kappa2 kappa3 hlam hwc hwsol
  have htraj := IWS.Interop.isTrajectoryOn_Icc_of_isCaratheodorySolutionOn hF
    (continuous_field6 _ hlam) hsol6 ⟨le_rfl, hT⟩
    ((structProjL.continuous.comp hwc).continuousOn)
  -- sur `[t₀, T]`, `structProj (projΔ (γ t)) = structProj (w t)`
  intro t ht
  have hcurve : EqOn (fun t => structProj (projΔ (γ t))) (fun t => structProj (w t)) (Icc t₀ T) :=
    fun s hs => by simp only [heq hs, projΔ_liftΔ]
  have := (htraj t ht).congr (fun s hs => hcurve hs) (hcurve ht)
  simpa [ContinuousSystem.vectorField, hcurve ht] using this

/-! ## C1d : réduction sur la diagonale interne `𝒟` -/

/-- Le plongement diagonal `ιD (x, y, ϑ) = ((x, x), (y, y), (ϑ, ϑ))`. -/
noncomputable def ιD (z : ℝ³) : ℝ⁶ := !₂[z 0, z 0, z 1, z 1, z 2, z 2]

/-- `ιD` comme application linéaire. -/
noncomputable def ιDₗ : ℝ³ →ₗ[ℝ] ℝ⁶ where
  toFun := ιD
  map_add' x y := by ext i; fin_cases i <;> simp [ιD]
  map_smul' c x := by ext i; fin_cases i <;> simp [ιD]

/-- `ιD` est continue. -/
noncomputable def ιDL : ℝ³ →L[ℝ] ℝ⁶ := LinearMap.toContinuousLinearMap ιDₗ

@[simp] lemma ιDL_apply (z : ℝ³) : ιDL z = ιD z := rfl

/-- **Entrelacement sur la diagonale.** `field6 ∘ ιD = ιD ∘ field(c = √2, u = 0)`. Sur `𝒟`, on a
`‖θ‖ = √(ϑ² + ϑ²) = √2 |ϑ|`, ce qui fixe le facteur `√2` dans `Γ` et dans `m`. -/
theorem field6_ιD (p : PlanarParams) (hlam : 0 ≤ p.lam) (z : ℝ³) :
    field6 p (ιD z) = ιD (field (p.toScalar √2) z) := by
  have hsq : √(z 2 ^ 2 + z 2 ^ 2) = √2 * |z 2| := by
    rw [show z 2 ^ 2 + z 2 ^ 2 = 2 * z 2 ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq_eq_abs]
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hD : 1 + (1 + p.lam) * (2 * z 2 ^ 2) ≠ 0 := by positivity
  have hm : z 0 - kap p.lam (z 2 ^ 2 + z 2 ^ 2) * (z 2 * z 0 + z 2 * z 0) * z 2 =
      mpar p.lam (√2 * z 2) * z 0 := by
    unfold kap mpar
    rw [mul_pow, hs2, show z 2 ^ 2 + z 2 ^ 2 = 2 * z 2 ^ 2 by ring]
    field_simp
    ring
  ext i
  fin_cases i <;> simp [field6, ιD, field, PlanarParams.toScalar, sqθ, dotθh, hsq] <;>
    linarith [hm]

/-- **Relèvement des trajectoires scalaires sur `𝒟`.** Toute trajectoire du système scalaire
(`c = √2`, sans forçage), relevée par `ιD`, est une trajectoire de `field6`. -/
theorem isTrajectoryOn_field6_ιD (p : PlanarParams) (hlam : 0 ≤ p.lam) {Y Y' : Type*}
    {s₃ : ContinuousSystem ℝ³ Unit Y} (hF₃ : ∀ t z, s₃.F t z () = field (p.toScalar √2) z)
    {s₆ : ContinuousSystem ℝ⁶ Unit Y'} (hF₆ : ∀ t z, s₆.F t z () = field6 p z)
    {γ : ℝ → ℝ³} {I : Set ℝ} (hγ : s₃.IsTrajectoryOn (fun _ => ()) γ I) :
    s₆.IsTrajectoryOn (fun _ => ()) (fun t => ιD (γ t)) I := by
  have h := IWS.Interop.IsIntegralCurveOn.map_clm (v' := fun _ y => field6 p y) ιDL hγ
    (fun t _ => by simp [ContinuousSystem.vectorField, hF₃, field6_ιD p hlam])
  intro t ht
  simpa [ContinuousSystem.vectorField, hF₆] using h t ht

end IWS.AnnexC
