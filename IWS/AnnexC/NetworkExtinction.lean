import IWS.AnnexC.GlobalExtinction
import IWS.AnnexC.Reduction
import IWS.AnnexC.HomogeneousSegment

/-!
# Annexe C, C-F6 : du réseau au sous-système structurel `fExt`, en dimension `d`

C1c (`isTrajectoryOn_field6_of_network`) raccorde le réseau à `field6`, mais seulement en
dimension `2`. Pour l'extinction globale de C5 (`λ = 0`), qui vaut en dimension `d`
quelconque, on établit ici le raccord direct réseau → `fExt`.

* `structProjD_F_A_bundle` : sans entrée et pour `λ = 0`, la partie structurelle
  `(h, v, θ)` du champ du réseau à un nœud est `fExt` appliqué à la partie structurelle de
  l'état. La pression n'intervient pas.
* `isTrajectoryOn_fExt_of_network` : la partie structurelle commune d'une solution du réseau
  complet issue de `Δ` est une trajectoire de `fExt` sur `[t₀, T]`.
* `isTrajectoryOn_fExt_of_network_Ici`, `tendsto_zero_of_network` : même chose sur
  `[t₀, +∞)`, puis convergence vers `0` par C5 ;
* `tendsto_zero_of_network_of_zeta_lt_one` : la même convergence pour tout `ζ < 1`.

**Périmètre.** Il s'agit de **flots homogènes sans saut** : une solution de Carathéodory à
graphe fixé, issue de `Δ`, sur l'intervalle considéré. Pour une exécution hybride, cela
s'applique au **flot final** (aucun saut après `segStart j₀`), ou à un segment entre deux sauts.
On ne démontre **pas** l'extinction d'une exécution hybride quelconque : chaque cascade
modifie `v` et la pression, et C5 ne contrôle pas la suite des sauts. L'entrée est nulle.
-/

open Set MeasureTheory Filter Topology

namespace IWS.AnnexC

variable {N d : ℕ}

/-- La partie structurelle `(h, v, θ)` d'un état à un nœud. -/
def structProjD (w : StateVec 1 d) : StructState d := (w.1 0, w.2.1 0, w.2.2.1 0)

/-- `structProjD` comme application linéaire continue. -/
noncomputable def structProjDL : StateVec 1 d →L[ℝ] StructState d :=
  LinearMap.toContinuousLinearMap
    { toFun := structProjD
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] lemma structProjDL_apply (w : StateVec 1 d) : structProjDL w = structProjD w := rfl

private lemma matMul_graph₁'' (H : Fin 1 → InternalVec d) :
    matMul (normalizedAdjacencyMatrix graph₁) H 0 = H 0 := by
  have hH : H = fun _ => H 0 := by funext i; fin_cases i; rfl
  rw [hH]
  exact matMul_normalizedAdjacencyMatrix_const graph₁ (H 0) 0

/-- **Entrelacement réseau → `fExt`** (sans entrée, `λ = 0`, dimension `d`). -/
theorem structProjD_F_A_bundle (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 t : ℝ)
    (w : StateVec 1 d) :
    structProjD (F_A_bundle graph₁ 0 gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
        (fun _ _ => 0) t w) =
      fExt ⟨gamma0, gamma1, alpha, beta, zeta⟩ (structProjD w) := by
  rw [fExt_eq_structural]
  simp only [structProjD, F_A_bundle, F_A_H_fn, F_A_V_fn, F_A_tau_fn, F_A_H, F_A_V, F_A_tau,
    stateVecToContinuousState, matMul_graph₁'', add_zero]

/-- **Transport des solutions réseau à un nœud → `fExt`.** -/
theorem isCaratheodorySolutionOn_structProjD (gamma0 gamma1 alpha beta zeta kappa1 kappa2
    kappa3 : ℝ) {w : ℝ → StateVec 1 d} (hwc : Continuous w) {t₀ : ℝ} {w₀ : StateVec 1 d}
    {s : Set ℝ}
    (hw : IsCaratheodorySolutionOn w
      (F_A_bundle graph₁ 0 gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 (fun _ _ => 0))
      t₀ w₀ s) :
    IsCaratheodorySolutionOn (fun t => structProjD (w t))
      (fun _ z => fExt ⟨gamma0, gamma1, alpha, beta, zeta⟩ z) t₀ (structProjD w₀) s := by
  intro t ht
  set F := F_A_bundle graph₁ 0 gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
    (fun _ _ => (0 : InternalVec d)) with hF
  have hcont : Continuous (fun τ => F τ (w τ)) :=
    (continuous_F_A_bundle graph₁ 0 gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 le_rfl
      (fun _ _ => (0 : InternalVec d)) 0).comp hwc
  have hint : IntervalIntegrable (fun τ => F τ (w τ)) volume t₀ t := hcont.intervalIntegrable _ _
  show structProjD (w t) = _
  rw [hw t ht]
  rw [show structProjD (w₀ + ∫ τ in t₀..t, F τ (w τ)) =
      structProjDL (w₀ + ∫ τ in t₀..t, F τ (w τ)) from rfl, map_add,
    ← structProjDL.intervalIntegral_comp_comm hint]
  simp only [structProjDL_apply, hF, structProjD_F_A_bundle]

/-- **Réseau complet → trajectoire de `fExt`** (C1a + raccord, `λ = 0`, sans entrée,
dimension `d`), sur un segment `[t₀, T]`. -/
theorem isTrajectoryOn_fExt_of_network [NeZero N] (G : Graph N)
    (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3)
    (t₀ T : ℝ) (hT : t₀ ≤ T) (w₀ : StateVec 1 d) (γ : ℝ → StateVec N d)
    (hγ : ContinuousOn γ (Icc t₀ T))
    (hsol : IsCaratheodorySolutionOn γ
      (F_A_bundle G 0 gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
        (uniformInput N (fun _ _ => 0))) t₀ (liftΔ N w₀) (Icc t₀ T))
    {Y : Type*} {sys : ContinuousSystem (StructState d) Unit Y}
    (hF : ∀ t z, sys.F t z () = fExt ⟨gamma0, gamma1, alpha, beta, zeta⟩ z) :
    sys.IsTrajectoryOn (fun _ => ()) (fun t => structProjD (projΔ (γ t))) (Icc t₀ T) := by
  obtain ⟨w, hwc, -, hwsol, heq⟩ := eqOn_liftΔ_of_caratheodorySolutionOn_continuousOn G 0
    gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 0 (fun _ _ => 0)
    (fun _ => measurable_const) (fun _ _ => by simp) le_rfl hgamma0 hgamma1 halpha hbeta hkappa1
    hkappa2 hkappa3 le_rfl t₀ T hT w₀ γ hγ hsol
  have hsolD := isCaratheodorySolutionOn_structProjD gamma0 gamma1 alpha beta zeta kappa1
    kappa2 kappa3 hwc hwsol
  have htraj := IWS.Interop.isTrajectoryOn_Icc_of_isCaratheodorySolutionOn hF
    (continuous_fExt _) hsolD ⟨le_rfl, hT⟩ ((structProjDL.continuous.comp hwc).continuousOn)
  intro t ht
  have hcurve : EqOn (fun t => structProjD (projΔ (γ t))) (fun t => structProjD (w t))
      (Icc t₀ T) := fun s hs => by simp only [heq hs, projΔ_liftΔ]
  have := (htraj t ht).congr (fun s hs => hcurve hs) (hcurve ht)
  simpa [ContinuousSystem.vectorField, hcurve ht] using this

/-- **Réseau complet → trajectoire de `fExt` sur `[t₀, +∞)`.** -/
theorem isTrajectoryOn_fExt_of_network_Ici [NeZero N] (G : Graph N)
    (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3)
    (t₀ : ℝ) (w₀ : StateVec 1 d) (γ : ℝ → StateVec N d) (hγ : ContinuousOn γ (Ici t₀))
    (hsol : IsCaratheodorySolutionOn γ
      (F_A_bundle G 0 gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
        (uniformInput N (fun _ _ => 0))) t₀ (liftΔ N w₀) (Ici t₀))
    {Y : Type*} {sys : ContinuousSystem (StructState d) Unit Y}
    (hF : ∀ t z, sys.F t z () = fExt ⟨gamma0, gamma1, alpha, beta, zeta⟩ z) :
    sys.IsTrajectoryOn (fun _ => ()) (fun t => structProjD (projΔ (γ t))) (Ici t₀) := by
  intro t ht
  have hT : t₀ ≤ t + 1 := by have : t₀ ≤ t := ht; linarith
  have h := isTrajectoryOn_fExt_of_network G gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
    hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 t₀ (t + 1) hT w₀ γ
    (hγ.mono Icc_subset_Ici_self) (solOn_mono hsol Icc_subset_Ici_self) hF t
    ⟨ht, by linarith⟩
  refine h.mono_of_mem_nhdsWithin ?_
  have := inter_mem_nhdsWithin (Ici t₀) (Iic_mem_nhds (show t < t + 1 by linarith))
  rwa [Ici_inter_Iic] at this

/-- **Extinction d'un flot homogène du réseau** (C5 transporté au réseau, `λ = 0`, sans
entrée). Une solution à graphe fixé du réseau complet sur `[t₀, +∞)`, issue de `Δ`, a une
partie structurelle `(h, v, θ)` qui tend vers `0`. Hypothèses de C5 : `γ₀ > 0` et `0 ≤ ζ < 1`. -/
theorem tendsto_zero_of_network [NeZero N] (G : Graph N)
    (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (hgamma0 : 0 < gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3)
    (hζ0 : 0 ≤ zeta) (hζ1 : zeta < 1)
    (t₀ : ℝ) (w₀ : StateVec 1 d) (γ : ℝ → StateVec N d) (hγ : ContinuousOn γ (Ici t₀))
    (hsol : IsCaratheodorySolutionOn γ
      (F_A_bundle G 0 gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
        (uniformInput N (fun _ _ => 0))) t₀ (liftΔ N w₀) (Ici t₀)) :
    Tendsto (fun t => structProjD (projΔ (γ t))) atTop (𝓝 0) := by
  let p : ExtParams := ⟨gamma0, gamma1, alpha, beta, zeta⟩
  let sys : ContinuousSystem (StructState d) Unit Unit :=
    ContinuousSystem.autonomous (fun _ x => fExt p x) fun _ _ => ()
  have hF : ∀ t z, sys.F t z () = fExt p z := fun _ _ => rfl
  exact tendsto_zero_of_lam_zero p hF hgamma0 hgamma1 halpha hbeta hζ0 hζ1
    (isTrajectoryOn_fExt_of_network_Ici G gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      hgamma0.le hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 t₀ w₀ γ hγ hsol hF)

/-- **Extinction d'un flot homogène du réseau pour tout `ζ < 1`** (fidèle au manuscrit). Même
énoncé que `tendsto_zero_of_network`, sans hypothèse de signe sur `ζ`. -/
theorem tendsto_zero_of_network_of_zeta_lt_one [NeZero N] (G : Graph N)
    (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (hgamma0 : 0 < gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3) (hζ1 : zeta < 1)
    (t₀ : ℝ) (w₀ : StateVec 1 d) (γ : ℝ → StateVec N d) (hγ : ContinuousOn γ (Ici t₀))
    (hsol : IsCaratheodorySolutionOn γ
      (F_A_bundle G 0 gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
        (uniformInput N (fun _ _ => 0))) t₀ (liftΔ N w₀) (Ici t₀)) :
    Tendsto (fun t => structProjD (projΔ (γ t))) atTop (𝓝 0) := by
  let p : ExtParams := ⟨gamma0, gamma1, alpha, beta, zeta⟩
  let sys : ContinuousSystem (StructState d) Unit Unit :=
    ContinuousSystem.autonomous (fun _ x => fExt p x) fun _ _ => ()
  have hF : ∀ t z, sys.F t z () = fExt p z := fun _ _ => rfl
  exact tendsto_zero_of_lam_zero_of_zeta_lt_one p hF hgamma0 hgamma1 halpha hbeta hζ1
    (isTrajectoryOn_fExt_of_network_Ici G gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      hgamma0.le hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 t₀ w₀ γ hγ hsol hF)

end IWS.AnnexC
