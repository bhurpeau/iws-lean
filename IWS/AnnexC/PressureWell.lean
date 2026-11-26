import IWS.AnnexC.Cascade
import IWS.AnnexC.Equilibria

/-!
# Annexe C, C6 : pression et sens du mot « puits »

(§ « La pression et le sens du mot "puits" ».)

* **L'origine est un vrai équilibre du système hybride complet** (`F_A_bundle_liftΔ_zero`,
  `not_guardActive_liftΔ_zero`) : le champ y est nul et la garde n'y est jamais active.
* **Un équilibre structurel actif n'est pas un point fixe du système hybride.** Sur un état
  structurel `(h*, 0, θ*)`, la pression évolue selon `ṗ = κ₁‖h*‖ - κ₃ p`
  (`isCaratheodorySolutionOn_wellTraj`), d'où
  `p(t) = p∞ + (p₀ - p∞) e^{-κ₃(t - t₀)}`, avec `p∞ = κ₁‖h*‖/κ₃`. Dans le réseau complet, la
  trajectoire issue de `ι_Δ(h*, 0, θ*, p₀)` est exactement celle-là (`eqOn_network_wellTraj`,
  par unicité).
* **Temps de retour** (`wellReturn`) : si `p∞ > Θ > r_P Θ`, le seuil est atteint pour la
  première fois après `Δ_p = (1/κ₃) log((p∞ - r_P Θ)/(p∞ - Θ))`.
* **Retour exact après la cascade** (`cascadePartial_well`) : comme `v* = 0`, la relaxation
  `v⁺ = r_V v⁻` ne change rien. Après les `N` sauts, l'état est de nouveau
  `ι_Δ(h*, 0, θ*, r_P Θ)`.
* **Dans une exécution hybride de l'Annexe A** (`wellStep`, `well_periodic`) : partie de
  `ι_Δ(h*, 0, θ*, r_P Θ)`, l'exécution fait un segment de flot de durée exactement `Δ_p`, puis
  une cascade instantanée de `N` sauts, et revient exactement à l'état de départ. Le « puits
  actif » est donc un **régime hybride périodique** de période `Δ_p`, et non un point fixe du
  système complet.

Les valeurs `‖h*‖ = 3.246832`, `p∞ = 3.896198` et `Δ_p = 0.535537` relèvent de `[PROP-NUM]`.
-/

open Set MeasureTheory Real

namespace IWS.AnnexC

variable {N d : ℕ}

/-! ## L'origine -/

private lemma blockTanh_zero : blockTanh (0 : InternalVec d) = 0 := by ext k; simp

private lemma Mmat_apply_zero (lam : ℝ) (θ : InternalVec d) : Mmat_apply lam θ 0 = 0 := by
  ext k; simp [Matrix.mulVec_zero]

/-- **L'origine est un équilibre du réseau complet**, pour tout graphe et sans entrée. -/
theorem F_A_bundle_liftΔ_zero [NeZero N] (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 t : ℝ) :
    F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      (uniformInput N (fun _ _ => (0 : InternalVec d))) t (liftΔ N 0) = 0 := by
  rw [F_A_bundle_liftΔ]
  have h0 : F_A_bundle graph₁ lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      (fun _ _ => (0 : InternalVec d)) t 0 = 0 := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> funext i <;>
      simp only [F_A_bundle, F_A_H_fn, F_A_V_fn, F_A_tau_fn, F_A_P_fn, F_A_H, F_A_V, F_A_tau,
        F_A_P, stateVecToContinuousState] <;>
      simp [blockTanh_zero, Mmat_apply_zero, matMul]
  rw [h0]
  rfl

/-- La garde n'est jamais active à l'origine (`Θ ≠ 0`). -/
theorem not_guardActive_liftΔ_zero {Θ : ℝ} (hΘ : Θ ≠ 0) :
    ¬ GuardActive (liftΔ N (0 : StateVec 1 d)) Θ := by
  rintro ⟨i, hi⟩
  exact hΘ (by simpa [liftΔ, stateVecToContinuousState] using hi.symm)

/-! ## La pression le long d'un état structurel actif -/

/-- `p(t) = p∞ + (p₀ - p∞) e^{-κ₃(t - t₀)}`. -/
noncomputable def pTraj (pinf p0 kappa3 t0 t : ℝ) : ℝ := pinf + (p0 - pinf) * exp (-kappa3 * (t - t0))

lemma hasDerivAt_pTraj (pinf p0 kappa3 t0 t : ℝ) :
    HasDerivAt (pTraj pinf p0 kappa3 t0) (-kappa3 * (pTraj pinf p0 kappa3 t0 t - pinf)) t := by
  have h1 : HasDerivAt (fun t => -kappa3 * (t - t0)) (-kappa3) t := by
    simpa using ((hasDerivAt_id t).sub_const t0).const_mul (-kappa3)
  have h := ((h1.exp).const_mul (p0 - pinf)).const_add pinf
  refine h.congr_deriv ?_
  simp [pTraj]
  ring

/-- La trajectoire « puits » du réseau à un nœud : `(h*, 0, θ*)` est fixe et la pression
relaxe vers `p∞`. -/
noncomputable def wellTraj (h θ : InternalVec d) (pinf p0 kappa3 t0 : ℝ) (t : ℝ) : StateVec 1 d :=
  (fun _ => h, fun _ => 0, fun _ => θ, fun _ => pTraj pinf p0 kappa3 t0 t)

/-- Le plongement de la pression dans l'état à un nœud. -/
private noncomputable def pressEmb : ℝ →L[ℝ] StateVec 1 d :=
  (ContinuousLinearMap.inr ℝ _ _).comp ((ContinuousLinearMap.inr ℝ _ _).comp
    ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ)))

private lemma pressEmb_apply (r : ℝ) :
    (pressEmb : ℝ →L[ℝ] StateVec 1 d) r = (0, 0, 0, fun _ => r) := rfl

/-- **Le long d'un équilibre structurel actif, seule la pression évolue.** Si `(h*, 0, θ*)`
est un équilibre structurel (`λ ≥ 0`, `β > 0`), alors `wellTraj` est une solution de
Carathéodory du réseau à un nœud sans entrée, avec `p∞ = κ₁‖h*‖/κ₃`. -/
theorem isCaratheodorySolutionOn_wellTraj {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
    kappa3 : ℝ} (hk3 : kappa3 ≠ 0) {h θ : InternalVec d}
    (he : IsStructuralEquilibrium lam gamma0 gamma1 alpha beta zeta h 0 θ) (p0 t0 : ℝ) (s : Set ℝ) :
    IsCaratheodorySolutionOn (wellTraj h θ (kappa1 * ‖h‖ / kappa3) p0 kappa3 t0)
      (F_A_bundle graph₁ lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 (fun _ _ => 0))
      t0 (wellTraj h θ (kappa1 * ‖h‖ / kappa3) p0 kappa3 t0 t0) s := by
  set pinf := kappa1 * ‖h‖ / kappa3
  obtain ⟨-, hV, hτ⟩ := he
  -- l'intégrande ne porte que sur la pression
  have hF : ∀ τ, F_A_bundle graph₁ lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      (fun _ _ => 0) τ (wellTraj h θ pinf p0 kappa3 t0 τ) =
      pressEmb (-kappa3 * (pTraj pinf p0 kappa3 t0 τ - pinf)) := by
    intro τ
    rw [pressEmb_apply]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> funext i <;>
      simp only [F_A_bundle, F_A_H_fn, F_A_V_fn, F_A_tau_fn, F_A_P_fn, F_A_H, F_A_V, F_A_tau,
        F_A_P, stateVecToContinuousState, wellTraj, matMul_normalizedAdjacencyMatrix_const]
    · rfl
    · rw [smul_zero, zero_sub, add_zero]
      rw [smul_zero, zero_sub] at hV
      exact hV
    · exact hτ
    · simp only [norm_zero, mul_zero, add_zero, pinf]
      show _ = -kappa3 * (pTraj (kappa1 * ‖h‖ / kappa3) p0 kappa3 t0 τ - kappa1 * ‖h‖ / kappa3)
      field_simp
      ring
  have hcont : Continuous (fun τ => -kappa3 * (pTraj pinf p0 kappa3 t0 τ - pinf)) := by
    unfold pTraj; fun_prop
  intro t _
  simp only [hF]
  rw [pressEmb.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hasDerivAt_pTraj pinf p0 kappa3 t0 τ)
      (hcont.intervalIntegrable _ _), pressEmb_apply]
  simp only [wellTraj, Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
  funext i
  simp

/-- **Dans le réseau complet, la trajectoire issue de `ι_Δ(h*, 0, θ*, p₀)` est le puits.** Pour
tout graphe, sans entrée, toute solution continue du réseau issue de cet état coïncide sur
`[t₀, T]` avec `ι_Δ ∘ wellTraj`. Ce résultat vient de C1a (le réseau à un nœud) et de
l'unicité de l'Annexe A. -/
theorem eqOn_network_wellTraj [NeZero N] (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3)
    {h θ : InternalVec d} (he : IsStructuralEquilibrium lam gamma0 gamma1 alpha beta zeta h 0 θ)
    (p0 t0 T : ℝ) (hT : t0 ≤ T) (γ : ℝ → StateVec N d) (hγ : Continuous γ)
    (hsol : IsCaratheodorySolutionOn γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
        (uniformInput N (fun _ _ => 0)))
      t0 (liftΔ N (wellTraj h θ (kappa1 * ‖h‖ / kappa3) p0 kappa3 t0 t0)) (Icc t0 T)) :
    EqOn γ (fun t => liftΔ N (wellTraj h θ (kappa1 * ‖h‖ / kappa3) p0 kappa3 t0 t)) (Icc t0 T) := by
  obtain ⟨w, hwc, -, hwsol, heq⟩ := eqOn_liftΔ_of_caratheodorySolutionOn G lam gamma0 gamma1
    alpha beta zeta kappa1 kappa2 kappa3 0 (fun _ _ => 0) (fun _ => measurable_const)
    (fun _ _ => by simp) hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 le_rfl
    t0 T hT _ γ hγ hsol
  -- `w` et `wellTraj` sont deux solutions du réseau à un nœud de même condition initiale
  have hwell := isCaratheodorySolutionOn_wellTraj (lam := lam) (gamma0 := gamma0)
    (gamma1 := gamma1) (alpha := alpha) (beta := beta) (zeta := zeta) (kappa1 := kappa1)
    (kappa2 := kappa2) hkappa3.ne' he p0 t0 (Icc t0 T)
  have hwellc : Continuous (wellTraj h θ (kappa1 * ‖h‖ / kappa3) p0 kappa3 t0) := by
    unfold wellTraj pTraj
    exact continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
      (continuous_pi fun _ => by fun_prop)))
  have huniq := eqOn_of_caratheodorySolutionOn_finite_horizon graph₁ lam gamma0 gamma1 alpha beta
    zeta kappa1 kappa2 kappa3 0 (fun _ _ => 0) (fun _ => measurable_const) (fun _ _ => by simp)
    hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 le_rfl t0 T hT
    (stateVecToContinuousState (wellTraj h θ (kappa1 * ‖h‖ / kappa3) p0 kappa3 t0 t0)) w _ hwc
    hwellc (by rwa [continuousStateToStateVec_stateVecToContinuousState])
    (by rwa [continuousStateToStateVec_stateVecToContinuousState])
  intro t ht
  rw [heq ht]
  show liftΔ N (w t) = _
  rw [huniq ht]

/-! ## Temps de retour au seuil -/

/-- `Δ_p = (1/κ₃) log((p∞ - p₀)/(p∞ - Θ))`. -/
noncomputable def returnTime (pinf p0 Θ kappa3 : ℝ) : ℝ := Real.log ((pinf - p0) / (pinf - Θ)) / kappa3

/-- **Temps de retour.** Si `κ₃ > 0` et `p₀ < Θ < p∞`, la pression part de `p₀`, reste
strictement sous `Θ` sur `[t₀, t₀ + Δ_p)`, et atteint `Θ` en `t₀ + Δ_p`, avec `Δ_p > 0`. -/
theorem wellReturn {pinf p0 Θ kappa3 t0 : ℝ} (hk : 0 < kappa3) (hp0 : p0 < Θ) (hΘ : Θ < pinf) :
    0 < returnTime pinf p0 Θ kappa3 ∧
      pTraj pinf p0 kappa3 t0 (t0 + returnTime pinf p0 Θ kappa3) = Θ ∧
      ∀ t ∈ Ico t0 (t0 + returnTime pinf p0 Θ kappa3), pTraj pinf p0 kappa3 t0 t < Θ := by
  have h1 : 0 < pinf - Θ := by linarith
  have h2 : 0 < pinf - p0 := by linarith
  have hq : 1 < (pinf - p0) / (pinf - Θ) := by rw [one_lt_div h1]; linarith
  have hlog : 0 < Real.log ((pinf - p0) / (pinf - Θ)) := Real.log_pos hq
  refine ⟨div_pos hlog hk, ?_, ?_⟩
  · unfold pTraj returnTime
    rw [show -kappa3 * (t0 + Real.log ((pinf - p0) / (pinf - Θ)) / kappa3 - t0) =
        -Real.log ((pinf - p0) / (pinf - Θ)) by field_simp; ring, Real.exp_neg,
      Real.exp_log (by positivity)]
    field_simp
    ring
  · intro t ht
    unfold pTraj
    have hh : t - t0 < Real.log ((pinf - p0) / (pinf - Θ)) / kappa3 := by
      unfold returnTime at ht; linarith [ht.2]
    have hh' : (t - t0) * kappa3 < Real.log ((pinf - p0) / (pinf - Θ)) := by
      rwa [lt_div_iff₀ hk] at hh
    have hlt : -kappa3 * (t - t0) > -Real.log ((pinf - p0) / (pinf - Θ)) := by linarith
    have hexp : exp (-Real.log ((pinf - p0) / (pinf - Θ))) < exp (-kappa3 * (t - t0)) :=
      Real.exp_lt_exp.mpr hlt
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at hexp
    have : (p0 - pinf) * exp (-kappa3 * (t - t0)) < (p0 - pinf) * ((pinf - Θ) / (pinf - p0)) :=
      mul_lt_mul_of_neg_left hexp (by linarith)
    rw [show (p0 - pinf) * ((pinf - Θ) / (pinf - p0)) = -(pinf - Θ) by field_simp; ring] at this
    linarith

/-! ## Retour exact après la cascade -/

/-- **Une cascade issue du puits ramène au puits.** Comme `v* = 0`, la relaxation `v⁺ = r_V v⁻`
ne change rien. L'état après les `N` sauts est `ι_Δ(h*, 0, θ*, r_P Θ)`, c'est-à-dire exactement
l'état après la cascade précédente. -/
theorem cascadePartial_well (h θ : InternalVec d) (Θ rP rV : ℝ) :
    cascadePartial N h 0 θ Θ rP rV N =
      ⟨fun _ => h, fun _ => 0, fun _ => θ, fun _ => rP * Θ⟩ := by
  rw [cascadePartial_N, smul_zero]

/-! ## Le puits dans une exécution hybride : un régime périodique -/

lemma wellTraj_start (h θ : InternalVec d) (pinf p0 kappa3 t0 : ℝ) :
    wellTraj h θ pinf p0 kappa3 t0 t0 = (fun _ => h, fun _ => 0, fun _ => θ, fun _ => p0) := by
  simp [wellTraj, pTraj]

private lemma guardActive_liftΔ_iff (w : StateVec 1 d) (Θ : ℝ) [NeZero N] :
    GuardActive (liftΔ N w) Θ ↔ w.2.2.2 0 = Θ := by
  constructor
  · rintro ⟨i, hi⟩; simpa [liftΔ, stateVecToContinuousState] using hi
  · intro h; exact ⟨0, by simpa [liftΔ, stateVecToContinuousState] using h⟩

variable {G0 : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ}
  {Θ rP rV t0 : ℝ} {x0 : StateVec N d}

/-- **Un pas hybride depuis le puits.** Soit une exécution de Carathéodory sans entrée, dont
l'indice `j` est actif et dont l'état au début du segment `j` est `ι_Δ(h*, 0, θ*, r_P Θ)`, avec
`(h*, 0, θ*)` un équilibre structurel et `p∞ = κ₁‖h*‖/κ₃ > Θ`. Alors :
* le segment `j` est un pas, et non un flot final ;
* il dure exactement `Δ_p = (1/κ₃) log((p∞ - r_P Θ)/(p∞ - Θ))` ;
* l'état avant le saut est homogène **au seuil**, `ι_Δ(h*, 0, θ*, Θ)`. -/
theorem wellStep [NeZero N]
    {e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      (uniformInput N (fun _ _ => (0 : InternalVec d))) Θ rP rV t0 x0}
    (hexec : IsCaratheodoryExecution e)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3)
    (hΘ : 0 < Θ) (hrP : rP < 1) {h θ : InternalVec d}
    (he : IsStructuralEquilibrium lam gamma0 gamma1 alpha beta zeta h 0 θ)
    (hpinf : Θ < kappa1 * ‖h‖ / kappa3) {j : ℕ} (hact : ∀ k < j, IsCaratheodoryStep e k)
    (hstart : e.state j (e.segStart j) =
      liftΔ N (fun _ => h, fun _ => 0, fun _ => θ, fun _ => rP * Θ)) :
    IsCaratheodoryStep e j ∧
      e.segStart (j + 1) = e.segStart j + returnTime (kappa1 * ‖h‖ / kappa3) (rP * Θ) Θ kappa3 ∧
      e.state j (e.segStart (j + 1)) =
        continuousStateToStateVec (cascadePartial N h 0 θ Θ rP rV 0) := by
  set a := e.segStart j
  set pinf := kappa1 * ‖h‖ / kappa3
  set Δ := returnTime pinf (rP * Θ) Θ kappa3
  have hp0 : rP * Θ < Θ := by nlinarith
  obtain ⟨hΔ, hpΔ, hbelow⟩ := wellReturn (t0 := a) hkappa3 hp0 hpinf
  -- sur tout intervalle `[a, T]` où l'état est une solution continue, c'est le puits
  have hwell : ∀ T, a ≤ T → ContinuousOn (e.state j) (Icc a T) →
      IsCaratheodorySolutionOn (e.state j)
        (F_A_bundle (e.graph j) lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
          (uniformInput N (fun _ _ => 0))) a (e.state j a) (Icc a T) →
      EqOn (e.state j) (fun t => liftΔ N (wellTraj h θ pinf (rP * Θ) kappa3 a t)) (Icc a T) := by
    intro T haT hc hs
    have hstart' : e.state j a = liftΔ N (wellTraj h θ pinf (rP * Θ) kappa3 a a) := by
      rw [wellTraj_start]; exact hstart
    have hsol' := solOn_congr hs (fun t ht => ⟨ht.1, Icc_subset_Icc_right ht.2⟩)
      (clampIcc_eqOn a T (e.state j))
    rw [hstart'] at hsol'
    have key := eqOn_network_wellTraj (e.graph j) lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
      kappa3 hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 he (rP * Θ) a T haT
      (clampIcc a T (e.state j)) (continuous_clampIcc haT hc) hsol'
    intro t ht
    rw [← clampIcc_eqOn a T (e.state j) ht]
    exact key ht
  have hguard_well : ∀ t, GuardActive (liftΔ N (wellTraj h θ pinf (rP * Θ) kappa3 a t)) Θ ↔
      pTraj pinf (rP * Θ) kappa3 a t = Θ := fun t => by
    rw [guardActive_liftΔ_iff]; rfl
  have hstep : IsCaratheodoryStep e j := by
    rcases IsCaratheodoryExecution.step_or_final e hexec hact with hs | hf
    · exact hs
    · exfalso
      obtain ⟨hc, hs, hng⟩ := hf
      have hEq := hwell (a + Δ) (by linarith) (hc.mono Icc_subset_Ici_self)
        (fun t ht => hs t (Icc_subset_Ici_self ht))
      have hg := hng (a + Δ) (by linarith)
      rw [hEq ⟨by linarith, le_rfl⟩, hguard_well] at hg
      exact hg hpΔ
  obtain ⟨⟨hc, hs, hng⟩, hjump⟩ := hstep
  set b := e.segStart (j + 1)
  have hab : a ≤ b := e.segStart_mono (Nat.le_succ j)
  have hb : b = a + Δ := by
    rcases lt_trichotomy b (a + Δ) with hlt | heq | hgt
    · exfalso
      have hEq := hwell b hab hc hs
      obtain ⟨hg, -⟩ := hjump
      rw [hEq ⟨hab, le_rfl⟩, hguard_well] at hg
      exact absurd hg (hbelow b ⟨hab, hlt⟩).ne
    · exact heq
    · exfalso
      have hEq := hwell (a + Δ) (by linarith) (hc.mono (Icc_subset_Icc_right hgt.le))
        (fun t ht => hs t (Icc_subset_Icc_right hgt.le ht))
      have hg := hng (a + Δ) ⟨by linarith, hgt⟩
      rw [hEq ⟨by linarith, le_rfl⟩, hguard_well] at hg
      exact hg hpΔ
  refine ⟨⟨⟨hc, hs, hng⟩, hjump⟩, hb, ?_⟩
  have hEq := hwell b hab hc hs
  rw [hEq ⟨hab, le_rfl⟩, hb, ← show a + Δ = a + returnTime pinf (rP * Θ) Θ kappa3 from rfl]
  have hp : pTraj pinf (rP * Θ) kappa3 a (a + Δ) = Θ := hpΔ
  simp only [wellTraj, liftΔ, continuousStateToStateVec, cascadePartial, Nat.not_lt_zero,
    ↓reduceIte, hp]

/-- **Le puits est un régime hybride périodique** (Annexe C, § « La pression et le sens du mot
"puits" »). Avec les hypothèses de `wellStep`, après le segment de durée `Δ_p` et la cascade
instantanée de `N` sauts, l'exécution revient **exactement** à l'état de départ
`ι_Δ(h*, 0, θ*, r_P Θ)`, à l'instant `segStart j + Δ_p`. Le « puits actif » est donc un point
fixe de la projection structurelle `(h, v, θ)`, mais pas du système hybride complet : la
pression oscille, avec des cascades Kairos répétées de période `Δ_p`. -/
theorem well_periodic [NeZero N]
    {e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      (uniformInput N (fun _ _ => (0 : InternalVec d))) Θ rP rV t0 x0}
    (hexec : IsCaratheodoryExecution e)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3)
    (hΘ : 0 < Θ) (hrP : rP < 1) {h θ : InternalVec d}
    (he : IsStructuralEquilibrium lam gamma0 gamma1 alpha beta zeta h 0 θ)
    (hpinf : Θ < kappa1 * ‖h‖ / kappa3) {j : ℕ} (hact : ∀ k < j, IsCaratheodoryStep e k)
    (hstart : e.state j (e.segStart j) =
      liftΔ N (fun _ => h, fun _ => 0, fun _ => θ, fun _ => rP * Θ)) :
    e.segStart (j + N) = e.segStart j + returnTime (kappa1 * ‖h‖ / kappa3) (rP * Θ) Θ kappa3 ∧
      e.state (j + N) (e.segStart (j + N)) =
        liftΔ N (fun _ => h, fun _ => 0, fun _ => θ, fun _ => rP * Θ) := by
  obtain ⟨hstep, hb, hpre⟩ := wellStep hexec hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2
    hkappa3 hΘ hrP he hpinf hact hstart
  obtain ⟨hseg, hpost, -⟩ := inDelta_after_cascade hexec hΘ hrP hact hstep hpre
  refine ⟨hseg.trans hb, ?_⟩
  rw [hpost, smul_zero]

end IWS.AnnexC
