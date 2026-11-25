import IWS.Core.Hybrid.GlobalFlow

/-! # Faits élémentaires sur un segment de flot de Carathéodory

Pour une trajectoire `γ` continue sur `[a,b]` et solution intégrale de `F_A_bundle` sur `[a,b]`
(sa propre valeur initiale `γ a` comme base), on établit :

* la borne de Grönwall `Y(t) ≤ (Y(a)+B)e^{t-a}-B`, `B = |ζ|√d + u_max`
  (§`annexe-existence-non-explosion`) ;
* la conservation de `P_i ≥ 0` (variation de la constante pour `P_i`) ;
* la dérivée p.p. du bundle et l'équation de Volterra de `P_i` (ce qu'exige `IsFlowSegment`).

Toutes les preuves passent par la troncature `clampIcc a b γ`, continue sur `ℝ` tout entier, ce
qui permet de réutiliser telles quelles les briques de `FiniteHorizonExistence.lean`. -/

namespace IWS

open MeasureTheory Filter Topology Set intervalIntegral
open scoped NNReal

variable {N d : ℕ}

private theorem norm_stateVec_le_aux' (w : StateVec N d) (i : Fin N) :
    ‖w.1 i‖ ≤ ‖w‖ ∧ ‖w.2.1 i‖ ≤ ‖w‖ ∧ ‖w.2.2.1 i‖ ≤ ‖w‖ ∧ |w.2.2.2 i| ≤ ‖w‖ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (norm_le_pi_norm w.1 i).trans (norm_fst_le w)
  · exact (norm_le_pi_norm w.2.1 i).trans ((norm_fst_le w.2).trans (norm_snd_le w))
  · exact (norm_le_pi_norm w.2.2.1 i).trans
      ((norm_fst_le w.2.2).trans ((norm_snd_le w.2).trans (norm_snd_le w)))
  · rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm w.2.2.2 i).trans
      ((norm_snd_le w.2.2).trans ((norm_snd_le w.2).trans (norm_snd_le w)))

variable [NeZero N] {G : Graph N}
  {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ}
  {u : ℝ → Fin N → InternalVec d}

/-- **Faits sur un segment de flot.** -/
theorem segment_facts
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → StateVec N d} (hc : ContinuousOn γ (Icc a b))
    (hs : IsCaratheodorySolutionOn γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) a (γ a) (Icc a b)) :
    (∀ t ∈ Icc a b, stateY (stateVecToContinuousState (γ t))
      ≤ (stateY (stateVecToContinuousState (γ a)) + (|zeta| * Real.sqrt d + umax))
          * Real.exp (t - a) - (|zeta| * Real.sqrt d + umax))
    ∧ (∀ i, ∀ t ∈ Icc a b, 0 ≤ (stateVecToContinuousState (γ a)).P i →
        0 ≤ (stateVecToContinuousState (γ t)).P i)
    ∧ (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivWithinAt γ
        (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ t))
        (Icc a b) t)
    ∧ (∀ i, ∀ t ∈ Icc a b, (stateVecToContinuousState (γ t)).P i
        = (stateVecToContinuousState (γ a)).P i
          + ∫ s in a..t, F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (γ s)) i) := by
  set F := F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u with hFdef
  have hCarath : IsCaratheodory F :=
    isCaratheodory_F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 hp.hlam u
      hp.hu
  set γc : ℝ → StateVec N d := clampIcc a b γ with hγcdef
  have hγccont : Continuous γc := continuous_clampIcc hab hc
  have hγceqOn : EqOn γc γ (Icc a b) := clampIcc_eqOn a b γ
  have hamem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hγca : γc a = γ a := hγceqOn hamem
  have hγcsol : IsCaratheodorySolutionOn γc F a (γ a) (Icc a b) :=
    solOn_congr hs Icc_star hγceqOn
  -- borne globale sur `γc`
  obtain ⟨R', hR'⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.exists_norm_le
  have hγcbound : ∀ t : ℝ, ‖γc t‖ ≤ R' := fun t =>
    hR' _ ⟨_, clampIcc_mem hab t, rfl⟩
  have hR'nn : 0 ≤ R' := (norm_nonneg _).trans (hγcbound a)
  set L' : ℝ := boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R' with hL'def
  have hL'pos : 0 < L' := boundL_pos gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d
    R' hR'nn hp.hgamma0 hp.hgamma1 hp.halpha hp.hbeta.le hp.hkappa1 hp.hkappa2 hp.hkappa3.le
    hp.humax
  have hLH' : R' + 1 ≤ L' := boundL_ge_termH gamma0 gamma1 alpha beta zeta kappa1 kappa2
    kappa3 umax d R' hR'nn hp.hgamma0 hp.hgamma1 hp.halpha hp.hbeta.le hp.hkappa1 hp.hkappa2
    hp.hkappa3.le hp.humax
  have hLV' : (gamma0 + gamma1 * (R' + 1)) * (R' + 1) + (R' + 1) + |zeta| * Real.sqrt d + umax
      ≤ L' := boundL_ge_termV gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R'
    hR'nn hp.hgamma0 hp.hgamma1 hp.halpha hp.hbeta.le hp.hkappa1 hp.hkappa2 hp.hkappa3.le
    hp.humax
  have hLtau' : alpha * Real.sqrt d + beta * (R' + 1) ≤ L' :=
    boundL_ge_termTau gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R' hR'nn
      hp.hgamma0 hp.hgamma1 hp.halpha hp.hbeta.le hp.hkappa1 hp.hkappa2 hp.hkappa3.le hp.humax
  have hLP' : kappa1 * (R' + 1) + kappa2 * (R' + 1) + kappa3 * (R' + 1) ≤ L' :=
    boundL_ge_termP gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R' hR'nn
      hp.hgamma0 hp.hgamma1 hp.halpha hp.hbeta.le hp.hkappa1 hp.hkappa2 hp.hkappa3.le hp.humax
  have hFboundc : ∀ τ : ℝ, ‖F τ (γc τ)‖ ≤ L' := by
    intro τ
    exact norm_F_A_bundle_le G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u τ
      (γc τ) (R' + 1) umax L' hp.hlam hp.hgamma0 hp.hgamma1 hp.halpha hp.hbeta.le hp.hkappa1
      hp.hkappa2 hp.hkappa3.le hLH' hLV' hLtau' hLP' (le_trans (hγcbound τ) (by linarith))
      (hp.hu_umax τ)
  set L'nn : ℝ≥0 := Real.toNNReal L' with hL'nndef
  have hL'nncoe : (L'nn : ℝ) = L' := Real.coe_toNNReal L' hL'pos.le
  have hintAll : ∀ p q : ℝ, IntervalIntegrable (fun r => F r (γc r)) volume p q := fun p q =>
    hCarath.comp_intervalIntegrable hγccont (intervalIntegrable_const (c := L'))
      (Filter.Eventually.of_forall hFboundc)
  have hintγc : ∀ s ∈ Icc a b, IntervalIntegrable (fun r => F r (γc r)) volume a s :=
    fun s _ => hintAll a s
  have hMHc : ∀ i, ∀ s ∈ Icc a b, ‖(stateVecToContinuousState (γc s)).V i‖ ≤ (L'nn : ℝ) := by
    intro i s _
    rw [hL'nncoe]
    exact le_trans (norm_stateVec_le_aux' (F s (γc s)) i).1 (hFboundc s)
  have hMVc : ∀ i, ∀ s ∈ Icc a b,
      ‖F_A_V G lam gamma0 gamma1 zeta u s (stateVecToContinuousState (γc s)) i‖
        ≤ (L'nn : ℝ) := by
    intro i s _
    rw [hL'nncoe]
    exact le_trans (norm_stateVec_le_aux' (F s (γc s)) i).2.1 (hFboundc s)
  have hbundleEqc : ∀ s ∈ Icc a b, γc s = γc a + ∫ r in a..s, F r (γc r) := by
    intro s hs'
    rw [hγca]
    exact hγcsol s hs'
  have hvolterraHc : ∀ i, ∀ s ∈ Icc a b,
      (stateVecToContinuousState (γc s)).H i
        = (stateVecToContinuousState (γc a)).H i
          + ∫ r in a..s, F_A_H (stateVecToContinuousState (γc r)) i :=
    fun i s hs' => volterra_H_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
      kappa3 u γc a i (Icc a b) hbundleEqc hintγc s hs'
  have hvolterraVc : ∀ i, ∀ s ∈ Icc a b,
      (stateVecToContinuousState (γc s)).V i
        = (stateVecToContinuousState (γc a)).V i
          + ∫ r in a..s,
              F_A_V G lam gamma0 gamma1 zeta u r (stateVecToContinuousState (γc r)) i :=
    fun i s hs' => volterra_V_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
      kappa3 u γc a i (Icc a b) hbundleEqc hintγc s hs'
  have hvolterraPc : ∀ i, ∀ s ∈ Icc a b,
      (stateVecToContinuousState (γc s)).P i
        = (stateVecToContinuousState (γc a)).P i
          + ∫ r in a..s, F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (γc r)) i :=
    fun i s hs' => volterra_P_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
      kappa3 u γc a i (Icc a b) hbundleEqc hintγc s hs'
  have hcontHc : ∀ i, Continuous (fun s => (stateVecToContinuousState (γc s)).H i) :=
    fun i => continuousOn_univ.mp
      (continuousOn_H_of_bundle γc Set.univ i hγccont.continuousOn)
  have hcontVc : ∀ i, Continuous (fun s => (stateVecToContinuousState (γc s)).V i) :=
    fun i => continuousOn_univ.mp
      (continuousOn_V_of_bundle γc Set.univ i hγccont.continuousOn)
  have hcontPc : ∀ i, Continuous (fun s => (stateVecToContinuousState (γc s)).P i) :=
    fun i => continuousOn_univ.mp
      (continuousOn_P_of_bundle γc Set.univ i hγccont.continuousOn)
  have hintVc : ∀ i, ∀ p q : ℝ, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w
        (stateVecToContinuousState (γc w)) i) volume p q :=
    intervalIntegrable_V_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      u γc hCarath hγccont L' hFboundc
  have hzYc : Continuous (fun s => Y (fun r => stateVecToContinuousState (γc r)) s) := by
    show Continuous (fun s => Finset.univ.sup' finUniv_nonempty
      (fun i => ‖(stateVecToContinuousState (γc s)).H i‖
        + ‖(stateVecToContinuousState (γc s)).V i‖))
    exact Continuous.finset_sup'_apply finUniv_nonempty
      (fun i _ => (hcontHc i).norm.add (hcontVc i).norm)
  have hderivγc_icc : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivWithinAt γc
      (F t (γc t)) (Icc a b) t := by
    have h := IsCaratheodorySolutionOn.ae_hasDerivWithinAt (E := StateVec N d) (γ := γc)
      (f := F) (t₀ := a) (x₀ := γ a) (a := a) (b := b)
      (by rw [Set.uIcc_of_le hab]; exact hγcsol)
      (by rw [Set.uIcc_of_le hab]; exact hamem) (hintAll a b)
    rwa [Set.uIcc_of_le hab] at h
  have hderivγc_icc' : ∀ᵐ t ∂volume, t ∈ Icc a b → HasDerivWithinAt γc
      (F t (γc t)) (Icc a b) t := by
    rwa [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at hderivγc_icc
  have hderivγc_ici' : ∀ᵐ t ∂volume.restrict (Ico a b), HasDerivWithinAt γc
      (F t (γc t)) (Ici t) t := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ico]
    filter_upwards [hderivγc_icc'] with t himpl htmem
    exact hasDerivWithinAt_Ici_of_Icc_congr htmem (himpl (Ico_subset_Icc_self htmem))
      (fun s _ => rfl) rfl
  have hdVc : ∀ᵐ t ∂volume.restrict (Ico a b), ∀ i, HasDerivWithinAt
      (fun s => (stateVecToContinuousState (γc s)).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (stateVecToContinuousState (γc t)) i)
      (Ici t) t := by
    filter_upwards [hderivγc_ici'] with t ht i
    exact hasDerivWithinAt_V_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
      kappa3 u t γc (Ici t) i ht
  have hgron := gronwall_Y_on_finite_horizon G lam gamma0 gamma1 zeta u a b
    (fun r => stateVecToContinuousState (γc r)) hab umax hp.hlam hp.hgamma0 hp.hgamma1
    hp.hu_umax hzYc hcontVc hvolterraHc hvolterraVc hintVc L'nn hMHc hMVc hdVc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have h1 := hgron t ht
    rw [Y_eq_stateY, Y_eq_stateY] at h1
    rwa [hγceqOn ht, hγca] at h1
  · intro i t ht hP0
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hrep := P_eq_variationOfConstants_on kappa1 kappa2 kappa3
      (fun r => stateVecToContinuousState (γc r)) i a t ht.1
      (hcontHc i).continuousOn (hcontVc i).continuousOn (hcontPc i).continuousOn
      (fun s hs' => hvolterraPc i s (hsub hs'))
    rw [hγceqOn ht, hγca] at hrep
    rw [hrep]
    have hint_nn : 0 ≤ ∫ s in a..t, Real.exp (-kappa3 * (t - s))
        * (kappa1 * ‖(stateVecToContinuousState (γc s)).H i‖
          + kappa2 * ‖(stateVecToContinuousState (γc s)).V i‖) := by
      apply intervalIntegral.integral_nonneg ht.1
      intro s _
      have h1 : 0 ≤ kappa1 * ‖(stateVecToContinuousState (γc s)).H i‖ :=
        mul_nonneg hp.hkappa1 (norm_nonneg _)
      have h2 : 0 ≤ kappa2 * ‖(stateVecToContinuousState (γc s)).V i‖ :=
        mul_nonneg hp.hkappa2 (norm_nonneg _)
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg h1 h2)
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le hP0) hint_nn
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hderivγc_icc'] with t himpl htmem
    have h := himpl htmem
    rw [hγceqOn htmem] at h
    exact h.congr (fun s hs' => (hγceqOn hs').symm) (hγceqOn htmem).symm
  · intro i t ht
    have h := hvolterraPc i t ht
    rw [hγceqOn ht, hγca] at h
    rw [h]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le ht.1] at hr
    show F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (γc r)) i
      = F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (γ r)) i
    rw [hγceqOn (Icc_subset_Icc_right ht.2 hr)]

end IWS
