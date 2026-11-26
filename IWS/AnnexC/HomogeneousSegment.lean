import IWS.AnnexC.Homogeneous
import IWS.Core.Hybrid.ClampSolution

/-!
# Annexe C, C-F1 : invariance de `Δ` sur un segment seulement continu sur l'intervalle

`eqOn_liftΔ_of_caratheodorySolutionOn` et `inDelta_of_caratheodorySolutionOn` (C1a) demandent
une solution continue sur `ℝ`. Les segments de flot d'une exécution hybride ne sont continus que
**sur** leur intervalle. Grâce au lemme générique
`exists_continuous_eqOn_of_caratheodorySolutionOn_Icc`, on obtient les mêmes conclusions sous
cette seule hypothèse. C'est la forme utilisée pour suivre `Δ` le long d'une exécution (C-F2).

Les énoncés de C1a ne sont pas modifiés : on ajoute des variantes.
-/

open Set

namespace IWS.AnnexC

variable {N d : ℕ}

/-- **C1a sur un segment** : variante de `eqOn_liftΔ_of_caratheodorySolutionOn` où `γ` n'est
continue que sur `[t₀, T]`. -/
theorem eqOn_liftΔ_of_caratheodorySolutionOn_continuousOn [NeZero N] (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ)
    (u₁ : ℝ → Fin 1 → InternalVec d) (hu : ∀ i, Measurable (fun t => u₁ t i))
    (hu_umax : ∀ t i, ‖u₁ t i‖ ≤ umax)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3) (humax : 0 ≤ umax)
    (t₀ T : ℝ) (hT : t₀ ≤ T) (w₀ : StateVec 1 d) (γ : ℝ → StateVec N d)
    (hγ : ContinuousOn γ (Icc t₀ T))
    (hsol : IsCaratheodorySolutionOn γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 (uniformInput N u₁))
      t₀ (liftΔ N w₀) (Icc t₀ T)) :
    ∃ w : ℝ → StateVec 1 d, Continuous w ∧ w t₀ = w₀ ∧
      IsCaratheodorySolutionOn w
        (F_A_bundle graph₁ lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u₁) t₀ w₀
        (Icc t₀ T) ∧
      EqOn γ (fun t => liftΔ N (w t)) (Icc t₀ T) := by
  obtain ⟨γ', hγ'c, hγ'eq, hγ'sol⟩ :=
    exists_continuous_eqOn_of_caratheodorySolutionOn_Icc hT hγ hsol
  obtain ⟨w, hwc, hw0, hwsol, heq⟩ := eqOn_liftΔ_of_caratheodorySolutionOn G lam gamma0 gamma1
    alpha beta zeta kappa1 kappa2 kappa3 umax u₁ hu hu_umax hlam hgamma0 hgamma1 halpha hbeta
    hkappa1 hkappa2 hkappa3 humax t₀ T hT w₀ γ' hγ'c hγ'sol
  exact ⟨w, hwc, hw0, hwsol, fun t ht => (hγ'eq ht).symm.trans (heq ht)⟩

/-- **C1a sur un segment** : variante de `inDelta_of_caratheodorySolutionOn` où `γ` n'est
continue que sur `[t₀, T]`. -/
theorem inDelta_of_caratheodorySolutionOn_continuousOn [NeZero N] (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ)
    (u₁ : ℝ → Fin 1 → InternalVec d) (hu : ∀ i, Measurable (fun t => u₁ t i))
    (hu_umax : ∀ t i, ‖u₁ t i‖ ≤ umax)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3) (humax : 0 ≤ umax)
    (t₀ T : ℝ) (hT : t₀ ≤ T) (w₀ : StateVec 1 d) (γ : ℝ → StateVec N d)
    (hγ : ContinuousOn γ (Icc t₀ T))
    (hsol : IsCaratheodorySolutionOn γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 (uniformInput N u₁))
      t₀ (liftΔ N w₀) (Icc t₀ T)) :
    ∀ t ∈ Icc t₀ T, InDelta (γ t) := by
  obtain ⟨w, -, -, -, heq⟩ := eqOn_liftΔ_of_caratheodorySolutionOn_continuousOn G lam gamma0
    gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u₁ hu hu_umax hlam hgamma0 hgamma1 halpha
    hbeta hkappa1 hkappa2 hkappa3 humax t₀ T hT w₀ γ hγ hsol
  exact fun t ht => ⟨w t, heq ht⟩

end IWS.AnnexC
