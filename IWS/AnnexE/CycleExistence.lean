import IWS.AnnexE.Cycle

/-!
# Annexe E, E2c : existence du cycle de l'interface R2 (E-E-cyc)

Annexe E, § « Cycle fixe de l'interface » (`annexe-r2-cycle-fixe`, l. 943–964,
`IWS_ANNEXE_E.tex`, tag `iws-notations-v1.0`). Le manuscrit pose l'équation de la période
`p(Δ; χ*⁺(Δ), r_P Θ) = Θ` et constate numériquement un cycle pour `g > g_K` ; il ne démontre pas
son existence. E-E-cyc (dossier E0, retenu) en est la démonstration analytique : c'est un
**enrichissement** du manuscrit.

**Choix d'architecture.** Module séparé, additif : `Cycle.lean` (E2b, validé) n'est pas modifié.

## Structure de la démonstration

Pour `g > g_K`, `r_χ ∈ [0, 1]` et `r_P < 1`, la fonction de période
`Ψ_g(Δ) = p(Δ; χ*⁺(Δ), r_P Θ) - Θ` (`periodFun`, E2b) vérifie :

1. `continuousOn_periodFun` : `Ψ_g` est continue sur `(0, ∞)` ;
2. `tendsto_periodFun_zero` : `Ψ_g(Δ) → -(1 - r_P) Θ < 0` quand `Δ → 0⁺`, par l'encadrement
   `r_P Θ e^{-κ₃Δ} ≤ p(Δ) ≤ r_P Θ e^{-κ₃Δ} + p∞ (1 - e^{-κ₃Δ})` (`le_pSol`, `pSol_le_bound`),
   valable dès que `χ*⁺(Δ) ∈ [0, χ∞]`, donc **uniformément en `r_χ ∈ [0, 1]`** (y compris
   `r_χ = 0` et `r_χ = 1`), sans étudier la limite de `χ*⁺` ;
3. `tendsto_periodFun_atTop` : `Ψ_g(Δ) → p∞ - Θ` quand `Δ → ∞`, par la seule borne
   `|χ*⁺(Δ) - χ∞| ≤ χ∞` et `kern → 0` (E2a, les deux cas `κ₃ ≠ λ_χ` et `κ₃ = λ_χ`) ;
   `p∞ - Θ > 0` pour `g > g_K` ;
4. `exists_periodFun_eq_zero` : valeurs intermédiaires ;
5. `exists_isCycle`, `exists_returnMap_fixed` : cycle effectif par `isCycle_iff` (E2b), point fixe
   de `𝓡_g` par `returnMap_of_isCycle` (E2b).

Puis `exists_isCycle_iff` et `exists_returnMap_fixed_iff` : pour `g ≥ 0`, un cycle existe si et
seulement si `g > g_K` (la non-existence pour `g ≤ g_K` est `not_isFirstPassage_of_le_gK`, E2a),
et `exists_trace_mean` : les hypothèses de `trace_mean_R2` ne sont pas vides pour `g > g_K`.

**Hors périmètre.** Ni unicité ni attractivité du cycle ; aucune convergence d'une suite
d'événements vers lui ; aucun énoncé de stabilité de Floquet ; aucune conclusion sur
l'appropriation. Aucune valeur numérique n'est formalisée.
-/

open Real Set Filter Topology

namespace IWS.AnnexE

namespace R2Params

variable (P : R2Params)

/-! ## Encadrement de la pression -/

/-- La pression est affine en `p₀`. -/
theorem pSol_eq_add (g χ₀ p₀ t : ℝ) :
    P.pSol g χ₀ p₀ t = p₀ * exp (-P.κ₃ * t) + P.pSol g χ₀ 0 t := by
  unfold pSol; ring

/-- **Minoration** `p₀ e^{-κ₃t} ≤ p(t)` sur le domaine invariant `χ₀ ∈ [0, χ∞]`. -/
theorem le_pSol (hP : P.Hyp) {g χ₀ : ℝ} (hχ : χ₀ ∈ Icc 0 (P.chiInf g)) (p₀ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : p₀ * exp (-P.κ₃ * t) ≤ P.pSol g χ₀ p₀ t := by
  rw [P.pSol_eq_add g χ₀ p₀ t]
  have := P.pSol_nonneg hP hχ le_rfl ht
  linarith

/-- **Encadrement de la pression le long du cycle candidat** :
`r_P Θ e^{-κ₃Δ} ≤ p(Δ; χ*⁺(Δ), r_P Θ) ≤ r_P Θ e^{-κ₃Δ} + p∞ (1 - e^{-κ₃Δ})`. -/
theorem pSol_chiStarPlus_mem_Icc (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) {g Δ : ℝ}
    (hg : 0 ≤ g) (hΔ : 0 < Δ) :
    P.pSol g (P.chiStarPlus g Δ) (P.rP * P.Θ) Δ ∈
      Icc (P.rP * P.Θ * exp (-P.κ₃ * Δ))
        (P.rP * P.Θ * exp (-P.κ₃ * Δ) + P.pInf g * (1 - exp (-P.κ₃ * Δ))) := by
  have hχ := P.chiStarPlus_mem_Icc hP hr hg hΔ
  refine ⟨P.le_pSol hP hχ _ hΔ.le, ?_⟩
  have := P.pSol_le_bound hP hχ.2 (P.rP * P.Θ) hΔ.le
  linarith

/-! ## Continuité de `Ψ_g` -/

/-- Décomposition de `Ψ_g` : partie de relaxation de la pression, plus le terme de charge
`c_χ (χ*⁺(Δ) - χ∞) kern(Δ)`. -/
theorem periodFun_eq (g : ℝ) : P.periodFun g = fun Δ =>
    (P.rP * P.Θ * exp (-P.κ₃ * Δ) + P.pInf g * (1 - exp (-P.κ₃ * Δ)) - P.Θ) +
      P.cχ * (P.chiStarPlus g Δ - P.chiInf g) * P.kern Δ := by
  funext Δ; unfold periodFun pSol pInf; ring

theorem continuous_kern : Continuous P.kern :=
  continuous_iff_continuousAt.2 fun t => (P.hasDerivAt_kern t).continuousAt

/-- `χ*⁺` est continue sur `(0, ∞)`. -/
theorem continuousOn_chiStarPlus (hP : P.Hyp) (hr : 0 ≤ P.rχ) (g : ℝ) :
    ContinuousOn (P.chiStarPlus g) (Ioi 0) := by
  have hn : Continuous fun Δ => P.chiInf g * (1 - exp (-P.lc * Δ)) := by fun_prop
  have hd : Continuous P.cycDen := by unfold cycDen; fun_prop
  have h : ContinuousOn (P.chiStarMinus g) (Ioi 0) :=
    hn.continuousOn.div hd.continuousOn fun Δ hΔ => (P.cycDen_pos hP hr hΔ).ne'
  exact continuousOn_const.mul h

/-- **Continuité** de `Ψ_g` sur les périodes strictement positives. -/
theorem continuousOn_periodFun (hP : P.Hyp) (hr : 0 ≤ P.rχ) (g : ℝ) :
    ContinuousOn (P.periodFun g) (Ioi 0) := by
  have hχ := P.continuousOn_chiStarPlus hP hr g
  have hk := P.continuous_kern
  have h1 : Continuous fun Δ =>
      P.rP * P.Θ * exp (-P.κ₃ * Δ) + P.pInf g * (1 - exp (-P.κ₃ * Δ)) - P.Θ := by fun_prop
  rw [P.periodFun_eq g]
  exact h1.continuousOn.add ((continuousOn_const.mul (hχ.sub continuousOn_const)).mul
    hk.continuousOn)

/-! ## Limites de `Ψ_g` -/

/-- **Limite en `0⁺`** : `Ψ_g(Δ) → -(1 - r_P) Θ`, uniformément en `r_χ ∈ [0, 1]`. -/
theorem tendsto_periodFun_zero (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) {g : ℝ} (hg : 0 ≤ g) :
    Tendsto (P.periodFun g) (𝓝[>] 0) (𝓝 (-((1 - P.rP) * P.Θ))) := by
  have hv : P.rP * P.Θ - P.Θ = -((1 - P.rP) * P.Θ) := by ring
  rw [← hv]
  have hL : Tendsto (fun Δ => P.rP * P.Θ * exp (-P.κ₃ * Δ) - P.Θ) (𝓝[>] 0)
      (𝓝 (P.rP * P.Θ - P.Θ)) := by
    have h : Continuous fun Δ => P.rP * P.Θ * exp (-P.κ₃ * Δ) - P.Θ := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hU : Tendsto (fun Δ => P.rP * P.Θ * exp (-P.κ₃ * Δ) +
      P.pInf g * (1 - exp (-P.κ₃ * Δ)) - P.Θ) (𝓝[>] 0) (𝓝 (P.rP * P.Θ - P.Θ)) := by
    have h : Continuous fun Δ => P.rP * P.Θ * exp (-P.κ₃ * Δ) +
        P.pInf g * (1 - exp (-P.κ₃ * Δ)) - P.Θ := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with Δ hΔ
    have := (P.pSol_chiStarPlus_mem_Icc hP hr hg hΔ).1
    unfold periodFun; linarith
  · filter_upwards [self_mem_nhdsWithin] with Δ hΔ
    have := (P.pSol_chiStarPlus_mem_Icc hP hr hg hΔ).2
    unfold periodFun; linarith

/-- **Limite à l'infini** : `Ψ_g(Δ) → p∞ - Θ`, par la seule borne uniforme
`|χ*⁺(Δ) - χ∞| ≤ χ∞` et `kern → 0`. -/
theorem tendsto_periodFun_atTop (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) {g : ℝ} (hg : 0 ≤ g) :
    Tendsto (P.periodFun g) atTop (𝓝 (P.pInf g - P.Θ)) := by
  rw [P.periodFun_eq g, ← add_zero (P.pInf g - P.Θ)]
  have he : Tendsto (fun Δ => exp (-P.κ₃ * Δ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hP.κ₃_pos))
  refine Tendsto.add ?_ ?_
  · have := ((he.const_mul (P.rP * P.Θ)).add (((tendsto_const_nhds (x := (1 : ℝ))).sub he).const_mul
      (P.pInf g))).sub_const P.Θ
    simpa using this
  · have hK : Tendsto (fun Δ => P.cχ * P.chiInf g * ‖P.kern Δ‖) atTop (𝓝 0) := by
      simpa using (P.tendsto_kern hP).norm.const_mul (P.cχ * P.chiInf g)
    refine squeeze_zero_norm' ?_ hK
    filter_upwards [eventually_gt_atTop 0] with Δ hΔ
    have hχ := P.chiStarPlus_mem_Icc hP hr hg hΔ
    have hc := P.cχ_pos hP
    have hb : |P.chiStarPlus g Δ - P.chiInf g| ≤ P.chiInf g := by
      rw [abs_le]; constructor <;> linarith [hχ.1, hχ.2]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hc.le) (abs_nonneg _)

/-! ## Existence -/

/-- **Zéro de l'équation de la période** pour `g > g_K` (valeurs intermédiaires). -/
theorem exists_periodFun_eq_zero (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) (hrP : P.rP < 1)
    {g : ℝ} (hg : P.gK < g) : ∃ Δ, 0 < Δ ∧ P.periodFun g Δ = 0 := by
  have hg0 : 0 ≤ g := (P.gK_pos hP).le.trans hg.le
  have hneg : -((1 - P.rP) * P.Θ) < 0 := by
    have := hP.Θ_pos; nlinarith
  have hpos : 0 < P.pInf g - P.Θ := sub_pos.2 ((P.Theta_lt_pInf_iff hP g).2 hg)
  obtain ⟨a, hΨa, ha⟩ := (((P.tendsto_periodFun_zero hP hr hg0).eventually
    (gt_mem_nhds hneg)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hΨb, hab⟩ := (((P.tendsto_periodFun_atTop hP hr hg0).eventually
    (lt_mem_nhds hpos)).and (eventually_gt_atTop a)).exists
  have hcont : ContinuousOn (P.periodFun g) (Icc a b) :=
    (P.continuousOn_periodFun hP hr.1 g).mono fun x hx => mem_Ioi.2 (lt_of_lt_of_le (mem_Ioi.1 ha) hx.1)
  obtain ⟨Δ, hΔ, hΨ⟩ := intermediate_value_Icc hab.le hcont ⟨hΨa.le, hΨb.le⟩
  exact ⟨Δ, lt_of_lt_of_le (mem_Ioi.1 ha) hΔ.1, hΨ⟩

/-- **E-E-cyc : existence d'un cycle effectif** de l'interface pour `g > g_K`, de charge
pré-événement `χ*⁻(Δ)`. Ni l'unicité ni l'attractivité ne sont affirmées. -/
theorem exists_isCycle (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) (hrP : P.rP < 1) {g : ℝ}
    (hg : P.gK < g) : ∃ Δ, 0 < Δ ∧ P.IsCycle g Δ (P.chiStarMinus g Δ) := by
  obtain ⟨Δ, hΔ, hΨ⟩ := P.exists_periodFun_eq_zero hP hr hrP hg
  exact ⟨Δ, hΔ, (P.isCycle_iff hP hr hrP ((P.gK_pos hP).le.trans hg.le)).2 ⟨hΔ, rfl, hΨ⟩⟩

/-- **Point fixe de l'application de retour** `𝓡_g` pour `g > g_K`. -/
theorem exists_returnMap_fixed (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) (hrP : P.rP < 1)
    {g : ℝ} (hg : P.gK < g) : ∃ χp, P.returnMap g χp = some χp := by
  obtain ⟨Δ, -, h⟩ := P.exists_isCycle hP hr hrP hg
  exact ⟨_, P.returnMap_of_isCycle h⟩

/-! ## Caractérisation du seuil d'existence -/

/-- **Seuil d'existence** : pour `g ≥ 0`, `r_χ ∈ [0, 1]` et `r_P < 1`, l'interface R2 admet un
cycle événementiel si et seulement si `g > g_K`. -/
theorem exists_isCycle_iff (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) (hrP : P.rP < 1) {g : ℝ}
    (hg : 0 ≤ g) : (∃ Δ χm, P.IsCycle g Δ χm) ↔ P.gK < g := by
  constructor
  · rintro ⟨Δ, χm, h⟩
    by_contra hle
    obtain ⟨hΔ, hχm, -⟩ := (P.isCycle_iff hP hr hrP hg).1 h
    have hle' : (1 - P.rχ) * χm ≤ P.chiInf g := by
      rw [hχm]; exact (P.chiStarPlus_mem_Icc hP hr hg hΔ).2
    have hp : P.rP * P.Θ < P.Θ := by have := hP.Θ_pos; nlinarith
    exact P.not_isFirstPassage_of_le_gK hP (not_lt.1 hle) hle' hp ⟨Δ, h.1⟩
  · intro hg'
    obtain ⟨Δ, -, h⟩ := P.exists_isCycle hP hr hrP hg'
    exact ⟨Δ, _, h⟩

/-- Même seuil pour les **points fixes de `𝓡_g`**. -/
theorem exists_returnMap_fixed_iff (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) (hrP : P.rP < 1)
    {g : ℝ} (hg : 0 ≤ g) : (∃ χp, P.returnMap g χp = some χp) ↔ P.gK < g := by
  rw [← P.exists_isCycle_iff hP hr hrP hg]
  constructor
  · rintro ⟨χp, h⟩
    obtain ⟨Δ, h', -⟩ := P.exists_isCycle_of_returnMap_eq h
    exact ⟨Δ, _, h'⟩
  · rintro ⟨Δ, χm, h⟩
    exact ⟨_, P.returnMap_of_isCycle h⟩

/-- **Non-vacuité de `trace_mean_R2`** pour `g > g_K` : il existe un cycle, et la trace moyenne y
vaut `κ_Q χ*⁻(Δ)/(βΔ)`. -/
theorem exists_trace_mean (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) (hrP : P.rP < 1) {g : ℝ}
    (hg : P.gK < g) {β : ℝ} (hβ : 0 < β) (κQ : ℝ) :
    ∃ Δ χm, 0 < Δ ∧ P.IsCycle g Δ χm ∧
      R2Trace.mean β κQ Δ χm = κQ * P.chiStarMinus g Δ / (β * Δ) := by
  obtain ⟨Δ, hΔ, h⟩ := P.exists_isCycle hP hr hrP hg
  exact ⟨Δ, _, hΔ, h, P.trace_mean_R2 hP hr.1 hβ κQ h⟩

end R2Params

end IWS.AnnexE
