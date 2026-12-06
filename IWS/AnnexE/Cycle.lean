import IWS.AnnexE.EventInterface
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Annexe E, E2b : cycle conditionnel de l'interface R2 et moyenne de la trace

Annexe E, § « Cycle fixe de l'interface » (`annexe-r2-cycle-fixe`, l. 867–964), « Application de
retour de la trace » (`annexe-r2-retour-trace`, l. 966–1032) et « Moyenne temporelle exacte de la
trace » (`annexe-r2-moyenne-trace`, l. 1034–1112, `prop:E-trace-moyenne-R2`), `IWS_ANNEXE_E.tex`,
tag `iws-notations-v1.0`. Le débit moyen d'écriture est celui de `annexe-interfaces-comparaison`
(l. 1573–1580).

Tout est **conditionnel à une période `Δ > 0` donnée**. L'existence d'une période (zéro de
`Ψ_g`, E-E-cyc) relève de E2c et n'est pas engagée ici.

## Résultats

**Cycle de l'interface `(χ, p)`.**

* `cycDen`, `chiStarMinus`, `chiStarPlus` : `1 - (1 - r_χ) e^{-λ_χ Δ}`, `χ*⁻(Δ)`, `χ*⁺(Δ)`.
* `IsChargeClosure` : relation de fermeture `χ⁻ = χ∞ + ((1 - r_χ) χ⁻ - χ∞) e^{-λ_χ Δ}` ;
  `isChargeClosure_iff_mul` (forme éliminée du manuscrit), `cycDen_pos`,
  `isChargeClosure_chiStarMinus`, `eq_chiStarMinus_of_isChargeClosure`, `isChargeClosure_iff` :
  **la charge fixe à période donnée existe et est unique**.
* `chiStarMinus_mem_Icc`, `chiStarPlus_mem_Icc`, `chiStarPlus_le_chiStarMinus`,
  `chiStarMinus_pos`, `chiStarPlus_pos` : bornes des charges du cycle.
* `chiStarMinus_of_rχ_eq_zero`, `chiStarPlus_of_rχ_eq_zero`, `chiStarMinus_of_rχ_eq_one`,
  `chiStarPlus_of_rχ_eq_one` : cas dégénérés `r_χ = 0` et `r_χ = 1`.
* `periodFun` (`Ψ_g`) et `IsCycle` : équation de la période et cycle événementiel de période `Δ`.
* `isFirstPassage_iff_of_le` : sous `χ₀ ≤ χ∞` et `p₀ < Θ`, **tout** instant `Δ > 0` où
  `p(Δ) = Θ` est le premier passage (unimodalité de E2a).
* `isCycle_iff` : un cycle de période `Δ` équivaut à `χ⁻ = χ*⁻(Δ)` et `Ψ_g(Δ) = 0`.
* `isCycle_charge_unique`, `returnMap_of_isCycle`, `exists_isCycle_of_returnMap_eq` : unicité de
  la charge d'un cycle de période donnée ; les cycles sont exactement les points fixes de `𝓡_g`.
  **L'unicité du cycle (de la période) n'est pas établie.**

**Trace périodique (`namespace R2Trace`).**

* `flow`, `hasDerivAt_flow` : flot `θ(t) = θ₀ e^{-β t}`.
* `quantum`, `step`, `step_eq`, `dist_step`, `factor_mem_Ioo` : quantum `κ_Q χ⁻`, carte affine de
  retour `θ⁺ ↦ e^{-βΔ} θ⁺ + κ_Q χ⁻`, contraction de facteur `e^{-βΔ} ∈ (0, 1)`.
* `thetaPlus`, `thetaMinus`, `step_thetaPlus`, `eq_thetaPlus_of_step_eq`, `thetaPlus_eq_jump` :
  point fixe unique, valeur pré-saut, relation de saut `θ*⁺ = θ*⁻ + κ_Q χ⁻`.
* `step_iterate`, `tendsto_step_iterate` : convergence des itérés à cycle **fixé**.
* `profile`, `continuous_profile`, `profile_zero`, `profile_period`, `profile_mem_Icc` : profil
  continu sur `[0, Δ]`, de la valeur post-saut à la valeur pré-saut (préparation de E3).
* `periodic`, `periodic_periodic`, `periodic_eq_profile`, `periodic_int_mul`,
  `tendsto_periodic_left` : profil périodique, convention post-saut aux instants `kΔ`, limite
  pré-saut à gauche.
* `integral_profile`, `integral_periodic`, `balance`, `mean`, `mean_eq`, `writeRate`,
  `mean_eq_writeRate` : intégrale sur une période, identité de bilan
  `β ∫₀^Δ θ* = κ_Q χ*⁻`, moyenne `θ̄ = κ_Q χ*⁻/(βΔ)`, débit moyen d'écriture.
* `R2Params.trace_mean_R2` : `prop:E-trace-moyenne-R2`, sur un cycle de l'interface.

La contraction de `step` est une propriété **à cycle fixé** ; elle n'est ni l'attractivité du
cycle de `(χ, p)`, ni la convergence de la trace pour une suite arbitraire de périodes et de
charges. Aucune valeur numérique n'est formalisée.
-/

open Real Set Filter Topology MeasureTheory

namespace IWS.AnnexE

namespace R2Params

variable (P : R2Params)

/-! ## Cycle de l'interface à période donnée -/

/-- Dénominateur `1 - (1 - r_χ) e^{-λ_χ Δ}` de la charge fixe. -/
noncomputable def cycDen (Δ : ℝ) : ℝ := 1 - (1 - P.rχ) * exp (-P.lc * Δ)

/-- Charge pré-événement du cycle de période `Δ` (l. 919–931). -/
noncomputable def chiStarMinus (g Δ : ℝ) : ℝ :=
  P.chiInf g * (1 - exp (-P.lc * Δ)) / P.cycDen Δ

/-- Charge post-événement du cycle de période `Δ` (l. 933–941). -/
noncomputable def chiStarPlus (g Δ : ℝ) : ℝ := (1 - P.rχ) * P.chiStarMinus g Δ

/-- **Relation de fermeture de la charge** (l. 884–902) : la charge pré-événement `χ⁻` est
reproduite après un saut `χ⁺ = (1 - r_χ) χ⁻` et un flot de durée `Δ`. -/
def IsChargeClosure (g Δ χm : ℝ) : Prop := χm = P.chiSol g ((1 - P.rχ) * χm) Δ

/-- **Équation de la période** `Ψ_g(Δ) = p(Δ; χ*⁺(Δ), r_P Θ) - Θ` (l. 943–955). -/
noncomputable def periodFun (g Δ : ℝ) : ℝ :=
  P.pSol g (P.chiStarPlus g Δ) (P.rP * P.Θ) Δ - P.Θ

/-- **Cycle événementiel** de période `Δ` et de charge pré-événement `χm` : depuis l'état
post-événement `((1 - r_χ) χm, r_P Θ)`, le premier passage a lieu en `Δ` et la charge y vaut
de nouveau `χm`. -/
def IsCycle (g Δ χm : ℝ) : Prop :=
  P.IsFirstPassage g ((1 - P.rχ) * χm) (P.rP * P.Θ) Δ ∧ P.IsChargeClosure g Δ χm

/-- **Forme éliminée** de la fermeture (l. 904–917) : `χ⁻ [1 - (1 - r_χ) E_χ] = χ∞ (1 - E_χ)`. -/
theorem isChargeClosure_iff_mul {g Δ χm : ℝ} :
    P.IsChargeClosure g Δ χm ↔ χm * P.cycDen Δ = P.chiInf g * (1 - exp (-P.lc * Δ)) := by
  unfold IsChargeClosure chiSol cycDen
  constructor <;> intro h <;> linarith

/-- **Positivité du dénominateur** pour `Δ > 0`, sous la seule hypothèse `r_χ ≥ 0`. -/
theorem cycDen_pos (hP : P.Hyp) (hr : 0 ≤ P.rχ) {Δ : ℝ} (hΔ : 0 < Δ) : 0 < P.cycDen Δ := by
  unfold cycDen
  have he : exp (-P.lc * Δ) < 1 := by
    rw [exp_lt_one_iff]; nlinarith [hP.lc_pos]
  have he0 := exp_pos (-P.lc * Δ)
  rcases le_or_gt 0 (1 - P.rχ) with h | h
  · nlinarith
  · nlinarith

/-- `χ*⁻(Δ)` **satisfait** la relation de fermeture. -/
theorem isChargeClosure_chiStarMinus (hP : P.Hyp) (hr : 0 ≤ P.rχ) (g : ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ) : P.IsChargeClosure g Δ (P.chiStarMinus g Δ) := by
  rw [isChargeClosure_iff_mul, chiStarMinus, div_mul_cancel₀ _ (P.cycDen_pos hP hr hΔ).ne']

/-- **Réciproque** : toute charge fixe de période `Δ > 0` est `χ*⁻(Δ)`. -/
theorem eq_chiStarMinus_of_isChargeClosure (hP : P.Hyp) (hr : 0 ≤ P.rχ) {g Δ χm : ℝ}
    (hΔ : 0 < Δ) (h : P.IsChargeClosure g Δ χm) : χm = P.chiStarMinus g Δ := by
  rw [isChargeClosure_iff_mul] at h
  rw [chiStarMinus, ← h, mul_div_cancel_right₀ _ (P.cycDen_pos hP hr hΔ).ne']

/-- **Existence et unicité de la charge fixe à période donnée.** -/
theorem isChargeClosure_iff (hP : P.Hyp) (hr : 0 ≤ P.rχ) {g Δ χm : ℝ} (hΔ : 0 < Δ) :
    P.IsChargeClosure g Δ χm ↔ χm = P.chiStarMinus g Δ :=
  ⟨P.eq_chiStarMinus_of_isChargeClosure hP hr hΔ,
    fun h => h ▸ P.isChargeClosure_chiStarMinus hP hr g hΔ⟩

/-- `χ*⁻(Δ) = χ(Δ; χ*⁺(Δ))` : la charge pré-événement est atteinte depuis `χ*⁺`. -/
theorem chiStarMinus_eq_chiSol (hP : P.Hyp) (hr : 0 ≤ P.rχ) (g : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    P.chiStarMinus g Δ = P.chiSol g (P.chiStarPlus g Δ) Δ :=
  P.isChargeClosure_chiStarMinus hP hr g hΔ

/-! ### Bornes et cas dégénérés -/

/-- `0 ≤ χ*⁻(Δ) ≤ χ∞` pour `g ≥ 0`, `r_χ ≥ 0` et `Δ > 0`. -/
theorem chiStarMinus_mem_Icc (hP : P.Hyp) (hr : 0 ≤ P.rχ) {g Δ : ℝ} (hg : 0 ≤ g)
    (hΔ : 0 < Δ) : P.chiStarMinus g Δ ∈ Icc 0 (P.chiInf g) := by
  have hD := P.cycDen_pos hP hr hΔ
  have hI := P.chiInf_nonneg hP hg
  have he : exp (-P.lc * Δ) < 1 := by
    rw [exp_lt_one_iff]; nlinarith [hP.lc_pos]
  have he0 := exp_pos (-P.lc * Δ)
  unfold chiStarMinus
  refine ⟨div_nonneg (mul_nonneg hI (by linarith)) hD.le, ?_⟩
  rw [div_le_iff₀ hD]
  unfold cycDen
  nlinarith [mul_nonneg (mul_nonneg hI hr) he0.le]

/-- `0 ≤ χ*⁺(Δ) ≤ χ*⁻(Δ)` pour `r_χ ∈ [0, 1]`. -/
theorem chiStarPlus_le_chiStarMinus (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) {g Δ : ℝ}
    (hg : 0 ≤ g) (hΔ : 0 < Δ) :
    0 ≤ P.chiStarPlus g Δ ∧ P.chiStarPlus g Δ ≤ P.chiStarMinus g Δ := by
  have h := (P.chiStarMinus_mem_Icc hP hr.1 hg hΔ).1
  unfold chiStarPlus
  exact ⟨mul_nonneg (by linarith [hr.2]) h, by nlinarith [hr.1]⟩

/-- `χ*⁺(Δ) ∈ [0, χ∞]` pour `r_χ ∈ [0, 1]`. -/
theorem chiStarPlus_mem_Icc (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) {g Δ : ℝ} (hg : 0 ≤ g)
    (hΔ : 0 < Δ) : P.chiStarPlus g Δ ∈ Icc 0 (P.chiInf g) :=
  P.jump_mem_Icc hr (P.chiStarMinus_mem_Icc hP hr.1 hg hΔ)

/-- `χ*⁻(Δ) > 0` pour `g > 0`. -/
theorem chiStarMinus_pos (hP : P.Hyp) (hr : 0 ≤ P.rχ) {g Δ : ℝ} (hg : 0 < g) (hΔ : 0 < Δ) :
    0 < P.chiStarMinus g Δ := by
  have he : exp (-P.lc * Δ) < 1 := by
    rw [exp_lt_one_iff]; nlinarith [hP.lc_pos]
  exact div_pos (mul_pos (P.chiInf_pos hP hg) (by linarith)) (P.cycDen_pos hP hr hΔ)

/-- `χ*⁺(Δ) > 0` pour `g > 0` et `r_χ < 1`. -/
theorem chiStarPlus_pos (hP : P.Hyp) (hr : 0 ≤ P.rχ) (hr1 : P.rχ < 1) {g Δ : ℝ} (hg : 0 < g)
    (hΔ : 0 < Δ) : 0 < P.chiStarPlus g Δ :=
  mul_pos (by linarith) (P.chiStarMinus_pos hP hr hg hΔ)

/-- **Cas dégénéré `r_χ = 0`** : la charge n'est pas réduite au saut et le cycle est au
plateau, `χ*⁻ = χ∞`. -/
theorem chiStarMinus_of_rχ_eq_zero (hP : P.Hyp) (hr : P.rχ = 0) (g : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    P.chiStarMinus g Δ = P.chiInf g := by
  have hD := P.cycDen_pos hP hr.ge hΔ
  unfold chiStarMinus
  rw [div_eq_iff hD.ne']
  unfold cycDen; rw [hr]; ring

theorem chiStarPlus_of_rχ_eq_zero (hP : P.Hyp) (hr : P.rχ = 0) (g : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    P.chiStarPlus g Δ = P.chiInf g := by
  rw [chiStarPlus, P.chiStarMinus_of_rχ_eq_zero hP hr g hΔ, hr, sub_zero, one_mul]

/-- **Cas dégénéré `r_χ = 1`** : la charge est remise à zéro au saut. -/
theorem chiStarMinus_of_rχ_eq_one (hr : P.rχ = 1) (g Δ : ℝ) :
    P.chiStarMinus g Δ = P.chiInf g * (1 - exp (-P.lc * Δ)) := by
  rw [chiStarMinus, cycDen, hr]; simp

theorem chiStarPlus_of_rχ_eq_one (hr : P.rχ = 1) (g Δ : ℝ) : P.chiStarPlus g Δ = 0 := by
  rw [chiStarPlus, hr, sub_self, zero_mul]

/-! ### Équation de la période et premier passage effectif -/

/-- Sous `χ₀ ≤ χ∞`, une montée stricte de la pression depuis `0` se poursuit : si
`p(0) < p(t)` avec `0 < t`, alors `p` croît strictement après `t`. -/
private lemma pSol_lt_of_lt (hP : P.Hyp) {g χ₀ p₀ t s : ℝ} (hχ₀ : χ₀ ≤ P.chiInf g)
    (ht : 0 < t) (hts : t < s) (h0 : P.pSol g χ₀ p₀ 0 < P.pSol g χ₀ p₀ t) :
    P.pSol g χ₀ p₀ t < P.pSol g χ₀ p₀ s := by
  obtain ⟨a, ha, hda⟩ := exists_hasDerivAt_eq_slope (P.pSol g χ₀ p₀)
    (fun t => P.cχ * P.chiSol g χ₀ t - P.κ₃ * P.pSol g χ₀ p₀ t) ht
    (P.continuous_pSol hP g χ₀ p₀).continuousOn
    (fun t _ => P.hasDerivAt_pSol hP g χ₀ p₀ t)
  have hslope : 0 < P.cχ * P.chiSol g χ₀ a - P.κ₃ * P.pSol g χ₀ p₀ a := by
    rw [hda]; exact div_pos (by linarith) (by linarith)
  have hφa : 0 < P.weightedSlope g χ₀ p₀ a := mul_pos (exp_pos _) hslope
  have hmono : StrictMonoOn (P.pSol g χ₀ p₀) (Ici a) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici a)
      (fun t _ => (P.hasDerivAt_pSol hP g χ₀ p₀ t).continuousAt.continuousWithinAt)
      (fun t _ => (P.hasDerivAt_pSol hP g χ₀ p₀ t).hasDerivWithinAt) (fun u hu => ?_)
    rw [interior_Ici] at hu
    have hφ := P.monotoneOn_weightedSlope hP hχ₀ p₀ (mem_Ici.2 ha.1.le)
      (mem_Ici.2 (ha.1.le.trans (le_of_lt hu))) (le_of_lt hu)
    have : 0 < P.weightedSlope g χ₀ p₀ u := hφa.trans_le hφ
    unfold weightedSlope at this
    exact pos_of_mul_pos_right this (exp_pos _).le
  exact hmono (mem_Ici.2 ha.2.le) (mem_Ici.2 (ha.2.le.trans hts.le)) hts

/-- **Raccord avec le premier passage effectif** : sous `χ₀ ≤ χ∞` et `p₀ < Θ`, tout instant
`Δ > 0` où `p(Δ) = Θ` est le premier passage. C'est l'unimodalité de E2a. -/
theorem isFirstPassage_iff_of_le (hP : P.Hyp) {g χ₀ p₀ Δ : ℝ} (hχ₀ : χ₀ ≤ P.chiInf g)
    (hp₀ : p₀ < P.Θ) : P.IsFirstPassage g χ₀ p₀ Δ ↔ 0 < Δ ∧ P.pSol g χ₀ p₀ Δ = P.Θ := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun t ht => ?_⟩⟩
  have heq := h.2
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, pSol_zero]; exact hp₀
  · by_contra hge
    have h1 : P.pSol g χ₀ p₀ 0 < P.pSol g χ₀ p₀ t := by
      rw [pSol_zero]; exact hp₀.trans_le (not_lt.1 hge)
    have := P.pSol_lt_of_lt hP hχ₀ h0 ht.2 h1
    rw [heq] at this
    exact hge this

/-- **Caractérisation du cycle par l'équation de la période** : pour `g ≥ 0`, `r_χ ∈ [0, 1]` et
`r_P < 1`, un cycle de période `Δ` et de charge `χm` équivaut à `Δ > 0`, `χm = χ*⁻(Δ)` et
`Ψ_g(Δ) = 0`. -/
theorem isCycle_iff (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) (hrP : P.rP < 1) {g Δ χm : ℝ}
    (hg : 0 ≤ g) :
    P.IsCycle g Δ χm ↔ 0 < Δ ∧ χm = P.chiStarMinus g Δ ∧ P.periodFun g Δ = 0 := by
  have hp₀ : P.rP * P.Θ < P.Θ := by nlinarith [hP.Θ_pos]
  constructor
  · rintro ⟨hfp, hcl⟩
    have hχ := P.eq_chiStarMinus_of_isChargeClosure hP hr.1 hfp.1 hcl
    refine ⟨hfp.1, hχ, ?_⟩
    rw [periodFun, chiStarPlus, ← hχ, hfp.2.1, sub_self]
  · rintro ⟨hΔ, hχ, hΨ⟩
    have hle : P.chiStarPlus g Δ ≤ P.chiInf g := (P.chiStarPlus_mem_Icc hP hr hg hΔ).2
    refine ⟨?_, (P.isChargeClosure_iff hP hr.1 hΔ).2 hχ⟩
    rw [hχ, ← chiStarPlus, P.isFirstPassage_iff_of_le hP hle hp₀]
    exact ⟨hΔ, by rw [periodFun, sub_eq_zero] at hΨ; exact hΨ⟩

/-- **Unicité de la charge d'un cycle de période donnée.** Elle ne dit rien de l'unicité de la
période : plusieurs zéros de `Ψ_g` ne sont pas exclus. -/
theorem isCycle_charge_unique (hP : P.Hyp) (hr : 0 ≤ P.rχ) {g Δ χ₁ χ₂ : ℝ}
    (h₁ : P.IsCycle g Δ χ₁) (h₂ : P.IsCycle g Δ χ₂) : χ₁ = χ₂ :=
  (P.eq_chiStarMinus_of_isChargeClosure hP hr h₁.1.1 h₁.2).trans
    (P.eq_chiStarMinus_of_isChargeClosure hP hr h₂.1.1 h₂.2).symm

/-- Un cycle fournit un **point fixe de l'application de retour** `𝓡_g`. -/
theorem returnMap_of_isCycle {g Δ χm : ℝ} (h : P.IsCycle g Δ χm) :
    P.returnMap g ((1 - P.rχ) * χm) = some ((1 - P.rχ) * χm) := by
  rw [P.returnMap_eq_some h.1, ← chiSol, ← h.2]

/-- Réciproquement, un **point fixe de `𝓡_g`** est la charge post-événement d'un cycle. -/
theorem exists_isCycle_of_returnMap_eq {g χp : ℝ} (h : P.returnMap g χp = some χp) :
    ∃ Δ, P.IsCycle g Δ (P.chiSol g χp Δ) ∧ χp = (1 - P.rχ) * P.chiSol g χp Δ := by
  rcases hf : P.firstPassage g χp (P.rP * P.Θ) with _ | Δ
  · simp [returnMap, hf] at h
  · have hfp := P.firstPassage_eq_some_iff.1 hf
    have hχp : χp = (1 - P.rχ) * P.chiSol g χp Δ := by
      rw [P.returnMap_eq_some hfp, ← chiSol] at h
      exact (Option.some_inj.1 h).symm
    refine ⟨Δ, ⟨?_, ?_⟩, hχp⟩
    · rwa [← hχp]
    · unfold IsChargeClosure; rw [← hχp]

end R2Params

/-! ## Trace périodique -/

namespace R2Trace

/-- **Flot de la trace** entre deux événements, `θ̇ = -β θ` (l. 578–581, 969–975). -/
noncomputable def flow (β θ₀ t : ℝ) : ℝ := θ₀ * exp (-β * t)

theorem flow_zero (β θ₀ : ℝ) : flow β θ₀ 0 = θ₀ := by simp [flow]

theorem hasDerivAt_flow (β θ₀ t : ℝ) : HasDerivAt (flow β θ₀) (-β * flow β θ₀ t) t := by
  have h : HasDerivAt (fun s => exp (-β * s)) (exp (-β * t) * (-β * 1)) t :=
    ((hasDerivAt_id' t).const_mul (-β)).exp
  refine (h.const_mul θ₀).congr_deriv ?_
  unfold flow; ring

/-- **Quantum d'écriture** au saut, `κ_Q χ⁻` (l. 549–556, 985–989). -/
def quantum (κQ χm : ℝ) : ℝ := κQ * χm

/-- **Carte affine de retour de la trace** à cycle fixé `(Δ, χ⁻)` (l. 991–1000) :
`θ⁺ ↦ e^{-βΔ} θ⁺ + κ_Q χ⁻`. -/
noncomputable def step (β κQ Δ χm θ : ℝ) : ℝ := exp (-β * Δ) * θ + quantum κQ χm

/-- La carte est le flot pendant `Δ` suivi du saut. -/
theorem step_eq (β κQ Δ χm θ : ℝ) : step β κQ Δ χm θ = flow β θ Δ + quantum κQ χm := by
  unfold step flow; ring

/-- **Facteur de contraction** : `0 < e^{-βΔ} < 1` pour `β > 0`, `Δ > 0`. -/
theorem factor_mem_Ioo {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) : exp (-β * Δ) ∈ Ioo 0 1 :=
  ⟨exp_pos _, by rw [exp_lt_one_iff]; nlinarith⟩

/-- La carte est affine de pente `e^{-βΔ}`. -/
theorem dist_step (β κQ Δ χm θ θ' : ℝ) :
    dist (step β κQ Δ χm θ) (step β κQ Δ χm θ') = exp (-β * Δ) * dist θ θ' := by
  simp only [Real.dist_eq, step]
  rw [show exp (-β * Δ) * θ + quantum κQ χm - (exp (-β * Δ) * θ' + quantum κQ χm) =
    exp (-β * Δ) * (θ - θ') by ring, abs_mul, abs_of_pos (exp_pos _)]

/-- **Point fixe** `θ*⁺ = κ_Q χ⁻ / (1 - e^{-βΔ})` (l. 1010–1018). -/
noncomputable def thetaPlus (β κQ Δ χm : ℝ) : ℝ := quantum κQ χm / (1 - exp (-β * Δ))

/-- **Valeur pré-saut** `θ*⁻ = e^{-βΔ} θ*⁺` (l. 1024–1031). -/
noncomputable def thetaMinus (β κQ Δ χm : ℝ) : ℝ := exp (-β * Δ) * thetaPlus β κQ Δ χm

private lemma one_sub_factor_pos {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) :
    0 < 1 - exp (-β * Δ) := by
  linarith [(factor_mem_Ioo hβ hΔ).2]

/-- `θ*⁺` est point fixe de la carte. -/
theorem step_thetaPlus {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (κQ χm : ℝ) :
    step β κQ Δ χm (thetaPlus β κQ Δ χm) = thetaPlus β κQ Δ χm := by
  have h := (one_sub_factor_pos hβ hΔ).ne'
  unfold step thetaPlus
  generalize exp (-β * Δ) = e at h ⊢
  field_simp
  ring

/-- **Unicité du point fixe.** -/
theorem eq_thetaPlus_of_step_eq {β Δ κQ χm θ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ)
    (h : step β κQ Δ χm θ = θ) : θ = thetaPlus β κQ Δ χm := by
  have hpos := (one_sub_factor_pos hβ hΔ).ne'
  unfold step at h
  unfold thetaPlus
  rw [eq_div_iff hpos]
  linarith

/-- **Relation de saut** au cycle : `θ*⁺ = θ*⁻ + κ_Q χ⁻`. -/
theorem thetaPlus_eq_jump {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (κQ χm : ℝ) :
    thetaPlus β κQ Δ χm = thetaMinus β κQ Δ χm + quantum κQ χm := by
  conv_lhs => rw [← step_thetaPlus hβ hΔ κQ χm]
  rfl

/-- **Itérés** de la carte : `T^n θ = θ*⁺ + e^{-βΔ n} (θ - θ*⁺)`. -/
theorem step_iterate {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (κQ χm θ : ℝ) (n : ℕ) :
    (step β κQ Δ χm)^[n] θ =
      thetaPlus β κQ Δ χm + exp (-β * Δ) ^ n * (θ - thetaPlus β κQ Δ χm) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    conv_lhs => rw [show step β κQ Δ χm (thetaPlus β κQ Δ χm + exp (-β * Δ) ^ n *
      (θ - thetaPlus β κQ Δ χm)) = step β κQ Δ χm (thetaPlus β κQ Δ χm) +
      exp (-β * Δ) ^ (n + 1) * (θ - thetaPlus β κQ Δ χm) by unfold step; ring]
    rw [step_thetaPlus hβ hΔ]

/-- **Convergence des itérés** vers `θ*⁺`, à cycle `(Δ, χ⁻)` fixé. -/
theorem tendsto_step_iterate {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (κQ χm θ : ℝ) :
    Tendsto (fun n : ℕ => (step β κQ Δ χm)^[n] θ) atTop (𝓝 (thetaPlus β κQ Δ χm)) := by
  have hf := factor_mem_Ioo hβ hΔ
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hf.1.le hf.2
  have := (h0.mul_const (θ - thetaPlus β κQ Δ χm)).const_add (thetaPlus β κQ Δ χm)
  rw [zero_mul, add_zero] at this
  simpa only [step_iterate hβ hΔ] using this

/-! ### Profil périodique -/

/-- **Profil de la trace sur une période**, `θ*(t) = θ*⁺ e^{-βt}` (l. 1037–1045), prolongé
continûment à `[0, Δ]`. -/
noncomputable def profile (β κQ Δ χm t : ℝ) : ℝ := flow β (thetaPlus β κQ Δ χm) t

theorem continuous_profile (β κQ Δ χm : ℝ) : Continuous (profile β κQ Δ χm) :=
  continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_flow β (thetaPlus β κQ Δ χm) t).continuousAt

theorem hasDerivAt_profile (β κQ Δ χm t : ℝ) :
    HasDerivAt (profile β κQ Δ χm) (-β * profile β κQ Δ χm t) t :=
  hasDerivAt_flow β _ t

/-- Convention **post-saut** en `0`. -/
theorem profile_zero (β κQ Δ χm : ℝ) : profile β κQ Δ χm 0 = thetaPlus β κQ Δ χm :=
  flow_zero β _

/-- Valeur **pré-saut** atteinte en `Δ`. -/
theorem profile_period (β κQ Δ χm : ℝ) : profile β κQ Δ χm Δ = thetaMinus β κQ Δ χm := by
  unfold profile flow thetaMinus; ring

/-- Pour `κ_Q χ⁻ ≥ 0`, le profil reste entre `θ*⁻` et `θ*⁺` sur `[0, Δ]`. -/
theorem profile_mem_Icc {β Δ κQ χm t : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ)
    (hq : 0 ≤ quantum κQ χm) (ht : t ∈ Icc 0 Δ) :
    profile β κQ Δ χm t ∈ Icc (thetaMinus β κQ Δ χm) (thetaPlus β κQ Δ χm) := by
  have hθ : 0 ≤ thetaPlus β κQ Δ χm := div_nonneg hq (one_sub_factor_pos hβ hΔ).le
  unfold profile flow thetaMinus
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [ht.2])) hθ
  · exact mul_le_of_le_one_right hθ (by rw [exp_le_one_iff]; nlinarith [ht.1])

/-- **Trace périodique** : `θ*(t) = θ*⁺ e^{-β Δ {t/Δ}}`, continue à droite, valant `θ*⁺`
(convention post-saut) aux instants d'événement `kΔ`. -/
noncomputable def periodic (β κQ Δ χm t : ℝ) : ℝ :=
  profile β κQ Δ χm (Δ * Int.fract (t / Δ))

theorem periodic_periodic {Δ : ℝ} (hΔ : 0 < Δ) (β κQ χm : ℝ) :
    Function.Periodic (periodic β κQ Δ χm) Δ := by
  intro t
  unfold periodic
  rw [add_div, div_self hΔ.ne', Int.fract_add_one]

/-- Sur `[0, Δ)`, la trace périodique est le profil. -/
theorem periodic_eq_profile {Δ : ℝ} (hΔ : 0 < Δ) (β κQ χm : ℝ) {t : ℝ} (ht : t ∈ Ico 0 Δ) :
    periodic β κQ Δ χm t = profile β κQ Δ χm t := by
  unfold periodic
  rw [Int.fract_eq_self.2 ⟨div_nonneg ht.1 hΔ.le, (div_lt_one hΔ).2 ht.2⟩,
    mul_div_cancel₀ _ hΔ.ne']

/-- Convention **post-saut** aux instants d'événement. -/
theorem periodic_int_mul {Δ : ℝ} (hΔ : 0 < Δ) (β κQ χm : ℝ) (k : ℤ) :
    periodic β κQ Δ χm (k * Δ) = thetaPlus β κQ Δ χm := by
  unfold periodic
  rw [mul_div_cancel_right₀ _ hΔ.ne', Int.fract_intCast, mul_zero, profile_zero]

/-- **Limite pré-saut** à gauche de chaque instant d'événement `kΔ`. -/
theorem tendsto_periodic_left {Δ : ℝ} (hΔ : 0 < Δ) (β κQ χm : ℝ) (k : ℤ) :
    Tendsto (periodic β κQ Δ χm) (𝓝[<] (k * Δ)) (𝓝 (thetaMinus β κQ Δ χm)) := by
  set c : ℝ := ((k : ℝ) - 1) * Δ with hc
  have hlt : c < k * Δ := by rw [hc]; nlinarith
  have heq : (fun t => profile β κQ Δ χm (t - c)) =ᶠ[𝓝[<] (k * Δ)] periodic β κQ Δ χm := by
    filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
    have h1 : t - c ∈ Ico 0 Δ := ⟨by linarith [ht.1], by rw [hc] at ht ⊢; nlinarith [ht.2]⟩
    rw [← periodic_eq_profile hΔ β κQ χm h1]
    have := (periodic_periodic hΔ β κQ χm).sub_int_mul_eq (x := t) (k - 1)
    rw [← this, hc]; push_cast; ring_nf
  refine Tendsto.congr' heq ?_
  have hcont : Continuous fun t => profile β κQ Δ χm (t - c) :=
    (continuous_profile β κQ Δ χm).comp (continuous_id.sub continuous_const)
  have : k * Δ - c = Δ := by rw [hc]; ring
  have h := (hcont.tendsto (k * Δ)).mono_left (nhdsWithin_le_nhds (s := Iio (k * Δ)))
  simpa only [this, profile_period] using h

/-! ### Intégrale, bilan, moyenne et débit -/

/-- **Intégrale sur une période** : `∫₀^Δ θ*(t) dt = θ*⁺ (1 - e^{-βΔ}) / β`. -/
theorem integral_profile {β : ℝ} (hβ : β ≠ 0) (κQ Δ χm : ℝ) :
    ∫ t in (0 : ℝ)..Δ, profile β κQ Δ χm t =
      thetaPlus β κQ Δ χm * (1 - exp (-β * Δ)) / β := by
  have hF : ∀ x ∈ uIcc (0 : ℝ) Δ, HasDerivAt (fun t => -(thetaPlus β κQ Δ χm / β) *
      exp (-β * t)) (profile β κQ Δ χm x) x := by
    intro x _
    have h : HasDerivAt (fun s => exp (-β * s)) (exp (-β * x) * (-β * 1)) x :=
      ((hasDerivAt_id' x).const_mul (-β)).exp
    refine (h.const_mul _).congr_deriv ?_
    unfold profile flow
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_profile β κQ Δ χm).intervalIntegrable 0 Δ)]
  field_simp
  rw [mul_zero, neg_zero, Real.exp_zero]
  ring

/-- La trace périodique a la même intégrale sur `[0, Δ]` que le profil continu. -/
theorem integral_periodic {Δ : ℝ} (hΔ : 0 < Δ) (β κQ χm : ℝ) :
    ∫ t in (0 : ℝ)..Δ, periodic β κQ Δ χm t = ∫ t in (0 : ℝ)..Δ, profile β κQ Δ χm t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume Δ] with t hne ht
  rw [uIoc_of_le hΔ.le] at ht
  exact periodic_eq_profile hΔ β κQ χm ⟨ht.1.le, lt_of_le_of_ne ht.2 hne⟩

/-- **Identité de bilan** `β ∫₀^Δ θ*(t) dt = κ_Q χ⁻` : l'oubli sur une période compense
exactement le quantum écrit. -/
theorem balance {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (κQ χm : ℝ) :
    β * ∫ t in (0 : ℝ)..Δ, profile β κQ Δ χm t = quantum κQ χm := by
  have h := (one_sub_factor_pos hβ hΔ).ne'
  rw [integral_profile hβ.ne', thetaPlus, div_mul_cancel₀ _ h, mul_div_cancel₀ _ hβ.ne']

/-- **Trace moyenne** sur une période. -/
noncomputable def mean (β κQ Δ χm : ℝ) : ℝ := (1 / Δ) * ∫ t in (0 : ℝ)..Δ, periodic β κQ Δ χm t

/-- **Débit moyen d'écriture** `κ_Q χ⁻ / Δ` (l. 1092–1096, 1573–1580). -/
noncomputable def writeRate (κQ Δ χm : ℝ) : ℝ := quantum κQ χm / Δ

/-- **Moyenne exacte** : `θ̄ = θ*⁺ (1 - e^{-βΔ}) / (βΔ) = κ_Q χ⁻ / (βΔ)` (l. 1047–1083). -/
theorem mean_eq {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (κQ χm : ℝ) :
    mean β κQ Δ χm = quantum κQ χm / (β * Δ) := by
  have h := balance hβ hΔ κQ χm
  rw [mean, integral_periodic hΔ, ← h]
  field_simp

/-- La trace moyenne est le débit moyen d'écriture divisé par le taux d'oubli. -/
theorem mean_eq_writeRate {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (κQ χm : ℝ) :
    mean β κQ Δ χm = writeRate κQ Δ χm / β := by
  rw [mean_eq hβ hΔ, writeRate, div_div, mul_comm Δ β]

end R2Trace

namespace R2Params

variable (P : R2Params)

/-- **`prop:E-trace-moyenne-R2`** (l. 1099–1112). Sur un cycle événementiel de l'interface de
période `Δ` et de charge pré-événement `χm`, la trace moyenne vaut
`κ_Q χ*⁻(Δ) / (β Δ)` : quantum par événement divisé par le produit de la période et du taux
d'oubli. -/
theorem trace_mean_R2 (hP : P.Hyp) (hr : 0 ≤ P.rχ) {β : ℝ} (hβ : 0 < β) (κQ : ℝ) {g Δ χm : ℝ}
    (h : P.IsCycle g Δ χm) :
    R2Trace.mean β κQ Δ χm = κQ * P.chiStarMinus g Δ / (β * Δ) := by
  rw [R2Trace.mean_eq hβ h.1.1, R2Trace.quantum,
    P.eq_chiStarMinus_of_isChargeClosure hP hr h.1.1 h.2]

end R2Params

end IWS.AnnexE
