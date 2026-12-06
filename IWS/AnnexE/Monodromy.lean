import IWS.AnnexE.CycleExistence
import IWS.AnnexC.ScalarSystem
import IWS.Analysis.LinearImpulsive
import IWS.Analysis.Schur2

/-!
# Annexe E, E3b : monodromie du repos périodique réduit de R2

Annexe E, § « Dynamique linéaire de `(x, v)` sur le cycle » (`annexe-r2-dynamique-lineaire`,
l. 1140–1254) et « Portée de la monodromie utilisée » (`annexe-r2-portee-monodromie`,
l. 1256–1280), `IWS_ANNEXE_E.tex`, tag `iws-notations-v1.0`.

## Périmètre

Modèle **réduit à horaire événementiel fixé** : l'horaire des événements est celui d'un cycle de
l'interface `(χ, p)` **choisi** (période `Δ`, charge pré-événement `χ⁻`), les variables `(x, v)`
évoluent linéairement le long de cet horaire, et la relaxation de `v` est incluse par `R_V`. Le
noyau hybride complet n'est **pas** linéarisé ; la saltation n'est pas étudiée.

**Dépendance envers le cycle.** Toutes les constructions prennent `(Δ, χ⁻)` (et `κ_Q`) en
arguments. L'existence d'un cycle pour `g > g_K` (E2c) n'entraîne pas son unicité : aucune
famille canonique de monodromies indexée par `g` seul n'est introduite, et aucune continuité en
`g` n'est revendiquée.

## Raccord des paramètres

Le receveur est le système scalaire de C (`IWS.AnnexC.ScalarParams`, `field`) :
`v̇ = −Γ(c|ϑ|) v − m(cϑ) x + ζ tanh x`, `ϑ̇ = α tanh x + u − βϑ`, avec `Γ(r) = γ₀ + γ₁ r`.
* le taux d'oubli de la trace est le `β` **du receveur** : `theta p κQ Δ χm = R2Trace.profile
  p.β κQ Δ χm` ;
* sans écriture continue (`u = 0`) et au repos `x = 0`, le profil résout l'équation de la trace
  de C entre deux événements (`hasDerivAt_theta`) ;
* sur la diagonale, `c = √2` (`r_* = √2 θ_*`) ; ce n'est imposé que pour la forme exacte de
  E-E-det (`det_monodromy_exact_of_isCycle`).

## Résultats

* `linBlock`, `Amat`, `resetV`, `fund`, `mono` : `A_g(t)`, `R_V = diag(1, r_V)`, `Φ_g`,
  `𝓜_g = R_V Φ_g(Δ)` (post-saut → post-saut).
* Raccord au champ de C : `field_eq_linBlock` (partie linéaire exacte, reste `ζ(tanh x − x)`
  d'ordre supérieur, `hasDerivAt_tanh_sub_self`), `field_rest` (le bloc `(x, v)` ne reçoit rien
  de `ϑ` au repos), `jac_rest_block`, `jac_rest_col` (accord avec la jacobienne `jac` de C pour
  `ϑ ≥ 0`).
* `continuous_Amat` : continuité des coefficients (sur `ℝ`, donc sur `[0, Δ]`).
* **E-E-det** : `det_monodromy` : `det 𝓜 = r_V exp(−∫₀^Δ Γ(c|θ*|))` ;
  `det_monodromy_mem_Ico` : `0 ≤ det 𝓜 < 1`.
* **E-E-det-exact** : `det_monodromy_exact` : `det 𝓜 = r_V exp(−γ₀Δ − c γ₁ κ_Q χ⁻ / β)` pour
  `κ_Q χ⁻ ≥ 0` ; `det_monodromy_exact_of_isCycle` : sur un cycle, avec `c = √2` et
  `χ⁻ = χ*⁻(Δ)`.
* Floquet : `isSchur_monodromy_iff`, `exists_decay`, `decay_of_jumps`, `exists_unbounded`.
* Multiplicateurs critiques : `norm_lt_one_of_im_ne_zero`, `eq_one_or_neg_one_of_norm_eq_one`,
  `exists_pm_one_of_critical`.

Ni unicité ni attractivité du cycle ; aucune valeur de `g_F` ; ni franchissement en `g`, ni
monotonie du rayon spectral, ni bifurcation.
-/

open Real Set Filter Matrix
open IWS.AnnexC (ScalarParams mpar field jac)
open IWS.Analysis.LinearImpulsive (fundamental monodromy segment IsLinSol)

namespace IWS.AnnexE.R2Monodromy

variable {rV : ℝ}

/-! ## Profil de trace, frottement, matrices -/

/-- **Profil continu de trace** sur une période, `θ*(t) = θ*⁺ e^{−βt}`, avec le taux d'oubli
`β` du receveur. -/
noncomputable def theta (p : ScalarParams) (κQ Δ χm t : ℝ) : ℝ := R2Trace.profile p.β κQ Δ χm t

/-- Frottement `Γ(c|θ|) = γ₀ + γ₁ c |θ|`, celui du champ de C. -/
noncomputable def friction (p : ScalarParams) (θ : ℝ) : ℝ := p.γ₀ + p.γ₁ * (p.c * |θ|)

/-- Bloc `(x, v)` linéarisé au repos, à trace gelée `θ` :
`[[0, 1], [ζ − m(cθ), −Γ(c|θ|)]]`. -/
noncomputable def linBlock (p : ScalarParams) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; p.ζ - mpar p.lam (p.c * θ), -friction p θ]

/-- **`A_g(t)`** le long du profil de trace du cycle choisi. -/
noncomputable def Amat (p : ScalarParams) (κQ Δ χm t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  linBlock p (theta p κQ Δ χm t)

/-- **Matrice de saut** `R_V = diag(1, r_V)` : position inchangée, vitesse relaxée. -/
def resetV (rV : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, rV]

/-- **Matrice fondamentale** `Φ_g` sur `[0, Δ]`. -/
noncomputable def fund (p : ScalarParams) (κQ Δ χm t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fundamental (Amat p κQ Δ χm) Δ t

/-- **Monodromie** post-saut → post-saut `𝓜 = R_V Φ_g(Δ)`, pour le cycle choisi `(Δ, χ⁻)`. -/
noncomputable def mono (p : ScalarParams) (rV κQ Δ χm : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  monodromy (Amat p κQ Δ χm) Δ (resetV rV)

theorem mono_eq (p : ScalarParams) (rV κQ Δ χm : ℝ) :
    mono p rV κQ Δ χm = resetV rV * fund p κQ Δ χm Δ := rfl

/-- Hypothèses du receveur et du reset utilisées pour le déterminant et les multiplicateurs. -/
structure Hyp (p : ScalarParams) (rV : ℝ) : Prop where
  lam_nonneg : 0 ≤ p.lam
  γ₀_pos : 0 < p.γ₀
  γ₁_nonneg : 0 ≤ p.γ₁
  c_nonneg : 0 ≤ p.c
  rV_mem : rV ∈ Icc (0 : ℝ) 1

/-! ## Raccord avec la trace et le champ de C -/

theorem continuous_theta (p : ScalarParams) (κQ Δ χm : ℝ) : Continuous (theta p κQ Δ χm) :=
  R2Trace.continuous_profile _ _ _ _

/-- **Raccord trace–receveur** : sans écriture continue (`u = 0`) et au repos (`x = 0`), le
profil résout l'équation de la trace du receveur, `ϑ̇ = α tanh x + u − βϑ`, entre deux
événements. -/
theorem hasDerivAt_theta (p : ScalarParams) (hu : p.u = 0) (κQ Δ χm v t : ℝ) :
    HasDerivAt (theta p κQ Δ χm)
      (field p (!₂[0, v, theta p κQ Δ χm t] : EuclideanSpace ℝ (Fin 3)) 2) t := by
  have h := R2Trace.hasDerivAt_profile p.β κQ Δ χm t
  show HasDerivAt (R2Trace.profile p.β κQ Δ χm) _ t
  convert h using 1
  simp [field, hu, theta]

/-- Le profil est positif ou nul dès que le quantum `κ_Q χ⁻` l'est. -/
theorem theta_nonneg (p : ScalarParams) (hβ : 0 < p.β) {κQ Δ χm : ℝ} (hΔ : 0 < Δ)
    (hq : 0 ≤ κQ * χm) (t : ℝ) : 0 ≤ theta p κQ Δ χm t := by
  have hf := R2Trace.factor_mem_Ioo hβ hΔ
  unfold theta R2Trace.profile R2Trace.flow R2Trace.thetaPlus R2Trace.quantum
  exact mul_nonneg (div_nonneg hq (by linarith [hf.2])) (exp_pos _).le

/-- `tanh x − x` est d'ordre supérieur en `0`. -/
theorem hasDerivAt_tanh_sub_self : HasDerivAt (fun x => tanh x - x) 0 0 := by
  have h := (Real.hasDerivAt_tanh 0).sub (hasDerivAt_id' (0 : ℝ))
  convert h using 1
  simp

/-- **Partie linéaire exacte** : à trace gelée `θ`, les composantes `(x, v)` du champ de C valent
`linBlock p θ · (x, v)`, plus le reste `ζ (tanh x − x)` sur la vitesse. -/
theorem field_eq_linBlock (p : ScalarParams) (x v θ : ℝ) :
    field p (!₂[x, v, θ] : EuclideanSpace ℝ (Fin 3)) 0 = (linBlock p θ *ᵥ ![x, v]) 0 ∧
      field p (!₂[x, v, θ] : EuclideanSpace ℝ (Fin 3)) 1 =
        (linBlock p θ *ᵥ ![x, v]) 1 + p.ζ * (tanh x - x) := by
  constructor
  · simp [field, linBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [field, linBlock, friction, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- **Réduction au bloc `(x, v)`** : au repos `x = v = 0`, les composantes `(x, v)` du champ
sont nulles pour **toute** trace : le bloc `(x, v)` ne reçoit rien de `ϑ`. -/
theorem field_rest (p : ScalarParams) (θ : ℝ) :
    field p (!₂[0, 0, θ] : EuclideanSpace ℝ (Fin 3)) 0 = 0 ∧
      field p (!₂[0, 0, θ] : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
  constructor <;> simp [field]

/-- Accord avec la jacobienne `jac` de C au repos, pour `θ ≥ 0` : son bloc `(x, v)` est
`linBlock p θ`. -/
theorem jac_rest_block (p : ScalarParams) {θ : ℝ} (hθ : 0 ≤ θ) (i j : Fin 2) :
    jac p (!₂[0, 0, θ] : EuclideanSpace ℝ (Fin 3)) i.castSucc j.castSucc = linBlock p θ i j := by
  fin_cases i <;> fin_cases j <;> simp [jac, linBlock, friction, abs_of_nonneg hθ, neg_add_eq_sub]

/-- **Triangularité** : au repos, la colonne `ϑ` de la jacobienne de C est nulle sur les lignes
`(x, v)`. -/
theorem jac_rest_col (p : ScalarParams) (θ : ℝ) :
    jac p (!₂[0, 0, θ] : EuclideanSpace ℝ (Fin 3)) 0 2 = 0 ∧
      jac p (!₂[0, 0, θ] : EuclideanSpace ℝ (Fin 3)) 1 2 = 0 := by
  constructor <;> simp [jac]

/-! ## Continuité et matrice fondamentale -/

theorem continuous_friction_theta (p : ScalarParams) (κQ Δ χm : ℝ) :
    Continuous fun t => friction p (theta p κQ Δ χm t) := by
  unfold friction
  exact continuous_const.add (continuous_const.mul
    (continuous_const.mul (continuous_theta p κQ Δ χm).abs))

/-- **Continuité des coefficients** de `A_g` sur `ℝ` (donc sur `[0, Δ]`). -/
theorem continuous_Amat (p : ScalarParams) (hlam : 0 ≤ p.lam) (κQ Δ χm : ℝ) (i j : Fin 2) :
    Continuous fun t => Amat p κQ Δ χm t i j := by
  have hm : Continuous fun t => mpar p.lam (p.c * theta p κQ Δ χm t) :=
    (IWS.AnnexC.contDiff_mpar hlam (n := 0)).continuous.comp
      (continuous_const.mul (continuous_theta p κQ Δ χm))
  have hf := continuous_friction_theta p κQ Δ χm
  fin_cases i <;> fin_cases j
  · exact (continuous_const (y := (0 : ℝ))).congr fun t => by simp [Amat, linBlock]
  · exact (continuous_const (y := (1 : ℝ))).congr fun t => by simp [Amat, linBlock]
  · exact ((continuous_const (y := p.ζ)).sub hm).congr fun t => by simp [Amat, linBlock]
  · exact hf.neg.congr fun t => by simp [Amat, linBlock]

theorem continuousOn_Amat (p : ScalarParams) (hlam : 0 ≤ p.lam) (κQ Δ χm : ℝ) :
    ∀ i j, ContinuousOn (fun t => Amat p κQ Δ χm t i j) (Icc 0 Δ) := fun i j =>
  (continuous_Amat p hlam κQ Δ χm i j).continuousOn

/-- `Φ_g(0) = I` et `Φ_g' = A_g Φ_g` sur `[0, Δ]`. -/
theorem fund_spec (p : ScalarParams) (hlam : 0 ≤ p.lam) {κQ Δ χm : ℝ} (hΔ : 0 ≤ Δ) :
    fund p κQ Δ χm 0 = 1 ∧ ∀ t ∈ Icc 0 Δ, ∀ i j,
      HasDerivWithinAt (fun s => fund p κQ Δ χm s i j)
        ((Amat p κQ Δ χm t * fund p κQ Δ χm t) i j) (Icc 0 Δ) t :=
  ⟨IWS.Analysis.LinearImpulsive.fundamental_zero hΔ (continuousOn_Amat p hlam κQ Δ χm),
    fun _ ht i j => IWS.Analysis.LinearImpulsive.hasDerivWithinAt_fundamental hΔ
      (continuousOn_Amat p hlam κQ Δ χm) ht i j⟩

/-! ## Déterminant de la monodromie (E-E-det) -/

theorem trace_linBlock (p : ScalarParams) (θ : ℝ) : (linBlock p θ).trace = -friction p θ := by
  simp [linBlock, Matrix.trace_fin_two]

theorem det_resetV (rV : ℝ) : (resetV rV).det = rV := by
  simp [resetV, Matrix.det_fin_two]

/-- **E-E-det** (Liouville intégré) : `det 𝓜 = r_V exp(−∫₀^Δ Γ(c|θ*(t)|) dt)`. -/
theorem det_monodromy (p : ScalarParams) (hlam : 0 ≤ p.lam) (rV κQ : ℝ) {Δ χm : ℝ}
    (hΔ : 0 ≤ Δ) :
    (mono p rV κQ Δ χm).det =
      rV * exp (-∫ t in (0 : ℝ)..Δ, friction p (theta p κQ Δ χm t)) := by
  rw [mono, IWS.Analysis.LinearImpulsive.det_monodromy hΔ (continuousOn_Amat p hlam κQ Δ χm),
    det_resetV]
  congr 2
  simp only [Amat, trace_linBlock, intervalIntegral.integral_neg]

/-- **Positivité du frottement** : `Γ(c|θ|) ≥ γ₀` pour `γ₁ ≥ 0`, `c ≥ 0`, quel que soit le signe
de `θ`. -/
theorem friction_ge (p : ScalarParams) (hγ₁ : 0 ≤ p.γ₁) (hc : 0 ≤ p.c) (θ : ℝ) :
    p.γ₀ ≤ friction p θ := by
  unfold friction
  have := mul_nonneg hγ₁ (mul_nonneg hc (abs_nonneg θ))
  linarith

theorem integral_friction_ge (p : ScalarParams) (hγ₁ : 0 ≤ p.γ₁) (hc : 0 ≤ p.c)
    (κQ : ℝ) {Δ χm : ℝ} (hΔ : 0 ≤ Δ) :
    p.γ₀ * Δ ≤ ∫ t in (0 : ℝ)..Δ, friction p (theta p κQ Δ χm t) := by
  have h := intervalIntegral.integral_mono_on hΔ
    (intervalIntegrable_const (μ := MeasureTheory.volume) (c := p.γ₀))
    ((continuous_friction_theta p κQ Δ χm).intervalIntegrable 0 Δ)
    (fun t _ => friction_ge p hγ₁ hc (theta p κQ Δ χm t))
  simpa [mul_comm] using h

/-- `det 𝓜 ≤ r_V e^{−γ₀Δ}`. -/
theorem det_monodromy_le (p : ScalarParams) (h : Hyp p rV) (κQ : ℝ) {Δ χm : ℝ} (hΔ : 0 ≤ Δ) :
    (mono p rV κQ Δ χm).det ≤ rV * exp (-(p.γ₀ * Δ)) := by
  rw [det_monodromy p h.lam_nonneg rV κQ hΔ]
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.2 (neg_le_neg (integral_friction_ge p h.γ₁_nonneg h.c_nonneg κQ hΔ)))
    h.rV_mem.1

/-- **E-E-det, borne** : `0 ≤ det 𝓜 < 1`. Le cas `r_V = 0` (monodromie singulière) est inclus. -/
theorem det_monodromy_mem_Ico (p : ScalarParams) (h : Hyp p rV) (κQ : ℝ) {Δ χm : ℝ}
    (hΔ : 0 < Δ) : (mono p rV κQ Δ χm).det ∈ Ico (0 : ℝ) 1 := by
  constructor
  · rw [det_monodromy p h.lam_nonneg rV κQ hΔ.le]
    exact mul_nonneg h.rV_mem.1 (exp_pos _).le
  · refine (det_monodromy_le p h κQ hΔ.le).trans_lt ?_
    have he : exp (-(p.γ₀ * Δ)) < 1 := by
      rw [exp_lt_one_iff]; nlinarith [h.γ₀_pos]
    calc rV * exp (-(p.γ₀ * Δ)) ≤ 1 * exp (-(p.γ₀ * Δ)) :=
          mul_le_mul_of_nonneg_right h.rV_mem.2 (exp_pos _).le
      _ < 1 := by rw [one_mul]; exact he

/-- Le cas `r_V = 0` : la monodromie est singulière. -/
theorem det_monodromy_of_rV_eq_zero (p : ScalarParams) (hlam : 0 ≤ p.lam) (κQ : ℝ)
    {Δ χm : ℝ} (hΔ : 0 ≤ Δ) : (mono p 0 κQ Δ χm).det = 0 := by
  rw [det_monodromy p hlam 0 κQ hΔ, zero_mul]

/-! ## Forme exacte (E-E-det-exact) -/

/-- Pour une trace positive ou nulle (`κ_Q χ⁻ ≥ 0`), `∫₀^Δ Γ(cθ*) = γ₀Δ + c γ₁ κ_Q χ⁻ / β`, par
l'identité de bilan `β ∫₀^Δ θ* = κ_Q χ⁻` (E-E-bilan). -/
theorem integral_friction_eq (p : ScalarParams) (hβ : 0 < p.β) {κQ Δ χm : ℝ} (hΔ : 0 < Δ)
    (hq : 0 ≤ κQ * χm) :
    ∫ t in (0 : ℝ)..Δ, friction p (theta p κQ Δ χm t) =
      p.γ₀ * Δ + p.c * p.γ₁ * κQ * χm / p.β := by
  have hcongr : ∀ t, friction p (theta p κQ Δ χm t) =
      p.γ₀ + (p.γ₁ * p.c) * R2Trace.profile p.β κQ Δ χm t := by
    intro t
    rw [friction, abs_of_nonneg (theta_nonneg p hβ hΔ hq t), theta]; ring
  simp_rw [hcongr]
  have hb := R2Trace.balance hβ hΔ κQ χm
  have hint : IntervalIntegrable (fun t => (p.γ₁ * p.c) * R2Trace.profile p.β κQ Δ χm t)
      MeasureTheory.volume 0 Δ :=
    (continuous_const.mul (R2Trace.continuous_profile _ _ _ _)).intervalIntegrable 0 Δ
  rw [intervalIntegral.integral_add intervalIntegrable_const hint,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  rw [R2Trace.quantum] at hb
  have hI : ∫ t in (0 : ℝ)..Δ, R2Trace.profile p.β κQ Δ χm t = κQ * χm / p.β := by
    rw [eq_div_iff hβ.ne', mul_comm, hb]
  rw [hI]
  field_simp
  ring

/-- **E-E-det-exact** : `det 𝓜 = r_V exp(−γ₀Δ − c γ₁ κ_Q χ⁻ / β)` pour `κ_Q χ⁻ ≥ 0`. -/
theorem det_monodromy_exact (p : ScalarParams) (hlam : 0 ≤ p.lam) (hβ : 0 < p.β) (rV : ℝ)
    {κQ Δ χm : ℝ} (hΔ : 0 < Δ) (hq : 0 ≤ κQ * χm) :
    (mono p rV κQ Δ χm).det = rV * exp (-p.γ₀ * Δ - p.c * p.γ₁ * κQ * χm / p.β) := by
  rw [det_monodromy p hlam rV κQ hΔ.le, integral_friction_eq p hβ hΔ hq]
  congr 2; ring

/-- **E-E-det-exact sur un cycle de l'interface** (diagonale `c = √2`) :
`det 𝓜 = r_V exp(−γ₀Δ − √2 γ₁ κ_Q χ*⁻(Δ) / β)`. -/
theorem det_monodromy_exact_of_isCycle (P : R2Params) (hP : P.Hyp) (hr : 0 ≤ P.rχ)
    (p : ScalarParams) (hlam : 0 ≤ p.lam) (hβ : 0 < p.β) (hc : p.c = √2) (rV : ℝ)
    {κQ : ℝ} (hκ : 0 ≤ κQ) {g Δ χm : ℝ} (hg : 0 ≤ g) (hcyc : P.IsCycle g Δ χm) :
    (mono p rV κQ Δ χm).det =
      rV * exp (-p.γ₀ * Δ - √2 * p.γ₁ * κQ * P.chiStarMinus g Δ / p.β) := by
  have hΔ : 0 < Δ := hcyc.1.1
  have hχ : χm = P.chiStarMinus g Δ := P.eq_chiStarMinus_of_isChargeClosure hP hr hΔ hcyc.2
  have hχ0 : 0 ≤ χm := hχ ▸ (P.chiStarMinus_mem_Icc hP hr hg hΔ).1
  rw [det_monodromy_exact p hlam hβ rV hΔ (mul_nonneg hκ hχ0), hc, hχ]

/-- **Existence d'un cycle à monodromie contrôlée** pour `g > g_K` : il existe **une** période
`Δ` (non nécessairement unique) dont la monodromie vérifie `0 ≤ det 𝓜 < 1`. -/
theorem exists_isCycle_det_mem_Ico (P : R2Params) (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1)
    (hrP : P.rP < 1) {g : ℝ} (hg : P.gK < g) (p : ScalarParams) (h : Hyp p rV) (κQ : ℝ) :
    ∃ Δ, 0 < Δ ∧ P.IsCycle g Δ (P.chiStarMinus g Δ) ∧
      (mono p rV κQ Δ (P.chiStarMinus g Δ)).det ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨Δ, hΔ, hcyc⟩ := P.exists_isCycle hP hr hrP hg
  exact ⟨Δ, hΔ, hcyc, det_monodromy_mem_Ico p h κQ hΔ⟩

/-! ## Critère de Floquet -/

/-- **Critère de Floquet (Jury)** : la monodromie est spectralement stable au sens strict si et
seulement si `|tr 𝓜| < 1 + det 𝓜`. -/
theorem isSchur_monodromy_iff (p : ScalarParams) (h : Hyp p rV) (κQ : ℝ) {Δ χm : ℝ}
    (hΔ : 0 < Δ) :
    LinearSystems.IsSchur (mono p rV κQ Δ χm) ↔
      |(mono p rV κQ Δ χm).trace| < 1 + (mono p rV κQ Δ χm).det := by
  have hd := det_monodromy_mem_Ico p h κQ (χm := χm) hΔ
  rw [IWS.Analysis.Schur2.isSchur_iff_abs]
  exact ⟨fun h' => h'.2, fun h' => ⟨abs_lt.2 ⟨by linarith [hd.1], hd.2⟩, h'⟩⟩

/-- **Décroissance exponentielle en temps physique** dans le régime spectral strictement stable.
Pour `t = kΔ + s`, `s ∈ [0, Δ]`, l'état `segment k s = Φ_g(s) 𝓜ᵏ z₀` vérifie
`‖z(t)‖ ≤ C e^{−ωt} ‖z₀‖`. Le cas `s = 0` est l'état post-saut en `kΔ`, le cas `s = Δ` l'état
pré-saut en `(k+1)Δ`. -/
theorem exists_decay (p : ScalarParams) (hlam : 0 ≤ p.lam) (rV κQ : ℝ) {Δ χm : ℝ}
    (hΔ : 0 < Δ) (hS : LinearSystems.IsSchur (mono p rV κQ Δ χm)) :
    ∃ C > (0 : ℝ), ∃ ω > (0 : ℝ), ∀ (z₀ : Fin 2 → ℝ) (k : ℕ), ∀ s ∈ Icc 0 Δ,
      ‖segment (Amat p κQ Δ χm) Δ (resetV rV) z₀ k s‖ ≤ C * exp (-ω * (k * Δ + s)) * ‖z₀‖ := by
  obtain ⟨Cp, hCp, r, hr0, hr1, hpow⟩ :=
    IWS.Analysis.Schur2.exists_norm_pow_mulVec_le_of_jury
      ((IWS.Analysis.Schur2.isSchur_iff_jury _).1 hS)
  obtain ⟨Cs, hCs, hseg⟩ := IWS.Analysis.LinearImpulsive.norm_segment_le hΔ.le
    (continuousOn_Amat p hlam κQ Δ χm) (resetV rV)
  have hlog : Real.log r < 0 := Real.log_neg hr0 hr1
  set ω := -Real.log r / Δ with hω
  have hωpos : 0 < ω := div_pos (by linarith) hΔ
  refine ⟨(Cs + 1) * Cp / r, by positivity, ω, hωpos, fun z₀ k s hs => ?_⟩
  -- `rᵏ · r ≤ e^{−ω(kΔ + s)}`.
  have hkey : r ^ k * r ≤ exp (-ω * (k * Δ + s)) := by
    have hrk : r ^ k = exp (k * Real.log r) := by
      rw [← Real.exp_log (pow_pos hr0 k), Real.log_pow]
    have hr : r = exp (Real.log r) := (Real.exp_log hr0).symm
    rw [hrk, hr, ← Real.exp_add, ← hr]
    apply exp_le_exp.2
    have hsΔ : s / Δ ≤ 1 := (div_le_one hΔ).2 hs.2
    have : -ω * (k * Δ + s) = k * Real.log r + (s / Δ) * Real.log r := by
      rw [hω]; field_simp
    rw [this]
    nlinarith [mul_le_mul_of_nonpos_right hsΔ hlog.le]
  have hM : ‖(mono p rV κQ Δ χm) ^ k *ᵥ z₀‖ ≤ Cp * r ^ k * ‖z₀‖ := hpow k z₀
  calc ‖segment (Amat p κQ Δ χm) Δ (resetV rV) z₀ k s‖
      ≤ Cs * ‖(mono p rV κQ Δ χm) ^ k *ᵥ z₀‖ := hseg z₀ k s hs
    _ ≤ (Cs + 1) * (Cp * r ^ k * ‖z₀‖) := by
        gcongr
        linarith
    _ = (Cs + 1) * Cp / r * (r ^ k * r) * ‖z₀‖ := by field_simp
    _ ≤ (Cs + 1) * Cp / r * exp (-ω * (k * Δ + s)) * ‖z₀‖ := by gcongr

/-- **Décroissance de toute exécution impulsive linéaire réduite** : toute suite de solutions de
`ẏ = A_g y` sur `[0, Δ]`, recollées par `R_V`, décroît exponentiellement en temps physique dans
le régime spectral strictement stable. -/
theorem decay_of_jumps (p : ScalarParams) (hlam : 0 ≤ p.lam) (rV κQ : ℝ) {Δ χm : ℝ}
    (hΔ : 0 < Δ) (hS : LinearSystems.IsSchur (mono p rV κQ Δ χm)) :
    ∃ C > (0 : ℝ), ∃ ω > (0 : ℝ), ∀ {y : ℕ → ℝ → Fin 2 → ℝ},
      (∀ k, IsLinSol (Amat p κQ Δ χm) Δ (y k)) → (∀ k, y (k + 1) 0 = resetV rV *ᵥ y k Δ) →
      ∀ k, ∀ s ∈ Icc 0 Δ, ‖y k s‖ ≤ C * exp (-ω * (k * Δ + s)) * ‖y 0 0‖ := by
  obtain ⟨C, hC, ω, hω, hb⟩ := exists_decay p hlam rV κQ hΔ hS
  refine ⟨C, hC, ω, hω, fun {y} hsol hjump k s hs => ?_⟩
  rw [IWS.Analysis.LinearImpulsive.eq_segment_of_jumps hΔ.le (continuousOn_Amat p hlam κQ Δ χm)
    (resetV rV) (y 0 0) hsol rfl hjump k s hs]
  exact hb (y 0 0) k s hs

/-- **Régime spectral strictement instable** : si un multiplicateur (racine de
`z² − tr 𝓜 z + det 𝓜`) est de module `> 1`, il existe un état initial réel dont les états
post-saut `𝓜ᵏ z₀` sont non bornés. -/
theorem exists_unbounded (p : ScalarParams) (hlam : 0 ≤ p.lam) (rV κQ : ℝ) {Δ χm : ℝ}
    (hΔ : 0 ≤ Δ) {μ : ℂ}
    (hμ : μ ^ 2 - ((mono p rV κQ Δ χm).trace : ℂ) * μ + ((mono p rV κQ Δ χm).det : ℂ) = 0)
    (h1 : 1 < ‖μ‖) :
    ∃ z₀ : Fin 2 → ℝ,
      ¬ BddAbove (Set.range fun k : ℕ => ‖segment (Amat p κQ Δ χm) Δ (resetV rV) z₀ k 0‖) := by
  obtain ⟨z₀, hz⟩ := IWS.Analysis.Schur2.exists_not_bddAbove_of_root hμ h1
  refine ⟨z₀, ?_⟩
  simpa only [mono, IWS.Analysis.LinearImpulsive.segment_zero hΔ (continuousOn_Amat p hlam κQ Δ χm)]
    using hz

/-! ## Multiplicateurs critiques -/

/-- Une racine non réelle de `z² − t z + d` (`t, d` réels) a pour module carré `d`. -/
private lemma sq_norm_of_im_ne_zero {t d : ℝ} {μ : ℂ} (hμ : μ ^ 2 - t * μ + d = 0)
    (him : μ.im ≠ 0) : ‖μ‖ ^ 2 = d := by
  have hre := congrArg Complex.re hμ
  have him' := congrArg Complex.im hμ
  simp [sq, Complex.mul_re, Complex.mul_im] at hre him'
  have ha : 2 * μ.re = t := by
    have : μ.im * (2 * μ.re - t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h him
    · linarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  linear_combination -hre + μ.re * ha

/-- **Multiplicateurs non réels** : sous `0 ≤ det 𝓜 < 1`, tout multiplicateur non réel est
strictement intérieur au disque unité (`|μ|² = det 𝓜`). -/
theorem norm_lt_one_of_im_ne_zero (p : ScalarParams) (h : Hyp p rV) (κQ : ℝ) {Δ χm : ℝ}
    (hΔ : 0 < Δ) {μ : ℂ} (hμ : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (mono p rV κQ Δ χm).complexify *ᵥ v = μ • v) (him : μ.im ≠ 0) : ‖μ‖ < 1 := by
  have hroot := (IWS.Analysis.Schur2.exists_eigenpair_iff _ μ).1 hμ
  have h2 := sq_norm_of_im_ne_zero hroot him
  have hd := det_monodromy_mem_Ico p h κQ (χm := χm) hΔ
  exact (sq_lt_one_iff₀ (norm_nonneg _)).1 (by rw [h2]; exact hd.2)

/-- **Multiplicateur de module un** : il vaut `+1` ou `−1`. -/
theorem eq_one_or_neg_one_of_norm_eq_one (p : ScalarParams) (h : Hyp p rV) (κQ : ℝ)
    {Δ χm : ℝ} (hΔ : 0 < Δ) {μ : ℂ} (hμ : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (mono p rV κQ Δ χm).complexify *ᵥ v = μ • v) (h1 : ‖μ‖ = 1) : μ = 1 ∨ μ = -1 := by
  have him : μ.im = 0 := by
    by_contra hne
    exact (norm_lt_one_of_im_ne_zero p h κQ hΔ hμ hne).ne h1
  have hμr : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hμr, Complex.norm_real, Real.norm_eq_abs] at h1
  rcases abs_eq (zero_le_one) |>.1 h1 with h' | h'
  · left; rw [hμr, h']; simp
  · right; rw [hμr, h']; simp

/-- **Conséquence spectrale ponctuelle au rayon spectral un** : si `𝓜` n'est pas strictement
stable (`¬ IsSchur`) et que tous ses multiplicateurs sont de module `≤ 1`, alors `+1` ou `−1`
est un multiplicateur. Rien n'est dit d'un franchissement en `g`. -/
theorem exists_pm_one_of_critical (p : ScalarParams) (h : Hyp p rV) (κQ : ℝ) {Δ χm : ℝ}
    (hΔ : 0 < Δ) (hnS : ¬ LinearSystems.IsSchur (mono p rV κQ Δ χm))
    (hle : ∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      (mono p rV κQ Δ χm).complexify *ᵥ v = μ • v → ‖μ‖ ≤ 1) :
    ∃ μ : ℂ, (μ = 1 ∨ μ = -1) ∧ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (mono p rV κQ Δ χm).complexify *ᵥ v = μ • v := by
  unfold LinearSystems.IsSchur at hnS
  push Not at hnS
  obtain ⟨μ, v, hv, hMv, hge⟩ := hnS
  have h1 : ‖μ‖ = 1 := le_antisymm (hle μ v hv hMv) hge
  exact ⟨μ, eq_one_or_neg_one_of_norm_eq_one p h κQ hΔ ⟨v, hv, hMv⟩ h1, v, hv, hMv⟩

end IWS.AnnexE.R2Monodromy
