import IWS.Core.Preconditioner

/-!
# Annexe B, B1 : constantes énergétiques et lemmes scalaires

Référence : `Volume_I/Annexes/IWS_ANNEXE_B.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
sections `annexe-energie-hypotheses`, `annexe-energie-equivalence`,
`annexe-energie-partie-quadratique`, `annexe-energie-entree-bornee`, `annexe-energie-effet-saut`,
`annexe-energie-temps-sejour`, `annexe-energie-combinaison`. Dossier de conception :
`docs/AnnexB/B0_conception.md` ; propositions : `docs/AnnexB/B0_propositions.md`.

## Traduction

* Les paramètres scalaires du manuscrit sont regroupés dans `EnergyParams N d` (aucune
  hypothèse de signe : les hypothèses sont portées séparément par `EnergyHyp`).
* Les constantes dérivées sont définies **telles que le manuscrit les écrit**, sans recalcul de la
  chaîne énergétique : `m₀`, `Γ̄`, `μ`, `B`, `c±`, `A_V`, `A_H`, `b`, `d₀`, `a`, `q`, `r_J`, `R_∞`,
  `R̂`, `ν(K)`, `δ(K)`.
* `τ̄` est un **paramètre** de `EnergyParams` ; `taubarOf` donne la valeur du manuscrit
  `max_i max{‖τ_i(t₀)‖, α√d/β}` et ses deux propriétés. La propagation de la borne de trace le long
  d'une exécution relève de B2.
* `(S)` : `SCond` ; choix de `ε` : `EpsAdm`.
* `(Z_R^♯)` : **forme corrigée CN-B-ZR** (conjonction des deux conditions), `ZRsharp`, et forme
  à fenêtre finie PD-B-ν, `ZRwin`, qui n'exclut pas `ν = 0`.
* Lemmes scalaires du prototype B0 (`docs/AnnexB/prototype/B0Proto.lean.txt`), certifiés ici.
  Les enrichissements (E-B-ε, E-B-c±) sont isolés dans une section dédiée.

## Convention sur `δ(K)`

En Lean, `x / 0 = 0`. Si `ν(K) = 0`, alors `δ(K) = 0` et la première clause de `ZRsharp` devient
`r_J ≤ 1/2`, fausse puisque `r_J ≥ 1`. La forme du manuscrit n'a de sens que pour `ν(K) > 0` ;
la forme `ZRwin` couvre le cas général (PD-B-ν), et `ZRwin_of_ZRsharp` relie les deux.
-/

namespace IWS.AnnexB

open Real

/-! ## Paramètres et constantes -/

/-- Paramètres scalaires de l'annexe B. `N` est le nombre de nœuds et `d` la dimension interne.
`taubar` est la borne de trace `τ̄` et `eps` le paramètre `ε` de la fonctionnelle `ℒ`. -/
structure EnergyParams (N d : ℕ) where
  lam : ℝ
  gamma0 : ℝ
  gamma1 : ℝ
  alpha : ℝ
  beta : ℝ
  zeta : ℝ
  umax : ℝ
  kappa1 : ℝ
  kappa2 : ℝ
  Theta : ℝ
  rP : ℝ
  taubar : ℝ
  eps : ℝ

namespace EnergyParams

variable {N d : ℕ} (P : EnergyParams N d)

/-- `m₀ = 1/(1+λ)` (`annexe-energie-hypotheses`). -/
noncomputable def m0 : ℝ := 1 / (1 + P.lam)

/-- `Γ̄ = γ₀ + γ₁τ̄`. -/
noncomputable def Gbar : ℝ := P.gamma0 + P.gamma1 * P.taubar

/-- `μ = L_M(λ)(α√d + βτ̄)`. -/
noncomputable def mu : ℝ := L_M P.lam * (P.alpha * Real.sqrt d + P.beta * P.taubar)

/-- `B = ζ√d + u_max`. -/
noncomputable def B : ℝ := P.zeta * Real.sqrt d + P.umax

/-- `c⁺ = 1 + 2ε/√m₀` (`annexe-energie-equivalence`). -/
noncomputable def cplus : ℝ := 1 + 2 * P.eps / Real.sqrt P.m0

/-- `c⁻ = 1 - 2ε/√m₀`. -/
noncomputable def cminus : ℝ := 1 - 2 * P.eps / Real.sqrt P.m0

/-- `A_V = γ₀ - ε(1 + Γ̄²/m₀)` (`annexe-energie-partie-quadratique`). -/
noncomputable def AV : ℝ := P.gamma0 - P.eps * (1 + P.Gbar ^ 2 / P.m0)

/-- `A_H = 3εm₀/4 - μ/2`. -/
noncomputable def AH : ℝ := 3 * P.eps * P.m0 / 4 - P.mu / 2

/-- `b = (N B²/2)(1/A_V + ε²/A_H)` (`annexe-energie-entree-bornee`). -/
noncomputable def b : ℝ := (N : ℝ) * P.B ^ 2 / 2 * (1 / P.AV + P.eps ^ 2 / P.AH)

/-- `d₀ = min(A_V, A_H)`. -/
noncomputable def d0 : ℝ := min P.AV P.AH

/-- `a = d₀/(2c⁺)`. -/
noncomputable def a : ℝ := P.d0 / (2 * P.cplus)

/-- `q = ε²/(c⁻m₀)` (`annexe-energie-effet-saut`). -/
noncomputable def q : ℝ := P.eps ^ 2 / (P.cminus * P.m0)

/-- `r_J = (1+q)^N` (`annexe-energie-combinaison`). -/
noncomputable def rJ : ℝ := (1 + P.q) ^ N

/-- `R_∞ = b/(2a)`. Le `C` résiduel de la section de combinaison au tag désigne cette constante
(PD-B-C). -/
noncomputable def Rinf : ℝ := P.b / (2 * P.a)

/-- Enveloppe `R̂ = r_J(R + R_∞)`. -/
noncomputable def Rhat (R : ℝ) : ℝ := P.rJ * (R + P.Rinf)

/-- `ν(K) = κ₁√(2K/(c⁻m₀)) + κ₂√(2K/c⁻)` (`annexe-energie-temps-sejour`). -/
noncomputable def nu (K : ℝ) : ℝ :=
  P.kappa1 * Real.sqrt (2 * K / (P.cminus * P.m0)) + P.kappa2 * Real.sqrt (2 * K / P.cminus)

/-- `δ(K) = (1-r_P)Θ/ν(K)`. Pertinent pour `ν(K) > 0` seulement (voir l'en-tête). -/
noncomputable def delta (K : ℝ) : ℝ := (1 - P.rP) * P.Theta / P.nu K

/-- Condition `(S)` : `μ < 3m₀γ₀/(4(1+Γ̄²/m₀))`. -/
def SCond : Prop := P.mu < 3 * P.m0 * P.gamma0 / (4 * (1 + P.Gbar ^ 2 / P.m0))

/-- Choix de `ε` : `2μ/(3m₀) < ε < γ₀/(2(1+Γ̄²/m₀))`. -/
def EpsAdm : Prop :=
  2 * P.mu / (3 * P.m0) < P.eps ∧ P.eps < P.gamma0 / (2 * (1 + P.Gbar ^ 2 / P.m0))

/-- **`(Z_R^♯)`, forme corrigée CN-B-ZR** : conjonction de `r_J e^{-2aδ(R̂)} ≤ 1/2` et de
`R ≥ 2r_J R_∞`. Conditions suffisantes seulement. -/
def ZRsharp (R : ℝ) : Prop :=
  P.rJ * Real.exp (-2 * P.a * P.delta (P.Rhat R)) ≤ 1 / 2 ∧ 2 * P.rJ * P.Rinf ≤ R

/-- **Forme à fenêtre finie (PD-B-ν)** : une fenêtre `T > 0` avec `T ν(R̂) ≤ (1-r_P)Θ`,
`r_J e^{-2aT} ≤ 1/2` et `R ≥ 2r_J R_∞`. Le cas `ν(R̂) = 0` n'est pas exclu. -/
def ZRwin (R T : ℝ) : Prop :=
  0 < T ∧ T * P.nu (P.Rhat R) ≤ (1 - P.rP) * P.Theta ∧
    P.rJ * Real.exp (-2 * P.a * T) ≤ 1 / 2 ∧ 2 * P.rJ * P.Rinf ≤ R

end EnergyParams

/-! ## Valeur de `τ̄` du manuscrit -/

section Taubar

variable {N d : ℕ}

/-- `τ̄ = max_i max{‖τ_i(t₀)‖, α√d/β}`. Pour `N = 0`, la valeur est `α√d/β`. -/
noncomputable def taubarOf (alpha beta : ℝ) (tau0 : Fin N → InternalVec d) : ℝ :=
  max (alpha * Real.sqrt d / beta) ((Finset.univ.sup fun i => ‖tau0 i‖₊ : NNReal) : ℝ)

theorem norm_le_taubarOf (alpha beta : ℝ) (tau0 : Fin N → InternalVec d) (i : Fin N) :
    ‖tau0 i‖ ≤ taubarOf alpha beta tau0 := by
  unfold taubarOf
  refine le_trans ?_ (le_max_right _ _)
  have h : ‖tau0 i‖₊ ≤ Finset.univ.sup fun i => ‖tau0 i‖₊ :=
    Finset.le_sup (f := fun i => ‖tau0 i‖₊) (Finset.mem_univ i)
  exact_mod_cast h

theorem le_taubarOf (alpha beta : ℝ) (tau0 : Fin N → InternalVec d) :
    alpha * Real.sqrt d / beta ≤ taubarOf alpha beta tau0 :=
  le_max_left _ _

theorem taubarOf_nonneg (alpha beta : ℝ) (tau0 : Fin N → InternalVec d) :
    0 ≤ taubarOf alpha beta tau0 :=
  le_trans (NNReal.coe_nonneg _) (le_max_right _ _)

end Taubar

/-! ## Lemmes scalaires (prototype B0)

Les normes agrégées sont des réels `h = ‖H‖`, `v = ‖V‖` ; le terme croisé est un réel `X`. -/

section Scalar

/-- Équivalence `E`/`ℒ` (forme du manuscrit, constante `2/√m₀`). -/
theorem equiv_bounds {m0 ε E h v X : ℝ} (hm0 : 0 < m0) (hε : 0 ≤ ε)
    (hE : v ^ 2 / 2 + m0 / 2 * h ^ 2 ≤ E) (hX : |X| ≤ h * v) :
    (1 - 2 * ε / √m0) * E ≤ E + ε * X ∧ E + ε * X ≤ (1 + 2 * ε / √m0) * E := by
  have hs : 0 < √m0 := Real.sqrt_pos.2 hm0
  have hsq : √m0 ^ 2 = m0 := Real.sq_sqrt hm0.le
  have key : √m0 * (h * v) ≤ E := by nlinarith [sq_nonneg (√m0 * h - v)]
  have hE0 : 0 ≤ E := by nlinarith [sq_nonneg v, sq_nonneg h]
  have hXb : |X| * √m0 ≤ 2 * E := by nlinarith [abs_nonneg X]
  have h1 : ε * |X| ≤ 2 * ε / √m0 * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]; nlinarith
  constructor
  · nlinarith [neg_abs_le X, abs_nonneg X]
  · nlinarith [le_abs_self X]

/-- Sous `(S)`, l'intervalle de choix de `ε` est non vide. -/
theorem exists_eps_of_S {m0 g0 G mu : ℝ} (hm0 : 0 < m0)
    (hS : mu < 3 * m0 * g0 / (4 * (1 + G ^ 2 / m0))) :
    ∃ ε, 2 * mu / (3 * m0) < ε ∧ ε < g0 / (2 * (1 + G ^ 2 / m0)) := by
  have hD : 0 < 1 + G ^ 2 / m0 := by positivity
  refine ⟨(2 * mu / (3 * m0) + g0 / (2 * (1 + G ^ 2 / m0))) / 2, ?_, ?_⟩ <;>
  · have : 2 * mu / (3 * m0) < g0 / (2 * (1 + G ^ 2 / m0)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      rw [lt_div_iff₀ (by positivity)] at hS; nlinarith
    linarith

/-- Réciproque : l'existence d'un `ε` admissible entraîne `(S)`. -/
theorem S_of_eps {m0 g0 G mu ε : ℝ} (hm0 : 0 < m0)
    (h1 : 2 * mu / (3 * m0) < ε) (h2 : ε < g0 / (2 * (1 + G ^ 2 / m0))) :
    mu < 3 * m0 * g0 / (4 * (1 + G ^ 2 / m0)) := by
  have hD : 0 < 1 + G ^ 2 / m0 := by positivity
  have h12 : 2 * mu / (3 * m0) < g0 / (2 * (1 + G ^ 2 / m0)) := h1.trans h2
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h12
  rw [lt_div_iff₀ (by positivity)]; nlinarith

/-- Saut, forme additive : `Δℒ ≤ ε²/2 · ‖H‖²` pour `0 ≤ r_V ≤ 1` (borne uniforme en `r_V`). -/
theorem jump_increment {r ε h v X : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hε : 0 ≤ ε)
    (hX : -X ≤ h * v) :
    -(1 / 2) * (1 - r) * (1 + r) * v ^ 2 - ε * (1 - r) * X ≤ ε ^ 2 / 2 * h ^ 2 := by
  have h1 : -(ε * (1 - r) * X) ≤ ε * (1 - r) * (h * v) := by
    have : 0 ≤ ε * (1 - r) := mul_nonneg hε (by linarith)
    nlinarith
  have h2 : -(1 / 2) * (1 - r) * (1 + r) * v ^ 2 + ε * (1 - r) * (h * v)
      ≤ ε ^ 2 / 2 * h ^ 2 := by
    have hsq := sq_nonneg ((1 + r) * v - ε * h)
    have h1r : 0 ≤ 1 - r := by linarith
    rw [← mul_le_mul_iff_of_pos_left (show (0:ℝ) < 2 * (1 + r) by linarith)]
    nlinarith [mul_nonneg h1r hsq, mul_nonneg hr0 (sq_nonneg (ε * h)), sq_nonneg (ε * h)]
  linarith

/-- Saut, forme multiplicative : `ℒ⁺ ≤ (1+q)ℒ⁻`, avec `‖H‖² ≤ 2ℒ⁻/(c⁻m₀)`. -/
theorem jump_mult {Lm Lp ε h cm m0 : ℝ} (hcm : 0 < cm) (hm0 : 0 < m0)
    (hinc : Lp - Lm ≤ ε ^ 2 / 2 * h ^ 2) (hH : h ^ 2 ≤ 2 * Lm / (cm * m0)) :
    Lp ≤ (1 + ε ^ 2 / (cm * m0)) * Lm := by
  have : ε ^ 2 / 2 * h ^ 2 ≤ ε ^ 2 / 2 * (2 * Lm / (cm * m0)) :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  have e : ε ^ 2 / 2 * (2 * Lm / (cm * m0)) = ε ^ 2 / (cm * m0) * Lm := by
    field_simp
  nlinarith

/-- Absorption de Young par nœud : `B y ≤ A/2 y² + B²/(2A)`. -/
theorem young_node {A B y : ℝ} (hA : 0 < A) : B * y ≤ A / 2 * y ^ 2 + B ^ 2 / (2 * A) := by
  have := sq_nonneg (A * y - B)
  rw [show A / 2 * y ^ 2 + B ^ 2 / (2 * A) = ((A * y) ^ 2 + B ^ 2) / (2 * A) by
    field_simp]
  rw [le_div_iff₀ (by positivity)]; nlinarith

/-- Partie quadratique, avec `A_V = γ₀ - ε(1+Γ̄²/m₀)` et `A_H = 3εm₀/4 - μ/2`. -/
theorem quadratic_part {g0 G m0 mu ε h v Xg QM Qd : ℝ} (hm0 : 0 < m0) (hε : 0 ≤ ε)
    (hXg : |Xg| ≤ G * h * v) (hQM : m0 * h ^ 2 ≤ QM) (hQd : Qd ≤ mu * h ^ 2) :
    -(g0 - ε) * v ^ 2 - ε * QM - ε * Xg + Qd / 2
      ≤ -(g0 - ε * (1 + G ^ 2 / m0)) * v ^ 2 - (3 * ε * m0 / 4 - mu / 2) * h ^ 2 := by
  have hY : ε * (G * h * v) ≤ ε * m0 / 4 * h ^ 2 + ε * G ^ 2 / m0 * v ^ 2 := by
    have := sq_nonneg (m0 / 2 * h - G * v)
    have e : ε * m0 / 4 * h ^ 2 + ε * G ^ 2 / m0 * v ^ 2
        = ε * ((m0 / 2 * h) ^ 2 + (G * v) ^ 2) / m0 := by field_simp; ring
    rw [e, le_div_iff₀ hm0]
    nlinarith [mul_nonneg hε this]
  have h1 : -(ε * Xg) ≤ ε * (G * h * v) := by
    nlinarith [neg_abs_le Xg, mul_le_mul_of_nonneg_left hXg hε]
  have h2 : -(ε * QM) ≤ -(ε * (m0 * h ^ 2)) := by nlinarith
  have e2 : ε * G ^ 2 / m0 * v ^ 2 = ε * (G ^ 2 / m0) * v ^ 2 := by ring
  nlinarith

/-- Passage à la forme `ℒ̇ ≤ -2aℒ + b`, `a = d₀/(2c⁺)`, `d₀ = min(A_V, A_H)`. -/
theorem to_linear_form {AV AH cp L h v b : ℝ} (hAV : 0 < AV) (hAH : 0 < AH) (hcp : 0 < cp)
    (hL : L ≤ cp / 2 * (v ^ 2 + h ^ 2)) :
    -(AV / 2) * v ^ 2 - AH / 2 * h ^ 2 + b ≤ -2 * (min AV AH / (2 * cp)) * L + b := by
  have hd : 0 < min AV AH := lt_min hAV hAH
  have h1 : min AV AH / 2 * (v ^ 2 + h ^ 2) ≤ AV / 2 * v ^ 2 + AH / 2 * h ^ 2 := by
    nlinarith [min_le_left AV AH, min_le_right AV AH, sq_nonneg v, sq_nonneg h]
  have h2 : 2 * (min AV AH / (2 * cp)) * L ≤ min AV AH / 2 * (v ^ 2 + h ^ 2) := by
    have e : 2 * (min AV AH / (2 * cp)) * L = min AV AH / cp * L := by field_simp
    rw [e, div_mul_eq_mul_div, div_le_iff₀ hcp]; nlinarith
  linarith

/-- Pas de fenêtre `(Z_R^♯)` (CN-B-ZR) : sous `r_J e^{-2aδ} ≤ 1/2` et `R ≥ r_J b/a`, la borne de
fin de fenêtre redonne `R`. Les **deux** conditions servent. -/
theorem window_step {rJ a b δ R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (hcontr : rJ * Real.exp (-2 * a * δ) ≤ 1 / 2) (hRb : rJ * (b / a) ≤ R) :
    rJ * (Real.exp (-2 * a * δ) * R + b / (2 * a)) ≤ R := by
  have e : rJ * (b / (2 * a)) = rJ * (b / a) / 2 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right hcontr hR]

/-- Combinaison : flot affine puis saut multiplicatif. -/
theorem flow_then_jump {L0 L1 L2 a b T q : ℝ} (hq : 0 ≤ q)
    (hflow : L1 ≤ Real.exp (-2 * a * T) * L0 + b / (2 * a) * (1 - Real.exp (-2 * a * T)))
    (hjump : L2 ≤ (1 + q) * L1) :
    L2 ≤ (1 + q) * (Real.exp (-2 * a * T) * L0 + b / (2 * a) * (1 - Real.exp (-2 * a * T))) :=
  hjump.trans (mul_le_mul_of_nonneg_left hflow (by linarith))

end Scalar

/-! ## Hypothèses et positivité des constantes -/

/-- Hypothèses de signe utilisées par les constantes, et choix de `ε`. `γ₀ > 0` n'est pas
supposé : il découle de `EpsAdm` (`EnergyHyp.gamma0_pos`). -/
structure EnergyHyp {N d : ℕ} (P : EnergyParams N d) : Prop where
  hlam : 0 ≤ P.lam
  hgamma1 : 0 ≤ P.gamma1
  halpha : 0 ≤ P.alpha
  hbeta : 0 ≤ P.beta
  htaubar : 0 ≤ P.taubar
  heps : P.EpsAdm

namespace EnergyParams

variable {N d : ℕ} (P : EnergyParams N d)

theorem m0_pos (hlam : 0 ≤ P.lam) : 0 < P.m0 := by
  unfold m0; positivity

theorem m0_le_one (hlam : 0 ≤ P.lam) : P.m0 ≤ 1 := by
  unfold m0; rw [div_le_one (by linarith)]; linarith

theorem gamma0_le_Gbar (hgamma1 : 0 ≤ P.gamma1) (htaubar : 0 ≤ P.taubar) :
    P.gamma0 ≤ P.Gbar := by
  unfold Gbar; nlinarith [mul_nonneg hgamma1 htaubar]

theorem L_M_nonneg (hlam : 0 ≤ P.lam) : 0 ≤ L_M P.lam := by
  show 0 ≤ (P.lam / Real.sqrt (1 + P.lam)) * (1 + 3 * Real.sqrt 3 / 8)
  exact mul_nonneg (div_nonneg hlam (Real.sqrt_nonneg _)) (by positivity)

theorem mu_nonneg (hlam : 0 ≤ P.lam) (halpha : 0 ≤ P.alpha) (hbeta : 0 ≤ P.beta)
    (htaubar : 0 ≤ P.taubar) : 0 ≤ P.mu := by
  unfold mu
  exact mul_nonneg (P.L_M_nonneg hlam) (by positivity)

theorem B_nonneg (hzeta : 0 ≤ P.zeta) (humax : 0 ≤ P.umax) : 0 ≤ P.B := by
  unfold B; positivity

/-- `(S)` donne un `ε` admissible ; seuls `m₀`, `Γ̄`, `μ`, `γ₀` interviennent, et ils ne dépendent
pas de `ε`. -/
theorem exists_eps (hlam : 0 ≤ P.lam) (hS : P.SCond) :
    ∃ ε, 2 * P.mu / (3 * P.m0) < ε ∧ ε < P.gamma0 / (2 * (1 + P.Gbar ^ 2 / P.m0)) :=
  exists_eps_of_S (P.m0_pos hlam) hS

theorem SCond_of_EpsAdm (hlam : 0 ≤ P.lam) (h : P.EpsAdm) : P.SCond :=
  S_of_eps (P.m0_pos hlam) h.1 h.2

end EnergyParams

namespace EnergyHyp

variable {N d : ℕ} {P : EnergyParams N d} (h : EnergyHyp P)
include h

theorem m0_pos : 0 < P.m0 := P.m0_pos h.hlam

theorem mu_nonneg : 0 ≤ P.mu := P.mu_nonneg h.hlam h.halpha h.hbeta h.htaubar

theorem denom_pos : 0 < 1 + P.Gbar ^ 2 / P.m0 := by
  have := h.m0_pos; positivity

theorem eps_pos : 0 < P.eps := by
  have h1 : 0 ≤ 2 * P.mu / (3 * P.m0) := by
    have := h.mu_nonneg; have := h.m0_pos; positivity
  exact lt_of_le_of_lt h1 h.heps.1

theorem gamma0_pos : 0 < P.gamma0 := by
  have h2 := h.heps.2
  have hD := h.denom_pos
  have hpos : 0 < P.gamma0 / (2 * (1 + P.Gbar ^ 2 / P.m0)) := lt_trans h.eps_pos h2
  rwa [div_pos_iff_of_pos_right (by positivity)] at hpos

theorem SCond : P.SCond := P.SCond_of_EpsAdm h.hlam h.heps

/-- `A_V ≥ γ₀/2` (marge explicite du manuscrit). -/
theorem AV_ge_half : P.gamma0 / 2 ≤ P.AV := by
  have hD := h.denom_pos
  have h2 := h.heps.2
  rw [lt_div_iff₀ (by positivity)] at h2
  unfold EnergyParams.AV; nlinarith

theorem AV_pos : 0 < P.AV := lt_of_lt_of_le (by linarith [h.gamma0_pos]) h.AV_ge_half

theorem AH_pos : 0 < P.AH := by
  have hm0 := h.m0_pos
  have h1 := h.heps.1
  rw [div_lt_iff₀ (by positivity)] at h1
  unfold EnergyParams.AH; nlinarith

/-- **E-B-ε** : `ε < √m₀/2`, conséquence de la borne supérieure de l'intervalle, puisque
`0 < γ₀ ≤ Γ̄`. La clause correspondante du manuscrit est redondante. -/
theorem eps_lt_sqrt : P.eps < √P.m0 / 2 := by
  have hm0 := h.m0_pos
  have hg0 := h.gamma0_pos
  have hG : P.gamma0 ≤ P.Gbar := P.gamma0_le_Gbar h.hgamma1 h.htaubar
  have hs : 0 < √P.m0 := Real.sqrt_pos.2 hm0
  have hsq : √P.m0 ^ 2 = P.m0 := Real.sq_sqrt hm0.le
  have hD := h.denom_pos
  have h1 : P.gamma0 / (2 * (1 + P.Gbar ^ 2 / P.m0)) ≤ √P.m0 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 1 + P.Gbar ^ 2 / P.m0 = (P.m0 + P.Gbar ^ 2) / P.m0 := by field_simp
    rw [this]
    have hG2 : P.gamma0 ^ 2 ≤ P.Gbar ^ 2 := by nlinarith
    rw [show P.gamma0 * 2 = 2 * P.gamma0 by ring, show √P.m0 * (2 * ((P.m0 + P.Gbar ^ 2) / P.m0))
      = 2 * √P.m0 * (P.m0 + P.Gbar ^ 2) / P.m0 by ring, le_div_iff₀ hm0]
    nlinarith [sq_nonneg (√P.m0 - P.gamma0), mul_pos hs hg0]
  linarith [h.heps.2]

theorem cminus_pos : 0 < P.cminus := by
  have hs : 0 < √P.m0 := Real.sqrt_pos.2 h.m0_pos
  have he := h.eps_lt_sqrt
  unfold EnergyParams.cminus
  have : 2 * P.eps / √P.m0 < 1 := by rw [div_lt_one hs]; linarith
  linarith

theorem cminus_le_one : P.cminus ≤ 1 := by
  have : 0 ≤ 2 * P.eps / √P.m0 := by have := h.eps_pos; positivity
  unfold EnergyParams.cminus; linarith

theorem one_le_cplus : 1 ≤ P.cplus := by
  have : 0 ≤ 2 * P.eps / √P.m0 := by have := h.eps_pos; positivity
  unfold EnergyParams.cplus; linarith

theorem cplus_pos : 0 < P.cplus := lt_of_lt_of_le one_pos h.one_le_cplus

theorem d0_pos : 0 < P.d0 := lt_min h.AV_pos h.AH_pos

theorem a_pos : 0 < P.a := by
  have := h.d0_pos; have := h.cplus_pos
  unfold EnergyParams.a; positivity

theorem b_nonneg : 0 ≤ P.b := by
  have := h.AV_pos; have := h.AH_pos
  unfold EnergyParams.b; positivity

theorem q_nonneg : 0 ≤ P.q := by
  have := h.cminus_pos; have := h.m0_pos
  unfold EnergyParams.q; positivity

theorem one_le_rJ : 1 ≤ P.rJ := by
  unfold EnergyParams.rJ
  exact one_le_pow₀ (by linarith [h.q_nonneg])

theorem rJ_pos : 0 < P.rJ := lt_of_lt_of_le one_pos h.one_le_rJ

theorem Rinf_nonneg : 0 ≤ P.Rinf := by
  have := h.b_nonneg; have := h.a_pos
  unfold EnergyParams.Rinf; positivity

theorem Rhat_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ P.Rhat R := by
  have := h.rJ_pos; have := h.Rinf_nonneg
  unfold EnergyParams.Rhat; positivity

theorem le_Rhat {R : ℝ} (hR : 0 ≤ R) : R ≤ P.Rhat R := by
  have h1 := h.one_le_rJ; have h2 := h.Rinf_nonneg
  unfold EnergyParams.Rhat; nlinarith

end EnergyHyp

namespace EnergyParams

variable {N d : ℕ} (P : EnergyParams N d)

theorem nu_nonneg (hk1 : 0 ≤ P.kappa1) (hk2 : 0 ≤ P.kappa2) (K : ℝ) : 0 ≤ P.nu K := by
  unfold nu; positivity

/-- Avec `ν(K) > 0`, la fenêtre `T = δ(K)` réalise exactement `T ν(K) = (1-r_P)Θ`. -/
theorem delta_mul_nu {K : ℝ} (hnu : 0 < P.nu K) : P.delta K * P.nu K = (1 - P.rP) * P.Theta := by
  unfold delta; field_simp

theorem delta_pos {K : ℝ} (hnu : 0 < P.nu K) (hrP : P.rP < 1) (hTheta : 0 < P.Theta) :
    0 < P.delta K := by
  unfold delta
  exact div_pos (mul_pos (by linarith) hTheta) hnu

/-- **PD-B-ν** : si `ν(R̂) > 0`, la forme du manuscrit corrigée (`ZRsharp`) donne la forme à
fenêtre finie (`ZRwin`) avec `T = δ(R̂)`. -/
theorem ZRwin_of_ZRsharp {R : ℝ} (hnu : 0 < P.nu (P.Rhat R)) (hrP : P.rP < 1)
    (hTheta : 0 < P.Theta) (h : P.ZRsharp R) : P.ZRwin R (P.delta (P.Rhat R)) :=
  ⟨P.delta_pos hnu hrP hTheta, (P.delta_mul_nu hnu).le, h.1, h.2⟩

/-- La seconde clause de `(Z_R^♯)`, sous la forme `r_J b/a ≤ R` utilisée par `window_step`. -/
theorem two_rJ_Rinf_eq (ha : 0 < P.a) : 2 * P.rJ * P.Rinf = P.rJ * (P.b / P.a) := by
  unfold Rinf; field_simp

end EnergyParams

/-! ## Enrichissement E-B-c± (séparé)

Constante d'équivalence plus fine `1 ± ε/√m₀`. Les constantes `c±` du manuscrit sont conservées
ci-dessus et restent valides. -/

section Sharp

/-- **E-B-c±** : `|X| ≤ h v` et `v²/2 + m₀h²/2 ≤ E` donnent `(1-ε/√m₀)E ≤ E+εX ≤ (1+ε/√m₀)E`. -/
theorem equiv_bounds_sharp {m0 ε E h v X : ℝ} (hm0 : 0 < m0) (hε : 0 ≤ ε)
    (hE : v ^ 2 / 2 + m0 / 2 * h ^ 2 ≤ E) (hX : |X| ≤ h * v) :
    (1 - ε / √m0) * E ≤ E + ε * X ∧ E + ε * X ≤ (1 + ε / √m0) * E := by
  have hs : 0 < √m0 := Real.sqrt_pos.2 hm0
  have hsq : √m0 ^ 2 = m0 := Real.sq_sqrt hm0.le
  have key : √m0 * (h * v) ≤ E := by nlinarith [sq_nonneg (√m0 * h - v)]
  have hXb : |X| * √m0 ≤ E := by nlinarith [abs_nonneg X]
  have h1 : ε * |X| ≤ ε / √m0 * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]; nlinarith
  constructor
  · nlinarith [neg_abs_le X, abs_nonneg X]
  · nlinarith [le_abs_self X]

/-- **E-B-saut** (scalaire) : borne non uniforme `Δℒ ≤ (1-r)ε²h²/(2(1+r))`, que le manuscrit
mentionne (« la borne plus précise conserve le facteur `(1-r_V)/(1+r_V)` »). -/
theorem jump_increment_sharp {r ε h v X : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hε : 0 ≤ ε)
    (hX : -X ≤ h * v) :
    -(1 / 2) * (1 - r) * (1 + r) * v ^ 2 - ε * (1 - r) * X
      ≤ (1 - r) / (2 * (1 + r)) * ε ^ 2 * h ^ 2 := by
  have hpos : 0 < 1 + r := by linarith
  have h1r : 0 ≤ 1 - r := by linarith
  have h1 : -(ε * (1 - r) * X) ≤ ε * (1 - r) * (h * v) := by
    have : 0 ≤ ε * (1 - r) := mul_nonneg hε h1r
    nlinarith
  have e : (1 - r) / (2 * (1 + r)) * ε ^ 2 * h ^ 2
      = (1 - r) * (ε * h) ^ 2 / (2 * (1 + r)) := by ring
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg h1r (sq_nonneg ((1 + r) * v - ε * h))]

end Sharp

end IWS.AnnexB
