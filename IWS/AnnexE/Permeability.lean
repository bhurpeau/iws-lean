import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Annexe E, E1 : l'interface R1 (perméabilité dynamique)

Annexe E, § « Interface R1 » (`annexe-r1-*`, `IWS_ANNEXE_E.tex`, l. 48–478, tag
`iws-notations-v1.0`). L'écriture continue `g w` dans la trace du receveur est filtrée par une
perméabilité `q ∈ [0, 1]` :

  `q̇ = ρ (1 - q) - η q g w`,  `ρ > 0`, `η > 0`, `g ≥ 0`, `w = tanh(x_A) > 0`,

et l'écriture effective devient `q(t) g w`.

Le sous-système `q` est **autonome** et **linéaire** : il ne dépend pas de l'état du receveur.
Ce module ne traite que ce sous-système et le couplage effectif qu'il produit. Le transport
**dynamique** des seuils de D par le système couplé (E1b) n'est pas abordé ici : le transport
formalisé est le transport **quasi-statique**, défini par `g_eff^∞(g) = g⋆⁰`.

## Résultats

* `hasDerivAt_qSol`, `qSol_zero`, `isSolution_qSol`, `eqOn_qSol_of_isSolution` : solution
  exacte, existence et unicité sur `[0, ∞)` (`annexe-r1-solution`).
* `qSol_mem_Icc`, `mem_Icc_of_isSolution` : invariance de `[0, 1]`.
* `field_eq_zero_iff`, `abs_qSol_sub_qInf`, `tendsto_qSol`, `abs_sub_qInf_of_isSolution` :
  équilibre unique `q∞`, convergence exponentielle globale au taux `a_R = 1/t_R`.
* `gEffInf_eq`, `hasDerivAt_gEffInf`, `strictMonoOn_gEffInf`, `gEffInf_lt_cap`,
  `tendsto_gEffInf_cap` : couplage effectif asymptotique, croissance stricte, plafond strict
  `ρ/(η w)` jamais atteint (`annexe-r1-couplage-effectif`).
* `gEffInf_transported`, `gEffInf_eq_iff_eq_transported`, `gEffInf_lt_iff_lt_transported` :
  transport quasi-statique d'un seuil (`prop:E-transport-seuil-R1`, cas accessible).
* `gEffInf_lt_of_cap_le`, `inaccessible_limit_case` : inaccessibilité, y compris le cas limite
  `ρ/(η w) = g⋆⁰` (`prop:E-transport-seuil-R1`, cas inaccessible) ; `protection_resistant`
  (`annexe-r1-protection`).
* `excess_eq`, `excess_pos_iff`, `pos_of_qInf_lt`, `excess_pos`, `integral_excess` : fenêtre
  initiale d'ouverture (`annexe-r1-fenetre-initiale`).
* `noHysteresis` : équilibre unique et globalement attractif du sous-système `q`
  (`annexe-r1-absence-hysteresis`).

Aucune valeur numérique du manuscrit (`ρ = 0,05`, `0,0510`, `0,0913`, `0,0863`, …) n'est
formalisée.
-/

open Real Set Filter Topology MeasureTheory

namespace IWS.AnnexE

/-- Paramètres de la loi de perméabilité R1 : taux de réouverture `ρ`, taux de fermeture `η`, et
amplitude `w = tanh(x_A)` du système source. -/
structure R1Params where
  /-- Taux de réouverture de l'interface. -/
  ρ : ℝ
  /-- Taux de fermeture sous exposition. -/
  η : ℝ
  /-- Amplitude `w = tanh(x_A)` du système source. -/
  w : ℝ

/-- Hypothèses du manuscrit (l. 61–67) : `ρ > 0`, `η > 0`, et `w = tanh(x_A) > 0` (puits
positif du système source). L'hypothèse `g ≥ 0` est portée par chaque énoncé. -/
structure R1Params.Hyp (P : R1Params) : Prop where
  ρ_pos : 0 < P.ρ
  η_pos : 0 < P.η
  w_pos : 0 < P.w

namespace R1Params

variable (P : R1Params)

/-- Le champ de perméabilité : `q̇ = ρ (1 - q) - η q g w`. -/
def field (g q : ℝ) : ℝ := P.ρ * (1 - q) - P.η * q * g * P.w

/-- Le taux de relaxation `a_R(g) = ρ + η g w`. -/
def aR (g : ℝ) : ℝ := P.ρ + P.η * g * P.w

/-- L'équilibre `q∞(g) = ρ / (ρ + η g w)`. -/
noncomputable def qInf (g : ℝ) : ℝ := P.ρ / P.aR g

/-- Le temps caractéristique `t_R(g) = 1 / (ρ + η g w)`. -/
noncomputable def tR (g : ℝ) : ℝ := 1 / P.aR g

/-- La solution exacte `q(t) = q∞ + (q₀ - q∞) e^{-a_R t}`. -/
noncomputable def qSol (g q₀ t : ℝ) : ℝ := P.qInf g + (q₀ - P.qInf g) * exp (-P.aR g * t)

/-- Le couplage effectif `g_eff(t; g) = g q(t)` le long de la solution issue de `q₀`. -/
noncomputable def gEff (g q₀ t : ℝ) : ℝ := g * P.qSol g q₀ t

/-- Le couplage effectif asymptotique `g_eff^∞(g) = g q∞(g)`. -/
noncomputable def gEffInf (g : ℝ) : ℝ := g * P.qInf g

/-- Le plafond `ρ / (η w)`. -/
noncomputable def cap : ℝ := P.ρ / (P.η * P.w)

/-- Le seuil transporté `g⋆^{R1} = ρ g⋆⁰ / (ρ - η w g⋆⁰)`. -/
noncomputable def transported (gs : ℝ) : ℝ := P.ρ * gs / (P.ρ - P.η * P.w * gs)

/-- `q` est solution de l'équation de perméabilité sur `[0, ∞)`, avec dérivée à droite en `0`. -/
def IsSolution (g : ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt q (P.field g (q t)) (Ici 0) t

variable {P}

/-! ## Taux, équilibre et forme linéaire du champ -/

theorem aR_pos (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : 0 < P.aR g := by
  unfold aR
  have := mul_nonneg (mul_nonneg hP.η_pos.le hg) hP.w_pos.le
  linarith [hP.ρ_pos]

theorem tR_pos (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : 0 < P.tR g :=
  one_div_pos.2 (aR_pos hP hg)

/-- `e^{-a_R t} = e^{-t / t_R}` : `t_R` est le temps caractéristique de la relaxation. -/
theorem exp_neg_aR_mul (g t : ℝ) : exp (-P.aR g * t) = exp (-t / P.tR g) := by
  unfold tR
  congr 1
  rw [div_div_eq_mul_div, div_one]
  ring

/-- Forme linéaire du champ : `q̇ = ρ - a_R q`. -/
theorem field_eq (g q : ℝ) : P.field g q = P.ρ - P.aR g * q := by
  unfold field aR
  ring

theorem field_sub_field (g q q' : ℝ) : P.field g q - P.field g q' = -P.aR g * (q - q') := by
  rw [field_eq, field_eq]
  ring

theorem qInf_pos (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : 0 < P.qInf g :=
  div_pos hP.ρ_pos (aR_pos hP hg)

theorem qInf_le_one (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : P.qInf g ≤ 1 := by
  rw [qInf, div_le_one (aR_pos hP hg)]
  unfold aR
  have := mul_nonneg (mul_nonneg hP.η_pos.le hg) hP.w_pos.le
  linarith

theorem qInf_zero (hP : P.Hyp) : P.qInf 0 = 1 := by
  simp [qInf, aR, hP.ρ_pos.ne']

/-- `q∞(g) < 1` si et seulement si `g > 0`. -/
theorem qInf_lt_one_iff (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : P.qInf g < 1 ↔ 0 < g := by
  rw [qInf, div_lt_one (aR_pos hP hg)]
  unfold aR
  constructor
  · intro h
    rcases hg.lt_or_eq with h' | h'
    · exact h'
    · subst h'
      simp at h
  · intro h
    have := mul_pos (mul_pos hP.η_pos h) hP.w_pos
    linarith

/-- **Équilibre unique** : pour `g ≥ 0`, `q∞(g)` est l'unique zéro du champ. -/
theorem field_eq_zero_iff (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) (q : ℝ) :
    P.field g q = 0 ↔ q = P.qInf g := by
  have ha := (aR_pos hP hg).ne'
  rw [field_eq, qInf, eq_div_iff ha]
  constructor <;> intro h <;> linarith [mul_comm (P.aR g) q]

/-! ## Solution exacte, existence et unicité -/

theorem qSol_zero (g q₀ : ℝ) : P.qSol g q₀ 0 = q₀ := by
  simp [qSol]

/-- La solution exacte vérifie l'équation de perméabilité en tout temps. -/
theorem hasDerivAt_qSol (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) (q₀ t : ℝ) :
    HasDerivAt (P.qSol g q₀) (P.field g (P.qSol g q₀ t)) t := by
  have ha := (aR_pos hP hg).ne'
  have h1 : HasDerivAt (fun s => -P.aR g * s) (-P.aR g) t := by
    simpa using (hasDerivAt_id' t).const_mul (-P.aR g)
  have h2 := (h1.exp.const_mul (q₀ - P.qInf g)).const_add (P.qInf g)
  refine h2.congr_deriv ?_
  rw [field_eq, qSol, qInf]
  field_simp
  ring

/-- **Existence** : la solution exacte est solution sur `[0, ∞)`. -/
theorem isSolution_qSol (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) (q₀ : ℝ) :
    P.IsSolution g (P.qSol g q₀) :=
  fun t _ => (hasDerivAt_qSol hP hg q₀ t).hasDerivWithinAt

/-- **Unicité** : toute solution sur `[0, ∞)` coïncide avec la solution exacte de même
condition initiale. -/
theorem eqOn_qSol_of_isSolution (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) {q : ℝ → ℝ}
    (hq : P.IsSolution g q) : EqOn q (P.qSol g (q 0)) (Ici 0) := by
  set d : ℝ → ℝ := fun t => (q t - P.qSol g (q 0) t) * exp (P.aR g * t) with hd
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt d 0 (Ici t) t := by
    intro t ht
    have hq' := (hq t ht).mono (Ici_subset_Ici.2 ht)
    have hs := (hasDerivAt_qSol hP hg (q 0) t).hasDerivWithinAt (s := Ici t)
    have he : HasDerivAt (fun x => exp (P.aR g * x)) (exp (P.aR g * t) * (P.aR g * 1)) t :=
      ((hasDerivAt_id' t).const_mul (P.aR g)).exp
    refine ((hq'.sub hs).mul he.hasDerivWithinAt).congr_deriv ?_
    have := field_sub_field (P := P) g (q t) (P.qSol g (q 0) t)
    simp only [Pi.sub_apply]
    linear_combination exp (P.aR g * t) * this
  have hcont : ContinuousOn d (Ici 0) := by
    intro t ht
    have hq' := (hq t ht).continuousWithinAt
    have hs := (hasDerivAt_qSol hP hg (q 0) t).continuousAt.continuousWithinAt (s := Ici 0)
    exact (hq'.sub hs).mul (by fun_prop)
  intro t ht
  have hconst := constant_of_has_deriv_right_zero (hcont.mono Icc_subset_Ici_self)
    (fun x hx => hderiv x hx.1) t ⟨ht, le_rfl⟩
  have h0 : d 0 = 0 := by simp [hd, qSol_zero]
  rw [h0] at hconst
  have := (mul_eq_zero.1 hconst).resolve_right (exp_pos _).ne'
  exact sub_eq_zero.1 this

/-! ## Invariance de `[0, 1]` -/

theorem qSol_eq_convex (g q₀ t : ℝ) :
    P.qSol g q₀ t = P.qInf g * (1 - exp (-P.aR g * t)) + q₀ * exp (-P.aR g * t) := by
  unfold qSol
  ring

theorem exp_neg_aR_mul_le_one (hP : P.Hyp) {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) :
    exp (-P.aR g * t) ≤ 1 := by
  rw [← exp_zero]
  exact exp_le_exp.2 (by nlinarith [aR_pos hP hg])

/-- **Invariance de `[0, 1]`** : si `q₀ ∈ [0, 1]`, alors `q(t) ∈ [0, 1]` pour tout `t ≥ 0`. -/
theorem qSol_mem_Icc (hP : P.Hyp) {g q₀ t : ℝ} (hg : 0 ≤ g) (hq₀ : q₀ ∈ Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) : P.qSol g q₀ t ∈ Icc (0 : ℝ) 1 := by
  rw [qSol_eq_convex]
  have he := exp_pos (-P.aR g * t)
  have he1 := exp_neg_aR_mul_le_one hP hg ht
  have hi := qInf_pos hP hg
  have hi1 := qInf_le_one hP hg
  constructor
  · exact add_nonneg (mul_nonneg hi.le (by linarith)) (mul_nonneg hq₀.1 he.le)
  · nlinarith [mul_le_mul_of_nonneg_right hi1 (sub_nonneg.2 he1),
      mul_le_mul_of_nonneg_right hq₀.2 he.le]

/-- Invariance de `[0, 1]` pour toute solution. -/
theorem mem_Icc_of_isSolution (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) {q : ℝ → ℝ}
    (hq : P.IsSolution g q) (hq₀ : q 0 ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    q t ∈ Icc (0 : ℝ) 1 := by
  rw [eqOn_qSol_of_isSolution hP hg hq (mem_Ici.2 ht)]
  exact qSol_mem_Icc hP hg hq₀ ht

/-! ## Convergence exponentielle globale -/

theorem qSol_sub_qInf (g q₀ t : ℝ) :
    P.qSol g q₀ t - P.qInf g = (q₀ - P.qInf g) * exp (-P.aR g * t) := by
  unfold qSol
  ring

/-- Écart exact à l'équilibre : `|q(t) - q∞| = |q₀ - q∞| e^{-a_R t}`, pour tout `q₀` réel. -/
theorem abs_qSol_sub_qInf (g q₀ t : ℝ) :
    |P.qSol g q₀ t - P.qInf g| = |q₀ - P.qInf g| * exp (-P.aR g * t) := by
  rw [qSol_sub_qInf, abs_mul, abs_of_pos (exp_pos _)]

theorem tendsto_exp_neg_aR_mul (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) :
    Tendsto (fun t => exp (-P.aR g * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => P.aR g * t) atTop atTop :=
    Tendsto.const_mul_atTop (aR_pos hP hg) tendsto_id
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr (fun t => ?_)
  simp [Function.comp, neg_mul]

/-- **Convergence globale** : toute solution exacte tend vers `q∞(g)`. -/
theorem tendsto_qSol (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) (q₀ : ℝ) :
    Tendsto (P.qSol g q₀) atTop (𝓝 (P.qInf g)) := by
  have := ((tendsto_exp_neg_aR_mul hP hg).const_mul (q₀ - P.qInf g)).const_add (P.qInf g)
  rw [mul_zero, add_zero] at this
  exact this

/-- **Stabilité exponentielle globale** : toute solution sur `[0, ∞)` vérifie
`|q(t) - q∞| = |q(0) - q∞| e^{-a_R t}`. -/
theorem abs_sub_qInf_of_isSolution (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) {q : ℝ → ℝ}
    (hq : P.IsSolution g q) {t : ℝ} (ht : 0 ≤ t) :
    |q t - P.qInf g| = |q 0 - P.qInf g| * exp (-P.aR g * t) := by
  rw [eqOn_qSol_of_isSolution hP hg hq (mem_Ici.2 ht), abs_qSol_sub_qInf]

theorem tendsto_of_isSolution (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) {q : ℝ → ℝ}
    (hq : P.IsSolution g q) : Tendsto q atTop (𝓝 (P.qInf g)) := by
  refine (tendsto_qSol hP hg (q 0)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (eqOn_qSol_of_isSolution hP hg hq (mem_Ici.2 ht)).symm

/-! ## Couplage effectif asymptotique -/

/-- `g_eff^∞(g) = ρ g / (ρ + η w g)`. -/
theorem gEffInf_eq (g : ℝ) : P.gEffInf g = P.ρ * g / (P.ρ + P.η * P.w * g) := by
  unfold gEffInf qInf aR
  rw [show P.η * g * P.w = P.η * P.w * g by ring]
  ring

theorem gEffInf_nonneg (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : 0 ≤ P.gEffInf g :=
  mul_nonneg hg (qInf_pos hP hg).le

theorem denom_pos (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : 0 < P.ρ + P.η * P.w * g := by
  have := mul_nonneg (mul_pos hP.η_pos hP.w_pos).le hg
  linarith [hP.ρ_pos]

/-- Dérivée : `d/dg g_eff^∞(g) = ρ² / (ρ + η g w)²`. -/
theorem hasDerivAt_gEffInf (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) :
    HasDerivAt P.gEffInf (P.ρ ^ 2 / (P.ρ + P.η * P.w * g) ^ 2) g := by
  have hd := (denom_pos hP hg).ne'
  have h1 : HasDerivAt (fun x => P.ρ * x) P.ρ g := by
    simpa using (hasDerivAt_id' g).const_mul P.ρ
  have h2 : HasDerivAt (fun x => P.ρ + P.η * P.w * x) (P.η * P.w) g := by
    simpa using ((hasDerivAt_id' g).const_mul (P.η * P.w)).const_add P.ρ
  have h3 := h1.div h2 hd
  rw [show P.gEffInf = fun x => P.ρ * x / (P.ρ + P.η * P.w * x) from funext gEffInf_eq]
  refine h3.congr_deriv ?_
  field_simp
  ring

/-- **Croissance stricte** de `g_eff^∞` sur `[0, ∞)`. -/
theorem strictMonoOn_gEffInf (hP : P.Hyp) : StrictMonoOn P.gEffInf (Ici 0) := by
  intro a ha b hb hab
  rw [gEffInf_eq, gEffInf_eq, div_lt_div_iff₀ (denom_pos hP ha) (denom_pos hP hb)]
  have hρ := hP.ρ_pos
  nlinarith [mul_pos (mul_pos hρ hρ) (sub_pos.2 hab)]

/-- **Plafond strict** : `g_eff^∞(g) < ρ / (η w)` pour tout `g ≥ 0`. -/
theorem gEffInf_lt_cap (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : P.gEffInf g < P.cap := by
  have hηw := mul_pos hP.η_pos hP.w_pos
  rw [gEffInf_eq, cap, div_lt_div_iff₀ (denom_pos hP hg) hηw]
  have hρ := hP.ρ_pos
  nlinarith [mul_pos hρ hρ]

/-- Le plafond est la limite de `g_eff^∞` en `+∞`. -/
theorem tendsto_gEffInf_cap (hP : P.Hyp) : Tendsto P.gEffInf atTop (𝓝 P.cap) := by
  have hηw := mul_pos hP.η_pos hP.w_pos
  have h1 : Tendsto (fun g : ℝ => P.ρ * g⁻¹ + P.η * P.w) atTop (𝓝 (P.ρ * 0 + P.η * P.w)) :=
    (tendsto_inv_atTop_zero.const_mul P.ρ).add_const _
  rw [mul_zero, zero_add] at h1
  have h2 := (tendsto_const_nhds (x := P.ρ)).div h1 hηw.ne'
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with g hg
  simp only [Pi.div_apply]
  rw [gEffInf_eq]
  have := hg.ne'
  field_simp

/-! ## Transport quasi-statique d'un seuil (`prop:E-transport-seuil-R1`) -/

/-- La condition d'accessibilité `ρ / (η w) > g⋆⁰` équivaut à `ρ > η w g⋆⁰`. -/
theorem lt_cap_iff (hP : P.Hyp) (gs : ℝ) : gs < P.cap ↔ P.η * P.w * gs < P.ρ := by
  have hηw := mul_pos hP.η_pos hP.w_pos
  rw [cap, lt_div_iff₀ hηw, mul_comm]

theorem transported_pos (hP : P.Hyp) {gs : ℝ} (hgs : 0 < gs) (hc : gs < P.cap) :
    0 < P.transported gs := by
  have := (lt_cap_iff hP gs).1 hc
  exact div_pos (mul_pos hP.ρ_pos hgs) (by linarith)

/-- Le seuil transporté est strictement supérieur au seuil continu. -/
theorem lt_transported (hP : P.Hyp) {gs : ℝ} (hgs : 0 < gs) (hc : gs < P.cap) :
    gs < P.transported gs := by
  have hD : 0 < P.ρ - P.η * P.w * gs := by linarith [(lt_cap_iff hP gs).1 hc]
  rw [transported, lt_div_iff₀ hD]
  have := mul_pos (mul_pos (mul_pos hP.η_pos hP.w_pos) hgs) hgs
  nlinarith

/-- **Transport** : `g_eff^∞(g⋆^{R1}) = g⋆⁰` lorsque `ρ / (η w) > g⋆⁰`. -/
theorem gEffInf_transported (hP : P.Hyp) {gs : ℝ} (hgs : 0 < gs) (hc : gs < P.cap) :
    P.gEffInf (P.transported gs) = gs := by
  have hD : 0 < P.ρ - P.η * P.w * gs := by linarith [(lt_cap_iff hP gs).1 hc]
  have hD' := hD.ne'
  have hD'' : P.ρ - gs * P.η * P.w ≠ 0 := by
    rw [show gs * P.η * P.w = P.η * P.w * gs by ring]; exact hD'
  have hden := denom_pos hP (transported_pos hP hgs hc).le
  rw [gEffInf_eq, div_eq_iff hden.ne']
  unfold transported
  field_simp
  ring

/-- **Unicité du seuil transporté** : sur `g ≥ 0`, `g_eff^∞(g) = g⋆⁰` si et seulement si
`g = g⋆^{R1}`. -/
theorem gEffInf_eq_iff_eq_transported (hP : P.Hyp) {gs g : ℝ} (hgs : 0 < gs)
    (hc : gs < P.cap) (hg : 0 ≤ g) : P.gEffInf g = gs ↔ g = P.transported gs := by
  constructor
  · intro h
    refine (strictMonoOn_gEffInf hP).injOn hg (transported_pos hP hgs hc).le ?_
    rw [h, gEffInf_transported hP hgs hc]
  · rintro rfl
    exact gEffInf_transported hP hgs hc

/-- **Ordre quasi-statique** : sur `g ≥ 0`, le couplage soutenu reste sous `g⋆⁰` si et seulement
si `g < g⋆^{R1}`. -/
theorem gEffInf_lt_iff_lt_transported (hP : P.Hyp) {gs g : ℝ} (hgs : 0 < gs)
    (hc : gs < P.cap) (hg : 0 ≤ g) : P.gEffInf g < gs ↔ g < P.transported gs := by
  conv_lhs => rw [← gEffInf_transported hP hgs hc]
  exact (strictMonoOn_gEffInf hP).lt_iff_lt hg (transported_pos hP hgs hc).le

/-- **Inaccessibilité** : si `ρ / (η w) ≤ g⋆⁰`, aucun `g ≥ 0` fini n'atteint `g⋆⁰` en régime
soutenu. -/
theorem gEffInf_lt_of_cap_le (hP : P.Hyp) {gs g : ℝ} (hc : P.cap ≤ gs) (hg : 0 ≤ g) :
    P.gEffInf g < gs :=
  (gEffInf_lt_cap hP hg).trans_le hc

/-- La condition d'inaccessibilité `ρ / (η w) ≤ g⋆⁰` équivaut à `ρ ≤ η w g⋆⁰`. -/
theorem cap_le_iff (hP : P.Hyp) (gs : ℝ) : P.cap ≤ gs ↔ P.ρ ≤ P.η * P.w * gs := by
  rw [← not_lt, lt_cap_iff hP, not_lt]

/-- **Cas limite** `ρ / (η w) = g⋆⁰` : le seuil n'est atteint pour aucun `g` fini, et il n'est
approché qu'à la limite `g → ∞`. -/
theorem inaccessible_limit_case (hP : P.Hyp) {gs : ℝ} (hc : P.cap = gs) :
    (∀ g, 0 ≤ g → P.gEffInf g < gs) ∧ Tendsto P.gEffInf atTop (𝓝 gs) :=
  ⟨fun _ hg => gEffInf_lt_of_cap_le hP hc.le hg, hc ▸ tendsto_gEffInf_cap hP⟩

/-- **Protection de la branche résistante** (`annexe-r1-protection`) : si
`g_c⁰ < ρ / (η w) ≤ g_H⁰`, le seuil transcritique est transporté en un unique seuil fini, tandis
que le seuil de Hopf reste inaccessible en régime soutenu. Les seuils `g_c⁰`, `g_H⁰` sont ici
des paramètres réels quelconques ; leurs valeurs numériques ne sont pas formalisées. -/
theorem protection_resistant (hP : P.Hyp) {gc gH : ℝ} (hgc : 0 < gc) (h1 : gc < P.cap)
    (h2 : P.cap ≤ gH) :
    (∃! g, 0 ≤ g ∧ P.gEffInf g = gc) ∧ ∀ g, 0 ≤ g → P.gEffInf g < gH := by
  refine ⟨⟨P.transported gc, ⟨(transported_pos hP hgc h1).le, gEffInf_transported hP hgc h1⟩,
    fun g hg => (gEffInf_eq_iff_eq_transported hP hgc h1 hg.1).1 hg.2⟩,
    fun g hg => gEffInf_lt_of_cap_le hP h2 hg⟩

/-! ## Fenêtre initiale d'ouverture -/

/-- Excès transmis : `g_eff(t; g) - g_eff^∞(g) = g (q₀ - q∞) e^{-a_R t}`. -/
theorem excess_eq (g q₀ t : ℝ) :
    P.gEff g q₀ t - P.gEffInf g = g * (q₀ - P.qInf g) * exp (-P.aR g * t) := by
  unfold gEff gEffInf qSol
  ring

/-- **Condition exacte de positivité** de l'excès, pour `g ≥ 0` et tout `t` : il est
strictement positif si et seulement si `g > 0` et `q₀ > q∞(g)`. -/
theorem excess_pos_iff {g : ℝ} (hg : 0 ≤ g) (q₀ t : ℝ) :
    0 < P.gEff g q₀ t - P.gEffInf g ↔ 0 < g ∧ P.qInf g < q₀ := by
  rw [excess_eq, mul_pos_iff_of_pos_right (exp_pos _), mul_pos_iff, sub_pos]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h.1 (not_lt.2 hg)
  · exact Or.inl

/-- Sous `q₀ ≤ 1` (l. 86–90), l'hypothèse `q₀ > q∞(g)` entraîne `g > 0`. -/
theorem pos_of_qInf_lt (hP : P.Hyp) {g q₀ : ℝ} (hg : 0 ≤ g) (hq₀ : q₀ ≤ 1)
    (h : P.qInf g < q₀) : 0 < g := by
  rcases hg.lt_or_eq with h' | h'
  · exact h'
  · subst h'
    rw [qInf_zero hP] at h
    linarith

/-- **Fenêtre initiale** (forme du manuscrit) : si `q₀ ≤ 1` et `q₀ > q∞(g)`, alors
`g_eff(t; g) > g_eff^∞(g)` pour tout temps `t`. -/
theorem excess_pos (hP : P.Hyp) {g q₀ : ℝ} (hg : 0 ≤ g) (hq₀ : q₀ ≤ 1) (h : P.qInf g < q₀)
    (t : ℝ) : P.gEffInf g < P.gEff g q₀ t :=
  sub_pos.1 ((excess_pos_iff hg q₀ t).2 ⟨pos_of_qInf_lt hP hg hq₀ h, h⟩)

theorem integrableOn_excess (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) (q₀ : ℝ) :
    IntegrableOn (fun t => P.gEff g q₀ t - P.gEffInf g) (Ioi 0) := by
  simp_rw [excess_eq]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.2 (aR_pos hP hg)) 0).const_mul _

/-- **Intégrale de l'excès** : `∫₀^∞ (g_eff - g_eff^∞) dt = g (q₀ - q∞) / (ρ + η g w)`. -/
theorem integral_excess (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) (q₀ : ℝ) :
    ∫ t in Ioi 0, (P.gEff g q₀ t - P.gEffInf g) = g * (q₀ - P.qInf g) / P.aR g := by
  have ha := aR_pos hP hg
  simp_rw [excess_eq]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 ha) 0]
  field_simp
  simp

/-! ## Absence d'hystérésis propre (sous-système `q`) -/

/-- **Absence d'hystérésis propre** : pour chaque `g ≥ 0`, le sous-système `q` possède un
unique équilibre, vers lequel converge toute solution sur `[0, ∞)`. Aucune branche ouverte ni
fermée ne coexiste à `g` fixé. L'énoncé porte sur le **seul** sous-système `q` ; le receveur
forcé peut, lui, posséder des équilibres coexistants. -/
theorem noHysteresis (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) :
    ∃! qs : ℝ, P.field g qs = 0 ∧
      ∀ q : ℝ → ℝ, P.IsSolution g q → Tendsto q atTop (𝓝 qs) := by
  refine ⟨P.qInf g, ⟨(field_eq_zero_iff hP hg _).2 rfl,
    fun q hq => tendsto_of_isSolution hP hg hq⟩, fun qs hqs => ?_⟩
  exact (field_eq_zero_iff hP hg qs).1 hqs.1

end R1Params

end IWS.AnnexE
