import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Annexe E, E2a : l'interface événementielle R2 au repos

Annexe E, § « R2 : écriture événementielle » (`annexe-r2-modele` à `annexe-r2-retour-chi`,
`IWS_ANNEXE_E.tex`, l. 506–865, tag `iws-notations-v1.0`). Au repos exact du receveur
(`x = 0`, `v = 0`), la charge d'interface `χ` et la pression `p` vérifient, entre deux
événements,

  `χ̇ = g w - λ_χ χ`,   `ṗ = c_χ χ - κ₃ p`,   `c_χ = κ_χ √2`,

et un Kairos se produit lorsque `p` atteint le seuil `Θ`, avec les sauts `χ⁺ = (1 - r_χ) χ⁻`,
`p⁺ = r_P Θ`. Ce module traite le **flot entre deux événements**, le **premier passage** au
seuil et l'**application de retour** de la charge. La trace `θ` (E2b) et le cycle (E2c) ne
sont pas abordés.

## Résultats

* `chiSol`, `pSol`, `hasDerivAt_chiSol`, `hasDerivAt_pSol`, `pSol_of_ne`, `pSol_of_eq`,
  `isSolution_sol`, `eqOn_sol_of_isSolution` : solutions explicites dans les deux cas
  `κ₃ ≠ λ_χ` et `κ₃ = λ_χ`, existence et unicité sur `[0, ∞)`.
* `tendsto_chiSol`, `tendsto_pSol` : limites `χ∞ = g w/λ_χ`, `p∞ = c_χ χ∞/κ₃`.
* `chiSol_nonneg`, `pSol_nonneg`, `chiSol_le`, `chiSol_mem_Icc`, `jump_mem_Icc` : positivité, invariance
  de `[0, χ∞]` par le flot et par le saut.
* `pSol_le_bound` : majoration `p(t) ≤ e^{-κ₃t} p₀ + p∞ (1 - e^{-κ₃t})` sous `χ₀ ≤ χ∞`.
* `gK`, `pInf_eq_Theta_iff`, `Theta_lt_pInf_iff`, `pInf_le_Theta_iff` : caractérisation
  algébrique de `g_K`.
* `IsFirstPassage`, `exists_isFirstPassage`, `isFirstPassage_unique`,
  `pSol_lt_Theta_of_le_gK`, `not_isFirstPassage_of_le_gK`, `firstPassage`,
  `firstPassage_eq_some_iff`, `firstPassage_eq_none_iff` : premier passage (relationnel, puis
  fonctionnel à valeurs dans `Option ℝ`, l'absence étant `none`).
* `hasDerivAt_weightedSlope`, `monotoneOn_weightedSlope`,
  `exists_strictMonoOn_of_isFirstPassage`, `deriv_pos_of_isFirstPassage`,
  `Theta_lt_pSol_of_isFirstPassage`, `eq_of_pSol_eq_Theta` : unimodalité, passage transverse et
  absence de second passage sans saut.
* `pSol_le_add`, `dwell_bound`, `dwell_bound_post`, `le_dwell` : temps de séjour uniforme
  `Θ - p₀ ≤ c_χ χ∞ Δ`, sans division ; forme divisée sous `c_χ χ∞ > 0`.
* `returnMap`, `returnMap_eq_some`, `returnMap_isSome`, `returnMap_eq_none`,
  `returnMap_mem_Icc` : application de retour sur son domaine effectif.
* `exists_eventSequence` : répétition des premiers passages pour `g > g_K`, avec divergence des
  instants cumulés justifiée par le temps de séjour uniforme. Ce n'est pas une exécution
  hybride.

Aucune valeur numérique (`λ_χ = 0,2`, `κ₃ = 0,5`, `g_K = 0,03608`, …) n'est formalisée.
-/

open Real Set Filter Topology

namespace IWS.AnnexE

/-- Paramètres de l'interface R2 au repos : relaxation de la charge `λ_χ`, gain de pression
`κ_χ`, relaxation de la pression `κ₃`, seuil `Θ`, coefficients de saut `r_P` et `r_χ`, amplitude
source `w`. -/
structure R2Params where
  lc : ℝ
  κχ : ℝ
  κ₃ : ℝ
  Θ : ℝ
  rP : ℝ
  rχ : ℝ
  w : ℝ

/-- Hypothèses de positivité. Les contraintes sur `r_P` et `r_χ` sont des hypothèses
explicites des seuls énoncés qui les utilisent. -/
structure R2Params.Hyp (P : R2Params) : Prop where
  lc_pos : 0 < P.lc
  κχ_pos : 0 < P.κχ
  κ₃_pos : 0 < P.κ₃
  Θ_pos : 0 < P.Θ
  w_pos : 0 < P.w

namespace R2Params

variable (P : R2Params)

/-! ## Définitions -/

/-- `c_χ = κ_χ √2`. -/
noncomputable def cχ : ℝ := P.κχ * √2

/-- Charge asymptotique `χ∞(g) = g w / λ_χ`. -/
noncomputable def chiInf (g : ℝ) : ℝ := g * P.w / P.lc

/-- Pression asymptotique `p∞(g) = c_χ χ∞(g) / κ₃`. -/
noncomputable def pInf (g : ℝ) : ℝ := P.cχ * P.chiInf g / P.κ₃

/-- Le seuil `g_K = Θ κ₃ λ_χ / (κ_χ √2 w)`. -/
noncomputable def gK : ℝ := P.Θ * P.κ₃ * P.lc / (P.κχ * √2 * P.w)

/-- Le noyau de la pression : `(e^{-λ_χ t} - e^{-κ₃ t})/(κ₃ - λ_χ)` si `κ₃ ≠ λ_χ`, et sa limite
`t e^{-κ₃ t}` si `κ₃ = λ_χ`. -/
noncomputable def kern (t : ℝ) : ℝ :=
  if P.κ₃ = P.lc then t * exp (-P.κ₃ * t)
  else (exp (-P.lc * t) - exp (-P.κ₃ * t)) / (P.κ₃ - P.lc)

/-- La charge entre deux événements, issue de `χ₀`. -/
noncomputable def chiSol (g χ₀ t : ℝ) : ℝ := P.chiInf g + (χ₀ - P.chiInf g) * exp (-P.lc * t)

/-- La pression entre deux événements, issue de `(χ₀, p₀)`. -/
noncomputable def pSol (g χ₀ p₀ t : ℝ) : ℝ :=
  p₀ * exp (-P.κ₃ * t) + P.cχ * P.chiInf g / P.κ₃ * (1 - exp (-P.κ₃ * t)) +
    P.cχ * (χ₀ - P.chiInf g) * P.kern t

/-- Solution du système `(χ, p)` sur `[0, ∞)`. -/
def IsSolution (g : ℝ) (χ p : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt χ (g * P.w - P.lc * χ t) (Ici 0) t ∧
    HasDerivWithinAt p (P.cχ * χ t - P.κ₃ * p t) (Ici 0) t

/-! ## Premiers faits -/

theorem cχ_pos (hP : P.Hyp) : 0 < P.cχ :=
  mul_pos hP.κχ_pos (Real.sqrt_pos.2 (by norm_num))

theorem chiInf_nonneg (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : 0 ≤ P.chiInf g :=
  div_nonneg (mul_nonneg hg hP.w_pos.le) hP.lc_pos.le

theorem pInf_eq (hP : P.Hyp) (g : ℝ) :
    P.pInf g = P.κχ * √2 * g * P.w / (P.κ₃ * P.lc) := by
  have := hP.lc_pos.ne'
  have := hP.κ₃_pos.ne'
  unfold pInf chiInf cχ
  field_simp

theorem kern_of_ne {t : ℝ} (h : P.κ₃ ≠ P.lc) :
    P.kern t = (exp (-P.lc * t) - exp (-P.κ₃ * t)) / (P.κ₃ - P.lc) := by
  simp [kern, h]

theorem kern_of_eq {t : ℝ} (h : P.κ₃ = P.lc) : P.kern t = t * exp (-P.κ₃ * t) := by
  simp [kern, h]

theorem kern_zero : P.kern 0 = 0 := by
  unfold kern; split_ifs <;> simp

/-- `kern' = e^{-λ_χ t} - κ₃ kern`, dans les deux cas. -/
theorem hasDerivAt_kern (t : ℝ) :
    HasDerivAt P.kern (exp (-P.lc * t) - P.κ₃ * P.kern t) t := by
  have hl : HasDerivAt (fun s => exp (-P.lc * s)) (exp (-P.lc * t) * (-P.lc)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-P.lc)).exp
  have hk : HasDerivAt (fun s => exp (-P.κ₃ * s)) (exp (-P.κ₃ * t) * (-P.κ₃)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-P.κ₃)).exp
  by_cases h : P.κ₃ = P.lc
  · have hfun : P.kern = fun s => s * exp (-P.κ₃ * s) := funext fun s => P.kern_of_eq h
    rw [hfun]
    refine ((hasDerivAt_id' t).mul hk).congr_deriv ?_
    rw [h]
    ring
  · have hfun : P.kern = fun s => (exp (-P.lc * s) - exp (-P.κ₃ * s)) / (P.κ₃ - P.lc) :=
      funext fun s => P.kern_of_ne h
    have hne : P.κ₃ - P.lc ≠ 0 := sub_ne_zero.2 h
    rw [hfun]
    refine ((hl.sub hk).div_const _).congr_deriv ?_
    field_simp
    ring

/-! ## Solutions explicites, existence et unicité -/

theorem chiSol_zero (g χ₀ : ℝ) : P.chiSol g χ₀ 0 = χ₀ := by simp [chiSol]

theorem pSol_zero (g χ₀ p₀ : ℝ) : P.pSol g χ₀ p₀ 0 = p₀ := by simp [pSol, kern_zero]

theorem hasDerivAt_chiSol (hP : P.Hyp) (g χ₀ t : ℝ) :
    HasDerivAt (P.chiSol g χ₀) (g * P.w - P.lc * P.chiSol g χ₀ t) t := by
  have hl : HasDerivAt (fun s => exp (-P.lc * s)) (exp (-P.lc * t) * (-P.lc)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-P.lc)).exp
  refine ((hl.const_mul (χ₀ - P.chiInf g)).const_add (P.chiInf g)).congr_deriv ?_
  have := hP.lc_pos.ne'
  unfold chiSol chiInf
  field_simp
  ring

theorem hasDerivAt_pSol (hP : P.Hyp) (g χ₀ p₀ t : ℝ) :
    HasDerivAt (P.pSol g χ₀ p₀)
      (P.cχ * P.chiSol g χ₀ t - P.κ₃ * P.pSol g χ₀ p₀ t) t := by
  have hk : HasDerivAt (fun s => exp (-P.κ₃ * s)) (exp (-P.κ₃ * t) * (-P.κ₃)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-P.κ₃)).exp
  have h := ((hk.const_mul p₀).add ((hk.const_sub 1).const_mul
    (P.cχ * P.chiInf g / P.κ₃))).add ((P.hasDerivAt_kern t).const_mul (P.cχ * (χ₀ - P.chiInf g)))
  refine h.congr_deriv ?_
  have := hP.κ₃_pos.ne'
  unfold pSol chiSol
  field_simp
  ring

/-- **Forme explicite, cas générique `κ₃ ≠ λ_χ`** (l. 669–705). -/
theorem pSol_of_ne (h : P.κ₃ ≠ P.lc) (g χ₀ p₀ t : ℝ) :
    P.pSol g χ₀ p₀ t = p₀ * exp (-P.κ₃ * t) +
      P.cχ * P.chiInf g / P.κ₃ * (1 - exp (-P.κ₃ * t)) +
      P.cχ * (χ₀ - P.chiInf g) * ((exp (-P.lc * t) - exp (-P.κ₃ * t)) / (P.κ₃ - P.lc)) := by
  rw [pSol, P.kern_of_ne h]

/-- **Forme explicite, cas limite `κ₃ = λ_χ`** (l. 705–715). -/
theorem pSol_of_eq (h : P.κ₃ = P.lc) (g χ₀ p₀ t : ℝ) :
    P.pSol g χ₀ p₀ t = p₀ * exp (-P.κ₃ * t) +
      P.cχ * P.chiInf g / P.κ₃ * (1 - exp (-P.κ₃ * t)) +
      P.cχ * (χ₀ - P.chiInf g) * (t * exp (-P.κ₃ * t)) := by
  rw [pSol, P.kern_of_eq h]

/-- **Existence** : les solutions explicites résolvent le système sur `[0, ∞)`. -/
theorem isSolution_sol (hP : P.Hyp) (g χ₀ p₀ : ℝ) :
    P.IsSolution g (P.chiSol g χ₀) (P.pSol g χ₀ p₀) := fun t _ =>
  ⟨(P.hasDerivAt_chiSol hP g χ₀ t).hasDerivWithinAt,
    (P.hasDerivAt_pSol hP g χ₀ p₀ t).hasDerivWithinAt⟩

/-- Une équation linéaire scalaire homogène `ḋ = -a d` de donnée nulle n'a que la solution
nulle sur `[0, ∞)`. -/
private lemma eqOn_zero_of_linear {a : ℝ} {d : ℝ → ℝ}
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt d (-a * d t) (Ici 0) t) (h0 : d 0 = 0) :
    EqOn d 0 (Ici 0) := by
  set e : ℝ → ℝ := fun t => d t * exp (a * t) with he
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt e 0 (Ici t) t := by
    intro t ht
    have hx : HasDerivAt (fun x => exp (a * x)) (exp (a * t) * (a * 1)) t :=
      ((hasDerivAt_id' t).const_mul a).exp
    refine (((hd t ht).mono (Ici_subset_Ici.2 ht)).mul hx.hasDerivWithinAt).congr_deriv ?_
    ring
  have hcont : ContinuousOn e (Ici 0) := fun t ht =>
    (hd t ht).continuousWithinAt.mul (by fun_prop)
  intro t ht
  have hconst := constant_of_has_deriv_right_zero (hcont.mono Icc_subset_Ici_self)
    (fun x hx => hderiv x hx.1) t ⟨ht, le_rfl⟩
  simp only [he, h0, zero_mul] at hconst
  exact (mul_eq_zero.1 hconst).resolve_right (exp_pos _).ne'

/-- **Unicité** : toute solution sur `[0, ∞)` coïncide avec la solution explicite de mêmes
données initiales. -/
theorem eqOn_sol_of_isSolution (hP : P.Hyp) {g : ℝ} {χ p : ℝ → ℝ} (h : P.IsSolution g χ p) :
    EqOn χ (P.chiSol g (χ 0)) (Ici 0) ∧ EqOn p (P.pSol g (χ 0) (p 0)) (Ici 0) := by
  have hχ : EqOn χ (P.chiSol g (χ 0)) (Ici 0) := by
    have := eqOn_zero_of_linear (a := P.lc) (d := fun t => χ t - P.chiSol g (χ 0) t)
      (fun t ht => ((h t ht).1.sub (P.hasDerivAt_chiSol hP g (χ 0) t).hasDerivWithinAt).congr_deriv
        (by ring)) (by simp [chiSol_zero])
    exact fun t ht => sub_eq_zero.1 (this ht)
  refine ⟨hχ, ?_⟩
  have := eqOn_zero_of_linear (a := P.κ₃) (d := fun t => p t - P.pSol g (χ 0) (p 0) t)
    (fun t ht => ((h t ht).2.sub
      (P.hasDerivAt_pSol hP g (χ 0) (p 0) t).hasDerivWithinAt).congr_deriv
        (by rw [hχ ht]; ring)) (by simp [pSol_zero])
  exact fun t ht => sub_eq_zero.1 (this ht)

/-! ## Limites asymptotiques -/

private lemma tendsto_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => exp (-a * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => a * t) atTop atTop := Tendsto.const_mul_atTop ha tendsto_id
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr (fun t => ?_)
  simp [Function.comp, neg_mul]

theorem tendsto_kern (hP : P.Hyp) : Tendsto P.kern atTop (𝓝 0) := by
  by_cases h : P.κ₃ = P.lc
  · have hfun : P.kern = fun s => s * exp (-P.κ₃ * s) := funext fun s => P.kern_of_eq h
    rw [hfun]
    have hk := hP.κ₃_pos
    have h1 : Tendsto (fun t => P.κ₃ * t) atTop atTop := Tendsto.const_mul_atTop hk tendsto_id
    have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1).div_const P.κ₃
    rw [zero_div] at h2
    refine h2.congr fun t => ?_
    simp only [Function.comp, pow_one]
    field_simp
  · have hfun : P.kern = fun s => (exp (-P.lc * s) - exp (-P.κ₃ * s)) / (P.κ₃ - P.lc) :=
      funext fun s => P.kern_of_ne h
    rw [hfun]
    have := ((tendsto_exp_neg_mul hP.lc_pos).sub (tendsto_exp_neg_mul hP.κ₃_pos)).div_const
      (P.κ₃ - P.lc)
    simpa using this

theorem tendsto_chiSol (hP : P.Hyp) (g χ₀ : ℝ) :
    Tendsto (P.chiSol g χ₀) atTop (𝓝 (P.chiInf g)) := by
  have := ((tendsto_exp_neg_mul hP.lc_pos).const_mul (χ₀ - P.chiInf g)).const_add (P.chiInf g)
  rw [mul_zero, add_zero] at this
  exact this

theorem tendsto_pSol (hP : P.Hyp) (g χ₀ p₀ : ℝ) :
    Tendsto (P.pSol g χ₀ p₀) atTop (𝓝 (P.pInf g)) := by
  have he := tendsto_exp_neg_mul hP.κ₃_pos
  have := ((he.const_mul p₀).add ((he.const_sub 1).const_mul (P.cχ * P.chiInf g / P.κ₃))).add
    ((P.tendsto_kern hP).const_mul (P.cχ * (χ₀ - P.chiInf g)))
  simp only [mul_zero, zero_add, sub_zero, mul_one, add_zero] at this
  exact this

/-! ## Caractérisation algébrique de `g_K` -/

theorem gK_pos (hP : P.Hyp) : 0 < P.gK := by
  have := hP.Θ_pos; have := hP.κ₃_pos; have := hP.lc_pos; have := hP.κχ_pos; have := hP.w_pos
  unfold gK
  positivity

private lemma pInf_sub (hP : P.Hyp) (g : ℝ) :
    P.pInf g - P.Θ = P.κχ * √2 * P.w / (P.κ₃ * P.lc) * (g - P.gK) := by
  have := hP.lc_pos.ne'; have := hP.κ₃_pos.ne'; have := hP.κχ_pos.ne'; have := hP.w_pos.ne'
  have : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  rw [P.pInf_eq hP, gK]
  field_simp

private lemma slope_pos (hP : P.Hyp) : 0 < P.κχ * √2 * P.w / (P.κ₃ * P.lc) := by
  have := hP.lc_pos; have := hP.κ₃_pos; have := hP.κχ_pos; have := hP.w_pos
  have : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  positivity

/-- `p∞(g) = Θ ⇔ g = g_K` (l. 742–790). -/
theorem pInf_eq_Theta_iff (hP : P.Hyp) (g : ℝ) : P.pInf g = P.Θ ↔ g = P.gK := by
  rw [← sub_eq_zero, P.pInf_sub hP, mul_eq_zero, sub_eq_zero]
  simp [(P.slope_pos hP).ne']

/-- `Θ < p∞(g) ⇔ g_K < g` : activité possible au-dessus de `g_K` (l. 762–767). -/
theorem Theta_lt_pInf_iff (hP : P.Hyp) (g : ℝ) : P.Θ < P.pInf g ↔ P.gK < g := by
  rw [← sub_pos, P.pInf_sub hP, mul_pos_iff_of_pos_left (P.slope_pos hP), sub_pos]

theorem pInf_le_Theta_iff (hP : P.Hyp) (g : ℝ) : P.pInf g ≤ P.Θ ↔ g ≤ P.gK := by
  rw [← not_lt, P.Theta_lt_pInf_iff hP, not_lt]

/-! ## Positivité, invariance de `[0, χ∞]`, majoration de la pression -/

/-- Monotonie sur `[0, ∞)` à partir d'une dérivée positive sur `(0, ∞)`. -/
private lemma monotoneOn_Ici_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t, 0 < t → 0 ≤ f' t) : MonotoneOn f (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivWithinAt)
    (fun t ht => h t ?_)
  simpa using ht

theorem chiSol_eq_convex (g χ₀ t : ℝ) :
    P.chiSol g χ₀ t = P.chiInf g * (1 - exp (-P.lc * t)) + χ₀ * exp (-P.lc * t) := by
  unfold chiSol; ring

private lemma exp_neg_le_one {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) : exp (-a * t) ≤ 1 := by
  rw [← exp_zero]; exact exp_le_exp.2 (by nlinarith)

/-- Sous `χ₀ ≤ χ∞`, la charge reste sous `χ∞`, à tout instant. -/
theorem chiSol_le (g : ℝ) {χ₀ : ℝ} (h : χ₀ ≤ P.chiInf g) (t : ℝ) : P.chiSol g χ₀ t ≤ P.chiInf g := by
  unfold chiSol
  nlinarith [exp_pos (-P.lc * t)]

/-- **Invariance de `[0, χ∞]` par le flot.** -/
theorem chiSol_mem_Icc (hP : P.Hyp) {g χ₀ t : ℝ} (h : χ₀ ∈ Icc 0 (P.chiInf g)) (ht : 0 ≤ t) :
    P.chiSol g χ₀ t ∈ Icc 0 (P.chiInf g) := by
  refine ⟨?_, P.chiSol_le g h.2 t⟩
  rw [chiSol_eq_convex]
  have he := exp_pos (-P.lc * t)
  have he1 := exp_neg_le_one hP.lc_pos.le ht
  exact add_nonneg (mul_nonneg (h.1.trans h.2) (by linarith)) (mul_nonneg h.1 he.le)

/-- **Invariance de `[0, χ∞]` par le saut** `χ⁺ = (1 - r_χ) χ⁻`, pour `r_χ ∈ [0, 1]`. -/
theorem jump_mem_Icc {g rχ χ : ℝ} (hr : rχ ∈ Icc (0 : ℝ) 1) (h : χ ∈ Icc 0 (P.chiInf g)) :
    (1 - rχ) * χ ∈ Icc 0 (P.chiInf g) := by
  have h1 : 0 ≤ 1 - rχ := by linarith [hr.2]
  refine ⟨mul_nonneg h1 h.1, ?_⟩
  nlinarith [h.1, h.2, hr.1]

/-- Dérivée de `t ↦ (p(t) - p∞) e^{κ₃ t}` : `c_χ e^{κ₃ t} (χ(t) - χ∞)`. -/
private lemma hasDerivAt_pSol_sub_weighted (hP : P.Hyp) (g χ₀ p₀ t : ℝ) :
    HasDerivAt (fun s => (P.pSol g χ₀ p₀ s - P.pInf g) * exp (P.κ₃ * s))
      (P.cχ * exp (P.κ₃ * t) * (P.chiSol g χ₀ t - P.chiInf g)) t := by
  have hx : HasDerivAt (fun x => exp (P.κ₃ * x)) (exp (P.κ₃ * t) * (P.κ₃ * 1)) t :=
    ((hasDerivAt_id' t).const_mul P.κ₃).exp
  refine (((P.hasDerivAt_pSol hP g χ₀ p₀ t).sub_const (P.pInf g)).mul hx).congr_deriv ?_
  have := hP.κ₃_pos.ne'
  unfold pInf
  field_simp
  ring

/-- **Majoration de la pression sous la borne de charge** (V-E5) : si `χ₀ ≤ χ∞`, alors
`p(t) ≤ e^{-κ₃t} p₀ + p∞ (1 - e^{-κ₃t})` pour tout `t ≥ 0`. La charge reste alors sous `χ∞`
(`chiSol_le`) ; c'est la variation de la constante, écrite sans intégrale. -/
theorem pSol_le_bound (hP : P.Hyp) {g χ₀ : ℝ} (hχ₀ : χ₀ ≤ P.chiInf g) (p₀ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    P.pSol g χ₀ p₀ t ≤ exp (-P.κ₃ * t) * p₀ + P.pInf g * (1 - exp (-P.κ₃ * t)) := by
  have hanti : AntitoneOn (fun s => (P.pSol g χ₀ p₀ s - P.pInf g) * exp (P.κ₃ * s)) (Ici 0) := by
    have := monotoneOn_Ici_of_hasDerivAt (f := fun s => -((P.pSol g χ₀ p₀ s - P.pInf g) *
      exp (P.κ₃ * s))) (fun t => (P.hasDerivAt_pSol_sub_weighted hP g χ₀ p₀ t).neg)
      (fun t _ => by
        have := P.chiSol_le g hχ₀ t
        have := P.cχ_pos hP
        have := exp_pos (P.κ₃ * t)
        nlinarith [mul_pos this (P.cχ_pos hP)])
    exact fun a ha b hb hab => by simpa using this ha hb hab
  have h := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [pSol_zero, mul_zero, exp_zero, mul_one] at h
  have he : exp (P.κ₃ * t) * exp (-P.κ₃ * t) = 1 := by rw [← exp_add]; simp
  have hpos := exp_pos (-P.κ₃ * t)
  have h1 := mul_le_mul_of_nonneg_right h hpos.le
  rw [mul_assoc, he, mul_one] at h1
  linarith

/-- **Positivité de la pression** : si `0 ≤ χ₀`, `0 ≤ χ∞` et `0 ≤ p₀`, alors `p(t) ≥ 0` pour
`t ≥ 0`. -/
theorem pSol_nonneg (hP : P.Hyp) {g χ₀ p₀ : ℝ} (hχ : χ₀ ∈ Icc 0 (P.chiInf g)) (hp₀ : 0 ≤ p₀)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ P.pSol g χ₀ p₀ t := by
  have hmono : MonotoneOn (fun s => P.pSol g χ₀ p₀ s * exp (P.κ₃ * s)) (Ici 0) := by
    refine monotoneOn_Ici_of_hasDerivAt (f' := fun t =>
      (P.cχ * P.chiSol g χ₀ t - P.κ₃ * P.pSol g χ₀ p₀ t) * exp (P.κ₃ * t) +
        P.pSol g χ₀ p₀ t * (exp (P.κ₃ * t) * (P.κ₃ * 1))) (fun t => ?_) (fun t ht => ?_)
    · have hx : HasDerivAt (fun x => exp (P.κ₃ * x)) (exp (P.κ₃ * t) * (P.κ₃ * 1)) t :=
        ((hasDerivAt_id' t).const_mul P.κ₃).exp
      exact (P.hasDerivAt_pSol hP g χ₀ p₀ t).mul hx
    · have := (P.chiSol_mem_Icc hP hχ ht.le).1
      have := P.cχ_pos hP
      have := exp_pos (P.κ₃ * t)
      nlinarith [mul_nonneg (mul_nonneg (P.cχ_pos hP).le this.le) ‹0 ≤ P.chiSol g χ₀ t›]
  have h := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [pSol_zero, mul_zero, exp_zero, mul_one] at h
  have := exp_pos (P.κ₃ * t)
  by_contra hneg
  have hneg := lt_of_not_ge hneg
  nlinarith [mul_neg_of_neg_of_pos hneg this]

theorem chiSol_nonneg (hP : P.Hyp) {g χ₀ t : ℝ} (hχ : χ₀ ∈ Icc 0 (P.chiInf g)) (ht : 0 ≤ t) :
    0 ≤ P.chiSol g χ₀ t := (P.chiSol_mem_Icc hP hχ ht).1

/-! ## Premier passage -/

theorem continuous_pSol (hP : P.Hyp) (g χ₀ p₀ : ℝ) : Continuous (P.pSol g χ₀ p₀) :=
  continuous_iff_continuousAt.2 fun t => (P.hasDerivAt_pSol hP g χ₀ p₀ t).continuousAt

/-- **Premier passage**, caractérisation relationnelle : `Δ > 0`, `p(Δ) = Θ` et `p(t) < Θ` pour
`0 ≤ t < Δ`. -/
def IsFirstPassage (g χ₀ p₀ Δ : ℝ) : Prop :=
  0 < Δ ∧ P.pSol g χ₀ p₀ Δ = P.Θ ∧ ∀ t ∈ Ico 0 Δ, P.pSol g χ₀ p₀ t < P.Θ

/-- **Unicité** du premier passage. -/
theorem isFirstPassage_unique {g χ₀ p₀ Δ₁ Δ₂ : ℝ} (h₁ : P.IsFirstPassage g χ₀ p₀ Δ₁)
    (h₂ : P.IsFirstPassage g χ₀ p₀ Δ₂) : Δ₁ = Δ₂ := by
  rcases lt_trichotomy Δ₁ Δ₂ with h | h | h
  · exact absurd h₁.2.1 (h₂.2.2 Δ₁ ⟨h₁.1.le, h⟩).ne
  · exact h
  · exact absurd h₂.2.1 (h₁.2.2 Δ₂ ⟨h₂.1.le, h⟩).ne

/-- **Existence, atteinte et minimalité** : si `g > g_K` et `p₀ < Θ`, un premier passage
existe, **quel que soit** `χ₀`. -/
theorem exists_isFirstPassage (hP : P.Hyp) {g : ℝ} (hg : P.gK < g) (χ₀ : ℝ) {p₀ : ℝ}
    (hp₀ : p₀ < P.Θ) : ∃ Δ, P.IsFirstPassage g χ₀ p₀ Δ := by
  set p := P.pSol g χ₀ p₀ with hpdef
  have hc := P.continuous_pSol hP g χ₀ p₀
  have hlim := P.tendsto_pSol hP g χ₀ p₀
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (hlim.eventually (lt_mem_nhds ((P.Theta_lt_pInf_iff hP g).2 hg)))
  set S : Set ℝ := {t | 0 ≤ t ∧ P.Θ ≤ p t} with hS
  have hne : S.Nonempty := ⟨max T 0, le_max_right _ _, (hT _ (le_max_left _ _)).le⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have hclosed : IsClosed S := (isClosed_le continuous_const continuous_id).inter
    (isClosed_le continuous_const hc)
  set Δ := sInf S with hΔ
  have hmem : Δ ∈ S := hclosed.csInf_mem hne hbdd
  have hbefore : ∀ t ∈ Ico 0 Δ, p t < P.Θ := by
    intro t ht
    by_contra hcon
    exact absurd (csInf_le hbdd ⟨ht.1, not_lt.1 hcon⟩) (not_le.2 ht.2)
  have hpos : 0 < Δ := by
    rcases hmem.1.eq_or_lt with h0 | h0
    · exfalso
      have := hmem.2
      rw [← h0, hpdef, pSol_zero] at this
      linarith
    · exact h0
  refine ⟨Δ, hpos, le_antisymm ?_ hmem.2, hbefore⟩
  have ht : Tendsto p (𝓝[<] Δ) (𝓝 (p Δ)) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hpos] with t ht'
  exact (hbefore t ⟨ht'.1.le, ht'.2⟩).le

/-- **Absence de premier passage** pour `g ≤ g_K` (PD-E-χ) : si `χ₀ ≤ χ∞` et `p₀ < Θ`, alors
`p(t) < Θ` pour tout `t ≥ 0`. -/
theorem pSol_lt_Theta_of_le_gK (hP : P.Hyp) {g χ₀ p₀ : ℝ} (hg : g ≤ P.gK)
    (hχ₀ : χ₀ ≤ P.chiInf g) (hp₀ : p₀ < P.Θ) {t : ℝ} (ht : 0 ≤ t) : P.pSol g χ₀ p₀ t < P.Θ := by
  have hb := P.pSol_le_bound hP hχ₀ p₀ ht
  have hI := (P.pInf_le_Theta_iff hP g).2 hg
  have he := exp_pos (-P.κ₃ * t)
  have he1 := exp_neg_le_one hP.κ₃_pos.le ht
  nlinarith [mul_le_mul_of_nonneg_right hI (sub_nonneg.2 he1), mul_lt_mul_of_pos_left hp₀ he]

theorem not_isFirstPassage_of_le_gK (hP : P.Hyp) {g χ₀ p₀ : ℝ} (hg : g ≤ P.gK)
    (hχ₀ : χ₀ ≤ P.chiInf g) (hp₀ : p₀ < P.Θ) : ¬ ∃ Δ, P.IsFirstPassage g χ₀ p₀ Δ := by
  rintro ⟨Δ, hΔ, heq, -⟩
  exact (P.pSol_lt_Theta_of_le_gK hP hg hχ₀ hp₀ hΔ.le).ne heq

/-- **Représentation fonctionnelle** du premier passage : `some Δ` s'il existe, `none` sinon.
L'absence n'est jamais un temps. -/
noncomputable def firstPassage (g χ₀ p₀ : ℝ) : Option ℝ := by
  classical
  exact if h : ∃ Δ, P.IsFirstPassage g χ₀ p₀ Δ then some h.choose else none

theorem firstPassage_eq_some_iff {g χ₀ p₀ Δ : ℝ} :
    P.firstPassage g χ₀ p₀ = some Δ ↔ P.IsFirstPassage g χ₀ p₀ Δ := by
  unfold firstPassage
  split_ifs with h
  · refine ⟨fun h' => ?_, fun h' => ?_⟩
    · rw [← Option.some_inj.1 h']; exact h.choose_spec
    · exact congrArg some (P.isFirstPassage_unique h.choose_spec h')
  · exact ⟨fun h' => absurd h' (by simp), fun h' => absurd ⟨Δ, h'⟩ h⟩

theorem firstPassage_eq_none_iff {g χ₀ p₀ : ℝ} :
    P.firstPassage g χ₀ p₀ = none ↔ ¬ ∃ Δ, P.IsFirstPassage g χ₀ p₀ Δ := by
  unfold firstPassage
  split_ifs with h <;> simp [h]

/-! ## Unimodalité de la pression -/

/-- La pente pondérée `e^{κ₃ t} ṗ(t)`. -/
noncomputable def weightedSlope (g χ₀ p₀ t : ℝ) : ℝ :=
  exp (P.κ₃ * t) * (P.cχ * P.chiSol g χ₀ t - P.κ₃ * P.pSol g χ₀ p₀ t)

/-- **Identité** `(e^{κ₃t} ṗ(t))' = c_χ e^{κ₃t} χ̇(t)`. -/
theorem hasDerivAt_weightedSlope (hP : P.Hyp) (g χ₀ p₀ t : ℝ) :
    HasDerivAt (P.weightedSlope g χ₀ p₀)
      (P.cχ * exp (P.κ₃ * t) * (g * P.w - P.lc * P.chiSol g χ₀ t)) t := by
  have hx : HasDerivAt (fun x => exp (P.κ₃ * x)) (exp (P.κ₃ * t) * (P.κ₃ * 1)) t :=
    ((hasDerivAt_id' t).const_mul P.κ₃).exp
  refine (hx.mul (((P.hasDerivAt_chiSol hP g χ₀ t).const_mul P.cχ).sub
    ((P.hasDerivAt_pSol hP g χ₀ p₀ t).const_mul P.κ₃))).congr_deriv ?_
  simp only [Pi.sub_apply]
  ring

/-- **Monotonie de la pente pondérée** sous `χ₀ ≤ χ∞` : `χ` est croissante, donc
`t ↦ e^{κ₃ t} ṗ(t)` aussi. -/
theorem monotoneOn_weightedSlope (hP : P.Hyp) {g χ₀ : ℝ} (hχ₀ : χ₀ ≤ P.chiInf g) (p₀ : ℝ) :
    MonotoneOn (P.weightedSlope g χ₀ p₀) (Ici 0) := by
  refine monotoneOn_Ici_of_hasDerivAt (P.hasDerivAt_weightedSlope hP g χ₀ p₀) (fun t _ => ?_)
  have h1 : g * P.w - P.lc * P.chiSol g χ₀ t = P.lc * (P.chiInf g - P.chiSol g χ₀ t) := by
    have := hP.lc_pos.ne'
    unfold chiInf; field_simp
  rw [h1]
  have := P.chiSol_le g hχ₀ t
  have := P.cχ_pos hP
  have := exp_pos (P.κ₃ * t)
  have := hP.lc_pos
  have : 0 ≤ P.chiInf g - P.chiSol g χ₀ t := by linarith
  positivity

/-- Sous `χ₀ ≤ χ∞`, un premier passage est suivi d'une croissance stricte : il existe
`s ∈ (0, Δ)` tel que `p` est strictement croissante sur `[s, ∞)`. -/
theorem exists_strictMonoOn_of_isFirstPassage (hP : P.Hyp) {g χ₀ p₀ Δ : ℝ}
    (hχ₀ : χ₀ ≤ P.chiInf g) (h : P.IsFirstPassage g χ₀ p₀ Δ) :
    ∃ s ∈ Ioo 0 Δ, StrictMonoOn (P.pSol g χ₀ p₀) (Ici s) := by
  obtain ⟨hΔ, heq, hlt⟩ := h
  have hp0 : P.pSol g χ₀ p₀ 0 < P.Θ := hlt 0 ⟨le_rfl, hΔ⟩
  obtain ⟨s, hs, hds⟩ := exists_hasDerivAt_eq_slope (P.pSol g χ₀ p₀)
    (fun t => P.cχ * P.chiSol g χ₀ t - P.κ₃ * P.pSol g χ₀ p₀ t) hΔ
    (P.continuous_pSol hP g χ₀ p₀).continuousOn
    (fun t _ => P.hasDerivAt_pSol hP g χ₀ p₀ t)
  have hslope : 0 < P.cχ * P.chiSol g χ₀ s - P.κ₃ * P.pSol g χ₀ p₀ s := by
    rw [hds, heq]
    exact div_pos (by linarith) (by linarith)
  have hφs : 0 < P.weightedSlope g χ₀ p₀ s := mul_pos (exp_pos _) hslope
  refine ⟨s, hs, strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici s)
    (fun t _ => (P.hasDerivAt_pSol hP g χ₀ p₀ t).continuousAt.continuousWithinAt)
    (fun t _ => (P.hasDerivAt_pSol hP g χ₀ p₀ t).hasDerivWithinAt) (fun t ht => ?_)⟩
  rw [interior_Ici] at ht
  have hφ := P.monotoneOn_weightedSlope hP hχ₀ p₀ (mem_Ici.2 hs.1.le)
    (mem_Ici.2 (hs.1.le.trans (le_of_lt ht))) (le_of_lt ht)
  have : 0 < P.weightedSlope g χ₀ p₀ t := hφs.trans_le hφ
  unfold weightedSlope at this
  exact pos_of_mul_pos_right this (exp_pos _).le

/-- **Passage transverse** : sous `χ₀ ≤ χ∞`, `ṗ(Δ) > 0` au premier passage. -/
theorem deriv_pos_of_isFirstPassage (hP : P.Hyp) {g χ₀ p₀ Δ : ℝ} (hχ₀ : χ₀ ≤ P.chiInf g)
    (h : P.IsFirstPassage g χ₀ p₀ Δ) :
    0 < P.cχ * P.chiSol g χ₀ Δ - P.κ₃ * P.pSol g χ₀ p₀ Δ := by
  obtain ⟨hΔ, heq, hlt⟩ := h
  have hp0 : P.pSol g χ₀ p₀ 0 < P.Θ := hlt 0 ⟨le_rfl, hΔ⟩
  obtain ⟨s, hs, hds⟩ := exists_hasDerivAt_eq_slope (P.pSol g χ₀ p₀)
    (fun t => P.cχ * P.chiSol g χ₀ t - P.κ₃ * P.pSol g χ₀ p₀ t) hΔ
    (P.continuous_pSol hP g χ₀ p₀).continuousOn
    (fun t _ => P.hasDerivAt_pSol hP g χ₀ p₀ t)
  have hslope : 0 < P.cχ * P.chiSol g χ₀ s - P.κ₃ * P.pSol g χ₀ p₀ s := by
    rw [hds, heq]
    exact div_pos (by linarith) (by linarith)
  have hφ := P.monotoneOn_weightedSlope hP hχ₀ p₀ (mem_Ici.2 hs.1.le) (mem_Ici.2 hΔ.le)
    hs.2.le
  have : 0 < P.weightedSlope g χ₀ p₀ Δ := (mul_pos (exp_pos _) hslope).trans_le hφ
  unfold weightedSlope at this
  exact pos_of_mul_pos_right this (exp_pos _).le

/-- **Pas de second passage sans saut** : sous `χ₀ ≤ χ∞`, `p(t) > Θ` pour tout `t > Δ`. -/
theorem Theta_lt_pSol_of_isFirstPassage (hP : P.Hyp) {g χ₀ p₀ Δ : ℝ} (hχ₀ : χ₀ ≤ P.chiInf g)
    (h : P.IsFirstPassage g χ₀ p₀ Δ) {t : ℝ} (ht : Δ < t) : P.Θ < P.pSol g χ₀ p₀ t := by
  obtain ⟨s, hs, hmono⟩ := P.exists_strictMonoOn_of_isFirstPassage hP hχ₀ h
  rw [← h.2.1]
  exact hmono (mem_Ici.2 hs.2.le) (mem_Ici.2 (hs.2.le.trans ht.le)) ht

/-- **Unicité du passage au seuil pendant le flot** : sous `χ₀ ≤ χ∞`, `Δ` est le seul instant
`t ≥ 0` où `p(t) = Θ`. -/
theorem eq_of_pSol_eq_Theta (hP : P.Hyp) {g χ₀ p₀ Δ : ℝ} (hχ₀ : χ₀ ≤ P.chiInf g)
    (h : P.IsFirstPassage g χ₀ p₀ Δ) {t : ℝ} (ht : 0 ≤ t) (heq : P.pSol g χ₀ p₀ t = P.Θ) :
    t = Δ := by
  rcases lt_trichotomy t Δ with h' | h' | h'
  · exact absurd heq (h.2.2 t ⟨ht, h'⟩).ne
  · exact h'
  · exact absurd heq (P.Theta_lt_pSol_of_isFirstPassage hP hχ₀ h h').ne'

/-! ## Temps de séjour uniforme -/

/-- **Majoration de la montée** : sur le domaine invariant, `p(t) ≤ p₀ + c_χ χ∞ t`. -/
theorem pSol_le_add (hP : P.Hyp) {g χ₀ p₀ : ℝ} (hχ : χ₀ ∈ Icc 0 (P.chiInf g)) (hp₀ : 0 ≤ p₀)
    {t : ℝ} (ht : 0 ≤ t) : P.pSol g χ₀ p₀ t ≤ p₀ + P.cχ * P.chiInf g * t := by
  have hmono : MonotoneOn (fun s => p₀ + P.cχ * P.chiInf g * s - P.pSol g χ₀ p₀ s) (Ici 0) := by
    refine monotoneOn_Ici_of_hasDerivAt (f' := fun t => P.cχ * P.chiInf g * 1 -
      (P.cχ * P.chiSol g χ₀ t - P.κ₃ * P.pSol g χ₀ p₀ t)) (fun t => ?_) (fun t ht => ?_)
    · exact (((hasDerivAt_id' t).const_mul (P.cχ * P.chiInf g)).const_add p₀).sub
        (P.hasDerivAt_pSol hP g χ₀ p₀ t)
    · have h1 := P.chiSol_le g hχ.2 t
      have h2 := P.pSol_nonneg hP hχ hp₀ ht.le
      have := P.cχ_pos hP
      have := hP.κ₃_pos
      nlinarith [mul_le_mul_of_nonneg_left h1 (P.cχ_pos hP).le, mul_nonneg this.le h2]
  have h := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [mul_zero, add_zero, pSol_zero, sub_self] at h
  linarith

/-- **Temps de séjour uniforme, forme sans division** : sur le domaine invariant
`χ₀ ∈ [0, χ∞]`, `p₀ ≥ 0`, tout premier passage vérifie `Θ - p₀ ≤ c_χ χ∞ Δ`. -/
theorem dwell_bound (hP : P.Hyp) {g χ₀ p₀ Δ : ℝ} (hχ : χ₀ ∈ Icc 0 (P.chiInf g)) (hp₀ : 0 ≤ p₀)
    (h : P.IsFirstPassage g χ₀ p₀ Δ) : P.Θ - p₀ ≤ P.cχ * P.chiInf g * Δ := by
  have := P.pSol_le_add hP hχ hp₀ h.1.le
  rw [h.2.1] at this
  linarith

/-- Temps de séjour après un événement (`p₀ = r_P Θ`) : `(1 - r_P) Θ ≤ c_χ χ∞ Δ`. -/
theorem dwell_bound_post (hP : P.Hyp) {g χ₀ Δ : ℝ} (hrP : 0 ≤ P.rP)
    (hχ : χ₀ ∈ Icc 0 (P.chiInf g)) (h : P.IsFirstPassage g χ₀ (P.rP * P.Θ) Δ) :
    (1 - P.rP) * P.Θ ≤ P.cχ * P.chiInf g * Δ := by
  have := P.dwell_bound hP hχ (mul_nonneg hrP hP.Θ_pos.le) h
  linarith

/-- Forme divisée, interprétée seulement si `c_χ χ∞ > 0`. -/
theorem le_dwell (hP : P.Hyp) {g χ₀ Δ : ℝ} (hrP : 0 ≤ P.rP) (hχ : χ₀ ∈ Icc 0 (P.chiInf g))
    (h : P.IsFirstPassage g χ₀ (P.rP * P.Θ) Δ) (hpos : 0 < P.cχ * P.chiInf g) :
    (1 - P.rP) * P.Θ / (P.cχ * P.chiInf g) ≤ Δ := by
  rw [div_le_iff₀ hpos]
  linarith [P.dwell_bound_post hP hrP hχ h]

/-! ## Application de retour de la charge -/

/-- **Application de retour** `𝓡_g` (l. 806–865) : depuis la charge post-événement `χ₀` et
`p₀ = r_P Θ`, la charge post-événement suivante, si un premier passage existe ; `none` sinon. -/
noncomputable def returnMap (g χ₀ : ℝ) : Option ℝ :=
  (P.firstPassage g χ₀ (P.rP * P.Θ)).map fun Δ => (1 - P.rχ) * P.chiSol g χ₀ Δ

/-- Formule du manuscrit (l. 838–855). -/
theorem returnMap_eq_some {g χ₀ Δ : ℝ} (h : P.IsFirstPassage g χ₀ (P.rP * P.Θ) Δ) :
    P.returnMap g χ₀ =
      some ((1 - P.rχ) * (P.chiInf g + (χ₀ - P.chiInf g) * exp (-P.lc * Δ))) := by
  rw [returnMap, P.firstPassage_eq_some_iff.2 h]
  rfl

/-- **Domaine effectif, `g > g_K`** : `𝓡_g` est défini en tout `χ₀`. -/
theorem returnMap_isSome (hP : P.Hyp) (hrP : P.rP < 1) {g : ℝ} (hg : P.gK < g) (χ₀ : ℝ) :
    (P.returnMap g χ₀).isSome := by
  obtain ⟨Δ, hΔ⟩ := P.exists_isFirstPassage hP hg χ₀
    (by nlinarith [hP.Θ_pos] : P.rP * P.Θ < P.Θ)
  rw [P.returnMap_eq_some hΔ]
  rfl

/-- **Domaine effectif, `g ≤ g_K`** : sur `χ₀ ≤ χ∞`, `𝓡_g` n'est pas défini. -/
theorem returnMap_eq_none (hP : P.Hyp) (hrP : P.rP < 1) {g χ₀ : ℝ} (hg : g ≤ P.gK)
    (hχ₀ : χ₀ ≤ P.chiInf g) : P.returnMap g χ₀ = none := by
  rw [returnMap, P.firstPassage_eq_none_iff.2
    (P.not_isFirstPassage_of_le_gK hP hg hχ₀ (by nlinarith [hP.Θ_pos]))]
  rfl

/-- **`𝓡_g` préserve `[0, χ∞]`**, pour `r_χ ∈ [0, 1]`. -/
theorem returnMap_mem_Icc (hP : P.Hyp) (hrχ : P.rχ ∈ Icc (0 : ℝ) 1) {g χ₀ y : ℝ}
    (hχ : χ₀ ∈ Icc 0 (P.chiInf g)) (h : P.returnMap g χ₀ = some y) : y ∈ Icc 0 (P.chiInf g) := by
  unfold returnMap at h
  obtain ⟨Δ, hΔ, rfl⟩ := Option.map_eq_some_iff.1 h
  have hfp := P.firstPassage_eq_some_iff.1 hΔ
  exact P.jump_mem_Icc hrχ (P.chiSol_mem_Icc hP hχ hfp.1.le)

/-! ## Répétition des événements et divergence des instants -/

theorem chiInf_pos (hP : P.Hyp) {g : ℝ} (hg : 0 < g) : 0 < P.chiInf g :=
  div_pos (mul_pos hg hP.w_pos) hP.lc_pos

/-- **Répétition, avec divergence justifiée des instants d'événements.** Pour `g > g_K`, depuis
toute charge `χ₀ ∈ [0, χ∞]`, il existe une suite de charges post-événement `χₙ` et de durées
`Δₙ` telles que :
* chaque `Δₙ` est le premier passage depuis `(χₙ, r_P Θ)` ;
* `χₙ₊₁ = (1 - r_χ) χ(Δₙ; χₙ)` (saut appliqué à la charge pré-événement) ;
* `χₙ ∈ [0, χ∞]` ;
* `Δₙ ≥ (1 - r_P) Θ / (c_χ χ∞)` (temps de séjour uniforme, `c_χ χ∞ > 0` car `g > g_K > 0`) ;
* les instants cumulés `Δ₀ + ⋯ + Δₙ₋₁` tendent vers `+∞`.

La divergence vient **spécifiquement** du temps de séjour uniforme sur le domaine invariant.
Ce n'est pas une exécution hybride : aucune trajectoire recollée n'est construite, et rien n'est
dit de la trace ni du receveur. -/
theorem exists_eventSequence (hP : P.Hyp) (hrP0 : 0 ≤ P.rP) (hrP : P.rP < 1)
    (hrχ : P.rχ ∈ Icc (0 : ℝ) 1) {g : ℝ} (hg : P.gK < g) {χ₀ : ℝ}
    (hχ : χ₀ ∈ Icc 0 (P.chiInf g)) :
    ∃ χs Δs : ℕ → ℝ, χs 0 = χ₀ ∧ (∀ n, χs n ∈ Icc 0 (P.chiInf g)) ∧
      (∀ n, P.IsFirstPassage g (χs n) (P.rP * P.Θ) (Δs n)) ∧
      (∀ n, χs (n + 1) = (1 - P.rχ) * P.chiSol g (χs n) (Δs n)) ∧
      (∀ n, (1 - P.rP) * P.Θ / (P.cχ * P.chiInf g) ≤ Δs n) ∧
      Tendsto (fun n => ∑ k ∈ Finset.range n, Δs k) atTop atTop := by
  have hp : P.rP * P.Θ < P.Θ := by nlinarith [hP.Θ_pos]
  have hex : ∀ c, ∃ Δ, P.IsFirstPassage g c (P.rP * P.Θ) Δ := fun c =>
    P.exists_isFirstPassage hP hg c hp
  choose D hD using hex
  let χs : ℕ → ℝ := fun n => Nat.rec χ₀ (fun _ c => (1 - P.rχ) * P.chiSol g c (D c)) n
  have hmem : ∀ n, χs n ∈ Icc 0 (P.chiInf g) := by
    intro n
    induction n with
    | zero => exact hχ
    | succ n ih => exact P.jump_mem_Icc hrχ (P.chiSol_mem_Icc hP ih (hD (χs n)).1.le)
  have hgpos : 0 < g := (P.gK_pos hP).trans hg
  have hcpos : 0 < P.cχ * P.chiInf g := mul_pos (P.cχ_pos hP) (P.chiInf_pos hP hgpos)
  set δ := (1 - P.rP) * P.Θ / (P.cχ * P.chiInf g) with hδ
  have hδpos : 0 < δ := div_pos (mul_pos (by linarith) hP.Θ_pos) hcpos
  have hdwell : ∀ n, δ ≤ D (χs n) := fun n => P.le_dwell hP hrP0 (hmem n) (hD (χs n)) hcpos
  refine ⟨χs, fun n => D (χs n), rfl, hmem, fun n => hD (χs n), fun n => rfl, hdwell, ?_⟩
  refine tendsto_atTop_mono (fun n => ?_)
    (tendsto_natCast_atTop_atTop.atTop_mul_const hδpos)
  have := Finset.card_nsmul_le_sum (Finset.range n) (fun k => D (χs k)) δ
    (fun k _ => hdwell k)
  simpa [nsmul_eq_mul] using this

end R2Params

end IWS.AnnexE
