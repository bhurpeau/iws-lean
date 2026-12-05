import IWS.AnnexB.Functionals
import IWS.Core.NonExplosion.FiniteHorizonExistence
import IWS.Core.Hybrid.WellPosedness

/-!
# Annexe B, B2 : estimation de flot

Référence : `Volume_I/Annexes/IWS_ANNEXE_B.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
sections `annexe-energie-hypotheses` (borne de trace, `Γ̄`, `μ`), `annexe-energie-derivee-flot`
et `annexe-energie-entree-bornee` (estimation `ℒ(t+T) ≤ e^{-2aT}ℒ(t) + (b/2a)(1-e^{-2aT})`).
Dossiers : `docs/AnnexB/B0_conception.md`, `docs/AnnexB/B1_rapport.md`.

## Méthode analytique

Approche **presque partout, par absolue continuité** (même schéma que `gronwall_Y` dans A) :

1. **Régularité.** Sur un segment de Carathéodory `[a,b]`, l'état `γ` est lipschitzien
   (`exists_lipschitzOnWith_segment`) : `γ(x) - γ(y) = ∫_y^x F(r,γ(r)) dr`, le champ étant borné
   sur le compact `γ([a,b])` (`norm_F_A_bundle_le`, A). Aucune continuité de `u` n'est utilisée :
   l'intégrabilité vient de la propriété de Carathéodory de `F_A_bundle` (A). Les composantes
   `H_i`, `V_i`, `τ_i` sont donc lipschitziennes, donc absolument continues ; `ℒ∘γ` l'est aussi
   (`absolutelyContinuousOnInterval_lyapL_comp`), par opérations sur les fonctions absolument
   continues et la forme explicite `M(τ)y = y - a(τ)⟨τ,y⟩τ`.
2. **Dérivée presque partout.** En tout point intérieur où `γ` admet la dérivée `F(t,γ(t))`
   (presque tout point, `segment_facts`, A), `ℒ∘γ` est dérivable de dérivée exactement
   `formalDerivL` (`hasDerivAt_lyapL_comp`), par la règle de chaîne pour `M(τ(t))H(t)`
   (`hasDerivAt_Mmat_apply_comp`). `V` n'est **pas** supposée dérivable en tout point.
3. **Majoration.** En ces points, la majoration ponctuelle de B1 (`EnergyHyp.formalDerivL_le`)
   s'applique, sous la borne de trace.
4. **Intégration.** Lemme de comparaison `le_of_ae_hasDerivAt_le_linear` : `g = e^{2a(t-t₁)}ℒ`
   est absolument continue, `g' ≤ e^{2a(t-t₁)}b` presque partout, et le théorème fondamental pour
   les fonctions absolument continues donne l'estimation exponentielle.

La majoration de la dérivée formelle n'est utilisée qu'aux points où elle **est** la dérivée de
`ℒ∘γ` ; elle ne remplace pas la démonstration.

## Borne de trace

`‖τ_i(t)‖ ≤ max(‖τ_i(t₀)‖, α√d/β)` sur chaque segment (`norm_tau_le_segment`, via
`norm_tau_le_max_on` de A), invariance aux sauts (`fullJumpStep_tau`, A), propagation sur tout le
domaine hybride (`norm_tau_le_hybridDomain`). Cette borne n'utilise que l'équation de `τ` et
`‖tanh‖ ≤ √d` : elle **ne dépend d'aucune borne énergétique**.
-/

namespace IWS.AnnexB

open IWS _root_.Real MeasureTheory Set Filter Topology
open scoped Matrix RealInnerProductSpace NNReal

variable {N d : ℕ}

/-! ## Lemmes génériques -/

section Generic

/-- **Lemme de comparaison** (forme presque partout) : si `f` est absolument continue sur
`[t₁,t₂]` et admet presque partout une dérivée `D ≤ -2a f + b` (`a > 0`), alors
`f(t₂) ≤ e^{-2a(t₂-t₁)} f(t₁) + b/(2a)(1-e^{-2a(t₂-t₁)})`. -/
theorem le_of_ae_hasDerivAt_le_linear {f : ℝ → ℝ} {t1 t2 a b : ℝ} (ha : 0 < a) (h12 : t1 ≤ t2)
    (hAC : AbsolutelyContinuousOnInterval f t1 t2)
    (hD : ∀ᵐ t ∂volume.restrict (Icc t1 t2), ∃ D, HasDerivAt f D t ∧ D ≤ -2 * a * f t + b) :
    f t2 ≤ Real.exp (-2 * a * (t2 - t1)) * f t1
      + b / (2 * a) * (1 - Real.exp (-2 * a * (t2 - t1))) := by
  set e : ℝ → ℝ := fun t => Real.exp (2 * a * (t - t1)) with he
  have he_deriv : ∀ t, HasDerivAt e (2 * a * e t) t := by
    intro t
    have h1 : HasDerivAt (fun t => 2 * a * (t - t1)) (2 * a) t := by
      simpa using ((hasDerivAt_id t).sub_const t1).const_mul (2 * a)
    have := h1.exp
    simpa [he, mul_comm] using this
  have he_cont : Continuous e := by fun_prop
  have heAC : AbsolutelyContinuousOnInterval e t1 t2 := by
    have : ContDiffOn ℝ 1 e (uIcc t1 t2) := by
      apply ContDiff.contDiffOn; fun_prop
    exact this.absolutelyContinuousOnInterval
  set g : ℝ → ℝ := fun t => e t * f t with hg
  have hgAC : AbsolutelyContinuousOnInterval g t1 t2 := heAC.fun_mul hAC
  have hgD : ∀ᵐ t ∂volume.restrict (Icc t1 t2), deriv g t ≤ e t * b := by
    filter_upwards [hD] with t ⟨D, hfD, hDle⟩
    have hgd : HasDerivAt g (2 * a * e t * f t + e t * D) t := by
      exact (he_deriv t).mul hfD
    rw [hgd.deriv]
    have hepos : 0 < e t := Real.exp_pos _
    nlinarith
  have hFTC : ∫ x in t1..t2, deriv g x = g t2 - g t1 := hgAC.integral_deriv_eq_sub
  have hint_b : IntervalIntegrable (fun t => e t * b) volume t1 t2 :=
    (he_cont.mul continuous_const).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_ae_restrict h12 hgAC.intervalIntegrable_deriv
    hint_b hgD
  have hprim : ∫ x in t1..t2, e x * b = b / (2 * a) * e t2 - b / (2 * a) * e t1 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      have := (he_deriv x).const_mul (b / (2 * a))
      convert this using 1
      field_simp
    · exact hint_b
  have he1 : e t1 = 1 := by simp [he]
  have hT : Real.exp (-2 * a * (t2 - t1)) * e t2 = 1 := by
    rw [he]; simp only; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hgt : e t2 * f t2 ≤ f t1 + b / (2 * a) * (e t2 - 1) := by
    have : g t2 - g t1 ≤ b / (2 * a) * e t2 - b / (2 * a) * e t1 := by linarith
    simp only [hg, he1] at this
    linarith
  have hE : 0 < Real.exp (-2 * a * (t2 - t1)) := Real.exp_pos _
  have := mul_le_mul_of_nonneg_left hgt hE.le
  calc f t2 = Real.exp (-2 * a * (t2 - t1)) * (e t2 * f t2) := by
        rw [← mul_assoc, hT, one_mul]
    _ ≤ _ := this
    _ = _ := by linear_combination (b / (2 * a)) * hT

variable {E : Type*} [NormedAddCommGroup E] {a b : ℝ}

/-- Les constantes sont absolument continues. -/
theorem ac_const (c : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b :=
  (LipschitzWith.const (α := ℝ) c).lipschitzOnWith.absolutelyContinuousOnInterval

/-- La norme d'une fonction absolument continue est absolument continue. -/
theorem ac_norm {f : ℝ → E} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖f t‖) a b :=
  lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hf

/-- Carré de la norme d'une fonction absolument continue. -/
theorem ac_norm_sq {f : ℝ → E} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖f t‖ ^ 2) a b := by
  simpa [pow_two] using (ac_norm hf).fun_mul (ac_norm hf)

/-- Produit scalaire de deux fonctions absolument continues, par polarisation. -/
theorem ac_inner [InnerProductSpace ℝ E] {f g : ℝ → E}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => ⟪f t, g t⟫) a b := by
  have h := ((((ac_norm_sq (hf.fun_add hg)).fun_sub (ac_norm_sq hf)).fun_sub
    (ac_norm_sq hg)).const_mul (1 / 2))
  refine h.congr ?_
  intro t _
  dsimp only
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  ring

/-- `x ↦ x⁻¹` est `1`-lipschitzienne sur `[1,+∞)`. -/
theorem lipschitzOnWith_inv_Ici_one : LipschitzOnWith 1 (fun x : ℝ => x⁻¹) (Ici 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have hx1 : (1 : ℝ) ≤ x := hx
  have hy1 : (1 : ℝ) ≤ y := hy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  have : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by field_simp
  rw [this, abs_div, abs_of_pos (mul_pos hx0 hy0), abs_sub_comm]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hx1 hy1)

/-- Inverse d'une fonction absolument continue minorée par `1`. -/
theorem ac_inv_of_one_le {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (h1 : ∀ t ∈ uIcc a b, 1 ≤ f t) :
    AbsolutelyContinuousOnInterval (fun t => (f t)⁻¹) a b :=
  lipschitzOnWith_inv_Ici_one.comp_absolutelyContinuousOnInterval (fun t ht => h1 t ht) hf

/-- Somme finie de fonctions absolument continues. -/
theorem ac_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ac_const (a := a) (b := b) 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).fun_add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Generic

/-! ## Forme explicite de `M` et règle de chaîne pour `M(τ)H` -/

section Precond

/-- Coefficient `a(τ) = λ/(1+(1+λ)‖τ‖²)` de `M(τ) = I - a(τ)ττᵀ`. -/
noncomputable def aM (lam : ℝ) (tau : InternalVec d) : ℝ := lam / (1 + (1 + lam) * ‖tau‖ ^ 2)

/-- Forme explicite `M(τ)y = y - a(τ)(τ·y)τ`. -/
theorem Mmat_apply_eq (lam : ℝ) (tau y : InternalVec d) :
    Mmat_apply lam tau y = y - (aM lam tau * ⟪tau, y⟫) • tau := by
  ext k
  simp only [Mmat_apply, Mmat, aM, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Forme explicite de `DM(τ)[h]y`. -/
theorem DMvec_eq (lam : ℝ) (tau h y : InternalVec d) :
    DMvec lam tau h y
      = (2 * lam * (1 + lam) * ⟪tau, h⟫ / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2 * ⟪tau, y⟫) • tau
        - aM lam tau • (⟪tau, y⟫ • h + ⟪h, y⟫ • tau) := by
  ext k
  simp only [DMvec, DMmat, aM, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hc : ∑ x, h.ofLp x * tau.ofLp x = ∑ x, tau.ofLp x * h.ofLp x :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hc]
  change ((_ : Matrix (Fin d) (Fin d) ℝ) *ᵥ (⇑y : Fin d → ℝ)) k = _
  generalize (2 * lam * (1 + lam) * ∑ i, tau.ofLp i * h.ofLp i) / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2
    = c
  generalize lam / (1 + (1 + lam) * ‖tau‖ ^ 2) = a
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

/-- **Règle de chaîne** pour `t ↦ M(τ(t))H(t)` : dérivée `DM(τ)[τ']H + M(τ)H'`. -/
theorem hasDerivAt_Mmat_apply_comp {lam : ℝ} (hlam : 0 ≤ lam) {τ H : ℝ → InternalVec d}
    {τ' H' : InternalVec d} {t : ℝ} (hτ : HasDerivAt τ τ' t) (hH : HasDerivAt H H' t) :
    HasDerivAt (fun s => Mmat_apply lam (τ s) (H s))
      (DMvec lam (τ t) τ' (H t) + Mmat_apply lam (τ t) H') t := by
  have hfun : (fun s => Mmat_apply lam (τ s) (H s))
      = fun s => H s - (aM lam (τ s) * ⟪τ s, H s⟫) • τ s := funext fun s => Mmat_apply_eq _ _ _
  rw [hfun]
  have hDpos : 0 < 1 + (1 + lam) * ‖τ t‖ ^ 2 := by positivity
  have hD : HasDerivAt (fun s => 1 + (1 + lam) * ‖τ s‖ ^ 2) ((1 + lam) * (2 * ⟪τ t, τ'⟫)) t :=
    (hτ.norm_sq.const_mul (1 + lam)).const_add 1
  have ha : HasDerivAt (fun s => aM lam (τ s))
      ((0 * (1 + (1 + lam) * ‖τ t‖ ^ 2) - lam * ((1 + lam) * (2 * ⟪τ t, τ'⟫))) / (1 + (1 + lam) * ‖τ t‖ ^ 2) ^ 2) t :=
    (hasDerivAt_const t lam).div hD hDpos.ne'
  have hi : HasDerivAt (fun s => ⟪τ s, H s⟫) (⟪τ t, H'⟫ + ⟪τ', H t⟫) t := hτ.inner ℝ hH
  have hall := hH.sub ((ha.mul hi).smul hτ)
  convert hall using 1
  rw [DMvec_eq, Mmat_apply_eq]
  simp only [aM, Pi.mul_apply]
  module

end Precond

/-! ## Dérivée de `ℒ` le long d'une courbe et absolue continuité -/

section Curve

/-- **Règle de chaîne pour `ℒ`** : si les composantes `H_i`, `V_i`, `τ_i` d'une courbe sont
dérivables en `t`, `ℒ` l'est, de dérivée donnée par la règle du produit, `Ṁ_i` étant
`DM(τ_i)[τ̇_i]`. -/
theorem hasDerivAt_lyapL_comp {lam eps : ℝ} (hlam : 0 ≤ lam) {z : ℝ → ContinuousState N d}
    {H' V' τ' : Fin N → InternalVec d} {t : ℝ}
    (hH : ∀ i, HasDerivAt (fun s => (z s).H i) (H' i) t)
    (hV : ∀ i, HasDerivAt (fun s => (z s).V i) (V' i) t)
    (hτ : ∀ i, HasDerivAt (fun s => (z s).tau i) (τ' i) t) :
    HasDerivAt (fun s => lyapL lam eps (z s))
      (∑ i, (⟪(z t).V i, V' i⟫
        + 1 / 2 * (⟪H' i, Mmat_apply lam ((z t).tau i) ((z t).H i)⟫
          + ⟪(z t).H i, Mmat_apply lam ((z t).tau i) (H' i)⟫
          + ⟪(z t).H i, DMvec lam ((z t).tau i) (τ' i) ((z t).H i)⟫)
        + eps * (⟪H' i, (z t).V i⟫ + ⟪(z t).H i, V' i⟫))) t := by
  have hnode : ∀ i, HasDerivAt
      (fun s => (1 / 2 * ‖(z s).V i‖ ^ 2
        + 1 / 2 * ⟪(z s).H i, Mmat_apply lam ((z s).tau i) ((z s).H i)⟫)
        + eps * ⟪(z s).H i, (z s).V i⟫)
      (⟪(z t).V i, V' i⟫
        + 1 / 2 * (⟪H' i, Mmat_apply lam ((z t).tau i) ((z t).H i)⟫
          + ⟪(z t).H i, Mmat_apply lam ((z t).tau i) (H' i)⟫
          + ⟪(z t).H i, DMvec lam ((z t).tau i) (τ' i) ((z t).H i)⟫)
        + eps * (⟪H' i, (z t).V i⟫ + ⟪(z t).H i, V' i⟫)) t := by
    intro i
    have h1 := ((hV i).norm_sq).const_mul (1 / 2)
    have hM := hasDerivAt_Mmat_apply_comp hlam (hτ i) (hH i)
    have h2 := ((hH i).inner ℝ hM).const_mul (1 / 2)
    have h3 := ((hH i).inner ℝ (hV i)).const_mul eps
    convert (h1.add h2).add h3 using 1
    simp only [inner_add_right]
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hnode i)
  convert hsum using 1
  funext s
  simp only [lyapL, energyE, cross, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- `yᵀM(τ)y = ‖y‖² - a(τ)(τ·y)²`. -/
theorem inner_Mmat_apply_self_eq (lam : ℝ) (tau y : InternalVec d) :
    ⟪y, Mmat_apply lam tau y⟫ = ⟪y, y⟫ - aM lam tau * (⟪tau, y⟫ * ⟪tau, y⟫) := by
  rw [Mmat_apply_eq, inner_sub_right, inner_smul_right, real_inner_comm y tau]
  ring

/-- **Absolue continuité de `ℒ`** le long d'une courbe à composantes absolument continues. -/
theorem ac_lyapL_comp {lam eps t1 t2 : ℝ} (hlam : 0 ≤ lam) {z : ℝ → ContinuousState N d}
    (hH : ∀ i, AbsolutelyContinuousOnInterval (fun s => (z s).H i) t1 t2)
    (hV : ∀ i, AbsolutelyContinuousOnInterval (fun s => (z s).V i) t1 t2)
    (hτ : ∀ i, AbsolutelyContinuousOnInterval (fun s => (z s).tau i) t1 t2) :
    AbsolutelyContinuousOnInterval (fun s => lyapL lam eps (z s)) t1 t2 := by
  have hnode : ∀ i, AbsolutelyContinuousOnInterval
      (fun s => (1 / 2 * ‖(z s).V i‖ ^ 2
        + 1 / 2 * ⟪(z s).H i, Mmat_apply lam ((z s).tau i) ((z s).H i)⟫)
        + eps * ⟪(z s).H i, (z s).V i⟫) t1 t2 := by
    intro i
    have hden : AbsolutelyContinuousOnInterval
        (fun s => (1 + (1 + lam) * ‖(z s).tau i‖ ^ 2)⁻¹) t1 t2 :=
      ac_inv_of_one_le ((ac_const 1).fun_add ((ac_norm_sq (hτ i)).const_mul (1 + lam)))
        (fun s _ => by nlinarith [sq_nonneg ‖(z s).tau i‖])
    have hq : AbsolutelyContinuousOnInterval
        (fun s => ⟪(z s).H i, (z s).H i⟫
          - lam * (1 + (1 + lam) * ‖(z s).tau i‖ ^ 2)⁻¹
            * (⟪(z s).tau i, (z s).H i⟫ * ⟪(z s).tau i, (z s).H i⟫)) t1 t2 :=
      (ac_inner (hH i) (hH i)).fun_sub ((hden.const_mul lam).fun_mul
        ((ac_inner (hτ i) (hH i)).fun_mul (ac_inner (hτ i) (hH i))))
    have h := (((ac_norm_sq (hV i)).const_mul (1 / 2)).fun_add (hq.const_mul (1 / 2))).fun_add
      ((ac_inner (hH i) (hV i)).const_mul eps)
    refine h.congr fun s _ => ?_
    simp only [inner_Mmat_apply_self_eq, aM, div_eq_mul_inv]
  have hsum := ac_finset_sum Finset.univ (fun i _ => hnode i)
  refine hsum.congr fun s _ => ?_
  simp only [lyapL, energyE, cross, Finset.mul_sum, ← Finset.sum_add_distrib]

end Curve

/-! ## Segments de Carathéodory -/

section Segment

variable {G : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ}
  {u : ℝ → Fin N → InternalVec d}

/-- Prolongement continu par troncature d'un segment de Carathéodory, à champ uniformément borné
(même construction que `segment_facts`, A). -/
theorem segment_clamp
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → StateVec N d} (hc : ContinuousOn γ (Icc a b))
    (hs : IsCaratheodorySolutionOn γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) a (γ a) (Icc a b)) :
    ∃ γc : ℝ → StateVec N d, ∃ L' : ℝ, 0 ≤ L' ∧ Continuous γc ∧ EqOn γc γ (Icc a b)
      ∧ (∀ s ∈ Icc a b, γc s = γc a + ∫ r in a..s,
          F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γc r))
      ∧ (∀ p q, IntervalIntegrable (fun r =>
          F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γc r)) volume p q)
      ∧ ∀ r, ‖F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γc r)‖ ≤ L' := by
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
  refine ⟨γc, L', hL'pos.le, hγccont, hγceqOn, fun s hs' => ?_, fun p q => ?_, hFboundc⟩
  · rw [hγca]; exact hγcsol s hs'
  · exact hCarath.comp_intervalIntegrable hγccont (intervalIntegrable_const (c := L'))
      (Filter.Eventually.of_forall hFboundc)

/-- **Régularité** : sur un segment de Carathéodory, l'état est lipschitzien. Aucune continuité
de l'entrée `u` n'est utilisée. -/
theorem exists_lipschitzOnWith_segment
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → StateVec N d} (hc : ContinuousOn γ (Icc a b))
    (hs : IsCaratheodorySolutionOn γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) a (γ a) (Icc a b)) :
    ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc a b) := by
  obtain ⟨γc, L', hL', -, heq, hsol, hint, hF⟩ := segment_clamp hp hab hc hs
  refine ⟨L'.toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [← heq hx, ← heq hy, dist_eq_norm, hsol x hx, hsol y hy, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hint a x) (hint a y), Real.coe_toNNReal _ hL',
    Real.dist_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => hF r

/-- **Borne de trace sur un segment** : `‖τ_i(t)‖ ≤ max(‖τ_i(a)‖, α√d/β)`. Elle ne repose que sur
l'équation de `τ` (`norm_tau_le_max_on`, A) et ne dépend d'aucune borne énergétique. -/
theorem norm_tau_le_segment
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → StateVec N d} (hc : ContinuousOn γ (Icc a b))
    (hs : IsCaratheodorySolutionOn γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) a (γ a) (Icc a b))
    (i : Fin N) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖(stateVecToContinuousState (γ t)).tau i‖
      ≤ max ‖(stateVecToContinuousState (γ a)).tau i‖ (alpha * Real.sqrt d / beta) := by
  obtain ⟨γc, L', -, hcont, heq, hsol, hint, -⟩ := segment_clamp hp hab hc hs
  have key := norm_tau_le_max_on G alpha beta hp.hbeta hp.halpha
    (fun s => stateVecToContinuousState (γc s)) i a t ht.1
    (fun j => continuousOn_H_of_bundle γc _ j hcont.continuousOn)
    (continuousOn_tau_of_bundle γc _ i hcont.continuousOn)
    (fun s hs' => volterra_tau_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
      kappa3 u γc a i (Icc a b) hsol (fun s _ => hint a s) s ⟨hs'.1, hs'.2.trans ht.2⟩)
  simpa only [heq ht, heq ⟨le_rfl, hab⟩] using key


/-- Projection continue linéaire de `StateVec N d` sur `H_i`. -/
noncomputable def projH (i : Fin N) : StateVec N d →L[ℝ] InternalVec d :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

/-- Projection sur `V_i`. -/
noncomputable def projV (i : Fin N) : StateVec N d →L[ℝ] InternalVec d :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Projection sur `τ_i`. -/
noncomputable def projTau (i : Fin N) : StateVec N d →L[ℝ] InternalVec d :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- **Estimation de flot effective sur un segment** (`annexe-energie-entree-bornee`) : pour tout
sous-segment `[t₁,t₂] ⊆ [a,b]` d'un segment de Carathéodory le long duquel la trace reste bornée
par `τ̄`, `ℒ(t₂) ≤ e^{-2a(t₂-t₁)}ℒ(t₁) + b/(2a)(1-e^{-2a(t₂-t₁)})`. Origine des temps `t₁`
quelconque. Méthode : absolue continuité de `ℒ∘γ` et dérivée presque partout égale à la dérivée
formelle de B1. -/
theorem lyapL_le_segment [NeZero N] {P : EnergyParams N d} (h : EnergyHyp P)
    (hzeta : 0 ≤ P.zeta) {kappa3 : ℝ}
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → StateVec N d} (hc : ContinuousOn γ (Icc a b))
    (hs : IsCaratheodorySolutionOn γ (F_A_bundle G P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta
      P.kappa1 P.kappa2 kappa3 u) a (γ a) (Icc a b))
    (htr : ∀ t ∈ Icc a b, ∀ i, ‖(stateVecToContinuousState (γ t)).tau i‖ ≤ P.taubar)
    {t1 t2 : ℝ} (ha1 : a ≤ t1) (h12 : t1 ≤ t2) (h2b : t2 ≤ b) :
    lyapL P.lam P.eps (stateVecToContinuousState (γ t2))
      ≤ Real.exp (-2 * P.a * (t2 - t1)) * lyapL P.lam P.eps (stateVecToContinuousState (γ t1))
        + P.b / (2 * P.a) * (1 - Real.exp (-2 * P.a * (t2 - t1))) := by
  have hsub : Icc t1 t2 ⊆ Icc a b := Icc_subset_Icc ha1 h2b
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_segment hp hab hc hs
  have hγAC : AbsolutelyContinuousOnInterval γ t1 t2 :=
    (hK.mono (by rw [uIcc_of_le h12]; exact hsub)).absolutelyContinuousOnInterval
  have hAC : AbsolutelyContinuousOnInterval
      (fun s => lyapL P.lam P.eps (stateVecToContinuousState (γ s))) t1 t2 :=
    ac_lyapL_comp h.hlam
      (fun i => (projH i).lipschitzWith.comp_absolutelyContinuousOnInterval hγAC)
      (fun i => (projV i).lipschitzWith.comp_absolutelyContinuousOnInterval hγAC)
      (fun i => (projTau i).lipschitzWith.comp_absolutelyContinuousOnInterval hγAC)
  have hfacts := (segment_facts hp hab hc hs).2.2.1
  have hIoo : ∀ᵐ x ∂volume.restrict (Icc t1 t2), x ∈ Ioo t1 t2 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioo
  have hD : ∀ᵐ t ∂volume.restrict (Icc t1 t2), ∃ D,
      HasDerivAt (fun s => lyapL P.lam P.eps (stateVecToContinuousState (γ s))) D t
        ∧ D ≤ -2 * P.a * lyapL P.lam P.eps (stateVecToContinuousState (γ t)) + P.b := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hfacts, hIoo] with t hder ht
    have hγd := hder.hasDerivAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
    set z := stateVecToContinuousState (γ t) with hz
    have hHd : ∀ i, HasDerivAt (fun s => (stateVecToContinuousState (γ s)).H i)
        (F_A_H z i) t := fun i => (projH i).hasFDerivAt.comp_hasDerivAt t hγd
    have hVd : ∀ i, HasDerivAt (fun s => (stateVecToContinuousState (γ s)).V i)
        (F_A_V G P.lam P.gamma0 P.gamma1 P.zeta u t z i) t :=
      fun i => (projV i).hasFDerivAt.comp_hasDerivAt t hγd
    have hτd : ∀ i, HasDerivAt (fun s => (stateVecToContinuousState (γ s)).tau i)
        (F_A_tau G P.alpha P.beta z i) t :=
      fun i => (projTau i).hasFDerivAt.comp_hasDerivAt t hγd
    refine ⟨formalDerivL P G u t z, hasDerivAt_lyapL_comp h.hlam hHd hVd hτd, ?_⟩
    exact h.formalDerivL_le P G u t z hzeta (hp.hu_umax t)
      (htr t (hsub (Ioo_subset_Icc_self ht)))
  exact le_of_ae_hasDerivAt_le_linear
    (f := fun s => lyapL P.lam P.eps (stateVecToContinuousState (γ s))) h.a_pos h12 hAC hD

end Segment

/-! ## Propagation sur l'exécution hybride -/

section Hybrid

variable {G0 : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV t0 : ℝ} {x0 : StateVec N d}

/-- **Invariance de la trace aux sauts** : l'état post-saut a la même trace que l'état pré-saut
(`fullJumpStep_tau`, A). -/
theorem tau_after_jump
    {e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0} {j : ℕ} (hj : IsEnabledJump e j) :
    (stateVecToContinuousState (e.state (j + 1) (e.segStart (j + 1)))).tau
      = (stateVecToContinuousState (e.state j (e.segStart (j + 1)))).tau := by
  obtain ⟨_, _, hjump⟩ := hj
  rw [hjump, stateVecToContinuousState_continuousStateToStateVec, fullJumpStep_tau]

/-- Borne de trace aux instants de début de segment, par récurrence sur les pas. -/
theorem norm_tau_le_segStart
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) (i : Fin N) :
    ∀ j, (∀ k < j, IsCaratheodoryStep e k) →
      ‖(stateVecToContinuousState (e.state j (e.segStart j))).tau i‖
        ≤ max ‖(stateVecToContinuousState x0).tau i‖ (alpha * Real.sqrt d / beta)
  | 0, _ => by rw [e.segStart_zero, e.state_zero_t0]; exact le_max_left _ _
  | j + 1, hk => by
    obtain ⟨⟨hc, hs, -⟩, hjump⟩ := hk j (Nat.lt_succ_self j)
    have ih := norm_tau_le_segStart hp e i j
      (fun k hk' => hk k (hk'.trans (Nat.lt_succ_self j)))
    have hab : e.segStart j ≤ e.segStart (j + 1) := e.segStart_mono (Nat.le_succ j)
    have hseg := norm_tau_le_segment hp hab hc hs i ⟨hab, le_rfl⟩
    rw [tau_after_jump hjump]
    exact hseg.trans (max_le ih (le_max_right _ _))

/-- **Borne de trace sur tout le domaine hybride** :
`‖τ_i(t,j)‖ ≤ max(‖τ_i(t₀)‖, α√d/β)` pour tout `(t,j)` du domaine (pas et flot final). La
démonstration n'utilise que l'équation de `τ` et l'invariance aux sauts ; aucune borne énergétique.
-/
theorem norm_tau_le_hybridDomain
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) {p : ℝ × ℕ} (hpD : p ∈ hybridDomain e) (i : Fin N) :
    ‖(stateVecToContinuousState (e.state p.2 p.1)).tau i‖
      ≤ max ‖(stateVecToContinuousState x0).tau i‖ (alpha * Real.sqrt d / beta) := by
  obtain ⟨hprev, ⟨⟨⟨hc, hs, -⟩, -⟩, ht⟩ | ⟨⟨hc, hs, -⟩, ht⟩⟩ := hpD
  · exact (norm_tau_le_segment hp (e.segStart_mono (Nat.le_succ p.2)) hc hs i ht).trans
      (max_le (norm_tau_le_segStart hp e i p.2 hprev) (le_max_right _ _))
  · have ht' : e.segStart p.2 ≤ p.1 := ht
    exact (norm_tau_le_segment hp ht' (hc.mono Icc_subset_Ici_self)
      (fun t ht'' => hs t (Icc_subset_Ici_self ht'')) i ⟨ht', le_rfl⟩).trans
      (max_le (norm_tau_le_segStart hp e i p.2 hprev) (le_max_right _ _))

/-- Forme `τ̄` : si `‖τ_i(t₀)‖ ≤ τ̄` et `α√d/β ≤ τ̄`, la trace reste bornée par `τ̄` sur tout le
domaine hybride. -/
theorem norm_tau_le_taubar_hybridDomain {taubar : ℝ}
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) (h0 : ∀ i, ‖(stateVecToContinuousState x0).tau i‖ ≤ taubar)
    (hα : alpha * Real.sqrt d / beta ≤ taubar) {p : ℝ × ℕ} (hpD : p ∈ hybridDomain e)
    (i : Fin N) : ‖(stateVecToContinuousState (e.state p.2 p.1)).tau i‖ ≤ taubar :=
  (norm_tau_le_hybridDomain hp e hpD i).trans (max_le (h0 i) hα)

/-- La valeur du manuscrit `τ̄ = max_i max{‖τ_i(t₀)‖, α√d/β}` (`taubarOf`, B1) convient. -/
theorem norm_tau_le_taubarOf_hybridDomain
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) {p : ℝ × ℕ} (hpD : p ∈ hybridDomain e) (i : Fin N) :
    ‖(stateVecToContinuousState (e.state p.2 p.1)).tau i‖
      ≤ taubarOf alpha beta (stateVecToContinuousState x0).tau :=
  norm_tau_le_taubar_hybridDomain hp e (norm_le_taubarOf alpha beta _) (le_taubarOf alpha beta _)
    hpD i

end Hybrid

section HybridEnergy

variable {G0 : Graph N} {kappa3 : ℝ} {u : ℝ → Fin N → InternalVec d} {Theta rP rV t0 : ℝ}
  {x0 : StateVec N d} {P : EnergyParams N d}

/-- **Borne uniforme de `Γ`** sur le domaine hybride : `Γ_i ≤ Γ̄`. -/
theorem Gamma_le_hybridDomain (hgamma1 : 0 ≤ P.gamma1)
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    (e : HybridExecution G0 P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2
      kappa3 u Theta rP rV t0 x0)
    (h0 : ∀ i, ‖(stateVecToContinuousState x0).tau i‖ ≤ P.taubar)
    (hα : P.alpha * Real.sqrt d / P.beta ≤ P.taubar) {p : ℝ × ℕ} (hpD : p ∈ hybridDomain e)
    (i : Fin N) :
    Gamma P.gamma0 P.gamma1 ((stateVecToContinuousState (e.state p.2 p.1)).tau i) ≤ P.Gbar :=
  Gamma_le P _ hgamma1 i (norm_tau_le_taubar_hybridDomain hp e h0 hα hpD i)

/-- **Borne de la variation de `M`** sur le domaine hybride : `‖DM(τ_i)[τ̇_i] y‖ ≤ μ‖y‖`, où `τ̇_i`
est le champ `F_A_tau` évalué en l'état courant (`DMmat_mulVec_norm_le_of_le`, A). -/
theorem norm_DMvec_le_hybridDomain (h : EnergyHyp P)
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    (e : HybridExecution G0 P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2
      kappa3 u Theta rP rV t0 x0)
    (h0 : ∀ i, ‖(stateVecToContinuousState x0).tau i‖ ≤ P.taubar)
    (hα : P.alpha * Real.sqrt d / P.beta ≤ P.taubar) {p : ℝ × ℕ} (hpD : p ∈ hybridDomain e)
    (i : Fin N) (y : InternalVec d) :
    ‖DMvec P.lam ((stateVecToContinuousState (e.state p.2 p.1)).tau i)
        (F_A_tau (e.graph p.2) P.alpha P.beta (stateVecToContinuousState (e.state p.2 p.1)) i) y‖
      ≤ P.mu * ‖y‖ :=
  DMmat_mulVec_norm_le_of_le P.lam P.alpha P.beta P.taubar _ _ y h.hlam h.halpha h.hbeta
    h.htaubar (norm_F_A_tau_le P (e.graph p.2) _ h.halpha h.hbeta i
      (norm_tau_le_taubar_hybridDomain hp e h0 hα hpD i))

/-- **Estimation de flot sur un pas** de l'exécution hybride : pour tout sous-segment
`[t₁,t₂] ⊆ [segStart j, segStart (j+1)]`,
`ℒ(t₂) ≤ e^{-2a(t₂-t₁)}ℒ(t₁) + b/(2a)(1-e^{-2a(t₂-t₁)})`. -/
theorem lyapL_le_step [NeZero N] (h : EnergyHyp P) (hzeta : 0 ≤ P.zeta)
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    (e : HybridExecution G0 P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2
      kappa3 u Theta rP rV t0 x0)
    (h0 : ∀ i, ‖(stateVecToContinuousState x0).tau i‖ ≤ P.taubar)
    (hα : P.alpha * Real.sqrt d / P.beta ≤ P.taubar) {j : ℕ}
    (hprev : ∀ k < j, IsCaratheodoryStep e k) (hj : IsCaratheodoryStep e j) {t1 t2 : ℝ}
    (h1 : e.segStart j ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 ≤ e.segStart (j + 1)) :
    lyapL P.lam P.eps (stateVecToContinuousState (e.state j t2))
      ≤ Real.exp (-2 * P.a * (t2 - t1)) * lyapL P.lam P.eps (stateVecToContinuousState (e.state j t1))
        + P.b / (2 * P.a) * (1 - Real.exp (-2 * P.a * (t2 - t1))) :=
  lyapL_le_segment h hzeta hp (e.segStart_mono (Nat.le_succ j)) hj.1.1 hj.1.2.1
    (fun t ht i => norm_tau_le_taubar_hybridDomain hp e h0 hα (p := (t, j))
      ⟨hprev, Or.inl ⟨hj, ht⟩⟩ i) h1 h12 h2

/-- **Estimation de flot sur le flot final** : pour tout `segStart j ≤ t₁ ≤ t₂`. -/
theorem lyapL_le_finalFlow [NeZero N] (h : EnergyHyp P) (hzeta : 0 ≤ P.zeta)
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    (e : HybridExecution G0 P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2
      kappa3 u Theta rP rV t0 x0)
    (h0 : ∀ i, ‖(stateVecToContinuousState x0).tau i‖ ≤ P.taubar)
    (hα : P.alpha * Real.sqrt d / P.beta ≤ P.taubar) {j : ℕ}
    (hprev : ∀ k < j, IsCaratheodoryStep e k) (hj : IsCaratheodoryFinalFlow e j) {t1 t2 : ℝ}
    (h1 : e.segStart j ≤ t1) (h12 : t1 ≤ t2) :
    lyapL P.lam P.eps (stateVecToContinuousState (e.state j t2))
      ≤ Real.exp (-2 * P.a * (t2 - t1)) * lyapL P.lam P.eps (stateVecToContinuousState (e.state j t1))
        + P.b / (2 * P.a) * (1 - Real.exp (-2 * P.a * (t2 - t1))) :=
  lyapL_le_segment h hzeta hp (h1.trans h12) (hj.1.mono Icc_subset_Ici_self)
    (fun t ht => hj.2.1 t (Icc_subset_Ici_self ht))
    (fun t ht i => norm_tau_le_taubar_hybridDomain hp e h0 hα (p := (t, j))
      ⟨hprev, Or.inr ⟨hj, ht.1⟩⟩ i) h1 h12 le_rfl

/-- Forme affaiblie du manuscrit : `e^{-2aT}ℒ + b/(2a)(1-e^{-2aT}) ≤ e^{-2aT}ℒ + b/(2a)`. -/
theorem flowBound_le (h : EnergyHyp P) (L T : ℝ) :
    Real.exp (-2 * P.a * T) * L + P.b / (2 * P.a) * (1 - Real.exp (-2 * P.a * T))
      ≤ Real.exp (-2 * P.a * T) * L + P.b / (2 * P.a) := by
  have hC : 0 ≤ P.b / (2 * P.a) := div_nonneg h.b_nonneg (by linarith [h.a_pos])
  have := Real.exp_pos (-2 * P.a * T)
  nlinarith

end HybridEnergy

end IWS.AnnexB
