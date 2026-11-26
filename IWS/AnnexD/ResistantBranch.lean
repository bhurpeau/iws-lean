import IWS.AnnexD.ForcedBranch
import IWS.AnnexC.BranchSlope
import IWS.Analysis.Tanhc
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Annexe D, D5b–D5c : la branche résistante par le théorème des fonctions implicites

Annexe D, § « Équation de la branche d'équilibre » et § « Naissance transcritique ». Les
équilibres non nuls `(x, 0, θ*(x, g))` sont les zéros du résidu divisé

  `G(g, x) = m(r(x, g)) - ζ tanhc x`,   `r(x, g) = √2 (α tanh x + g w)/β`   (`Gres`).

Le résidu complet est `F = x · G` : c'est la fonction de branche `Gfun` de C3
(`Gfun_forced_eq`).

## Résultats

* `Gres_crit` : `G(g_c, 0) = 0` ;
* `hasFDerivAt_Gres_crit` : `∂ₓG(g_c, 0) = m₁ A ≠ 0` et `∂_g G(g_c, 0) = m₁ B`, avec
  `A = √2 α/β`, `B = √2 w/β` et `m₁ = m'(τ_ign) < 0` ;
* `xRes` : la branche implicite, `xRes g_c = 0` (`xRes_crit`), `C^∞` en `g_c`
  (`contDiffAt_xRes`) ;
* `eventually_Gres_eq_zero_iff` : **unicité locale**, près de `(g_c, 0)`, `G(g, x) = 0 ⇔ x = xRes g` ;
* `hasDerivAt_xRes` : `xRes'(g_c) = -w/α` ;
* `xRes_neg_of_gt`, `xRes_pos_of_lt` : `xRes g < 0` pour `g > g_c` proche (branche
  **antiparallèle**) et `xRes g > 0` pour `g < g_c` proche ;
* `eventually_equilibrium_iff` (D5c) : près de `(g_c, 0)`, `(x, 0, θ*(x, g))` est un équilibre
  forcé **si et seulement si** `x = 0` ou `x = xRes g`. Les deux branches se croisent en `g_c`.

**Ce qui n'est pas encore démontré ici** : l'échange de stabilité (D6). Le nom de « bifurcation
transcritique » est réservé au théorème assemblé.

## Hypothèses

`λ ≥ 0`, `1/(1+λ) < ζ < 1`, `α > 0`, `β > 0`, `w > 0`.
-/

open Real Filter Topology Set

namespace IWS.AnnexD

open IWS.AnnexC

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {lam α β ζ w : ℝ}

/-- Le résidu divisé `G(g, x) = m(√2 (α tanh x + g w)/β) - ζ tanhc x`. -/
noncomputable def Gres (lam α β ζ w : ℝ) (q : ℝ × ℝ) : ℝ :=
  mpar lam (√2 / β * (α * tanh q.2 + q.1 * w)) - ζ * tanhc q.2

/-- **Le résidu complet est `x · G`.** La fonction de branche `Gfun` de C3, pour les paramètres
forcés, vaut `x · G(g, x)`. -/
theorem Gfun_forced_eq (γ₀ γ₁ g x : ℝ) :
    Gfun (forcedParams lam γ₀ γ₁ α β ζ g w) x = x * Gres lam α β ζ w (g, x) := by
  unfold Gfun Gres ϑEq
  simp only [forcedParams]
  rw [mul_sub, ← mul_tanhc x]
  ring_nf

/-- Le point critique `(g_c, 0)`. -/
noncomputable def critPt (lam β ζ w : ℝ) : ℝ × ℝ := (gCrit lam β ζ w, 0)

lemma r_crit (hβ : 0 < β) (hw : 0 < w) :
    √2 / β * (α * tanh 0 + gCrit lam β ζ w * w) = tauIgn lam ζ := by
  unfold gCrit
  have := sqrt2_pos
  simp only [Real.tanh_zero, mul_zero, zero_add]
  field_simp

/-- **`G(g_c, 0) = 0`.** -/
theorem Gres_crit (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hβ : 0 < β)
    (hw : 0 < w) : Gres lam α β ζ w (critPt lam β ζ w) = 0 := by
  unfold Gres critPt
  simp only
  rw [r_crit hβ hw, (mpar_tauIgn hlam hlow hhigh).2, tanhc_zero]
  ring

theorem contDiff_Gres (hlam : 0 ≤ lam) {n : WithTop ℕ∞} : ContDiff ℝ n (Gres lam α β ζ w) := by
  unfold Gres
  have ht : ContDiff ℝ n (fun q : ℝ × ℝ => tanh q.2) := Real.contDiff_tanh.comp contDiff_snd
  exact ((contDiff_mpar hlam).comp (contDiff_const.mul ((contDiff_const.mul ht).add
    (contDiff_fst.mul contDiff_const)))).sub (contDiff_const.mul (contDiff_tanhc.comp contDiff_snd))

/-- La dérivée partielle en `x`, le long de la droite `t ↦ (g, t)`. -/
private lemma fderiv_Gres_inr (hlam : 0 ≤ lam) (g : ℝ) :
    fderiv ℝ (Gres lam α β ζ w) (g, 0) (0, 1) =
      mparDeriv lam (√2 / β * (α * tanh 0 + g * w)) * (√2 / β * α) := by
  have hL := ((contDiff_Gres (α := α) (β := β) (ζ := ζ) (w := w) hlam (n := 1)).differentiable
    one_ne_zero (g, 0)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (g, t)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const 0 g).prodMk (hasDerivAt_id 0)
  have h1 := hL.comp_hasDerivAt (x := (0 : ℝ)) hline
  have hr : HasDerivAt (fun t : ℝ => √2 / β * (α * tanh t + g * w)) (√2 / β * (α * (1 - tanh 0 ^ 2))) 0 :=
    (((Real.hasDerivAt_tanh 0).const_mul α).add_const (g * w)).const_mul (√2 / β)
  have hm := HasDerivAt.comp (h := fun t : ℝ => √2 / β * (α * tanh t + g * w)) (h₂ := mpar lam) 0
    (hasDerivAt_mpar hlam _) hr
  have h2 := hm.sub (hasDerivAt_tanhc_zero.const_mul ζ)
  have := h1.unique h2
  rw [this]; simp only [Real.tanh_zero]; ring

/-- La dérivée partielle en `g`, le long de la droite `t ↦ (t, 0)`. -/
private lemma fderiv_Gres_inl (hlam : 0 ≤ lam) (g : ℝ) :
    fderiv ℝ (Gres lam α β ζ w) (g, 0) (1, 0) =
      mparDeriv lam (√2 / β * (α * tanh 0 + g * w)) * (√2 / β * w) := by
  have hL := ((contDiff_Gres (α := α) (β := β) (ζ := ζ) (w := w) hlam (n := 1)).differentiable
    one_ne_zero (g, 0)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) g :=
    (hasDerivAt_id g).prodMk (hasDerivAt_const g 0)
  have h1 := hL.comp_hasDerivAt (x := g) hline
  have hr : HasDerivAt (fun t : ℝ => √2 / β * (α * tanh 0 + t * w)) (√2 / β * (1 * w)) g :=
    (((hasDerivAt_id g).mul_const w).const_add (α * tanh 0)).const_mul (√2 / β)
  have hm := HasDerivAt.comp (h := fun t : ℝ => √2 / β * (α * tanh 0 + t * w)) (h₂ := mpar lam) g
    (hasDerivAt_mpar hlam _) hr
  have h2 := hm.sub_const (ζ * tanhc 0)
  have := h1.unique h2
  rw [this]; ring

/-- `m₁ = m'(τ_ign) < 0`. -/
lemma m1_neg (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) :
    mparDeriv lam (tauIgn lam ζ) < 0 := by
  have hlam' : 0 < lam := by
    by_contra h
    have : lam = 0 := le_antisymm (not_lt.mp h) hlam
    rw [this] at hlow; linarith
  exact mparDeriv_neg hlam' (mpar_tauIgn hlam hlow hhigh).1

/-- Une forme linéaire `ℓ : ℝ →L[ℝ] ℝ` telle que `ℓ 1 = c ≠ 0` est inversible. -/
private lemma eq_unitsEquivAut {ℓ : ℝ →L[ℝ] ℝ} {c : ℝ} (h1 : ℓ 1 = c) (hc : c ≠ 0) :
    ℓ = (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc) : ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.ext_ring (by simp [h1])

/-- Le coefficient `∂ₓG(g_c, 0) = m₁ A`. -/
noncomputable def GxCrit (lam α β ζ : ℝ) : ℝ := mparDeriv lam (tauIgn lam ζ) * (√2 / β * α)

/-- Le coefficient `∂_g G(g_c, 0) = m₁ B`. -/
noncomputable def GgCrit (lam β ζ w : ℝ) : ℝ := mparDeriv lam (tauIgn lam ζ) * (√2 / β * w)

lemma GxCrit_neg (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hα : 0 < α)
    (hβ : 0 < β) : GxCrit lam α β ζ < 0 := by
  unfold GxCrit
  have := sqrt2_pos
  exact mul_neg_of_neg_of_pos (m1_neg hlam hlow hhigh) (by positivity)

private lemma fderiv_inr (hlam : 0 ≤ lam) (hβ : 0 < β) (hw : 0 < w) :
    (fderiv ℝ (Gres lam α β ζ w) (critPt lam β ζ w) ∘L .inr ℝ ℝ ℝ) 1 = GxCrit lam α β ζ := by
  have := fderiv_Gres_inr (α := α) (β := β) (ζ := ζ) (w := w) hlam (gCrit lam β ζ w)
  rw [r_crit hβ hw] at this
  exact this

private lemma fderiv_inl (hlam : 0 ≤ lam) (hβ : 0 < β) (hw : 0 < w) :
    (fderiv ℝ (Gres lam α β ζ w) (critPt lam β ζ w) ∘L .inl ℝ ℝ ℝ) 1 = GgCrit lam β ζ w := by
  have := fderiv_Gres_inl (α := α) (β := β) (ζ := ζ) (w := w) hlam (gCrit lam β ζ w)
  rw [r_crit hβ hw] at this
  exact this

open scoped ContDiff in
private lemma isInvertible_inr (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1)
    (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) :
    (fderiv ℝ (Gres lam α β ζ w) (critPt lam β ζ w) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
  rw [eq_unitsEquivAut (fderiv_inr hlam hβ hw) (GxCrit_neg hlam hlow hhigh hα hβ).ne]
  exact ContinuousLinearMap.isInvertible_equiv

open scoped ContDiff

/-- La branche implicite `x = xRes(g)`, définie près de `g_c`. -/
noncomputable def xRes (lam α β ζ w : ℝ) (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam))
    (hhigh : ζ < 1) (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) : ℝ → ℝ :=
  ((contDiff_Gres (α := α) (β := β) (ζ := ζ) (w := w) hlam (n := ∞)).contDiffAt
    (x := critPt lam β ζ w)).implicitFunction (by simp)
    (isInvertible_inr hlam hlow hhigh hα hβ hw)

variable (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hα : 0 < α) (hβ : 0 < β)
  (hw : 0 < w)

include hlam hlow hhigh hα hβ hw

/-- `xRes(g_c) = 0`. -/
theorem xRes_crit : xRes lam α β ζ w hlam hlow hhigh hα hβ hw (gCrit lam β ζ w) = 0 :=
  ContDiffAt.implicitFunction_apply_self _ _ _

/-- **Unicité locale** : près de `(g_c, 0)`, `G(g, x) = 0 ⇔ x = xRes(g)`. -/
theorem eventually_Gres_eq_zero_iff :
    ∀ᶠ q in 𝓝 (critPt lam β ζ w),
      Gres lam α β ζ w q = 0 ↔ xRes lam α β ζ w hlam hlow hhigh hα hβ hw q.1 = q.2 := by
  have h := ContDiffAt.eventually_apply_eq_iff_implicitFunction
    ((contDiff_Gres (α := α) (β := β) (ζ := ζ) (w := w) hlam (n := ∞)).contDiffAt
      (x := critPt lam β ζ w)) (by simp) (isInvertible_inr hlam hlow hhigh hα hβ hw)
  rw [Gres_crit hlam hlow hhigh hβ hw] at h
  exact h

/-- La branche est `C^∞` en `g_c`. -/
theorem contDiffAt_xRes :
    ContDiffAt ℝ ∞ (xRes lam α β ζ w hlam hlow hhigh hα hβ hw) (gCrit lam β ζ w) :=
  ContDiffAt.contDiffAt_implicitFunction _ _ _

/-- **Pente de la branche** : `xRes'(g_c) = -w/α`. -/
theorem hasDerivAt_xRes :
    HasDerivAt (xRes lam α β ζ w hlam hlow hhigh hα hβ hw) (-w / α) (gCrit lam β ζ w) := by
  have h := (ContDiffAt.hasStrictFDerivAt_implicitFunction
    ((contDiff_Gres (α := α) (β := β) (ζ := ζ) (w := w) hlam (n := ∞)).contDiffAt
      (x := critPt lam β ζ w)) (by simp) (isInvertible_inr hlam hlow hhigh hα hβ hw)).hasFDerivAt
  have hGx := (GxCrit_neg hlam hlow hhigh hα hβ).ne
  rw [eq_unitsEquivAut (fderiv_inr hlam hβ hw) hGx, ContinuousLinearMap.inverse_equiv] at h
  have h' : HasDerivAt (xRes lam α β ζ w hlam hlow hhigh hα hβ hw) _ (gCrit lam β ζ w) :=
    h.hasDerivAt
  convert h' using 1
  have hinl := fderiv_inl (α := α) (ζ := ζ) hlam hβ hw
  rw [neg_apply, ContinuousLinearMap.comp_apply, hinl,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply_symm,
    Units.val_inv_eq_inv_val, Units.val_mk0]
  unfold GgCrit GxCrit
  have := sqrt2_pos
  have hm := (m1_neg hlam hlow hhigh).ne
  field_simp

private lemma eventually_sign :
    (∀ᶠ g in 𝓝[>] gCrit lam β ζ w, xRes lam α β ζ w hlam hlow hhigh hα hβ hw g < 0) ∧
      ∀ᶠ g in 𝓝[<] gCrit lam β ζ w, 0 < xRes lam α β ζ w hlam hlow hhigh hα hβ hw g := by
  have hd := hasDerivAt_xRes hlam hlow hhigh hα hβ hw
  have h0 := xRes_crit hlam hlow hhigh hα hβ hw
  have hneg : -w / α < 0 := div_neg_of_neg_of_pos (by linarith) hα
  have hev : ∀ᶠ g in 𝓝[≠] gCrit lam β ζ w,
      slope (xRes lam α β ζ w hlam hlow hhigh hα hβ hw) (gCrit lam β ζ w) g < 0 :=
    hd.tendsto_slope (Iio_mem_nhds hneg)
  constructor
  · filter_upwards [nhdsWithin_mono _ (fun _ h => ne_of_gt h) hev, self_mem_nhdsWithin]
      with g hg hgt
    rw [slope_def_field, h0, sub_zero] at hg
    rcases div_neg_iff.mp hg with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact absurd h2 (not_lt.mpr (sub_pos.mpr hgt).le)
    · exact h1
  · filter_upwards [nhdsWithin_mono _ (fun _ h => ne_of_lt h) hev, self_mem_nhdsWithin]
      with g hg hlt
    rw [slope_def_field, h0, sub_zero] at hg
    rcases div_neg_iff.mp hg with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact h1
    · exact absurd h2 (not_lt.mpr (sub_neg.mpr hlt).le)

/-- **Branche antiparallèle** : `xRes g < 0` pour `g > g_c` proche. -/
theorem xRes_neg_of_gt :
    ∀ᶠ g in 𝓝[>] gCrit lam β ζ w, xRes lam α β ζ w hlam hlow hhigh hα hβ hw g < 0 :=
  (eventually_sign hlam hlow hhigh hα hβ hw).1

/-- `xRes g > 0` pour `g < g_c` proche. -/
theorem xRes_pos_of_lt :
    ∀ᶠ g in 𝓝[<] gCrit lam β ζ w, 0 < xRes lam α β ζ w hlam hlow hhigh hα hβ hw g :=
  (eventually_sign hlam hlow hhigh hα hβ hw).2

/-- **Classification locale des équilibres forcés** (D5c). Près de `(g_c, 0)`, le point
`(x, 0, θ*(x, g))` est un équilibre du système forcé si et seulement si `x = 0` ou
`x = xRes(g)`. Les deux branches se croisent en `g = g_c`. -/
theorem eventually_equilibrium_iff (γ₀ γ₁ : ℝ) :
    ∀ᶠ q in 𝓝 (critPt lam β ζ w),
      Gfun (forcedParams lam γ₀ γ₁ α β ζ q.1 w) q.2 = 0 ↔
        q.2 = 0 ∨ q.2 = xRes lam α β ζ w hlam hlow hhigh hα hβ hw q.1 := by
  filter_upwards [eventually_Gres_eq_zero_iff hlam hlow hhigh hα hβ hw] with q hq
  rw [Gfun_forced_eq, mul_eq_zero, hq]
  exact or_congr Iff.rfl eq_comm

end IWS.AnnexD
