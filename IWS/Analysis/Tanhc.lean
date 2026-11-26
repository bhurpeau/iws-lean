import IWS.Analysis.Tanh
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# La fonction `tanhc x = tanh x / x`, prolongée par `1` en `0` (Annexe D, D5a)

On définit `tanhc := dslope tanh 0`. C'est `tanh x / x` pour `x ≠ 0`, et `tanh'(0) = 1` en `0`.
Comme `tanh = sinh / cosh` est analytique, `tanhc` l'est aussi partout (`AnalyticAt.dslope`), donc
de classe `C^∞` : on évite la représentation intégrale `∫₀¹ sech²(tx) dt`.

## Résultats

* `tanhc_zero`, `tanhc_of_ne_zero`, `mul_tanhc` : `tanhc 0 = 1`, `tanhc x = tanh x / x`,
  `x · tanhc x = tanh x` (pour tout `x`) ;
* `analyticAt_tanhc`, `contDiff_tanhc` : analyticité et régularité `C^∞` ;
* `tanhc_neg` : `tanhc` est paire ;
* `hasDerivAt_tanhc_zero` : `tanhc'(0) = 0` ;
* `hasDerivAt_deriv_tanhc_zero` : `tanhc''(0) = -2/3`, obtenu en dérivant trois fois
  `x · tanhc x = tanh x`.
-/

open Real
open scoped ContDiff

namespace Real

/-- `tanhc x = tanh x / x`, prolongée par `1` en `0`. -/
noncomputable def tanhc : ℝ → ℝ := dslope tanh 0

lemma analyticAt_tanh (x : ℝ) : AnalyticAt ℝ tanh x := by
  have hfun : tanh = fun y => sinh y / cosh y := funext fun y => tanh_eq_sinh_div_cosh y
  rw [hfun]
  exact analyticAt_sinh.div analyticAt_cosh (cosh_pos x).ne'

theorem analyticAt_tanhc (x : ℝ) : AnalyticAt ℝ tanhc x := (analyticAt_tanh x).dslope 0

theorem contDiff_tanhc {n : WithTop ℕ∞} : ContDiff ℝ n tanhc :=
  contDiff_iff_contDiffAt.mpr fun x => (analyticAt_tanhc x).contDiffAt

theorem tanhc_zero : tanhc 0 = 1 := by
  rw [tanhc, dslope_same, deriv_tanh]; simp

theorem tanhc_of_ne_zero {x : ℝ} (hx : x ≠ 0) : tanhc x = tanh x / x := by
  rw [tanhc, dslope_of_ne _ hx, slope_def_field]; simp

theorem mul_tanhc (x : ℝ) : x * tanhc x = tanh x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [tanhc_of_ne_zero hx]; field_simp

theorem tanhc_neg (x : ℝ) : tanhc (-x) = tanhc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [tanhc_of_ne_zero hx, tanhc_of_ne_zero (neg_ne_zero.mpr hx), Real.tanh_neg, neg_div_neg_eq]

theorem differentiable_tanhc : Differentiable ℝ tanhc :=
  (contDiff_tanhc (n := 1)).differentiable one_ne_zero

/-- **`tanhc'(0) = 0`** : `tanhc` est paire et dérivable. -/
theorem hasDerivAt_tanhc_zero : HasDerivAt tanhc 0 0 := by
  have hd := (differentiable_tanhc 0).hasDerivAt
  have heven : deriv tanhc 0 = -deriv tanhc 0 := by
    have h := deriv_comp_neg (f := tanhc) (x := 0)
    simp only [neg_zero] at h
    rw [← h]
    congr 1
    funext y
    exact (tanhc_neg y).symm
  have : deriv tanhc 0 = 0 := by linarith
  rwa [this] at hd

private lemma contDiff_deriv_tanhc : ContDiff ℝ ∞ (deriv tanhc) :=
  (contDiff_infty_iff_deriv.mp (contDiff_tanhc (n := ∞))).2

/-- `tanhc x + x tanhc' x = 1 - tanh² x`. -/
private lemma id1 (x : ℝ) : tanhc x + x * deriv tanhc x = 1 - tanh x ^ 2 := by
  have h1 : HasDerivAt (fun y => y * tanhc y) (1 * tanhc x + x * deriv tanhc x) x :=
    (hasDerivAt_id x).mul (differentiable_tanhc x).hasDerivAt
  have hfun : (fun y => y * tanhc y) = tanh := funext mul_tanhc
  rw [hfun] at h1
  have := h1.unique (hasDerivAt_tanh x)
  linarith

/-- `2 tanhc' x + x tanhc'' x = -2 tanh x (1 - tanh² x)`. -/
private lemma id2 (x : ℝ) :
    2 * deriv tanhc x + x * deriv (deriv tanhc) x = -2 * tanh x * (1 - tanh x ^ 2) := by
  have hd1 : Differentiable ℝ (deriv tanhc) := contDiff_deriv_tanhc.differentiable (by simp)
  have hL : HasDerivAt (fun y => tanhc y + y * deriv tanhc y)
      (deriv tanhc x + (1 * deriv tanhc x + x * deriv (deriv tanhc) x)) x :=
    (differentiable_tanhc x).hasDerivAt.add ((hasDerivAt_id x).mul (hd1 x).hasDerivAt)
  have hR : HasDerivAt (fun y => 1 - tanh y ^ 2) (-(2 * tanh x * (1 - tanh x ^ 2))) x := by
    simpa using ((hasDerivAt_tanh x).pow 2).const_sub 1
  have hfun : (fun y => tanhc y + y * deriv tanhc y) = fun y => 1 - tanh y ^ 2 := funext id1
  rw [hfun] at hL
  have := hL.unique hR
  linarith

/-- **`tanhc''(0) = -2/3`.** -/
theorem hasDerivAt_deriv_tanhc_zero : HasDerivAt (deriv tanhc) (-2 / 3) 0 := by
  have hd1 : Differentiable ℝ (deriv tanhc) := contDiff_deriv_tanhc.differentiable (by simp)
  have hd2 : Differentiable ℝ (deriv (deriv tanhc)) :=
    ((contDiff_infty_iff_deriv.mp contDiff_deriv_tanhc).2).differentiable (by simp)
  have hL : HasDerivAt (fun y => 2 * deriv tanhc y + y * deriv (deriv tanhc) y)
      (2 * deriv (deriv tanhc) 0 + (1 * deriv (deriv tanhc) 0 + 0 * deriv (deriv (deriv tanhc)) 0))
      0 :=
    ((hd1 0).hasDerivAt.const_mul 2).add ((hasDerivAt_id 0).mul (hd2 0).hasDerivAt)
  have hR : HasDerivAt (fun y => -2 * tanh y * (1 - tanh y ^ 2))
      (-2 * (1 - tanh 0 ^ 2) * (1 - tanh 0 ^ 2) + -2 * tanh 0 * (-(2 * tanh 0 * (1 - tanh 0 ^ 2))))
      0 := by
    have h1 := hasDerivAt_tanh 0
    have h2 : HasDerivAt (fun y => 1 - tanh y ^ 2) (-(2 * tanh 0 * (1 - tanh 0 ^ 2))) 0 := by
      simpa using ((hasDerivAt_tanh 0).pow 2).const_sub 1
    exact (h1.const_mul (-2)).mul h2
  have hfun : (fun y => 2 * deriv tanhc y + y * deriv (deriv tanhc) y) =
      fun y => -2 * tanh y * (1 - tanh y ^ 2) := funext id2
  rw [hfun] at hL
  have h := hL.unique hR
  simp at h
  have : deriv (deriv tanhc) 0 = -2 / 3 := by linarith
  rw [← this]
  exact (hd1 0).hasDerivAt

end Real
