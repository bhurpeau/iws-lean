import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Dérivée et régularité de `tanh`

Mathlib fournit les dérivées de `sinh` et `cosh`, mais pas celle de `tanh`. On l'obtient à
partir de `tanh = sinh / cosh` et de `cosh > 0`, ce qui donne `tanh' = 1 - tanh² = sech²`.
-/

namespace Real

/-- `tanh' = 1 - tanh²`. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have hc : cosh x ≠ 0 := (cosh_pos x).ne'
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) hc
  have hfun : (sinh / cosh) = tanh := funext fun y => (tanh_eq_sinh_div_cosh y).symm
  rw [hfun] at h
  convert h using 1
  rw [tanh_eq_sinh_div_cosh]
  field_simp

theorem deriv_tanh (x : ℝ) : deriv tanh x = 1 - tanh x ^ 2 := (hasDerivAt_tanh x).deriv

/-- `tanh` est de classe `C^∞`. -/
theorem contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n tanh := by
  have hfun : tanh = fun y => sinh y / cosh y := funext fun y => tanh_eq_sinh_div_cosh y
  rw [hfun]
  exact contDiff_sinh.div contDiff_cosh fun y => (cosh_pos y).ne'

theorem continuous_tanh : Continuous tanh := contDiff_tanh.continuous (n := 0)

end Real
