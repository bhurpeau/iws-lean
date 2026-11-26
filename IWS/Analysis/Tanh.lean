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

/-- `tanh` est strictement positive sur `(0, ∞)`. -/
theorem tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < tanh x := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.mpr hx) (cosh_pos x)

/-- `tanh` est impaire. -/
theorem tanh_neg' (x : ℝ) : tanh (-x) = -tanh x := Real.tanh_neg x

/-- `tanh x < x` pour `x > 0`. -/
theorem tanh_lt_self {x : ℝ} (hx : 0 < x) : tanh x < x := by
  have hmono : StrictMonoOn (fun y => y - tanh y) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (continuous_id.sub continuous_tanh).continuousOn
    · intro y hy
      rw [interior_Ici] at hy
      have hd : HasDerivAt (fun y => y - tanh y) (1 - (1 - tanh y ^ 2)) y :=
        (hasDerivAt_id y).sub (hasDerivAt_tanh y)
      rw [hd.deriv]
      have := tanh_pos_of_pos hy
      nlinarith
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simp at this
  linarith

/-- `φ(x) = x / tanh x`. -/
noncomputable def xOverTanh (x : ℝ) : ℝ := x / tanh x

/-- **`x / tanh x` est strictement croissante sur `(0, ∞)`.** Après réduction,
`φ' > 0 ⇔ sinh x cosh x > x ⇔ sinh(2x) > 2x`. -/
theorem strictMonoOn_xOverTanh : StrictMonoOn xOverTanh (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro y hy
    exact (continuousAt_id.div continuous_tanh.continuousAt
      (tanh_pos_of_pos hy).ne').continuousWithinAt
  · intro y hy
    rw [interior_Ioi] at hy
    have ht := tanh_pos_of_pos hy
    have hd : HasDerivAt xOverTanh ((1 * tanh y - y * (1 - tanh y ^ 2)) / tanh y ^ 2) y :=
      (hasDerivAt_id y).div (hasDerivAt_tanh y) ht.ne'
    rw [hd.deriv]
    apply div_pos _ (by positivity)
    -- `tanh y - y (1 - tanh² y) > 0` ⇔ `sinh y cosh y > y`
    have hc := cosh_pos y
    have hy0 : 0 < y := hy
    have h2 : 2 * y < sinh (2 * y) := self_lt_sinh_iff.mpr (by linarith)
    rw [sinh_two_mul] at h2
    have hsq : cosh y ^ 2 - sinh y ^ 2 = 1 := by rw [cosh_sq]; ring
    rw [tanh_eq_sinh_div_cosh]
    rw [show 1 * (sinh y / cosh y) - y * (1 - (sinh y / cosh y) ^ 2) =
        (sinh y * cosh y - y * (cosh y ^ 2 - sinh y ^ 2)) / cosh y ^ 2 by field_simp, hsq]
    apply div_pos _ (by positivity)
    linarith

/-- **Unicité de la racine positive de `x = c tanh x`.** -/
theorem eq_of_eq_mul_tanh {c x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxe : x = c * tanh x) (hye : y = c * tanh y) : x = y := by
  have hcx : xOverTanh x = c := by
    unfold xOverTanh; rw [div_eq_iff (tanh_pos_of_pos hx).ne']; exact hxe
  have hcy : xOverTanh y = c := by
    unfold xOverTanh; rw [div_eq_iff (tanh_pos_of_pos hy).ne']; exact hye
  exact strictMonoOn_xOverTanh.injOn hx hy (hcx.trans hcy.symm)

end Real
