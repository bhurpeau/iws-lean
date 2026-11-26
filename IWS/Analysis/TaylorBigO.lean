import Mathlib.Analysis.Calculus.MeanValue

/-!
# Restes de Taylor en grand O, par le lemme de la moyenne

Mathlib fournit `Convex.isLittleO_pow_succ_real` : si `f(x₀) = 0` et `f' = o((x - x₀)ⁿ)`, alors
`f = o((x - x₀)ⁿ⁺¹)`. On établit ici la version **grand O**, par l'inégalité des accroissements
finis (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`) :

* `isBigO_pow_succ_of_hasDerivAt` : si `f` est dérivable près de `x₀`, `f(x₀) = 0` et
  `f' = O((x - x₀)ⁿ)`, alors `f = O((x - x₀)ⁿ⁺¹)`.

Itérée, elle donne des restes de Taylor d'ordre arbitraire à partir de la dérivabilité des
dérivées successives.
-/

open Filter Topology Asymptotics Metric

namespace IWS.Analysis

/-- **Lemme de la moyenne en grand O.** -/
theorem isBigO_pow_succ_of_hasDerivAt {f f' : ℝ → ℝ} {x₀ : ℝ} {n : ℕ}
    (hd : ∀ᶠ x in 𝓝 x₀, HasDerivAt f (f' x) x) (h0 : f x₀ = 0)
    (hf' : f' =O[𝓝 x₀] fun x => (x - x₀) ^ n) :
    f =O[𝓝 x₀] fun x => (x - x₀) ^ (n + 1) := by
  obtain ⟨C₀, hC₀⟩ := hf'.bound
  set C := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC : ∀ᶠ x in 𝓝 x₀, ‖f' x‖ ≤ C * ‖(x - x₀) ^ n‖ := hC₀.mono fun x hx =>
    hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hd.and hC)
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds x₀ hε] with x hx
  set ρ := |x - x₀|
  have hρ : ρ < ε := by simpa [ρ, Real.dist_eq] using hx
  have hsub : closedBall x₀ ρ ⊆ ball x₀ ε := closedBall_subset_ball hρ
  have hderiv : ∀ y ∈ closedBall x₀ ρ, HasDerivWithinAt f (f' y) (closedBall x₀ ρ) y :=
    fun y hy => ((hball y (hsub hy)).1).hasDerivWithinAt
  have hbound : ∀ y ∈ closedBall x₀ ρ, ‖f' y‖ ≤ C * ρ ^ n := by
    intro y hy
    have h1 := (hball y (hsub hy)).2
    have hy' : |y - x₀| ≤ ρ := by simpa [Real.dist_eq] using hy
    refine h1.trans ?_
    rw [norm_pow, Real.norm_eq_abs]
    gcongr
  have hx₀ : x₀ ∈ closedBall x₀ ρ := mem_closedBall_self (abs_nonneg _)
  have hxx : x ∈ closedBall x₀ ρ := by simp [ρ, Real.dist_eq]
  have := (convex_closedBall x₀ ρ).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    hx₀ hxx
  rw [h0, sub_zero, Real.norm_eq_abs] at this
  rw [norm_pow, Real.norm_eq_abs, pow_succ]
  calc ‖f x‖ ≤ C * ρ ^ n * ‖x - x₀‖ := this
    _ = C * (ρ ^ n * ρ) := by rw [Real.norm_eq_abs]; ring

end IWS.Analysis
