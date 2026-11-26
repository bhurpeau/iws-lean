import IWS.AnnexD.ForcedBranch
import IWS.Analysis.Tanhc

/-!
# Annexe D, D4 (complément) : développement de la correction de marginalité

Annexe D, § « La trace n'est pas exactement épinglée au seuil ». En un équilibre tel que
`x* ≠ 0`, `m(r*) = ζ tanh x*/x* = ζ tanhc x*` (`mpar_eq_zeta_tanh_div`). Avec
`tanhc x = 1 - x²/3 + O(x⁴)` (`Real.isBigO_tanhc`), on obtient la forme du manuscrit :

  `m(r*) = ζ - (ζ/3)(x*)² + O((x*)⁴)`   (`marginality_expansion`).

La constante `C` et le rayon `δ` sont **uniformes** : ils ne dépendent que de `tanhc`, et
valent pour tous les paramètres et tous les équilibres d'amplitude `|x*| < δ`.
-/

open Real Filter Topology Asymptotics

namespace IWS.AnnexD

open IWS.AnnexC

/-- **`m(r*) = ζ - (ζ/3)(x*)² + O((x*)⁴)`**, uniformément en les paramètres. -/
theorem marginality_expansion :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ {p : ScalarParams} {x ϑ : ℝ}, x ≠ 0 → |x| < δ →
      mpar p.lam (p.c * ϑ) * x = p.ζ * tanh x →
        |mpar p.lam (p.c * ϑ) - (p.ζ - p.ζ / 3 * x ^ 2)| ≤ |p.ζ| * C * x ^ 4 := by
  obtain ⟨C, hC⟩ := Real.isBigO_tanhc.bound
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hC
  refine ⟨C, δ, hδ, fun {p x ϑ} hx hxδ heq₁ => ?_⟩
  have hm : mpar p.lam (p.c * ϑ) = p.ζ * tanhc x := by
    rw [mpar_eq_zeta_tanh_div hx heq₁, tanhc_of_ne_zero hx]
  have hb := hball x (by simpa [Real.dist_eq] using hxδ)
  rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs] at hb
  rw [hm, show p.ζ * tanhc x - (p.ζ - p.ζ / 3 * x ^ 2) = p.ζ * (tanhc x - 1 + x ^ 2 / 3) by ring,
    abs_mul, mul_assoc, show x ^ 4 = |x| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

end IWS.AnnexD
