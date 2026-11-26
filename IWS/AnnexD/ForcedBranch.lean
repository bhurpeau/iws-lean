import IWS.AnnexD.RestStability

/-!
# Annexe D, D3–D4 : jacobien sur une branche forcée, signe des coefficients, marginalité

Annexe D, § « Jacobien sur une branche forcée », § « Signe des coefficients sur la branche
résistante » et § « La trace n'est pas exactement épinglée au seuil ».

Soit un équilibre forcé `(x*, 0, θ*)` avec `θ* > 0`. On distingue l'**amplitude scalaire** `x*`
de la **norme de la trace** `r* = √2 θ*`. Avec `Γ* = Γ(r*)`, `s* = sech² x*`, `c* = ζ s*`,
`κ* = m(r*) - c*` et `b* = -√2 m'(r*) x*`, les coefficients sont (C2,
`charCoeffs_jac_equilibrium`)

  `a₂ = Γ* + β`,  `a₁ = Γ* β + κ*`,  `a₀ = β κ* - α b* s*`.

## Résultats

* `sech_sq_lt_tanh_div` : `∀ x ≠ 0, sech² x < tanh x / x`, une seule inégalité pour les deux
  branches ;
* `mpar_eq_zeta_tanh_div` et `mpar_lt_zeta_of_equilibrium` (D4) : en un équilibre tel que
  `x* ≠ 0`, `m(r*) = ζ tanh x*/x*`, donc `m(r*) < ζ` dès que `ζ > 0`. La résistance ne tient pas
  le système exactement sur la marge `m = ζ` ;
* `kappa_eq_of_equilibrium`, `kappa_pos_of_equilibrium` : `κ* = ζ(tanh x*/x* - s*) > 0` ;
* `charCoeffs_pos_of_resistant` : sur une branche **antiparallèle** (`x* < 0`), `b* < 0` et
  `a₂, a₁, a₀ > 0` ;
* `routhHurwitz_gap_eq` : `a₂a₁ - a₀ = Γ*²β + Γ*β² + Γ*κ* + α b* s*`. C'est la seule condition
  de Routh–Hurwitz susceptible de changer de signe ;
* `locallyExponentiallyStable_of_resistant` : stabilité dès que ce terme est positif.
-/

open Real Matrix

namespace IWS.AnnexD

open IWS.AnnexC

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- `tanh x > x sech² x` pour `x > 0`, c'est-à-dire `sinh x cosh x > x`. -/
private lemma x_sech_sq_lt_tanh {x : ℝ} (hx : 0 < x) : x * (1 - tanh x ^ 2) < tanh x := by
  have hc := cosh_pos x
  have h2 : 2 * x < sinh (2 * x) := self_lt_sinh_iff.mpr (by linarith)
  rw [sinh_two_mul] at h2
  have hsq : cosh x ^ 2 - sinh x ^ 2 = 1 := by rw [cosh_sq]; ring
  rw [tanh_eq_sinh_div_cosh]
  rw [show x * (1 - (sinh x / cosh x) ^ 2) = x * (cosh x ^ 2 - sinh x ^ 2) / cosh x ^ 2 by
    field_simp, hsq, div_lt_div_iff₀ (by positivity) hc]
  nlinarith

/-- **`sech² x < tanh x / x` pour tout `x ≠ 0`.** Les deux membres sont pairs. -/
theorem sech_sq_lt_tanh_div {x : ℝ} (hx : x ≠ 0) : 1 - tanh x ^ 2 < tanh x / x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have h := x_sech_sq_lt_tanh (neg_pos.mpr hneg)
    rw [Real.tanh_neg, neg_sq] at h
    rw [lt_div_iff_of_neg hneg]
    linarith
  · rw [lt_div_iff₀ hpos]
    linarith [x_sech_sq_lt_tanh hpos]

/-- `0 < tanh x / x < 1` pour `x ≠ 0`. -/
lemma tanh_div_mem_Ioo {x : ℝ} (hx : x ≠ 0) : 0 < tanh x / x ∧ tanh x / x < 1 := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have ht := Real.tanh_pos_of_pos (neg_pos.mpr hneg)
    have hl := Real.tanh_lt_self (neg_pos.mpr hneg)
    rw [Real.tanh_neg] at ht hl
    constructor
    · exact div_pos_of_neg_of_neg (by linarith) hneg
    · rw [div_lt_one_of_neg hneg]; linarith
  · exact ⟨div_pos (Real.tanh_pos_of_pos hpos) hpos,
      (div_lt_one hpos).mpr (Real.tanh_lt_self hpos)⟩

/-- `sech² x = 1 - tanh² x > 0`. -/
lemma one_sub_tanh_sq_pos (x : ℝ) : 0 < 1 - tanh x ^ 2 := by
  have hc := cosh_pos x
  have hsq : cosh x ^ 2 - sinh x ^ 2 = 1 := by rw [cosh_sq]; ring
  rw [tanh_eq_sinh_div_cosh, div_pow, sub_pos, div_lt_one (by positivity)]
  linarith

variable {lam γ₀ γ₁ α β ζ g w : ℝ}

/-- **Marginalité (D4), égalité.** En un équilibre tel que `x* ≠ 0`, `m(r*) = ζ tanh x*/x*`. -/
theorem mpar_eq_zeta_tanh_div {p : ScalarParams} {x ϑ : ℝ} (hx : x ≠ 0)
    (heq₁ : mpar p.lam (p.c * ϑ) * x = p.ζ * tanh x) :
    mpar p.lam (p.c * ϑ) = p.ζ * (tanh x / x) := by
  field_simp
  linarith

/-- **La trace n'est pas épinglée au seuil (D4).** En un équilibre tel que `x* ≠ 0`, avec
`ζ > 0`, on a `m(r*) < ζ`. -/
theorem mpar_lt_zeta_of_equilibrium {p : ScalarParams} {x ϑ : ℝ} (hx : x ≠ 0) (hζ : 0 < p.ζ)
    (heq₁ : mpar p.lam (p.c * ϑ) * x = p.ζ * tanh x) :
    mpar p.lam (p.c * ϑ) < p.ζ := by
  rw [mpar_eq_zeta_tanh_div hx heq₁]
  have := (tanh_div_mem_Ioo hx).2
  nlinarith

/-- `κ* = ζ (tanh x*/x* - sech² x*)` en un équilibre tel que `x* ≠ 0`. -/
theorem kappa_eq_of_equilibrium {p : ScalarParams} {x ϑ : ℝ} (hx : x ≠ 0)
    (heq₁ : mpar p.lam (p.c * ϑ) * x = p.ζ * tanh x) :
    mpar p.lam (p.c * ϑ) - p.ζ * (1 - tanh x ^ 2) = p.ζ * (tanh x / x - (1 - tanh x ^ 2)) := by
  rw [mpar_eq_zeta_tanh_div hx heq₁]; ring

/-- **`κ* > 0`** en un équilibre tel que `x* ≠ 0`, pour `ζ > 0`. -/
theorem kappa_pos_of_equilibrium {p : ScalarParams} {x ϑ : ℝ} (hx : x ≠ 0) (hζ : 0 < p.ζ)
    (heq₁ : mpar p.lam (p.c * ϑ) * x = p.ζ * tanh x) :
    0 < mpar p.lam (p.c * ϑ) - p.ζ * (1 - tanh x ^ 2) := by
  rw [kappa_eq_of_equilibrium hx heq₁]
  exact mul_pos hζ (sub_pos.mpr (sech_sq_lt_tanh_div hx))

/-- `m'(r) < 0` pour `r > 0` et `λ > 0`. -/
lemma mparDeriv_neg {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) : mparDeriv lam r < 0 := by
  unfold mparDeriv
  have hD : 0 < (1 + (1 + lam) * r ^ 2) ^ 2 := by positivity
  rw [neg_div]
  exact neg_neg_of_pos (div_pos (by positivity) hD)

/-- **L'écart de Routh–Hurwitz** : `a₂a₁ - a₀ = Γ*²β + Γ*β² + Γ*κ* + α b* s*`, en tout point
`(x, 0, ϑ)`. -/
theorem routhHurwitz_gap_eq (p : ScalarParams) (x ϑ : ℝ) :
    let Γs := p.γ₀ + p.γ₁ * (p.c * ϑ)
    let κs := mpar p.lam (p.c * ϑ) - p.ζ * (1 - tanh x ^ 2)
    let bs := -(p.c * mparDeriv p.lam (p.c * ϑ) * x)
    charCoeff₂ (jac p !₂[x, 0, ϑ]) * charCoeff₁ (jac p !₂[x, 0, ϑ]) - charCoeff₀ (jac p !₂[x, 0, ϑ])
      = Γs ^ 2 * p.β + Γs * p.β ^ 2 + Γs * κs + p.α * bs * (1 - tanh x ^ 2) := by
  intro Γs κs bs
  obtain ⟨e2, e1, e0⟩ := charCoeffs_jac_equilibrium p x ϑ
  rw [e2, e1, e0]
  ring

/-- **Signe des coefficients sur la branche résistante.** En un équilibre forcé `(x*, 0, θ*)`
avec `x* < 0` (branche antiparallèle) et `θ* > 0`, pour `λ > 0`, `ζ > 0`, `α ≥ 0`, `β > 0` et
`Γ* > 0` : `b* < 0`, et `a₂, a₁, a₀ > 0`. -/
theorem charCoeffs_pos_of_resistant (hlam : 0 < lam) (hζ : 0 < ζ) (hα : 0 ≤ α) (hβ : 0 < β)
    {x θ : ℝ} (hx : x < 0) (hθ : 0 < θ) (hΓ : 0 < γ₀ + γ₁ * (√2 * θ))
    (heq₁ : mpar lam (√2 * θ) * x = ζ * tanh x) :
    let p := forcedParams lam γ₀ γ₁ α β ζ g w
    (-(√2 * mparDeriv lam (√2 * θ) * x) < 0) ∧
      0 < charCoeff₂ (jac p !₂[x, 0, θ]) ∧ 0 < charCoeff₁ (jac p !₂[x, 0, θ]) ∧
      0 < charCoeff₀ (jac p !₂[x, 0, θ]) := by
  intro p
  have hκ := kappa_pos_of_equilibrium (p := p) hx.ne hζ heq₁
  have hm' := mparDeriv_neg hlam (mul_pos sqrt2_pos hθ)
  have hb : -(√2 * mparDeriv lam (√2 * θ) * x) < 0 := by
    have : 0 < √2 * mparDeriv lam (√2 * θ) * x :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg sqrt2_pos hm') hx
    linarith
  have hs : 0 < 1 - tanh x ^ 2 := one_sub_tanh_sq_pos x
  obtain ⟨e2, e1, e0⟩ := charCoeffs_jac_equilibrium p x θ
  simp only [p, forcedParams] at e2 e1 e0 hκ
  refine ⟨hb, ?_, ?_, ?_⟩
  · simp only [p, forcedParams]; rw [e2]; linarith
  · simp only [p, forcedParams]; rw [e1]; nlinarith [mul_pos hΓ hβ]
  · simp only [p, forcedParams]; rw [e0]; nlinarith [mul_nonneg (mul_nonneg hα (neg_nonneg.mpr hb.le)) hs.le, mul_pos hβ hκ]

/-- **Stabilité d'un point de la branche résistante** dès que l'écart de Routh–Hurwitz
`Γ*²β + Γ*β² + Γ*κ* + α b* s*` est strictement positif. -/
theorem locallyExponentiallyStable_of_resistant {Y : Type*} {sys : ContinuousSystem ℝ³ Unit Y}
    (hF : ∀ t z, sys.F t z () = field (forcedParams lam γ₀ γ₁ α β ζ g w) z)
    (hlam0 : 0 ≤ lam) (hlam : 0 < lam) (hζ : 0 < ζ) (hα : 0 ≤ α) (hβ : 0 < β)
    {x θ : ℝ} (hx : x < 0) (hθ : 0 < θ) (hΓ : 0 < γ₀ + γ₁ * (√2 * θ))
    (heq₁ : mpar lam (√2 * θ) * x = ζ * tanh x) (heq₂ : α * tanh x + g * w = β * θ)
    (hgap : 0 < (γ₀ + γ₁ * (√2 * θ)) ^ 2 * β + (γ₀ + γ₁ * (√2 * θ)) * β ^ 2
      + (γ₀ + γ₁ * (√2 * θ)) * (mpar lam (√2 * θ) - ζ * (1 - tanh x ^ 2))
      + α * (-(√2 * mparDeriv lam (√2 * θ) * x)) * (1 - tanh x ^ 2)) :
    sys.LocallyExponentiallyStable !₂[x, 0, θ] := by
  set p := forcedParams lam γ₀ γ₁ α β ζ g w
  obtain ⟨-, h₂, -, h₀⟩ := charCoeffs_pos_of_resistant (g := g) (w := w) (γ₀ := γ₀) (γ₁ := γ₁)
    hlam hζ hα hβ hx hθ hΓ heq₁
  have hgap' := routhHurwitz_gap_eq p x θ
  simp only [p, forcedParams] at hgap'
  exact locallyExponentiallyStable_equilibrium_of_routhHurwitz p hF hlam0 hθ heq₁ heq₂ h₂ h₀
    (by simp only [p, forcedParams]; linarith)

end IWS.AnnexD
