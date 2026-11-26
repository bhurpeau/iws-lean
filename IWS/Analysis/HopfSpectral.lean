import IWS.Analysis.RouthHurwitzConverse

/-!
# Condition spectrale de Hopf pour une matrice `3 × 3` (Annexe D, D7)

Annexe D, § « Condition de Hopf ». Si `a₂ a₁ = a₀`, alors
`p(s) = (s + a₂)(s² + a₁)` (`cubic_eq_of_boundary`). Si de plus `a₁ > 0`, le spectre est
**exactement** `{-a₂, i√a₁, -i√a₁}`, et la pulsation de Hopf est `ω_H = √a₁`.

C'est une **caractérisation spectrale**, d'où le nom `hopf_spectral_condition`. On ne démontre ni
la transversalité (le franchissement de l'axe imaginaire à vitesse non nulle, évalué
numériquement dans le manuscrit), ni le signe du premier coefficient de Lyapunov, ni
l'apparition d'orbites périodiques : ce n'est **pas** un théorème de bifurcation de Hopf.
-/

open Matrix Complex

namespace IWS

/-- Les racines de `(s + a₂)(s² + a₁)` pour `a₁ > 0`. -/
theorem boundary_roots_iff {a₂ a₁ : ℝ} (h₁ : 0 < a₁) (μ : ℂ) :
    (μ + a₂) * (μ ^ 2 + a₁) = 0 ↔
      μ = -a₂ ∨ μ = (√a₁ : ℝ) * I ∨ μ = -((√a₁ : ℝ) * I) := by
  have hsq : ((√a₁ : ℝ) : ℂ) ^ 2 = a₁ := by rw [← ofReal_pow, Real.sq_sqrt h₁.le]
  have hfac : μ ^ 2 + a₁ = (μ - (√a₁ : ℝ) * I) * (μ + (√a₁ : ℝ) * I) := by
    rw [← hsq]; ring_nf; rw [I_sq]; ring
  rw [hfac, mul_eq_zero, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero,
    add_eq_zero_iff_eq_neg]

/-- **Condition spectrale de Hopf.** Si `c₂ c₁ = c₀` et `c₁ > 0`, les valeurs propres complexes
d'une matrice réelle `3 × 3` sont exactement `-c₂` et `±i√c₁`. -/
theorem hopf_spectral_condition (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hb : charCoeff₂ A * charCoeff₁ A = charCoeff₀ A) (h₁ : 0 < charCoeff₁ A) (μ : ℂ) :
    (∃ v : Fin 3 → ℂ, v ≠ 0 ∧ A.complexify *ᵥ v = μ • v) ↔
      μ = -charCoeff₂ A ∨ μ = (√(charCoeff₁ A) : ℝ) * I ∨ μ = -((√(charCoeff₁ A) : ℝ) * I) := by
  rw [← boundary_roots_iff h₁, ← cubic_eq_of_boundary hb]
  constructor
  · rintro ⟨v, hv, heig⟩
    exact charpoly_fin_three_eval_eq_zero_of_eigenpair hv heig
  · exact exists_eigenvector_of_charpoly_root_fin_three A

/-- **Pulsation de Hopf** : sur la frontière, `i ω_H` avec `ω_H = √c₁` est valeur propre. -/
theorem exists_eigenvector_I_omegaH (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hb : charCoeff₂ A * charCoeff₁ A = charCoeff₀ A) (h₁ : 0 < charCoeff₁ A) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ A.complexify *ᵥ v = ((√(charCoeff₁ A) : ℝ) * I) • v :=
  (hopf_spectral_condition A hb h₁ _).mpr (Or.inr (Or.inl rfl))

end IWS
