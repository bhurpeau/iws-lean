import IWS.Analysis.RouthHurwitz

/-!
# Réciproque du critère de Routh–Hurwitz cubique, et frontière `a₂ a₁ = a₀` (C-F5)

`cubic_re_neg_of_routhHurwitz` donne le sens « conditions ⇒ racines à gauche ». On démontre ici
la réciproque. Si toutes les racines complexes de `p(s) = s³ + a₂ s² + a₁ s + a₀` sont de partie
réelle strictement négative, alors `a₂ > 0`, `a₀ > 0` et `a₂ a₁ > a₀`.

**Preuve, sans discussion des configurations spectrales.** Un polynôme cubique réel a une racine
réelle `r` (`exists_real_root_cubic`, déduit de `exists_pos_root_of_cubic_coeff_neg`), et
`r < 0`. On factorise `p(s) = (s - r)(s² + b s + c)` avec `b = a₂ + r` et `c = a₁ + r b`. Les
racines du facteur quadratique sont des racines de `p`, donc `b > 0` et `c > 0`
(`quadratic_coeff_pos_of_roots_re_neg`). Alors `a₂ = b - r > 0`, `a₀ = -r c > 0` et
`a₂ a₁ - a₀ = b (c - r b + r²) > 0`.

Au niveau des matrices, `isHurwitz_fin_three_iff_routhHurwitz` est l'équivalence complète.
Toute racine du polynôme caractéristique est une valeur propre, car `det = 0` donne un noyau non
nul.

## Frontière

`cubic_eq_of_boundary` : si `a₂ a₁ = a₀`, alors `p(s) = (s + a₂)(s² + a₁)`. Si de plus
`a₁ > 0`, `±i√a₁` sont racines (`cubic_root_I_sqrt_of_boundary`), et une matrice dont les
coefficients sont sur la frontière n'est pas Hurwitz (`not_isHurwitz_of_boundary`). C'est un
énoncé de **perte de la stricte stabilité spectrale**. Ce n'est **pas** un théorème de Hopf :
ni transversalité, ni coefficient de Lyapunov, ni orbite périodique ne sont traités.
-/

open Matrix Complex

namespace IWS

/-- **Racine réelle d'un polynôme cubique unitaire réel.** -/
theorem exists_real_root_cubic (a₂ a₁ a₀ : ℝ) :
    ∃ r : ℝ, r ^ 3 + a₂ * r ^ 2 + a₁ * r + a₀ = 0 := by
  rcases lt_trichotomy a₀ 0 with h | h | h
  · obtain ⟨x, -, hx⟩ := exists_pos_root_of_cubic_coeff_neg a₂ a₁ a₀ h
    exact ⟨x, hx⟩
  · exact ⟨0, by simp [h]⟩
  · obtain ⟨y, -, hy⟩ := exists_pos_root_of_cubic_coeff_neg (-a₂) a₁ (-a₀) (by linarith)
    exact ⟨-y, by linear_combination -hy⟩

/-- **Réciproque de Routh–Hurwitz en degré deux.** Si toute racine complexe de `s² + b s + c`
est de partie réelle strictement négative, alors `b > 0` et `c > 0`. -/
theorem quadratic_coeff_pos_of_roots_re_neg {b c : ℝ}
    (h : ∀ μ : ℂ, μ ^ 2 + b * μ + c = 0 → μ.re < 0) : 0 < b ∧ 0 < c := by
  set D := b ^ 2 - 4 * c
  rcases le_or_gt 0 D with hD | hD
  · set s := √D
    have hs2 : s ^ 2 = D := Real.sq_sqrt hD
    have hs0 : 0 ≤ s := Real.sqrt_nonneg D
    have hroot : ∀ r : ℝ, r ^ 2 + b * r + c = 0 → r < 0 := fun r hr => by
      have := h r (by exact_mod_cast hr)
      simpa using this
    have hplus := hroot ((-b + s) / 2) (by nlinarith)
    have hminus := hroot ((-b - s) / 2) (by nlinarith)
    refine ⟨by linarith, ?_⟩
    have hc : c = ((-b + s) / 2) * ((-b - s) / 2) := by nlinarith
    rw [hc]
    exact mul_pos_of_neg_of_neg hplus hminus
  · set t := √(-D)
    have ht2 : t ^ 2 = -D := Real.sq_sqrt (by linarith)
    have hμ : ((-b / 2 : ℝ) + (t / 2 : ℝ) * I : ℂ) ^ 2 + b * ((-b / 2 : ℝ) + (t / 2 : ℝ) * I) + c
        = 0 := by
      apply Complex.ext <;> simp [pow_two] <;> nlinarith
    have := h _ hμ
    simp at this
    refine ⟨by linarith, by nlinarith [sq_nonneg b]⟩

/-- **Réciproque de Routh–Hurwitz cubique.** Si toute racine complexe de
`s³ + a₂ s² + a₁ s + a₀` est de partie réelle strictement négative, alors `a₂ > 0`, `a₀ > 0`
et `a₂ a₁ > a₀`. -/
theorem routhHurwitz_of_cubic_roots_re_neg {a₂ a₁ a₀ : ℝ}
    (h : ∀ μ : ℂ, μ ^ 3 + a₂ * μ ^ 2 + a₁ * μ + a₀ = 0 → μ.re < 0) :
    0 < a₂ ∧ 0 < a₀ ∧ a₀ < a₂ * a₁ := by
  obtain ⟨r, hr⟩ := exists_real_root_cubic a₂ a₁ a₀
  have hrneg : r < 0 := by
    have := h r (by exact_mod_cast hr)
    simpa using this
  set b := a₂ + r
  set c := a₁ + r * b
  have hfac : ∀ μ : ℂ, μ ^ 3 + a₂ * μ ^ 2 + a₁ * μ + a₀
      = (μ - r) * (μ ^ 2 + b * μ + c) + (r ^ 3 + a₂ * r ^ 2 + a₁ * r + a₀ : ℝ) := by
    intro μ; push_cast; simp only [b, c]; push_cast; ring
  obtain ⟨hb, hc⟩ := quadratic_coeff_pos_of_roots_re_neg (b := b) (c := c) fun μ hμ =>
    h μ (by rw [hfac, hμ, hr]; simp)
  have ha₀ : a₀ = -r * c := by simp only [c, b]; linarith
  refine ⟨by simp only [b] at hb; linarith, ?_, ?_⟩
  · rw [ha₀]; exact mul_pos (by linarith) hc
  · have hkey : a₂ * a₁ - a₀ = b * (c - r * b + r ^ 2) := by
      rw [ha₀]; simp only [c, b]; ring
    have : 0 < b * (c - r * b + r ^ 2) := by
      apply mul_pos hb
      nlinarith [mul_pos (neg_pos.mpr hrneg) hb, sq_nonneg r]
    linarith

/-- Toute racine du polynôme caractéristique d'une matrice réelle `3 × 3` est une valeur propre
de sa complexifiée. -/
theorem exists_eigenvector_of_charpoly_root_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) {μ : ℂ}
    (hμ : μ ^ 3 + (charCoeff₂ A : ℂ) * μ ^ 2 + (charCoeff₁ A : ℂ) * μ + (charCoeff₀ A : ℂ) = 0) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ A.complexify *ᵥ v = μ • v := by
  rw [← det_smul_one_sub_complexify_fin_three] at hμ
  obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  refine ⟨v, hv, ?_⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hker
  exact hker.symm

/-- **Routh–Hurwitz, sens réciproque, pour une matrice `3 × 3`.** -/
theorem routhHurwitz_of_isHurwitz_fin_three {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : LinearSystems.IsHurwitz A) :
    0 < charCoeff₂ A ∧ 0 < charCoeff₀ A ∧ charCoeff₀ A < charCoeff₂ A * charCoeff₁ A :=
  routhHurwitz_of_cubic_roots_re_neg fun _ hμ =>
    let ⟨v, hv, heig⟩ := exists_eigenvector_of_charpoly_root_fin_three A hμ
    hA _ v hv heig

/-- **Routh–Hurwitz `3 × 3`, équivalence.** -/
theorem isHurwitz_fin_three_iff_routhHurwitz (A : Matrix (Fin 3) (Fin 3) ℝ) :
    LinearSystems.IsHurwitz A ↔
      0 < charCoeff₂ A ∧ 0 < charCoeff₀ A ∧ charCoeff₀ A < charCoeff₂ A * charCoeff₁ A :=
  ⟨routhHurwitz_of_isHurwitz_fin_three, fun ⟨h₂, h₀, h₂₁⟩ =>
    isHurwitz_fin_three_of_routhHurwitz A h₂ h₀ h₂₁⟩

/-! ## Frontière `a₂ a₁ = a₀` -/

/-- Sur la frontière `a₂ a₁ = a₀`, `p(s) = (s + a₂)(s² + a₁)`. -/
theorem cubic_eq_of_boundary {a₂ a₁ a₀ : ℝ} (hb : a₂ * a₁ = a₀) (s : ℂ) :
    s ^ 3 + a₂ * s ^ 2 + a₁ * s + a₀ = (s + a₂) * (s ^ 2 + a₁) := by
  rw [← hb]; push_cast; ring

/-- Sur la frontière, et si `a₁ > 0`, `i√a₁` est racine (partie réelle nulle). -/
theorem cubic_root_I_sqrt_of_boundary {a₂ a₁ a₀ : ℝ} (hb : a₂ * a₁ = a₀) (h₁ : 0 < a₁) :
    let μ : ℂ := (√a₁ : ℝ) * I
    μ ^ 3 + a₂ * μ ^ 2 + a₁ * μ + a₀ = 0 ∧ μ.re = 0 := by
  intro μ
  refine ⟨?_, by simp [μ]⟩
  rw [cubic_eq_of_boundary hb]
  have hsq : ((√a₁ : ℝ) : ℂ) ^ 2 = a₁ := by
    rw [← ofReal_pow, Real.sq_sqrt h₁.le]
  have : μ ^ 2 + a₁ = 0 := by
    simp only [μ, mul_pow, hsq, I_sq]; ring
  rw [this, mul_zero]

/-- **Sur la frontière, la matrice n'est pas Hurwitz.** -/
theorem not_isHurwitz_of_boundary (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hb : charCoeff₂ A * charCoeff₁ A = charCoeff₀ A) : ¬ LinearSystems.IsHurwitz A := by
  intro hA
  have := (routhHurwitz_of_isHurwitz_fin_three hA).2.2
  linarith

end IWS
