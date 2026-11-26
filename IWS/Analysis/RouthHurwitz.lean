import LeanForControl.LinearSystems.Stability.DefsStability
import LeanForControl.MatrixAlgebra.Complexify

/-!
# Critère de Routh–Hurwitz cubique (C2)

Pour les Annexes C et D, il suffit du critère de degré trois. Soit
`p(s) = s³ + a₂ s² + a₁ s + a₀`. Si `a₂ > 0`, `a₀ > 0` et `a₂ a₁ > a₀`, toutes les racines
complexes de `p` ont une partie réelle strictement négative.

**Preuve élémentaire, sans tableau de Routh.** Soit `s = x + iy` une racine avec `x ≥ 0`.
* Si `y = 0`, alors `p(x) > 0`, ce qui est absurde.
* Si `y ≠ 0`, la partie imaginaire de `p(s) = 0` donne `y² = 3x² + 2a₂x + a₁`. En reportant
  dans la partie réelle, on obtient
  `0 = -(8x³ + 8a₂x² + 2(a₂² + a₁)x + a₂a₁ - a₀)`. Le membre de droite est strictement
  négatif, d'où une contradiction.

La condition `a₁ > 0` du critère usuel n'est pas supposée : elle découle de
`a₂ a₁ > a₀ > 0` et `a₂ > 0` (voir `RouthHurwitz.a₁_pos`).

## Résultats principaux

* `cubic_re_neg_of_routhHurwitz` : le critère au niveau polynomial.
* `exists_pos_root_of_cubic_coeff_neg` : si `a₀ < 0`, le polynôme unitaire `p` a une racine
  réelle strictement positive, par le théorème des valeurs intermédiaires. C'est l'argument
  d'instabilité des points d'axe de l'Annexe C.
* Pour `A : Matrix (Fin 3) (Fin 3) ℝ`, on note `charCoeff₂ A`, `charCoeff₁ A` et `charCoeff₀ A`
  les coefficients de `det(s·1 - A) = s³ + c₂ s² + c₁ s + c₀` :
  - `isHurwitz_fin_three_of_routhHurwitz` : Routh–Hurwitz donne `IsHurwitz A` au sens de
    LeanForControl ;
  - `exists_eigenpair_re_pos_fin_three_of_charCoeff₀_neg` : si `c₀ < 0`, on obtient une valeur
    propre réelle strictement positive, sous la forme exacte qu'attend
    `unstable_of_exists_complex_eigenvalue_re_pos`.
-/

open Matrix Complex Polynomial

namespace IWS

/-! ## Niveau polynomial -/

/-- Le coefficient `a₁` est automatiquement positif sous les hypothèses de Routh–Hurwitz. -/
theorem RouthHurwitz.a₁_pos {a₂ a₁ a₀ : ℝ} (h₂ : 0 < a₂) (h₀ : 0 < a₀) (h₂₁ : a₀ < a₂ * a₁) :
    0 < a₁ := by
  by_contra h
  push Not at h
  nlinarith

/-- **Routh–Hurwitz cubique.** Si `a₂ > 0`, `a₀ > 0` et `a₂ a₁ > a₀`, toute racine complexe de
`s³ + a₂ s² + a₁ s + a₀` a une partie réelle strictement négative. -/
theorem cubic_re_neg_of_routhHurwitz {a₂ a₁ a₀ : ℝ} (h₂ : 0 < a₂) (h₀ : 0 < a₀)
    (h₂₁ : a₀ < a₂ * a₁) {s : ℂ} (hs : s ^ 3 + a₂ * s ^ 2 + a₁ * s + a₀ = 0) : s.re < 0 := by
  have h₁ : 0 < a₁ := RouthHurwitz.a₁_pos h₂ h₀ h₂₁
  have hre := congrArg Complex.re hs
  have him := congrArg Complex.im hs
  simp only [pow_succ, pow_zero, one_mul, mul_re, mul_im, add_re, add_im, ofReal_re,
    ofReal_im, zero_re, zero_im] at hre him
  -- hre : partie réelle, him : partie imaginaire de `p(s) = 0`
  by_contra hx
  push Not at hx
  generalize s.re = x at hre him hx
  generalize s.im = y at hre him
  have him' : y * (3 * x ^ 2 - y ^ 2 + 2 * a₂ * x + a₁) = 0 := by nlinarith [him]
  rcases mul_eq_zero.mp him' with hy | hy
  · -- racine réelle `x ≥ 0` : `p(x) > 0`
    rw [hy] at hre
    nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, mul_nonneg h₂.le (pow_nonneg hx 2),
      mul_nonneg h₁.le hx]
  · -- `y² = 3x² + 2a₂x + a₁`, que l'on reporte dans la partie réelle
    have hy2 : y ^ 2 = 3 * x ^ 2 + 2 * a₂ * x + a₁ := by linarith
    have hkey : 8 * x ^ 3 + 8 * a₂ * x ^ 2 + 2 * (a₂ ^ 2 + a₁) * x + (a₂ * a₁ - a₀) = 0 := by
      nlinarith [hre, hy2]
    nlinarith [pow_nonneg hx 3, mul_nonneg h₂.le (pow_nonneg hx 2),
      mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (a₂ ^ 2 + a₁)) hx]

/-- **Racine réelle positive.** Si `a₀ < 0`, le polynôme unitaire `s³ + a₂ s² + a₁ s + a₀` a
une racine réelle strictement positive. On applique les valeurs intermédiaires entre `0`, où
`p(0) = a₀ < 0`, et `R = 1 + |a₂| + |a₁| + |a₀|`, où `p(R) > 0`. -/
theorem exists_pos_root_of_cubic_coeff_neg (a₂ a₁ a₀ : ℝ) (h₀ : a₀ < 0) :
    ∃ x : ℝ, 0 < x ∧ x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ = 0 := by
  set p : ℝ → ℝ := fun x => x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ with hp
  set R : ℝ := 1 + |a₂| + |a₁| + |a₀| with hR
  have hR1 : 1 ≤ R := by have := abs_nonneg a₂; have := abs_nonneg a₁; have := abs_nonneg a₀; linarith
  have hR0 : 0 ≤ R := by linarith
  have hpR : 0 ≤ p R := by
    have h2 : -(|a₂| * R ^ 2) ≤ a₂ * R ^ 2 := by
      have := neg_abs_le a₂; nlinarith [sq_nonneg R]
    have hR2 : 1 ≤ R ^ 2 := by nlinarith
    have h1 : -(|a₁| * R ^ 2) ≤ a₁ * R := by
      have h1a : -|a₁| * R ≤ a₁ * R := mul_le_mul_of_nonneg_right (neg_abs_le a₁) hR0
      have h1b : |a₁| * R ≤ |a₁| * R ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg a₁)
      linarith
    have h0 : -(|a₀| * R ^ 2) ≤ a₀ := by
      have h0b : |a₀| ≤ |a₀| * R ^ 2 := le_mul_of_one_le_right (abs_nonneg a₀) hR2
      linarith [neg_abs_le a₀]
    have hmain : R ^ 3 - (|a₂| + |a₁| + |a₀|) * R ^ 2 = R ^ 2 := by rw [hR]; ring
    simp only [hp]
    nlinarith [sq_nonneg R]
  have hcont : ContinuousOn p (Set.Icc 0 R) := by fun_prop
  obtain ⟨x, hx, hpx⟩ := intermediate_value_Icc hR0 hcont
    (show (0 : ℝ) ∈ Set.Icc (p 0) (p R) from ⟨by simp [hp]; linarith, hpR⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, hpx⟩
  rintro rfl
  simp [hp] at hpx
  linarith

/-! ## Raccord avec les matrices `3 × 3` -/

/-- Coefficient de `s²` dans `det(s·1 - A)`, soit `-tr A`. -/
def charCoeff₂ (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := -(A 0 0 + A 1 1 + A 2 2)

/-- Coefficient de `s` dans `det(s·1 - A)`, soit la somme des mineurs principaux d'ordre 2. -/
def charCoeff₁ (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0 + A 0 0 * A 2 2 - A 0 2 * A 2 0
    + A 1 1 * A 2 2 - A 1 2 * A 2 1

/-- Coefficient constant de `det(s·1 - A)`, soit `-det A`. -/
def charCoeff₀ (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := -A.det

/-- Polynôme caractéristique explicite d'une matrice réelle `3 × 3`, sur `ℝ`. -/
theorem det_smul_one_sub_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ) :
    (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det
      = x ^ 3 + charCoeff₂ A * x ^ 2 + charCoeff₁ A * x + charCoeff₀ A := by
  simp only [charCoeff₂, charCoeff₁, charCoeff₀, det_fin_three]
  simp
  ring

/-- Polynôme caractéristique explicite de la complexifiée d'une matrice réelle `3 × 3`. -/
theorem det_smul_one_sub_complexify_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℂ) :
    (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A.complexify).det
      = μ ^ 3 + (charCoeff₂ A : ℂ) * μ ^ 2 + (charCoeff₁ A : ℂ) * μ + (charCoeff₀ A : ℂ) := by
  simp only [charCoeff₂, charCoeff₁, charCoeff₀, det_fin_three]
  simp
  ring

/-- Toute valeur propre complexe d'une matrice réelle `3 × 3` est racine de son polynôme
caractéristique explicite. -/
theorem charpoly_fin_three_eval_eq_zero_of_eigenpair {A : Matrix (Fin 3) (Fin 3) ℝ} {μ : ℂ}
    {v : Fin 3 → ℂ} (hv : v ≠ 0) (heig : A.complexify *ᵥ v = μ • v) :
    μ ^ 3 + (charCoeff₂ A : ℂ) * μ ^ 2 + (charCoeff₁ A : ℂ) * μ + (charCoeff₀ A : ℂ) = 0 := by
  rw [← det_smul_one_sub_complexify_fin_three]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
  rw [sub_mulVec, heig, smul_mulVec, one_mulVec, sub_self]

/-- **Routh–Hurwitz pour une matrice réelle `3 × 3`.** Si `c₂ > 0`, `c₀ > 0` et
`c₂ c₁ > c₀`, la matrice est Hurwitz au sens de LeanForControl. -/
theorem isHurwitz_fin_three_of_routhHurwitz (A : Matrix (Fin 3) (Fin 3) ℝ)
    (h₂ : 0 < charCoeff₂ A) (h₀ : 0 < charCoeff₀ A)
    (h₂₁ : charCoeff₀ A < charCoeff₂ A * charCoeff₁ A) :
    LinearSystems.IsHurwitz A := fun _ _ hv heig =>
  cubic_re_neg_of_routhHurwitz h₂ h₀ h₂₁ (charpoly_fin_three_eval_eq_zero_of_eigenpair hv heig)

/-- La complexifiée d'un vecteur propre réel est un vecteur propre de la complexifiée. -/
theorem complexify_mulVec_ofReal {n : Type*} [Fintype n] (A : Matrix n n ℝ) (v : n → ℝ) :
    A.complexify *ᵥ (fun i => (v i : ℂ)) = fun i => ((A *ᵥ v) i : ℂ) := by
  ext i
  simp [mulVec, dotProduct]

/-- **Valeur propre réelle positive d'une matrice `3 × 3`.** Si `c₀ = -det A < 0`, la matrice a
une valeur propre réelle strictement positive. Elle est fournie sous la forme qu'attend
l'hypothèse `hunstable` de `unstable_of_exists_complex_eigenvalue_re_pos`. -/
theorem exists_eigenpair_re_pos_fin_three_of_charCoeff₀_neg (A : Matrix (Fin 3) (Fin 3) ℝ)
    (h₀ : charCoeff₀ A < 0) :
    ∃ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 ∧ A.complexify *ᵥ v = μ • v ∧ 0 < μ.re := by
  obtain ⟨x, hx, hroot⟩ := exists_pos_root_of_cubic_coeff_neg _ _ _ h₀
  have hdet : (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det = 0 := by
    rw [det_smul_one_sub_fin_three]; exact hroot
  obtain ⟨w, hw, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heigR : A *ᵥ w = x • w := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hker
    exact hker.symm
  refine ⟨(x : ℂ), fun i => (w i : ℂ), ?_, ?_, by simpa using hx⟩
  · intro h
    apply hw
    funext i
    have := congrFun h i
    simpa using this
  · rw [complexify_mulVec_ofReal, heigR]
    ext i
    simp

end IWS
