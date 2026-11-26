import IWS.Analysis.RouthHurwitz
import IWS.Analysis.BlockDiagonalization

/-!
# Matrices compagnes `2 × 2`

La matrice `C(a, g) = [[0, 1], [-a, -g]]` est celle de l'oscillateur `ẍ + g ẋ + a x = 0`. Son
polynôme caractéristique est `s² + g s + a`.

* `isHurwitz_companion2` : si `g > 0` et `a > 0`, `C(a, g)` est Hurwitz (Routh–Hurwitz en
  degré deux) ;
* `hasEigenvalueRePos_companion2` : si `a < 0`, `C(a, g)` a une valeur propre réelle
  strictement positive, quel que soit `g`.
-/

open Matrix

namespace IWS

/-- La matrice compagne de `s² + g s + a`. -/
def companion2 (a g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -a, -g]

/-- Racines de `s² + g s + a` avec `g > 0`, `a > 0` : partie réelle strictement négative. -/
theorem quadratic_re_neg {a g : ℝ} (hg : 0 < g) (ha : 0 < a) {μ : ℂ}
    (h : μ ^ 2 + g * μ + a = 0) : μ.re < 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two] at hre him
  -- him : μ.re * μ.im + μ.im * μ.re + g * μ.im = 0
  by_cases hy : μ.im = 0
  · rw [hy] at hre
    nlinarith [sq_nonneg μ.re]
  · have : 2 * μ.re + g = 0 := by
      have h2 : μ.im * (2 * μ.re + g) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 hy
      · exact h3
    linarith

/-- **Routh–Hurwitz en degré deux.** Si `g > 0` et `a > 0`, `C(a, g)` est Hurwitz. -/
theorem isHurwitz_companion2 {a g : ℝ} (hg : 0 < g) (ha : 0 < a) :
    LinearSystems.IsHurwitz (companion2 a g) := by
  intro μ v hv heig
  have e0 := congrFun heig 0
  have e1 := congrFun heig 1
  simp [companion2, Matrix.complexify, mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
  -- e0 : v 1 = μ * v 0 ; e1 : -(a * v 0) - g * v 1 = μ * v 1
  have hv0 : v 0 ≠ 0 := by
    intro h0
    apply hv
    funext i
    fin_cases i
    · exact h0
    · simp [e0, h0]
  apply quadratic_re_neg hg ha
  have : (μ ^ 2 + g * μ + a) * v 0 = 0 := by
    rw [e0] at e1
    linear_combination -e1
  exact (mul_eq_zero.mp this).resolve_right hv0

/-- **Instabilité en degré deux.** Si `a < 0`, `C(a, g)` a la valeur propre réelle
`(-g + √(g² - 4a))/2 > 0`. -/
theorem hasEigenvalueRePos_companion2 {a : ℝ} (g : ℝ) (ha : a < 0) :
    HasEigenvalueRePos (companion2 a g) := by
  set D := g ^ 2 - 4 * a
  have hD : 0 ≤ D := by nlinarith [sq_nonneg g]
  set s := √D
  have hs2 : s ^ 2 = D := Real.sq_sqrt hD
  have hs : |g| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg g) (by nlinarith)
  set x := (-g + s) / 2
  have hx : 0 < x := by have := le_abs_self g; simp only [x]; linarith
  have hroot : x ^ 2 + g * x + a = 0 := by simp only [x]; nlinarith
  have heigR : companion2 a g *ᵥ ![1, x] = x • ![1, x] := by
    ext i; fin_cases i <;> simp [companion2, mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith
  refine ⟨(x : ℂ), fun i => ((![1, x] : Fin 2 → ℝ) i : ℂ), ?_, ?_, by simpa using hx⟩
  · intro h
    have := congrFun h 0
    simp at this
  · rw [complexify_mulVec_ofReal, heigR]
    ext i
    simp

end IWS
