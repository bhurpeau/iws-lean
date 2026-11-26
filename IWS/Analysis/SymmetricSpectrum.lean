import IWS.Analysis.BlockDiagonalization

/-!
# Valeurs propres réelles d'une matrice semblable à une matrice symétrique

* `im_eq_zero_of_eigenpair_of_transpose_eq` : toute valeur propre complexe d'une matrice réelle
  symétrique est réelle ;
* `im_eq_zero_of_eigenpair_of_conj_symm` : il en va de même pour une matrice `A` dès que
  `Q A P` est symétrique, avec `Q P = 1`.
-/

open Matrix
open scoped ComplexOrder

namespace IWS

variable {X : Type*} [Fintype X]

/-- **Spectre réel d'une matrice symétrique réelle.** -/
theorem im_eq_zero_of_eigenpair_of_transpose_eq {S : Matrix X X ℝ} (hS : Sᵀ = S) {μ : ℂ}
    {v : X → ℂ} (hv : v ≠ 0) (heig : S.complexify *ᵥ v = μ • v) : μ.im = 0 := by
  have hH : S.complexify.IsHermitian := by
    unfold IsHermitian; rw [complexify_conjTranspose, hS]
  have hq := hH.star_dotProduct_mulVec_comm v v
  rw [heig, dotProduct_smul, smul_eq_mul, star_mul'] at hq
  have hn : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := by
    simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hn] at hq
  have hn0 : star v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_star_self_eq_zero.mp h)
  have hμ : star μ = μ := mul_right_cancel₀ hn0 hq
  exact Complex.conj_eq_iff_im.mp hμ

/-- **Spectre réel par similitude.** Si `Q P = 1` et `Q A P` est symétrique, toute valeur propre
complexe de `A` est réelle. -/
theorem im_eq_zero_of_eigenpair_of_conj_symm [DecidableEq X] {A P Q : Matrix X X ℝ}
    (hQP : Q * P = 1) (hS : (Q * A * P)ᵀ = Q * A * P) {μ : ℂ} {v : X → ℂ} (hv : v ≠ 0)
    (heig : A.complexify *ᵥ v = μ • v) : μ.im = 0 :=
  let ⟨hw, hweig⟩ := eigenpair_conj hQP hv heig
  im_eq_zero_of_eigenpair_of_transpose_eq hS hw hweig

end IWS
