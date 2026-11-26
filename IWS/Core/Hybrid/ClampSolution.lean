import IWS.Core.Hybrid.GlobalFlow

/-!
# Lemme générique de troncature d'une solution de Carathéodory (C-F1)

Les segments de flot d'une exécution hybride ne sont continus que **sur** leur intervalle,
alors que plusieurs résultats (unicité de l'Annexe A, invariance de `Δ` en C1a, puits en C6)
sont énoncés pour des fonctions continues sur `ℝ`. Le passage de l'un à l'autre se faisait
jusqu'ici à la main, en combinant `clampIcc`, `continuous_clampIcc` et `solOn_congr`. On le
regroupe ici une fois pour toutes.

Le lemme vaut pour **tout** champ `f` : il n'utilise que la forme intégrale de la solution.
-/

namespace IWS

open Set

/-- **Troncature d'une solution sur un segment.** Une solution de Carathéodory sur `[a, b]`,
seulement continue sur `[a, b]`, coïncide sur `[a, b]` avec une fonction continue sur `ℝ` qui
est encore solution sur `[a, b]`, avec la même donnée initiale. -/
theorem exists_continuous_eqOn_of_caratheodorySolutionOn_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E → E} {a b : ℝ} {x₀ : E} {γ : ℝ → E} (hab : a ≤ b)
    (hc : ContinuousOn γ (Icc a b)) (hs : IsCaratheodorySolutionOn γ f a x₀ (Icc a b)) :
    ∃ γ' : ℝ → E, Continuous γ' ∧ EqOn γ' γ (Icc a b) ∧
      IsCaratheodorySolutionOn γ' f a x₀ (Icc a b) :=
  ⟨clampIcc a b γ, continuous_clampIcc hab hc, clampIcc_eqOn a b γ,
    solOn_congr hs Icc_star (clampIcc_eqOn a b γ)⟩

end IWS
