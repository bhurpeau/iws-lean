import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Basic
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Unicité des courbes intégrales d'un champ autonome localement lipschitzien

Lemme générique (C-F1). Mathlib fournit `ODE_solution_unique_of_mem_Icc_right`, qui demande un
champ lipschitzien sur un ensemble contenant les deux courbes. Pour un champ autonome
**localement** lipschitzien sur un espace propre, cet ensemble s'obtient sans hypothèse
supplémentaire : les deux courbes sont continues sur le compact `[a, b]`, donc bornées, et le
champ est lipschitzien sur toute boule fermée.

Aucune hypothèse de régularité globale (`C¹`, lipschitzien global) n'est demandée. C'est ce qui
permet de traiter `field6`, dont le frottement `γ₁‖θ‖v` n'est pas différentiable en `θ = 0`.
-/

open Set Filter Topology Metric

namespace IWS.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Unicité sur un segment** pour un champ autonome localement lipschitzien. Deux courbes
intégrales de `v` sur `[a, b]` qui coïncident en `a` coïncident sur `[a, b]`. -/
theorem eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz {v : E → E} (hv : LocallyLipschitz v)
    {γ₁ γ₂ : ℝ → E} {a b : ℝ} (h₁ : IsIntegralCurveOn γ₁ (fun _ => v) (Icc a b))
    (h₂ : IsIntegralCurveOn γ₂ (fun _ => v) (Icc a b)) (ha : γ₁ a = γ₂ a) :
    EqOn γ₁ γ₂ (Icc a b) := by
  have hc₁ := h₁.continuousOn
  have hc₂ := h₂.continuousOn
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc.image_of_continuousOn hc₁).isBounded.exists_norm_le
  obtain ⟨R₂, hR₂⟩ := (isCompact_Icc.image_of_continuousOn hc₂).isBounded.exists_norm_le
  set R := max R₁ R₂
  obtain ⟨K, hK⟩ := (hv.locallyLipschitzOn (s := closedBall (0 : E) R)).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 R)
  have hmem₁ : ∀ t ∈ Ico a b, γ₁ t ∈ closedBall (0 : E) R := fun t ht => by
    rw [mem_closedBall_zero_iff]
    exact (hR₁ _ ⟨t, Ico_subset_Icc_self ht, rfl⟩).trans (le_max_left _ _)
  have hmem₂ : ∀ t ∈ Ico a b, γ₂ t ∈ closedBall (0 : E) R := fun t ht => by
    rw [mem_closedBall_zero_iff]
    exact (hR₂ _ ⟨t, Ico_subset_Icc_self ht, rfl⟩).trans (le_max_right _ _)
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => v) (s := fun _ => closedBall 0 R)
    (fun _ _ => hK) hc₁ (fun t ht => ?_) hmem₁ hc₂ (fun t ht => ?_) hmem₂ ha
  · exact (h₁ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · exact (h₂ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

end IWS.Analysis
