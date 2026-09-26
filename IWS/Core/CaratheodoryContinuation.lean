import IWS.Vendor.Caratheodory

/-! # Recollement de solutions de Carathéodory (B1a, `annexe-existence-hybride`)

Brique de plomberie générique (abstrait sur `f : ℝ → E → E`, aucune spécialisation à `F_A_bundle`
ici) pour la construction de B1 (existence-unicité globale en temps, à graphe fixé) : si `γ₁`
résout l'équation intégrale de Carathéodory sur `[t0,t1]` et `γ₂` sur `[t1,t2]` en partant
EXACTEMENT de l'état atteint par `γ₁` en `t1`, alors leur recollement résout l'équation sur
`[t0,t2]`. Utilisé à la fois par B1b (récurrence finie sur un horizon `[t0,T]` fixé) et par B1c
(recollement `T→∞`, à la manière de `isCaratheodorySolutionOn_patching`,
`IWS/Vendor/Caratheodory/Global.lean`, mais en sens unique : seulement `t≥t0`). -/

namespace IWS

open MeasureTheory Filter Topology Set intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Recollement de deux solutions de Carathéodory adjacentes** (B1a) : `γ₁` résout l'équation
intégrale sur `[t0,t1]` (base `(t0,x0)`), `γ₂` sur `[t1,t2]` (base `(t1,γ₁ t1)` — EXACTEMENT la
valeur atteinte par `γ₁` en `t1`, pas une hypothèse séparée d'égalité, cf. `hsol₂`). Alors la
fonction `if t ≤ t1 then γ₁ t else γ₂ t` est continue et résout l'équation sur `[t0,t2]`, base
`(t0,x0)`.

L'intégrabilité nécessaire au recollement (`intervalIntegral.integral_add_adjacent_intervals`)
n'est PAS transportée depuis une hypothèse d'intégrabilité séparée sur `γ₁`/`γ₂` — ce qui
demanderait de faire transiter une égalité ponctuelle (`EqOn`) à travers `IntervalIntegrable`, sans
lemme direct disponible dans la base — mais reconstruite di­rectement pour la fonction recollée via
`IsCaratheodory.comp_intervalIntegrable` (même schéma que `intervalIntegrable_comp_compProj`,
`CaratheodoryPicardLindelof.lean`), à partir d'une borne UNIQUE `M` valable sur les deux morceaux
(`hbound1`/`hbound2`) : c'est un cas d'usage réaliste (`F_A_bundle` restera dans une même boule sur
les deux morceaux consécutifs d'un même pas d'existence locale) et ça évite toute manipulation
d'égalité presque-partout. -/
theorem IsCaratheodorySolutionOn.glue {f : ℝ → E → E} (hcarath : IsCaratheodory f)
    {t0 t1 t2 : ℝ} {x0 : E} {γ₁ γ₂ : ℝ → E} (ht01 : t0 ≤ t1) (ht12 : t1 ≤ t2)
    (hγ₁cont : Continuous γ₁) (hγ₂cont : Continuous γ₂)
    (hsol₁ : IsCaratheodorySolutionOn γ₁ f t0 x0 (Icc t0 t1))
    (hsol₂ : IsCaratheodorySolutionOn γ₂ f t1 (γ₁ t1) (Icc t1 t2))
    {M : ℝ} (hbound1 : ∀ τ : ℝ, ‖f τ (γ₁ τ)‖ ≤ M) (hbound2 : ∀ τ : ℝ, ‖f τ (γ₂ τ)‖ ≤ M) :
    Continuous (fun t ↦ if t ≤ t1 then γ₁ t else γ₂ t) ∧
      IsCaratheodorySolutionOn (fun t ↦ if t ≤ t1 then γ₁ t else γ₂ t) f t0 x0 (Icc t0 t2) := by
  set γ : ℝ → E := fun t ↦ if t ≤ t1 then γ₁ t else γ₂ t with hγdef
  have hγt1 : γ₂ t1 = γ₁ t1 := hsol₂.initial (Set.left_mem_Icc.mpr ht12)
  have hγcont : Continuous γ :=
    hγ₁cont.if_le hγ₂cont continuous_id continuous_const (fun a ha ↦ by rw [ha, hγt1])
  have hγ1 : EqOn γ γ₁ (Icc t0 t1) := by
    intro t ht
    show (if t ≤ t1 then γ₁ t else γ₂ t) = γ₁ t
    exact if_pos ht.2
  have hγ2 : EqOn γ γ₂ (Icc t1 t2) := by
    intro t ht
    show (if t ≤ t1 then γ₁ t else γ₂ t) = γ₂ t
    rcases ht.1.lt_or_eq with hlt | heq
    · exact if_neg (not_le.mpr hlt)
    · rw [← heq, if_pos le_rfl]
      exact hγt1.symm
  have hbound : ∀ τ : ℝ, ‖f τ (γ τ)‖ ≤ M := by
    intro τ
    show ‖f τ (if τ ≤ t1 then γ₁ τ else γ₂ τ)‖ ≤ M
    split_ifs with h
    · exact hbound1 τ
    · exact hbound2 τ
  have hint : ∀ p q : ℝ, IntervalIntegrable (fun τ ↦ f τ (γ τ)) volume p q := by
    intro p q
    apply hcarath.comp_intervalIntegrable hγcont (intervalIntegrable_const (c := M))
    filter_upwards with s
    exact hbound s
  refine ⟨hγcont, fun t ht ↦ ?_⟩
  rcases le_total t t1 with htle | htge
  · have htIcc : t ∈ Icc t0 t1 := ⟨ht.1, htle⟩
    have heq : (∫ τ in t0..t, f τ (γ τ)) = ∫ τ in t0..t, f τ (γ₁ τ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      show f s (γ s) = f s (γ₁ s)
      rw [uIcc_of_le ht.1] at hs
      rw [hγ1 (Icc_subset_Icc_right htle hs)]
    calc γ t = γ₁ t := hγ1 htIcc
      _ = x0 + ∫ τ in t0..t, f τ (γ₁ τ) := hsol₁ t htIcc
      _ = x0 + ∫ τ in t0..t, f τ (γ τ) := by rw [heq]
  · have ht1t2 : t ∈ Icc t1 t2 := ⟨htge, ht.2⟩
    have heq1 : (∫ τ in t0..t1, f τ (γ τ)) = ∫ τ in t0..t1, f τ (γ₁ τ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      show f s (γ s) = f s (γ₁ s)
      rw [uIcc_of_le ht01] at hs
      rw [hγ1 hs]
    have heq2 : (∫ τ in t1..t, f τ (γ τ)) = ∫ τ in t1..t, f τ (γ₂ τ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      show f s (γ s) = f s (γ₂ s)
      rw [uIcc_of_le htge] at hs
      rw [hγ2 ⟨hs.1, hs.2.trans ht.2⟩]
    have hx1 : γ₁ t1 = x0 + ∫ τ in t0..t1, f τ (γ₁ τ) := hsol₁ t1 (Set.right_mem_Icc.mpr ht01)
    calc γ t = γ₂ t := hγ2 ht1t2
      _ = γ₁ t1 + ∫ τ in t1..t, f τ (γ₂ τ) := hsol₂ t ht1t2
      _ = (x0 + ∫ τ in t0..t1, f τ (γ₁ τ)) + ∫ τ in t1..t, f τ (γ₂ τ) := by rw [hx1]
      _ = x0 + ((∫ τ in t0..t1, f τ (γ₁ τ)) + ∫ τ in t1..t, f τ (γ₂ τ)) := by rw [add_assoc]
      _ = x0 + ((∫ τ in t0..t1, f τ (γ τ)) + ∫ τ in t1..t, f τ (γ τ)) := by rw [heq1, heq2]
      _ = x0 + ∫ τ in t0..t, f τ (γ τ) := by
          rw [intervalIntegral.integral_add_adjacent_intervals (hint t0 t1) (hint t1 t)]

end IWS
