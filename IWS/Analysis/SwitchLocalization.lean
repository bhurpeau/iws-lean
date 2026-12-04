import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Points de bascule et localisation (HK1a)

Lemmes génériques de topologie relative pour les annexes H et I (`cor:H-localisation-bascules`,
`cor:H-equation-seuil`, `cor:I-localisation-bascules`). Aucune dépendance à l'annexe G.

* `IsSwitch I f a` : `f` n'est constante sur aucun voisinage de `a` relatif à `I` (définition de
  `cor:H-localisation-bascules`), avec `a ∈ I`.
* `isSwitch_iff_mem_closure` : caractérisation par l'**accessibilité locale de la région de
  réponse opposée**, sans hypothèse.
* `switch_mem_frontier` : localisation des bascules d'une lecture binaire `Ω ∘ S` sur la frontière
  de `Ω⁻¹{1}`, sous continuité relative de `S`.
* Convention fermée `𝟏_{[s*, +∞)}` (`eq:annexe-H-omega-seuil`) : caractérisation exacte des
  bascules (correction CN-H2, `isSwitch_closedThreshold_iff`), cas de translation sur un domaine
  intervalle (`isSwitch_translation_iff`), et contre-exemples de tangence et de discontinuité.
-/

open Set Filter Topology

namespace IWS.Analysis

section Switch

variable {α Y : Type*} [TopologicalSpace α]

/-- **Point de bascule** de `f` relativement à `I` (`cor:H-localisation-bascules`) : `a ∈ I` et
`f` n'est constante sur aucun voisinage de `a` relatif à `I`. -/
def IsSwitch (I : Set α) (f : α → Y) (a : α) : Prop :=
  a ∈ I ∧ ¬ ∀ᶠ u in 𝓝[I] a, f u = f a

/-- **Accessibilité locale de la région de réponse opposée.** `a` est une bascule si et seulement
si `a ∈ I` et `a` est adhérent aux points de `I` où la réponse diffère de `f a`. Aucune
hypothèse. -/
theorem isSwitch_iff_mem_closure {I : Set α} {f : α → Y} {a : α} :
    IsSwitch I f a ↔ a ∈ I ∧ a ∈ closure ({u | f u ≠ f a} ∩ I) := by
  refine and_congr_right fun _ => ?_
  rw [not_eventually, frequently_nhdsWithin_iff, mem_closure_iff_frequently]
  rfl

/-- **Localisation (`cor:H-localisation-bascules`, `cor:I-localisation-bascules` (a)).** Si `S`
est continue en `a` relativement à `I`, une bascule de `Ω ∘ S`, pour `Ω` à deux valeurs, est
envoyée sur la frontière de `Ω⁻¹{1}`. -/
theorem switch_mem_frontier {Λ : Type*} [TopologicalSpace Λ] {I : Set α} {S : α → Λ}
    {Ω : Λ → Bool} {a : α} (hS : ContinuousWithinAt S I a) (h : IsSwitch I (Ω ∘ S) a) :
    S a ∈ frontier (Ω ⁻¹' {true}) := by
  by_contra hfr
  apply h.2
  have hloc : ∀ᶠ y in 𝓝 (S a), Ω y = Ω (S a) := by
    rw [frontier, Set.mem_sdiff, not_and_or, not_not] at hfr
    rcases hfr with hc | hi
    · have hm : S a ∈ interior (Ω ⁻¹' {true})ᶜ := by
        rw [interior_compl]; exact hc
      filter_upwards [mem_interior_iff_mem_nhds.1 hm] with y hy
      have h1 : Ω y ≠ true := hy
      have h2 : Ω (S a) ≠ true := interior_subset hm
      simp only [ne_eq, Bool.not_eq_true] at h1 h2
      rw [h1, h2]
    · filter_upwards [mem_interior_iff_mem_nhds.1 hi] with y hy
      have h1 : Ω y = true := hy
      have h2 : Ω (S a) = true := interior_subset hi
      rw [h1, h2]
  exact hS.eventually hloc

end Switch

/-! ## Convention fermée `𝟏_{[s*, +∞)}` -/

section Threshold

variable {α : Type*} [TopologicalSpace α]

/-- Lecture binaire au seuil `s*`, convention **fermée** du manuscrit : `𝟏_{[s*, +∞)}`
(`eq:annexe-H-omega-seuil`). -/
noncomputable def closedThreshold (s x : ℝ) : Bool := decide (s ≤ x)

theorem closedThreshold_preimage_true (s : ℝ) : closedThreshold s ⁻¹' {true} = Ici s := by
  ext x; simp [closedThreshold]

theorem frontier_closedThreshold (s : ℝ) : frontier (closedThreshold s ⁻¹' {true}) = {s} := by
  rw [closedThreshold_preimage_true, frontier_Ici]

/-- Lorsque la réponse vaut `1` en `b` (`s* ≤ S b`), `b` est une bascule si et seulement si `b`
est adhérent, relativement à `I`, à la région de réponse opposée `{S < s*}`. Sans continuité. -/
theorem isSwitch_closedThreshold_iff_of_le {I : Set α} {S : α → ℝ} {s : ℝ} {b : α}
    (hb : s ≤ S b) :
    IsSwitch I (closedThreshold s ∘ S) b ↔ b ∈ I ∧ b ∈ closure ({u | S u < s} ∩ I) := by
  rw [isSwitch_iff_mem_closure]
  have : {u | (closedThreshold s ∘ S) u ≠ (closedThreshold s ∘ S) b} = {u | S u < s} := by
    ext u; simp [closedThreshold, hb]
  rw [this]

/-- Sous continuité relative, une bascule résout l'équation de seuil `S b = s*`. -/
theorem switch_solves {I : Set α} {S : α → ℝ} {s : ℝ} {b : α} (hS : ContinuousWithinAt S I b)
    (h : IsSwitch I (closedThreshold s ∘ S) b) : S b = s := by
  have := switch_mem_frontier hS h
  rwa [frontier_closedThreshold] at this

/-- **Correction CN-H2 (`cor:H-equation-seuil`), caractérisation exacte.** Pour la convention
fermée et `S` continue en `b` relativement à `I`, `b` est une bascule si et seulement si `b ∈ I`,
`S b = s*` et `b` est adhérent, relativement à `I`, à `{S < s*}`. Aucune traversée stricte des
deux côtés n'est exigée. -/
theorem isSwitch_closedThreshold_iff {I : Set α} {S : α → ℝ} {s : ℝ} {b : α}
    (hS : ContinuousWithinAt S I b) :
    IsSwitch I (closedThreshold s ∘ S) b ↔
      b ∈ I ∧ S b = s ∧ b ∈ closure ({u | S u < s} ∩ I) := by
  constructor
  · intro h
    have hs := switch_solves hS h
    obtain ⟨hI, hc⟩ := (isSwitch_closedThreshold_iff_of_le hs.ge).1 h
    exact ⟨hI, hs, hc⟩
  · rintro ⟨hI, hs, hc⟩
    exact (isSwitch_closedThreshold_iff_of_le hs.ge).2 ⟨hI, hc⟩

/-- **Cas de translation sur un domaine intervalle.** Pour `S u = u + δ` et `I` un intervalle
(`OrdConnected`), `b` est une bascule si et seulement si `b ∈ I`, `b + δ = s*` et `b` n'est pas
l'extrémité gauche de `I`. -/
theorem isSwitch_translation_iff {I : Set ℝ} [hI : I.OrdConnected] {δ s b : ℝ} :
    IsSwitch I (closedThreshold s ∘ fun u => u + δ) b ↔ b ∈ I ∧ b + δ = s ∧ ∃ u ∈ I, u < b := by
  have hc : ContinuousWithinAt (fun u : ℝ => u + δ) I b :=
    (continuous_id.add continuous_const).continuousWithinAt
  rw [isSwitch_closedThreshold_iff hc]
  refine and_congr_right fun hb => and_congr_right fun hs => ?_
  have hset : {u : ℝ | u + δ < s} = Iio b := by
    ext u; simp only [mem_ofPred_eq, mem_Iio, ← hs, add_lt_add_iff_right]
  rw [hset]
  constructor
  · intro hc
    by_contra hne
    simp only [not_exists, not_and, not_lt] at hne
    have : Iio b ∩ I = ∅ := by
      ext u; simp only [mem_inter_iff, mem_Iio, mem_empty_iff_false, iff_false, not_and]
      exact fun hu huI => absurd hu (not_lt.2 (hne u huI))
    rw [this, closure_empty] at hc
    exact hc
  · rintro ⟨u, huI, hub⟩
    have hsub : Ico u b ⊆ Iio b ∩ I := fun x hx =>
      ⟨hx.2, hI.out huI hb ⟨hx.1, hx.2.le⟩⟩
    have : b ∈ closure (Ico u b) := by
      rw [closure_Ico hub.ne]; exact ⟨hub.le, le_rfl⟩
    exact closure_mono hsub this

/-! ### Contre-exemples à la forme « les bascules sont les solutions » -/

/-- **Solution sans bascule (tangence), convention fermée** : `S b = s* + b²`. -/
theorem tangent_solution_not_switch (s : ℝ) :
    (fun b : ℝ => s + b ^ 2) 0 = s ∧ ¬ IsSwitch univ (closedThreshold s ∘ fun b => s + b ^ 2) 0 := by
  refine ⟨by simp, fun h => h.2 ?_⟩
  exact Eventually.of_forall fun u => by simp [closedThreshold, sq_nonneg]

/-- **Solution sans bascule, convention ouverte** `𝟏_{(s*, +∞)}` : `S b = s* − b²`. -/
theorem tangent_solution_not_switch_open (s : ℝ) :
    (fun b : ℝ => s - b ^ 2) 0 = s ∧
      ¬ IsSwitch univ ((fun x => decide (s < x)) ∘ fun b : ℝ => s - b ^ 2) 0 := by
  refine ⟨by simp, fun h => h.2 (Eventually.of_forall fun u => ?_)⟩
  have : ¬ s < s - u ^ 2 := by nlinarith [sq_nonneg u]
  simp [this]

/-- **Bascule sans solution, sans continuité** : `S b = s* − 1` pour `b < 0`, `s* + 1` sinon. -/
theorem switch_without_solution (s : ℝ) :
    IsSwitch univ (closedThreshold s ∘ fun b : ℝ => if b < 0 then s - 1 else s + 1) 0 ∧
      ∀ b : ℝ, (if b < 0 then s - 1 else s + 1) ≠ s := by
  refine ⟨?_, fun b => ?_⟩
  · rw [isSwitch_closedThreshold_iff_of_le (by simp)]
    refine ⟨mem_univ _, ?_⟩
    have hsub : Iio (0 : ℝ) ⊆ {u : ℝ | (if u < 0 then s - 1 else s + 1) < s} ∩ univ :=
      fun u hu => ⟨by have h : u < 0 := hu; simp only [mem_ofPred_eq, h, ↓reduceIte]; linarith,
        trivial⟩
    exact closure_mono hsub (by rw [closure_Iio]; exact mem_Iic.2 le_rfl)
  · split_ifs <;> intro h <;> linarith

end Threshold

end IWS.Analysis
