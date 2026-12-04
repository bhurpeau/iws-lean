import IWS.AnnexI.Framework
import IWS.AnnexH.Threshold
import IWS.Analysis.RelativeFrontier

/-!
# Annexe I, HK2 : frontière de réponse, localisation des bascules, frontière relative

Référence : `Volume_I/Annexes/IWS_ANNEXE_I.tex` au tag `iws-notations-v1.0`,
`annexe-I-frontiere` (`eq:annexe-I-Sigma`), `cor:I-localisation-bascules` et le paragraphe qui
suit (raccord avec la section éteinte de H).

## Contenu

* **Familles historiques.** Sous (A2), (A4), (A3), la réponse d'une famille `a ↦ X a` d'états
  initiaux alignés soumis aux histoires `𝒜 a · g · 𝒫` vaut `Ω̂ ∘ H` avec
  `H a = ζ (histMap Φ (𝒜 a) (X a))` (`historic_family_eqOn`).
* **I6(a).** Sous **continuité relative de `H`** en `a`, une bascule est envoyée dans
  `Σ = ∂_Z A` (`historic_switch_mem_frontier`). **Insuffisance du manuscrit (CN-I6a)** : l'énoncé
  (a) ne mentionne aucune continuité ; sans elle, l'inclusion est fausse
  (`switch_not_mem_frontier_of_discontinuous`).
* **I6(b).** Si `H` est continue sur un domaine préconnexe `S` (par exemple l'image d'un chemin)
  et si la lecture est localement constante hors d'une frontière déclarée `Σ'`, deux issues
  différentes sur `S` forcent un antécédent de `Σ'` dans `S` (`exists_mem_frontier_of_ne`). Pour
  `Σ' = ∂_Z A`, la constance locale est automatique (`eventually_eq_of_not_mem_frontier`).
* **Frontière relative.** L'inclusion générale de HK1a, et la condition **nécessaire et
  suffisante** d'égalité : l'accessibilité bilatérale, dans `D`, de chaque point de la trace de la
  frontière (`frontier_preimage_val_eq_iff`). Le cas ouvert et le contre-exemple de tangence sont
  ceux de HK1a. Aucune notion de transversalité différentielle n'est introduite.
-/

namespace IWS.AnnexI

open Set Filter Topology IWS.AnnexG IWS.Analysis

/-! ## Familles historiques -/

section Family

variable {E 𝔛 Z C 𝒴 α : Type*} {Φ : E → 𝔛 → 𝔛} {τ : 𝔛 → 𝒴} {𝔓 : Set (FreeMonoid E)}
  {Mal : Set 𝔛} {ι : Z → C → 𝔛} {ζ : 𝔛 → Z} {ω : 𝔛 → C} {g : E}

/-- **Réponse d'une famille historique.** Pour une famille `X : α → 𝔛` d'états initiaux alignés
sur `I` et des histoires `𝒜 : α → FreeMonoid E`, la réponse à `𝒜 a · g · 𝒫` est `Ω̂ ∘ H` sur
`I`, avec `H a = ζ (histMap Φ (𝒜 a) (X a))`. Hypothèses : (A2), (A4), (A3) ; `𝒫 ∈ 𝔓`. -/
theorem historic_family_eqOn (hA2 : IsAlignedInvariant Φ Mal)
    (hA4 : IsAlignedRegraine Φ g Mal ι ζ ω) (hA3 : A3Resp (terminalResponse Φ τ) 𝔓 ι) (c₀ : C)
    {I : Set α} {X : α → 𝔛} (hX : ∀ a ∈ I, X a ∈ Mal) (A : α → FreeMonoid E)
    {Pr : FreeMonoid E} (hPr : Pr ∈ 𝔓) :
    EqOn (fun a => terminalResponse Φ τ (X a) (A a * FreeMonoid.of g * Pr))
      (omegaHat (terminalResponse Φ τ) ι c₀ Pr ∘ fun a => ζ (histMap Φ (A a) (X a))) I :=
  fun a ha => terminal_history_eq_omegaHat hA2 hA4 hA3 c₀ (hX a ha) (A a) hPr

end Family

/-! ## I6(a) : localisation sous continuité -/

section Localization

variable {α Z : Type*} [TopologicalSpace α] [TopologicalSpace Z]

/-- **`cor:I-localisation-bascules` (a), forme corrigée (CN-I6a).** Si la réponse de la famille
vaut `Ω̂ ∘ H` sur `I` et si `H` est **continue en `a` relativement à `I`**, toute bascule `a` vérifie
`H a ∈ Σ = ∂_Z (Ω̂⁻¹{1})`. -/
theorem switch_mem_Sigma {I : Set α} {f : α → Bool} {Ωh : Z → Bool} {H : α → Z}
    (hf : EqOn f (Ωh ∘ H) I) {a : α} (hH : ContinuousWithinAt H I a) (h : IsSwitch I f a) :
    H a ∈ frontier (Ωh ⁻¹' {true}) :=
  switch_mem_frontier hH ((IWS.AnnexH.isSwitch_congr hf).1 h)

/-- **I6(a) pour une famille historique.** Hypothèses : (A2), (A4), (A3) sur `𝔓 ∋ 𝒫`, états
initiaux alignés sur `I`, continuité relative de `H` en `a`. -/
theorem historic_switch_mem_frontier {E 𝔛 C : Type*} {Φ : E → 𝔛 → 𝔛} {τ : 𝔛 → Bool}
    {𝔓 : Set (FreeMonoid E)} {Mal : Set 𝔛} {ι : Z → C → 𝔛} {ζ : 𝔛 → Z} {ω : 𝔛 → C} {g : E}
    (hA2 : IsAlignedInvariant Φ Mal) (hA4 : IsAlignedRegraine Φ g Mal ι ζ ω)
    (hA3 : A3Resp (terminalResponse Φ τ) 𝔓 ι) (c₀ : C) {I : Set α} {X : α → 𝔛}
    (hX : ∀ a ∈ I, X a ∈ Mal) (A : α → FreeMonoid E) {Pr : FreeMonoid E} (hPr : Pr ∈ 𝔓) {a : α}
    (hH : ContinuousWithinAt (fun a => ζ (histMap Φ (A a) (X a))) I a)
    (h : IsSwitch I (fun a => terminalResponse Φ τ (X a) (A a * FreeMonoid.of g * Pr)) a) :
    ζ (histMap Φ (A a) (X a)) ∈ frontier (omegaHat (terminalResponse Φ τ) ι c₀ Pr ⁻¹' {true}) :=
  switch_mem_Sigma (historic_family_eqOn hA2 hA4 hA3 c₀ hX A hPr) hH h

end Localization

/-- **Contre-exemple : la continuité est nécessaire dans I6(a) (CN-I6a).** `Ω̂ = 𝟏_{[0,+∞)}`
sur `Z = ℝ`, `H a = -1` si `a < 0` et `1` sinon. La famille `Ω̂ ∘ H` bascule en `0`, mais
`H 0 = 1 ∉ Σ = {0}`. -/
theorem switch_not_mem_frontier_of_discontinuous :
    IsSwitch univ (closedThreshold 0 ∘ fun a : ℝ => if a < 0 then (-1 : ℝ) else 1) 0 ∧
      (fun a : ℝ => if a < 0 then (-1 : ℝ) else 1) 0 ∉ frontier (closedThreshold 0 ⁻¹' {true}) := by
  refine ⟨?_, ?_⟩
  · rw [isSwitch_closedThreshold_iff_of_le (by norm_num)]
    refine ⟨mem_univ _, ?_⟩
    have : {u : ℝ | (if u < 0 then (-1 : ℝ) else 1) < 0} ∩ univ = Iio 0 := by
      ext u; by_cases hu : u < 0 <;> simp [hu]
    rw [this, closure_Iio]
    exact mem_Iic.2 le_rfl
  · rw [frontier_closedThreshold]
    norm_num

/-! ## I6(b) : passage effectif d'issue -/

section Passage

variable {α Z : Type*} [TopologicalSpace α] [TopologicalSpace Z]

/-- Hors de `∂_Z (Ω̂⁻¹{1})`, une lecture binaire est localement constante. Aucune hypothèse. -/
theorem eventually_eq_of_not_mem_frontier {Ωh : Z → Bool} {z : Z}
    (hz : z ∉ frontier (Ωh ⁻¹' {true})) : ∀ᶠ w in 𝓝 z, Ωh w = Ωh z := by
  rw [frontier, Set.mem_sdiff, not_and_or, not_not] at hz
  rcases hz with hc | hi
  · have hm : z ∈ interior (Ωh ⁻¹' {true})ᶜ := by rw [interior_compl]; exact hc
    filter_upwards [mem_interior_iff_mem_nhds.1 hm] with w hw
    have h1 : Ωh w ≠ true := hw
    have h2 : Ωh z ≠ true := interior_subset hm
    simp only [ne_eq, Bool.not_eq_true] at h1 h2
    rw [h1, h2]
  · filter_upwards [mem_interior_iff_mem_nhds.1 hi] with w hw
    have h1 : Ωh w = true := hw
    have h2 : Ωh z = true := interior_subset hi
    rw [h1, h2]

/-- **`cor:I-localisation-bascules` (b).** Soit `Σ'` une frontière déclarée hors de laquelle la
lecture est localement constante relativement à `Z ∖ Σ'`. Si `H` est continue sur un domaine
préconnexe `S` et si l'issue prend deux valeurs différentes sur `S`, alors `S` contient un
antécédent de `Σ'`. Hypothèses : préconnexité de `S`, continuité de `H` sur `S`, constance locale
relative hors de `Σ'`. -/
theorem exists_mem_frontier_of_ne {Ωh : Z → Bool} {Sig : Set Z}
    (hloc : ∀ z ∉ Sig, ∀ᶠ w in 𝓝[Sigᶜ] z, Ωh w = Ωh z) {S : Set α} (hS : IsPreconnected S)
    {H : α → Z} (hH : ContinuousOn H S) {a b : α} (ha : a ∈ S) (hb : b ∈ S)
    (hne : Ωh (H a) ≠ Ωh (H b)) : ∃ t ∈ S, H t ∈ Sig := by
  by_contra hcon
  push Not at hcon
  have hmaps : MapsTo H S Sigᶜ := fun t ht => hcon t ht
  have hc : ContinuousOn (Ωh ∘ H) S := by
    intro t ht
    have ht' := ((hH t ht).tendsto_nhdsWithin hmaps).eventually (hloc (H t) (hcon t ht))
    show Tendsto (Ωh ∘ H) (𝓝[S] t) (𝓝 (Ωh (H t)))
    rw [nhds_discrete, tendsto_pure]
    exact ht'
  exact hne (hS.constant hc ha hb)

/-- **I6(b) pour `Σ = ∂_Z A`.** La constance locale hors de `Σ` est automatique : sous la seule
continuité de `H` sur un domaine préconnexe `S`, tout changement effectif d'issue sur `S` se
produit en un antécédent de `Σ`. -/
theorem exists_mem_Sigma_of_ne {Ωh : Z → Bool} {S : Set α} (hS : IsPreconnected S) {H : α → Z}
    (hH : ContinuousOn H S) {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hne : Ωh (H a) ≠ Ωh (H b)) :
    ∃ t ∈ S, H t ∈ frontier (Ωh ⁻¹' {true}) :=
  exists_mem_frontier_of_ne
    (fun _ hz => eventually_nhdsWithin_of_eventually_nhds (eventually_eq_of_not_mem_frontier hz))
    hS hH ha hb hne

/-- **I6(b) le long d'un chemin.** Si `γ : [0,1] → Z` est continu et que les issues aux extrémités
diffèrent, le chemin rencontre `Σ = ∂_Z A`. -/
theorem path_meets_Sigma {Ωh : Z → Bool} {γ : ℝ → Z} (hγ : ContinuousOn γ (Icc 0 1))
    (hne : Ωh (γ 0) ≠ Ωh (γ 1)) : ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ frontier (Ωh ⁻¹' {true}) :=
  exists_mem_Sigma_of_ne isPreconnected_Icc hγ (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) hne

end Passage

/-! ## Frontière relative -/

section RelFrontier

variable {Z : Type*} [TopologicalSpace Z]

/-- **Frontière relative : condition nécessaire et suffisante d'égalité.** Pour `D ⊆ Z` et
`A ⊆ Z`, la frontière, relative à `D`, de la trace de `A` est égale à la trace de `∂_Z A` si et
seulement si tout point de `D ∩ ∂_Z A` est adhérent, **dans `D`**, à la fois à `A ∩ D` et à
`Aᶜ ∩ D` (accessibilité bilatérale relative). L'inclusion `⊆` est toujours vraie
(`frontier_preimage_val_subset`). -/
theorem frontier_preimage_val_eq_iff (D A : Set Z) :
    frontier ((↑) ⁻¹' A : Set D) = (↑) ⁻¹' frontier A ↔
      ∀ z : D, (z : Z) ∈ frontier A →
        z ∈ closure ((↑) ⁻¹' A : Set D) ∧ z ∈ closure ((↑) ⁻¹' Aᶜ : Set D) := by
  constructor
  · intro h z hz
    have hz' : z ∈ frontier ((↑) ⁻¹' A : Set D) := by rw [h]; exact hz
    rw [frontier_eq_closure_inter_closure, ← preimage_compl] at hz'
    exact hz'
  · intro h
    refine Subset.antisymm (frontier_preimage_val_subset D A) fun z hz => ?_
    rw [frontier_eq_closure_inter_closure, ← preimage_compl]
    exact h z hz

/-- **Raccord avec la section éteinte de H.** Sous l'accessibilité bilatérale relative à
`Z_ext`, la frontière de la restriction `A^ext` est exactement `Σ ∩ Z_ext`. -/
theorem frontier_restriction_eq_of_twoSided {Zext A : Set Z}
    (h : ∀ z : Zext, (z : Z) ∈ frontier A →
      z ∈ closure ((↑) ⁻¹' A : Set Zext) ∧ z ∈ closure ((↑) ⁻¹' Aᶜ : Set Zext)) :
    frontier ((↑) ⁻¹' A : Set Zext) = (↑) ⁻¹' frontier A :=
  (frontier_preimage_val_eq_iff Zext A).2 h

end RelFrontier

end IWS.AnnexI
