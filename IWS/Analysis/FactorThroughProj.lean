import Mathlib.Data.Set.Image
import Mathlib.Logic.Function.Basic

/-!
# Factorisation par une projection (HK1a)

Lemme générique pour les annexes I et K (`cor:I-factorisation-ablation`,
`prop:K-cinquieme-coordonnee`) et pour l'unicité des résumés sur le domaine atteint
(`prop:I-etat-lent-aligne`). Aucune dépendance à l'annexe G ; le raccord avec
`IWS.AnnexG.IsSufficientSummary` relève de HK2.

Deux formes sont distinguées :
* la factorisation **sur l'image** `π '' D` (`exists_factor_image_iff`), sans hypothèse sur le
  codomaine ;
* l'**extension** de la factorisation à tout le codomaine de `π` (`exists_factor_iff`), sous
  l'hypothèse `Nonempty β`, **suffisante** pour l'extension générale ; elle n'est pas nécessaire
  dans toute situation particulière (par exemple si `π` est surjective).

L'unicité ne vaut que sur l'image (`factor_eqOn_image`) ; hors de l'image, une factorisation peut
être modifiée librement (`factor_update_of_not_mem_image`).
-/

open Set

namespace IWS.Analysis

variable {α β γ : Type*}

/-- **Factorisation sur l'image.** `f` se factorise par `π` sur `D`, au moyen d'une application
définie sur `π '' D` seulement, si et seulement si aucune paire de `D` de même projection n'est
séparée par `f`. Aucune hypothèse sur `β`. -/
theorem exists_factor_image_iff (D : Set α) (f : α → β) (π : α → γ) :
    (∃ F : π '' D → β, ∀ x (hx : x ∈ D), f x = F ⟨π x, mem_image_of_mem π hx⟩) ↔
      ∀ x ∈ D, ∀ y ∈ D, π x = π y → f x = f y := by
  constructor
  · rintro ⟨F, hF⟩ x hx y hy hxy
    rw [hF x hx, hF y hy]
    congr 1
    exact Subtype.ext hxy
  · intro h
    refine ⟨fun c => f c.2.choose, fun x hx => ?_⟩
    have hc := (⟨π x, mem_image_of_mem π hx⟩ : π '' D).2.choose_spec
    exact h x hx _ hc.1 hc.2.symm

/-- **Extension au codomaine.** Sous l'hypothèse suffisante `Nonempty β`, la factorisation
s'étend à tout `γ`. -/
theorem exists_factor_iff [Nonempty β] (D : Set α) (f : α → β) (π : α → γ) :
    (∃ F : γ → β, ∀ x ∈ D, f x = F (π x)) ↔ ∀ x ∈ D, ∀ y ∈ D, π x = π y → f x = f y := by
  classical
  constructor
  · rintro ⟨F, hF⟩ x hx y hy hxy
    rw [hF x hx, hF y hy, hxy]
  · intro h
    obtain ⟨F, hF⟩ := (exists_factor_image_iff D f π).2 h
    refine ⟨fun c => if hc : c ∈ π '' D then F ⟨c, hc⟩ else Classical.arbitrary β,
      fun x hx => ?_⟩
    simp only [mem_image_of_mem π hx, ↓reduceDIte]
    exact hF x hx

/-- **Critère du témoin (`prop:K-cinquieme-coordonnee`).** Une paire de `D` de même projection et
de réponses distinctes interdit toute factorisation par `π`. -/
theorem not_exists_factor_of_witness (D : Set α) (f : α → β) (π : α → γ) {x y : α}
    (hx : x ∈ D) (hy : y ∈ D) (hπ : π x = π y) (hf : f x ≠ f y) :
    ¬ ∃ F : γ → β, ∀ z ∈ D, f z = F (π z) := by
  rintro ⟨F, hF⟩
  exact hf (by rw [hF x hx, hF y hy, hπ])

/-- **Unicité sur l'image.** Deux factorisations coïncident sur `π '' D`. -/
theorem factor_eqOn_image {D : Set α} {f : α → β} {π : α → γ} {F G : γ → β}
    (hF : ∀ x ∈ D, f x = F (π x)) (hG : ∀ x ∈ D, f x = G (π x)) : EqOn F G (π '' D) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [← hF x hx, hG x hx]

/-- **Non-unicité hors de l'image.** Une factorisation modifiée en un point hors de `π '' D` reste
une factorisation. -/
theorem factor_update_of_not_mem_image [DecidableEq γ] {D : Set α} {f : α → β} {π : α → γ}
    {F : γ → β} (hF : ∀ x ∈ D, f x = F (π x)) {c : γ} (hc : c ∉ π '' D) (b : β) :
    ∀ x ∈ D, f x = Function.update F c b (π x) := by
  intro x hx
  rw [Function.update_of_ne (fun h => hc ⟨x, hx, h⟩), hF x hx]

end IWS.Analysis
