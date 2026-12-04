import IWS.AnnexI.Framework
import IWS.AnnexH.Framework

/-!
# Annexe I, HK2 : raccord avec H et emboîtement des résumés

Référence : `Volume_I/Annexes/IWS_ANNEXE_I.tex` au tag `iws-notations-v1.0`,
`annexe-I-relation-H` (`eq:annexe-I-restriction-H`) et `cor:I-emboitement-resumes`.

## Raccord avec H

Les deux constructions vivent sur le même espace d'états `Y × P × S × O` de H et pour la **même**
réponse `R`. L'égalité `Ω(s) = Ω̂(0, 0, 0, s)` n'est **pas** obtenue par définition : elle est
démontrée sous des conditions explicites de cohérence :
* **injections** : `j : S → Z` plonge la section éteinte, et `ι (j s) c = (y₀, 0, s, κ c)` pour une
  correspondance `κ : C → O` des variables omises (`hinj`) ;
* **références** : soit `κ c₀ = o₀` (`omegaH_eq_omegaHat_of_ref`), soit (E3) de H sur la classe de
  sondes, qui rend la référence indifférente (`omegaH_eq_omegaHat`) ;
* **lectures** : la même `R` dans les deux annexes.

## Emboîtement

La réponse se factorise par le résumé restant lorsque les coordonnées supprimées sont **exactement
éteintes** sur le domaine (`factor_of_section`) ou **comportementalement inertes**
(`isSufficientSummary_of_inert`, raccord avec G9) ; les factorisations se composent
(`factor_trans`). Hiérarchie de résumés suffisants relative au protocole et à la résolution, non
hiérarchie ontologique.
-/

namespace IWS.AnnexI

open Set IWS.AnnexG

section Restriction

variable {E Y P S O Z C 𝒴 : Type*} [Zero P]

/-- **`eq:annexe-I-restriction-H`, références cohérentes.** Sous la cohérence des injections et
`κ c₀ = o₀`, la carte nue de H est la restriction de la carte lente à la section éteinte. -/
theorem omegaH_eq_omegaHat_of_ref {R : Y × P × S × O → FreeMonoid E → 𝒴} {y₀ : Y}
    {ι : Z → C → Y × P × S × O} {j : S → Z} {κ : C → O}
    (hinj : ∀ s c, ι (j s) c = (y₀, 0, s, κ c)) {o₀ : O} {c₀ : C} (href : κ c₀ = o₀)
    (Pr : FreeMonoid E) (s : S) :
    IWS.AnnexH.omegaH R y₀ o₀ Pr s = omegaHat R ι c₀ Pr (j s) := by
  simp only [IWS.AnnexH.omegaH, omegaHat, hinj, href]

/-- **`eq:annexe-I-restriction-H`, références quelconques.** Sous la cohérence des injections et
(E3) de H sur la classe `𝔓`, l'égalité vaut pour toutes références et toute sonde de `𝔓`. -/
theorem omegaH_eq_omegaHat {R : Y × P × S × O → FreeMonoid E → 𝒴} {y₀ : Y}
    {𝔓 : Set (FreeMonoid E)} (hE3 : IWS.AnnexH.E3Resp R 𝔓 y₀)
    {ι : Z → C → Y × P × S × O} {j : S → Z} {κ : C → O}
    (hinj : ∀ s c, ι (j s) c = (y₀, 0, s, κ c)) (o₀ : O) (c₀ : C) {Pr : FreeMonoid E}
    (hPr : Pr ∈ 𝔓) (s : S) :
    IWS.AnnexH.omegaH R y₀ o₀ Pr s = omegaHat R ι c₀ Pr (j s) := by
  simp only [IWS.AnnexH.omegaH, omegaHat, hinj]
  exact hE3 Pr hPr s o₀ (κ c₀)

end Restriction

section Nesting

variable {Z Z₁ Z₂ 𝒴 : Type*}

/-- **Coordonnées exactement éteintes.** Si, sur `D`, le résumé est reconstruit à partir du résumé
restant par une section `e` (`e (π z) = z`), toute réponse se factorise par `π` sur `D`. -/
theorem factor_of_section {D : Set Z} {π : Z → Z₁} {e : Z₁ → Z} (hsec : ∀ z ∈ D, e (π z) = z)
    (f : Z → 𝒴) : ∀ z ∈ D, f z = (f ∘ e) (π z) := fun z hz => by
  rw [Function.comp_apply, hsec z hz]

/-- **Composition des factorisations** (chaîne `z → (θ, s) → s`). -/
theorem factor_trans {D : Set Z} {f : Z → 𝒴} {π₁ : Z → Z₁} {π₂ : Z₁ → Z₂} {F₁ : Z₁ → 𝒴}
    {F₂ : Z₂ → 𝒴} (h₁ : ∀ z ∈ D, f z = F₁ (π₁ z)) (h₂ : ∀ w ∈ π₁ '' D, F₁ w = F₂ (π₂ w)) :
    ∀ z ∈ D, f z = F₂ (π₂ (π₁ z)) := fun z hz => by
  rw [h₁ z hz, h₂ _ (mem_image_of_mem π₁ hz)]

/-- **Coordonnées comportementalement inertes, raccord avec G9.** Sous (A3), si la réponse des
états alignés regrainés ne distingue pas deux résumés de même projection `π`, le résumé restant
`π ∘ z` est suffisant (au sens de `IsSufficientSummary`) pour la réponse transportée sur `Z × C`. -/
theorem isSufficientSummary_of_inert {E 𝔛 C : Type*} {R : 𝔛 → FreeMonoid E → 𝒴}
    {𝔓 : Set (FreeMonoid E)} {ι : Z → C → 𝔛} (hA3 : A3Resp R 𝔓 ι) {π : Z → Z₁} (c₀ : C)
    (hinert : ∀ Pr ∈ 𝔓, ∀ z z', π z = π z' → omegaHat R ι c₀ Pr z = omegaHat R ι c₀ Pr z') :
    IsSufficientSummary (fun zc : Z × C => π zc.1) (fun zc Pr => R (ι zc.1 zc.2) Pr) 𝔓 := by
  rintro ⟨z, c⟩ ⟨z', c'⟩ hzz' Pr hPr
  simp only at hzz' ⊢
  rw [response_eq_omegaHat hA3 c₀ z c hPr, response_eq_omegaHat hA3 c₀ z' c' hPr]
  exact hinert Pr hPr z z' hzz'

end Nesting

end IWS.AnnexI
