import IWS.AnnexG.Monotonicity

/-!
# Annexe G, G9 : résumés suffisants

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
section `annexe-histoires-consequences` : `eq:annexe-G-resume-suffisant` et la remarque qui suit
(« ne vaut pas automatiquement après enrichissement […] reste suffisant après projection vers un
niveau moins exigeant »). Dossier de conception : `docs/AnnexG/G0_conception.md`, § 5 (G9).

## Contenu

* `IsSufficientSummary Z R 𝔅` : `Z X = Z Y → X ∼_{𝔅,𝔯} Y` (`eq:annexe-G-resume-suffisant`),
  caractérisée par l'inclusion `Setoid.ker Z ≤ obsSetoid R 𝔅`.
* Factorisation naturelle :
  * par le quotient du noyau de `Z` (`summaryKerFactor`, sans choix) ;
  * par l'**image** `Set.range Z` (`summaryFactor`), et non par le codomaine `𝒵` entier.
* Conservation de la suffisance dans le **sens grossier** (budget plus petit, résolution plus
  grossière) ; non-conservation dans le sens fin (contre-exemples).

## Hypothèses non requises

* Aucune structure sur le codomaine `𝒵` du résumé.
* `Z` n'est supposé ni injectif, ni surjectif, ni minimal, ni unique.
* La réciproque `X ∼ Y → Z X = Z Y` n'est pas supposée (`exists_sufficient_not_converse`).

## Ce qui n'est pas affirmé

* Aucune extension de la factorisation au codomaine `𝒵` entier : elle exigerait de choisir des
  valeurs hors de l'image, sous des hypothèses supplémentaires qui ne sont pas posées ici.
* Aucune notion statistique ou probabiliste de suffisance.
* Aucune identification des résumés suffisants à des objets du volume II.
-/

namespace IWS.AnnexG

variable {E 𝔛 𝒴 𝒴₁ 𝒴₂ 𝒵 𝒵' : Type*}

/-- **Résumé suffisant** (`eq:annexe-G-resume-suffisant`) : `Z X = Z Y ⇒ X ∼_{𝔅,𝔯} Y`. La
suffisance est relative au couple `(𝔅, 𝔯)` déclaré ; la réciproque n'est pas requise. -/
def IsSufficientSummary (Z : 𝔛 → 𝒵) (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) :
    Prop :=
  ∀ X Y, Z X = Z Y → ObsEquiv R 𝔅 X Y

section Basic

variable {Z : 𝔛 → 𝒵} {R : 𝔛 → FreeMonoid E → 𝒴} {𝔅 : Set (FreeMonoid E)}

/-- **Caractérisation par le noyau** : `Z` est suffisant si et seulement si le noyau de `Z` est
inclus dans l'équivalence observationnelle. -/
theorem isSufficientSummary_iff_ker_le :
    IsSufficientSummary Z R 𝔅 ↔ Setoid.ker Z ≤ obsSetoid R 𝔅 := by
  rw [Setoid.le_def]
  simp only [Setoid.ker_def, obsSetoid_r_iff]
  exact Iff.rfl

/-- La projection canonique sur le quotient est un résumé suffisant. -/
theorem isSufficientSummary_obsMk : IsSufficientSummary (obsMk R 𝔅) R 𝔅 :=
  fun _ _ h => obsMk_eq_iff.1 h

/-- La réponse globale `𝓡^{𝔅,𝔯}` est un résumé suffisant. -/
theorem isSufficientSummary_globalResponse :
    IsSufficientSummary (globalResponse R 𝔅) R 𝔅 :=
  fun _ _ h => (obsEquiv_iff_globalResponse_eq).2 h

/-- L'identité est un résumé suffisant. -/
theorem isSufficientSummary_id : IsSufficientSummary (id : 𝔛 → 𝔛) R 𝔅 := by
  intro X Y h
  cases h
  exact fun _ _ => rfl

/-- Budget vide : tout résumé est suffisant. -/
theorem isSufficientSummary_empty (Z : 𝔛 → 𝒵) : IsSufficientSummary Z R ∅ :=
  fun X Y _ => obsEquiv_empty R X Y

/-- **Un résumé plus fin reste suffisant** : si `Z` est suffisant et se factorise par `Z'`
(`Z = g ∘ Z'`), alors `Z'` est suffisant. Aucune hypothèse sur `g`. -/
theorem IsSufficientSummary.of_comp {Z' : 𝔛 → 𝒵'} {g : 𝒵' → 𝒵}
    (h : IsSufficientSummary (g ∘ Z') R 𝔅) : IsSufficientSummary Z' R 𝔅 :=
  fun X Y hXY => h X Y (congrArg g hXY)

end Basic

/-! ## Conservation dans le sens grossier -/

section Mono

variable {Z : 𝔛 → 𝒵}

/-- Appauvrissement du budget : `𝔅₁ ⊆ 𝔅₂`, `Z` suffisant pour `𝔅₂` ⇒ suffisant pour `𝔅₁`. -/
theorem IsSufficientSummary.mono_budget {R : 𝔛 → FreeMonoid E → 𝒴}
    {𝔅₁ 𝔅₂ : Set (FreeMonoid E)} (h : IsSufficientSummary Z R 𝔅₂) (h𝔅 : 𝔅₁ ⊆ 𝔅₂) :
    IsSufficientSummary Z R 𝔅₁ :=
  fun X Y hXY => obsEquiv_mono_budget h𝔅 (h X Y hXY)

/-- Appauvrissement de la résolution : `𝔯₁ ⪯ 𝔯₂`, `Z` suffisant pour `𝔯₂` ⇒ suffisant pour
`𝔯₁`. -/
theorem IsSufficientSummary.mono_refines {R₁ : 𝔛 → FreeMonoid E → 𝒴₁}
    {R₂ : 𝔛 → FreeMonoid E → 𝒴₂} {𝔅 : Set (FreeMonoid E)} (h : IsSufficientSummary Z R₂ 𝔅)
    (hρ : Refines R₁ R₂) : IsSufficientSummary Z R₁ 𝔅 :=
  fun X Y hXY => obsEquiv_mono_refines hρ (h X Y hXY)

/-- **Sens grossier** (remarque suivant `eq:annexe-G-resume-suffisant`) : un résumé suffisant à
un niveau fin `(𝔅₂, 𝔯₂)` reste suffisant à tout niveau moins exigeant `(𝔅₁, 𝔯₁)`. -/
theorem IsSufficientSummary.mono {R₁ : 𝔛 → FreeMonoid E → 𝒴₁} {R₂ : 𝔛 → FreeMonoid E → 𝒴₂}
    {𝔅₁ 𝔅₂ : Set (FreeMonoid E)} (h : IsSufficientSummary Z R₂ 𝔅₂) (h𝔅 : 𝔅₁ ⊆ 𝔅₂)
    (hρ : Refines R₁ R₂) : IsSufficientSummary Z R₁ 𝔅₁ :=
  fun X Y hXY => obsEquiv_mono h𝔅 hρ (h X Y hXY)

end Mono

/-! ## Factorisation -/

section Factor

variable {Z : 𝔛 → 𝒵} {R : 𝔛 → FreeMonoid E → 𝒴} {𝔅 : Set (FreeMonoid E)}

/-- Factorisation par le quotient du noyau de `Z` : `[X]_Z ↦ [X]_{𝔅,𝔯}`. Construite sans
choix, à partir de la seule inclusion des noyaux. -/
def summaryKerFactor (h : IsSufficientSummary Z R 𝔅) :
    Quotient (Setoid.ker Z) → ObsQuotient R 𝔅 :=
  Quot.factor _ _ fun X Y hXY => obsSetoid_r_iff.2 (h X Y hXY)

@[simp] theorem summaryKerFactor_mk (h : IsSufficientSummary Z R 𝔅) (X : 𝔛) :
    summaryKerFactor h (Quotient.mk _ X) = obsMk R 𝔅 X :=
  rfl

/-- **Factorisation naturelle par l'image** `Set.range Z → 𝔛/∼_{𝔅,𝔯}`, `Z X ↦ [X]_{𝔅,𝔯}`.

Elle est définie sur l'**image** de `Z`, et non sur le codomaine `𝒵` entier. Dépendance
axiomatique : `Classical.choice`, héritée de `Setoid.quotientKerEquivRange` (choix d'un
antécédent), comme `obsQuotientEquivRange` en G3. La version par le noyau
(`summaryKerFactor`) n'en dépend pas. -/
noncomputable def summaryFactor (h : IsSufficientSummary Z R 𝔅) :
    Set.range Z → ObsQuotient R 𝔅 :=
  summaryKerFactor h ∘ (Setoid.quotientKerEquivRange Z).symm

/-- Valeur de la factorisation : `summaryFactor h (Z X) = [X]_{𝔅,𝔯}`. -/
theorem summaryFactor_spec (h : IsSufficientSummary Z R 𝔅) (X : 𝔛) :
    summaryFactor h ⟨Z X, X, rfl⟩ = obsMk R 𝔅 X := by
  have : (Setoid.quotientKerEquivRange Z).symm ⟨Z X, X, rfl⟩ = Quotient.mk _ X := by
    rw [Equiv.symm_apply_eq]
    rfl
  simp only [summaryFactor, Function.comp_apply, this, summaryKerFactor_mk]

/-- **Unicité** de la factorisation sur l'image : deux applications `Set.range Z → 𝔛/∼` qui
envoient `Z X` sur `[X]` coïncident. -/
theorem summaryFactor_unique {f g : Set.range Z → ObsQuotient R 𝔅}
    (hf : ∀ X, f ⟨Z X, X, rfl⟩ = obsMk R 𝔅 X) (hg : ∀ X, g ⟨Z X, X, rfl⟩ = obsMk R 𝔅 X) :
    f = g := by
  funext ⟨z, X, hX⟩
  subst hX
  rw [hf, hg]

/-- **Caractérisation par factorisation** : `Z` est suffisant si et seulement s'il existe une
application de l'image de `Z` vers le quotient envoyant `Z X` sur `[X]_{𝔅,𝔯}`. -/
theorem isSufficientSummary_iff_exists_factor :
    IsSufficientSummary Z R 𝔅 ↔
      ∃ f : Set.range Z → ObsQuotient R 𝔅, ∀ X, f ⟨Z X, X, rfl⟩ = obsMk R 𝔅 X := by
  constructor
  · intro h
    exact ⟨summaryFactor h, summaryFactor_spec h⟩
  · rintro ⟨f, hf⟩ X Y hXY
    have hsub : (⟨Z X, X, rfl⟩ : Set.range Z) = ⟨Z Y, Y, rfl⟩ := Subtype.ext hXY
    rw [← obsMk_eq_iff, ← hf X, ← hf Y, hsub]

end Factor

/-! ## Contre-exemples de portée -/

/-- **La réciproque n'est pas requise** : un résumé suffisant (l'identité, sur le budget vide)
peut distinguer deux réalisations équivalentes. -/
theorem exists_sufficient_not_converse :
    ∃ (Z : Bool → Bool) (R : Bool → FreeMonoid Unit → Bool) (𝔅 : Set (FreeMonoid Unit))
      (X Y : Bool), IsSufficientSummary Z R 𝔅 ∧ ObsEquiv R 𝔅 X Y ∧ Z X ≠ Z Y :=
  ⟨id, fun X _ => X, ∅, true, false, isSufficientSummary_empty _, obsEquiv_empty _ _ _,
    by decide⟩

/-- **Pas de conservation par enrichissement du budget** : un résumé constant est suffisant sur
`{ε}` pour la réponse `X || H.isEmpty`, mais pas sur `𝔐` qui la contient. -/
theorem exists_sufficient_not_mono_budget :
    ∃ (Z : Bool → Unit) (R : Bool → FreeMonoid Unit → Bool) (𝔅₁ 𝔅₂ : Set (FreeMonoid Unit)),
      𝔅₁ ⊆ 𝔅₂ ∧ IsSufficientSummary Z R 𝔅₁ ∧ ¬ IsSufficientSummary Z R 𝔅₂ := by
  refine ⟨fun _ => (), fun X H => X || H.toList.isEmpty, {1}, Set.univ, Set.subset_univ _, ?_, ?_⟩
  · intro X Y _ H hH
    rw [Set.mem_singleton_iff] at hH
    subst hH
    simp
  · intro h
    have := h true false rfl (FreeMonoid.of ()) (Set.mem_univ _)
    simp at this

/-- **Pas de conservation par raffinement de la résolution** : un résumé constant est suffisant
pour une réponse constante, mais pas pour la réponse `X`, qui la raffine. -/
theorem exists_sufficient_not_mono_refines :
    ∃ (Z : Bool → Unit) (R₁ : Bool → FreeMonoid Unit → Unit) (R₂ : Bool → FreeMonoid Unit → Bool)
      (𝔅 : Set (FreeMonoid Unit)),
      Refines R₁ R₂ ∧ IsSufficientSummary Z R₁ 𝔅 ∧ ¬ IsSufficientSummary Z R₂ 𝔅 := by
  refine ⟨fun _ => (), fun _ _ => (), fun X _ => X, Set.univ, ⟨fun _ => (), fun _ _ => rfl⟩,
    fun _ _ _ _ _ => rfl, ?_⟩
  intro h
  exact Bool.noConfusion (h true false rfl 1 (Set.mem_univ _))

end IWS.AnnexG
