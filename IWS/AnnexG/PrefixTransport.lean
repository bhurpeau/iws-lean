import IWS.AnnexG.Readouts
import IWS.AnnexG.Equivalence

/-!
# Annexe G, G4 : transport par préfixe (arbitrage S1, « ancrage seul »)

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
section `annexe-histoires-transport`, `lem:G-transport-prefixe`,
`eq:annexe-G-identite-transport`, `eq:annexe-G-transport`, paragraphe « Portée ». Dossier de
conception : `docs/AnnexG/G0_conception.md`, § 4.1 à 4.3 et § 4.6 (CE1) ; écart S1 :
`docs/AnnexG/S1_proposition_correction.md`.

## Deux notions distinctes

* **Identité de transport** (`eq:annexe-G-identite-transport`) : égalité de **réponses**. La
  réponse à `𝓗` depuis `Φ_{𝓗₀}(X)` coïncide avec la lecture de la coupe `(𝓗₀, 𝓗)`.
  - terminale : `terminalResponse_transport`, **sans hypothèse** (composition seule) ;
  - de chemin : `anchoredResponse_eq_of_suffixCompatible`, sous **compatibilité au suffixe** ;
  - elle **échoue** pour un ancrage intégral (CE1, `CE1.identity_fails`).
* **Transport d'une équivalence** (`eq:annexe-G-transport`) : une équivalence sur `𝔅` donne une
  équivalence sur `𝓗₀⁻¹𝔅` entre les réalisations transformées.
  - terminale : `obsEquiv_transport_terminal`, équivalence **ordinaire**, sans hypothèse ;
  - de chemin : `obsEquiv_transport_path`, sous compatibilité au suffixe, à partir de
    l'équivalence **ancrée** au préfixe `𝓗₀` (`AnchoredEquiv`). C'est la clause du manuscrit
    « avec la même convention d'ancrage terminal pour les histoires préfixées », explicitée
    (précision P2, correction N2 de S1). Aucun transport de l'équivalence **ordinaire** n'est
    affirmé pour une lecture de chemin, ni a fortiori pour une lecture intégrale arbitraire.

## Équivalences ancrées

* `AnchoredEquiv M ωfin 𝔅 𝓗₀` : coupes `(𝓗₀, 𝓗)` à préfixe **fixé**, `𝓗 ∈ 𝓗₀⁻¹𝔅`.
* `AnchoredEquivAll M ωfin 𝔅` : **toutes les coupes admissibles** `(𝓗₀, 𝓗)`, `𝓗₀ · 𝓗 ∈ 𝔅`.
* Stabilité sous préfixages successifs (`anchoredResponse_mul`, `anchoredEquivAll_prefix`), sous
  compatibilité au suffixe : une coupe `(𝓗₁·𝓗₀, 𝓗)` de `𝔅` est la coupe `(𝓗₀, 𝓗)` de `𝓗₁⁻¹𝔅`.

## Conservation sur le même budget

Condition suffisante `𝔅 ⊆ 𝓗₀⁻¹𝔅` (`obsEquiv_terminal_of_subset_contClass`,
`obsEquiv_path_of_subset_contClass`). Elle n'est pas toujours satisfaite, même pour un budget
préfixe-fermé (`not_subset_contClass_budget_length_le_one`).

## Ce qui n'est pas fait ici

**Portée des hypothèses.** La compatibilité au suffixe est une condition suffisante qui garantit
les propriétés générales de transport et de stabilité. Aucun énoncé n'établit qu'elle est
nécessaire dans toute instanciation : CE1 montre seulement qu'en son absence, l'identité de
transport **peut** échouer.

Ni Nerode, ni congruence relative à la classe (G5) ; ni maximalité, coïncidence ou projection
entre quotients (enrichissements E1 à E4, G5) ; ni CE2 (G5) ; ni opérateur d'intérieur, ni
simplifiabilité à gauche (notes de recherche, hors périmètre). Aucune hypothèse de l'énoncé
historique n'est renforcée silencieusement : chaque lemme porte exactement les hypothèses
indiquées.
-/

open Set

namespace IWS.AnnexG

variable {E 𝔛 Ex 𝒴 : Type*} {Φ : E → 𝔛 → 𝔛}

/-! ## Identités de transport -/

/-- **`eq:annexe-G-identite-transport`, cas terminal** :
`τ(Φ_𝓗(Φ_{𝓗₀}(X))) = τ(Φ_{𝓗₀·𝓗}(X))`. Aucune hypothèse : seule la composition
`eq:annexe-G-composition` intervient. -/
theorem terminalResponse_transport (τ : 𝔛 → 𝒴) (X : 𝔛) (H₀ H : FreeMonoid E) :
    terminalResponse Φ τ (histMap Φ H₀ X) H = terminalResponse Φ τ X (H₀ * H) := by
  simp [terminalResponse, histMap_mul_apply]

variable {M : ExecModel Φ Ex} {ω : Ex → 𝒴} {ωfin : SplitExec M → 𝒴}

/-- **`eq:annexe-G-identite-transport`, cas de chemin** : pour une lecture compatible au suffixe,
la lecture de la coupe `(𝓗₀, 𝓗)` est la réponse de chemin à `𝓗` depuis `Φ_{𝓗₀}(X)`,
`𝓡_X^{𝔯,fin}(𝓗₀·𝓗 ; 𝓗) = 𝓡_{Φ_{𝓗₀}(X)}^𝔯(𝓗)`. -/
theorem anchoredResponse_eq_of_suffixCompatible (hsc : IsSuffixCompatible M ω ωfin) (X : 𝔛)
    (H₀ H : FreeMonoid E) :
    anchoredResponse M ωfin X H₀ H = pathResponse M ω (histMap Φ H₀ X) H :=
  hsc _

/-- Coupe de préfixe vide : la lecture ancrée compatible au suffixe est la réponse de chemin. -/
theorem anchoredResponse_one (hsc : IsSuffixCompatible M ω ωfin) (X : 𝔛) (H : FreeMonoid E) :
    anchoredResponse M ωfin X 1 H = pathResponse M ω X H :=
  hsc _

/-- **Stabilité sous préfixages successifs** de la lecture ancrée, sous compatibilité au
suffixe : `𝓡_X^{fin}(𝓗₁·𝓗₀ ; 𝓗) = 𝓡_{Φ_{𝓗₁}(X)}^{fin}(𝓗₀ ; 𝓗)`. La compatibilité au suffixe est une
condition **suffisante** qui garantit la propriété en général ; sa nécessité n'est pas établie
pour chaque modèle. Sans elle, la propriété peut échouer : un ancrage intégral relit `𝓗₁`. -/
theorem anchoredResponse_mul (hsc : IsSuffixCompatible M ω ωfin) (X : 𝔛)
    (H₁ H₀ H : FreeMonoid E) :
    anchoredResponse M ωfin X (H₁ * H₀) H = anchoredResponse M ωfin (histMap Φ H₁ X) H₀ H := by
  rw [anchoredResponse_eq_of_suffixCompatible hsc, anchoredResponse_eq_of_suffixCompatible hsc,
    histMap_mul_apply]

/-! ## Équivalences ancrées -/

/-- **Équivalence ancrée au préfixe `𝓗₀`** sur `𝔅` : égalité des lectures des coupes `(𝓗₀, 𝓗)`
pour `𝓗 ∈ 𝓗₀⁻¹𝔅`. Famille de relations indexée par `𝓗₀`. -/
def AnchoredEquiv (M : ExecModel Φ Ex) (ωfin : SplitExec M → 𝒴) (𝔅 : Set (FreeMonoid E))
    (H₀ : FreeMonoid E) (X Y : 𝔛) : Prop :=
  ∀ H ∈ contClass H₀ 𝔅, anchoredResponse M ωfin X H₀ H = anchoredResponse M ωfin Y H₀ H

/-- **Équivalence ancrée sur toutes les coupes admissibles** de `𝔅` : coupes `(𝓗₀, 𝓗)` avec
`𝓗₀ · 𝓗 ∈ 𝔅`, `𝓗₀` quelconque. -/
def AnchoredEquivAll (M : ExecModel Φ Ex) (ωfin : SplitExec M → 𝒴) (𝔅 : Set (FreeMonoid E))
    (X Y : 𝔛) : Prop :=
  ∀ H₀, AnchoredEquiv M ωfin 𝔅 H₀ X Y

/-- `AnchoredEquiv` est une relation d'équivalence, pour tout `ωfin` (sans hypothèse). -/
theorem anchoredEquiv_equivalence (M : ExecModel Φ Ex) (ωfin : SplitExec M → 𝒴)
    (𝔅 : Set (FreeMonoid E)) (H₀ : FreeMonoid E) : Equivalence (AnchoredEquiv M ωfin 𝔅 H₀) :=
  ⟨fun _ _ _ => rfl, fun h H hH => (h H hH).symm,
    fun h₁ h₂ H hH => (h₁ H hH).trans (h₂ H hH)⟩

/-- `AnchoredEquivAll` est une relation d'équivalence, pour tout `ωfin` (sans hypothèse). -/
theorem anchoredEquivAll_equivalence (M : ExecModel Φ Ex) (ωfin : SplitExec M → 𝒴)
    (𝔅 : Set (FreeMonoid E)) : Equivalence (AnchoredEquivAll M ωfin 𝔅) :=
  ⟨fun X H₀ => (anchoredEquiv_equivalence M ωfin 𝔅 H₀).refl X,
    fun h H₀ => (anchoredEquiv_equivalence M ωfin 𝔅 H₀).symm (h H₀),
    fun h₁ h₂ H₀ => (anchoredEquiv_equivalence M ωfin 𝔅 H₀).trans (h₁ H₀) (h₂ H₀)⟩

/-- Au préfixe vide, l'équivalence ancrée d'une lecture compatible au suffixe est l'équivalence
ordinaire de la lecture de chemin. -/
theorem anchoredEquiv_one_iff (hsc : IsSuffixCompatible M ω ωfin) (𝔅 : Set (FreeMonoid E))
    (X Y : 𝔛) : AnchoredEquiv M ωfin 𝔅 1 X Y ↔ ObsEquiv (pathResponse M ω) 𝔅 X Y := by
  simp only [AnchoredEquiv, ObsEquiv, contClass_one, anchoredResponse_one hsc]

/-! ## Transport de l'équivalence vers `𝓗₀⁻¹𝔅` -/

/-- **`eq:annexe-G-transport`, cas terminal** : l'équivalence **ordinaire** sur `𝔅` est
transportée vers `𝓗₀⁻¹𝔅`. Classe minimale, aucune hypothèse. -/
theorem obsEquiv_transport_terminal {τ : 𝔛 → 𝒴} {𝔅 : Set (FreeMonoid E)} {X Y : 𝔛}
    (h : ObsEquiv (terminalResponse Φ τ) 𝔅 X Y) (H₀ : FreeMonoid E) :
    ObsEquiv (terminalResponse Φ τ) (contClass H₀ 𝔅) (histMap Φ H₀ X) (histMap Φ H₀ Y) := by
  intro H hH
  rw [terminalResponse_transport, terminalResponse_transport]
  exact h _ hH

/-- **Caractérisation exacte du transport, cas de chemin** : sous compatibilité au suffixe,
l'équivalence ancrée au préfixe `𝓗₀` sur `𝔅` équivaut à l'équivalence ordinaire sur `𝓗₀⁻¹𝔅`
entre les réalisations transformées. -/
theorem anchoredEquiv_iff (hsc : IsSuffixCompatible M ω ωfin) (𝔅 : Set (FreeMonoid E))
    (H₀ : FreeMonoid E) (X Y : 𝔛) :
    AnchoredEquiv M ωfin 𝔅 H₀ X Y ↔
      ObsEquiv (pathResponse M ω) (contClass H₀ 𝔅) (histMap Φ H₀ X) (histMap Φ H₀ Y) := by
  simp only [AnchoredEquiv, ObsEquiv, anchoredResponse_eq_of_suffixCompatible hsc]

/-- **`eq:annexe-G-transport`, cas de chemin** (clause d'ancrage explicitée). Ce transport est
fidèle à l'interprétation ancrée prévue par la clause du manuscrit ; il est **distinct** du
transport de l'équivalence ordinaire, qui n'est pas affirmé (S1, correction de portée). Sous
compatibilité au suffixe, l'équivalence **ancrée** au préfixe `𝓗₀` sur `𝔅` est transportée en
équivalence ordinaire sur `𝓗₀⁻¹𝔅`. L'hypothèse porte sur l'équivalence ancrée, et non sur
l'équivalence ordinaire sur `𝔅` (arbitrage S1). -/
theorem obsEquiv_transport_path (hsc : IsSuffixCompatible M ω ωfin) {𝔅 : Set (FreeMonoid E)}
    {H₀ : FreeMonoid E} {X Y : 𝔛} (h : AnchoredEquiv M ωfin 𝔅 H₀ X Y) :
    ObsEquiv (pathResponse M ω) (contClass H₀ 𝔅) (histMap Φ H₀ X) (histMap Φ H₀ Y) :=
  (anchoredEquiv_iff hsc 𝔅 H₀ X Y).1 h

/-- Toutes les coupes admissibles : `AnchoredEquivAll` est l'intersection, sur les préfixes
`𝓗₀`, des préimages par `Φ_{𝓗₀}` des équivalences ordinaires sur les classes `𝓗₀⁻¹𝔅`. -/
theorem anchoredEquivAll_iff (hsc : IsSuffixCompatible M ω ωfin) (𝔅 : Set (FreeMonoid E))
    (X Y : 𝔛) :
    AnchoredEquivAll M ωfin 𝔅 X Y ↔ ∀ H₀,
      ObsEquiv (pathResponse M ω) (contClass H₀ 𝔅) (histMap Φ H₀ X) (histMap Φ H₀ Y) :=
  forall_congr' fun H₀ => anchoredEquiv_iff hsc 𝔅 H₀ X Y

/-- **Stabilité de l'équivalence ancrée complète sous préfixage** : sous compatibilité au
suffixe, `AnchoredEquivAll` sur `𝔅` entre `X` et `Y` donne `AnchoredEquivAll` sur `𝓗₁⁻¹𝔅` entre
`Φ_{𝓗₁}(X)` et `Φ_{𝓗₁}(Y)`. -/
theorem anchoredEquivAll_prefix (hsc : IsSuffixCompatible M ω ωfin) {𝔅 : Set (FreeMonoid E)}
    {X Y : 𝔛} (h : AnchoredEquivAll M ωfin 𝔅 X Y) (H₁ : FreeMonoid E) :
    AnchoredEquivAll M ωfin (contClass H₁ 𝔅) (histMap Φ H₁ X) (histMap Φ H₁ Y) := by
  intro H₀ H hH
  rw [← contClass_mul] at hH
  have := h (H₁ * H₀) H hH
  rwa [anchoredResponse_mul hsc, anchoredResponse_mul hsc] at this

/-! ## Conservation sur le même budget : condition suffisante -/

/-- Cas terminal : si `𝔅 ⊆ 𝓗₀⁻¹𝔅`, l'équivalence ordinaire sur `𝔅` est conservée sur `𝔅` après
le préfixe `𝓗₀`. -/
theorem obsEquiv_terminal_of_subset_contClass {τ : 𝔛 → 𝒴} {𝔅 : Set (FreeMonoid E)}
    {H₀ : FreeMonoid E} (hsub : 𝔅 ⊆ contClass H₀ 𝔅) {X Y : 𝔛}
    (h : ObsEquiv (terminalResponse Φ τ) 𝔅 X Y) :
    ObsEquiv (terminalResponse Φ τ) 𝔅 (histMap Φ H₀ X) (histMap Φ H₀ Y) :=
  fun H hH => obsEquiv_transport_terminal h H₀ H (hsub hH)

/-- Cas de chemin : sous compatibilité au suffixe et si `𝔅 ⊆ 𝓗₀⁻¹𝔅`, l'équivalence **ancrée** au
préfixe `𝓗₀` sur `𝔅` donne l'équivalence ordinaire sur `𝔅` après le préfixe `𝓗₀`. -/
theorem obsEquiv_path_of_subset_contClass (hsc : IsSuffixCompatible M ω ωfin)
    {𝔅 : Set (FreeMonoid E)} {H₀ : FreeMonoid E} (hsub : 𝔅 ⊆ contClass H₀ 𝔅) {X Y : 𝔛}
    (h : AnchoredEquiv M ωfin 𝔅 H₀ X Y) :
    ObsEquiv (pathResponse M ω) 𝔅 (histMap Φ H₀ X) (histMap Φ H₀ Y) :=
  fun H hH => obsEquiv_transport_path hsc h H (hsub hH)

/-- La condition suffisante n'est pas toujours satisfaite, même par un budget préfixe-fermé :
pour le budget « au plus un épisode » et le préfixe `(e)`, `𝔅 ⊄ (e)⁻¹𝔅`. -/
theorem not_subset_contClass_budget_length_le_one (e : E) :
    ¬ budget (cumulative (fun _ : E => (1 : ℕ))) 1 ⊆
      contClass (FreeMonoid.of e) (budget (cumulative (fun _ : E => (1 : ℕ))) 1) := by
  intro h
  have he : FreeMonoid.of e ∈ budget (cumulative (fun _ : E => (1 : ℕ))) 1 := by
    rw [mem_budget, cumulative_of]
  have := h he
  rw [mem_contClass, mem_budget, cumulative_mul, cumulative_of] at this
  omega

/-! ## CE1 : échec de l'identité de transport intégrale, sans échec de la congruence

Modèle `lengthModel E 𝔛` de G2 : transitions identiques, exécution = nombre d'épisodes,
concaténation = somme ; lecture de chemin `ω = id`, ancrée intégralement
(`integralAnchoring`). C'est la lecture « nombre total d'épisodes de l'exécution composée »,
analogue au « nombre total de Kairos » du paragraphe « Portée ». -/

namespace CE1

/-- CE1 satisfait l'interface mise à l'épreuve : l'ancrage est intégral. -/
theorem isIntegralAnchoring :
    IsIntegralAnchoring (lengthModel E 𝔛) id (integralAnchoring (lengthModel E 𝔛) id) :=
  isIntegralAnchoring_integralAnchoring _ _

/-- L'ancrage intégral de CE1 n'est pas compatible au suffixe (dès que `E` est non vide). -/
theorem not_isSuffixCompatible (e : E) (X : 𝔛) :
    ¬ IsSuffixCompatible (lengthModel E 𝔛) id (integralAnchoring (lengthModel E 𝔛) id) := by
  intro h
  have := h ((lengthModel E 𝔛).split X (FreeMonoid.of e) (FreeMonoid.of e))
  simp [integralAnchoring, ExecModel.split, lengthModel] at this

/-- **L'identité de transport échoue pour un ancrage intégral** : la lecture de la coupe
`((e), (e))` (deux épisodes) diffère de la réponse à `(e)` depuis `Φ_{(e)}(X)` (un épisode). -/
theorem identity_fails (e : E) (X : 𝔛) :
    anchoredResponse (lengthModel E 𝔛) (integralAnchoring (lengthModel E 𝔛) id) X
        (FreeMonoid.of e) (FreeMonoid.of e) ≠
      pathResponse (lengthModel E 𝔛) id
        (histMap (fun (_ : E) (x : 𝔛) => x) (FreeMonoid.of e) X) (FreeMonoid.of e) := by
  simp [anchoredResponse, integralAnchoring, pathResponse, ExecModel.split, lengthModel]

/-- **La congruence de l'équivalence ordinaire tient néanmoins** dans CE1 : l'échec de l'identité
de transport n'entraîne pas celui de la congruence. -/
theorem congruence_holds {X Y : 𝔛} (_h : ObsEquiv (pathResponse (lengthModel E 𝔛) id) univ X Y)
    (H₀ : FreeMonoid E) :
    ObsEquiv (pathResponse (lengthModel E 𝔛) id) univ
      (histMap (fun (_ : E) (x : 𝔛) => x) H₀ X) (histMap (fun (_ : E) (x : 𝔛) => x) H₀ Y) :=
  fun _ _ => rfl

end CE1

end IWS.AnnexG
