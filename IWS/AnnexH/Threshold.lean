import IWS.AnnexH.SurvivingContent
import IWS.Analysis.SwitchLocalization

/-!
# Annexe H, HK1b : bascules de la famille préfixée, équation de seuil corrigée

Référence : `Volume_I/Annexes/IWS_ANNEXE_H.tex` au tag `iws-notations-v1.0`,
`cor:H-localisation-bascules` (`eq:annexe-H-preimage-frontiere`), `cor:H-equation-seuil`
(`eq:annexe-H-omega-seuil`, `eq:annexe-H-seuil-general`, `eq:annexe-H-seuil-translation`).
Correction CN-H2 : `docs/HIJK/HK0_propositions.md`. Lemmes génériques : HK1a,
`IWS.Analysis.SwitchLocalization`.

## Cadre

* `Λ : Set ℝ` est le domaine scalaire des contenus alignés, muni de la topologie induite ;
  `line : Λ → S` est l'injection `s ↦ s 𝐮₁`.
* La famille préfixée est `X₀ : ℝ → 𝔛`, de paramètre `s₀ ∈ I`. La carte totale d'écriture est
  donnée sous forme scalaire `SA : ℝ → Λ`, avec `writeMap Φ 𝒜 (X₀ s₀) = line (SA s₀)` sur `I`.
* La réponse préfixée est une fonction `f : ℝ → Bool` vérifiant `f s₀ = Ωs (SA s₀)` sur `I`, où
  `Ωs s = omegaH … (line s)`. Cette égalité est fournie par `cor:H-prediction-prefixe` pour les
  lectures terminales (`terminal_family_eq`) et ancrées compatibles au suffixe
  (`anchored_family_eq`).

## Trois niveaux distincts

* **Définition** d'une bascule : `IsSwitch I f b` (non-constance relative à `I`).
* **Localisation topologique** : `prefixed_switch_mem_frontier` (`cor:H-localisation-bascules`),
  inclusion dans la préimage de la frontière **relative à `Λ`**, sous continuité de `SA`.
* **Équation de seuil corrigée** (CN-H2) : `prefixed_isSwitch_iff_threshold`, caractérisation
  exacte sous commutation unique et continuité relative ; `prefixed_isSwitch_iff_translation`,
  cas de translation, sur un **domaine intervalle** `I`.

Aucune description différentielle n'intervient.
-/

namespace IWS.AnnexH

open Set Filter Topology IWS.AnnexG IWS.Analysis

/-- La notion de bascule ne dépend que des valeurs sur `I`. -/
theorem isSwitch_congr {α Y : Type*} [TopologicalSpace α] {I : Set α} {f f' : α → Y} {b : α}
    (h : EqOn f f' I) : IsSwitch I f b ↔ IsSwitch I f' b := by
  unfold IsSwitch
  refine and_congr_right fun hb => not_congr ?_
  have hev : ∀ᶠ u in 𝓝[I] b, f u = f' u := eventually_nhdsWithin_of_forall fun u hu => h hu
  rw [h hb]
  constructor
  · intro hf; filter_upwards [hf, hev] with u h1 h2; rw [← h2, h1]
  · intro hf; filter_upwards [hf, hev] with u h1 h2; rw [h2, h1]

section Family

variable {E Y P S O : Type*} [Zero P] {Φ : E → Y × P × S × O → Y × P × S × O} {g : E} {y₀ : Y}
  {𝔓 : Set (FreeMonoid E)} {Λ : Set ℝ}

/-- **Réponse de la famille préfixée, lecture terminale** : sur `I`, la réponse à `𝒜 · g · 𝒫` est
la carte de la sonde nue composée avec la carte d'écriture. Les hypothèses d'extinction et
d'écriture portent sur chaque membre de la famille. -/
theorem terminal_family_eq {τ : Y × P × S × O → Bool} (hE1 : IsRegraine Φ g y₀)
    (hE3 : E3Resp (terminalResponse Φ τ) 𝔓 y₀) (o₀ : O) (line : Λ → S) (X₀ : ℝ → Y × P × S × O)
    (A : FreeMonoid E) (SA : ℝ → Λ) {I : Set ℝ}
    (hext : ∀ s₀ ∈ I, histMap Φ A (X₀ s₀) ∈ Extinct)
    (hwrite : ∀ s₀ ∈ I, writeMap Φ A (X₀ s₀) = line (SA s₀)) {Pr : FreeMonoid E} (hPr : Pr ∈ 𝔓) :
    EqOn (fun s₀ => terminalResponse Φ τ (X₀ s₀) (A * FreeMonoid.of g * Pr))
      ((fun s => omegaH (terminalResponse Φ τ) y₀ o₀ Pr (line s)) ∘ SA) I := fun s₀ hs₀ => by
  simp only [Function.comp_apply]
  rw [terminal_prefix_eq_omegaH hE1 hE3 o₀ (X₀ s₀) A (hext s₀ hs₀) hPr, hwrite s₀ hs₀]

/-- **Réponse de la famille préfixée, lecture de chemin ancrée compatible au suffixe.** -/
theorem anchored_family_eq {Ex : Type*} {M : ExecModel Φ Ex} {ω : Ex → Bool}
    {ωfin : SplitExec M → Bool} (hsc : IsSuffixCompatible M ω ωfin) (hE1 : IsRegraine Φ g y₀)
    (hE3 : E3Resp (pathResponse M ω) 𝔓 y₀) (o₀ : O) (line : Λ → S) (X₀ : ℝ → Y × P × S × O)
    (A : FreeMonoid E) (SA : ℝ → Λ) {I : Set ℝ}
    (hext : ∀ s₀ ∈ I, histMap Φ A (X₀ s₀) ∈ Extinct)
    (hwrite : ∀ s₀ ∈ I, writeMap Φ A (X₀ s₀) = line (SA s₀)) {Pr : FreeMonoid E} (hPr : Pr ∈ 𝔓) :
    EqOn (fun s₀ => anchoredResponse M ωfin (X₀ s₀) (A * FreeMonoid.of g) Pr)
      ((fun s => omegaH (pathResponse M ω) y₀ o₀ Pr (line s)) ∘ SA) I := fun s₀ hs₀ => by
  simp only [Function.comp_apply]
  rw [anchored_prefix_eq_omegaH hsc hE1 hE3 o₀ (X₀ s₀) A (hext s₀ hs₀) hPr, hwrite s₀ hs₀]

end Family

section Switches

variable {Λ : Set ℝ} {I : Set ℝ} {f : ℝ → Bool} {Ωs : Λ → Bool} {SA : ℝ → Λ}

/-- **`cor:H-localisation-bascules`.** Si la réponse préfixée vaut `Ωs ∘ SA` sur `I` et que `SA`
est continue en `b` relativement à `I`, toute bascule `b` est envoyée par `SA` sur la frontière,
**relative à `Λ`**, de `Ωs⁻¹{1}`. L'inclusion peut être stricte (`Toy`). -/
theorem prefixed_switch_mem_frontier (hf : EqOn f (Ωs ∘ SA) I) {b : ℝ}
    (hS : ContinuousWithinAt SA I b) (h : IsSwitch I f b) :
    SA b ∈ frontier (Ωs ⁻¹' {true}) :=
  switch_mem_frontier hS ((isSwitch_congr hf).1 h)

/-- **`cor:H-equation-seuil`, forme corrigée (CN-H2).** Sous commutation unique
`Ωs = 𝟏_{[s*, +∞)}` sur les contenus atteints depuis `I` (`eq:annexe-H-omega-seuil`, convention
fermée) et continuité de la carte d'écriture en `b` relativement à `I`, `b` est une bascule si et
seulement si `b ∈ I`, `S_𝒜(b) = s*` et `b` est adhérent, relativement à `I`, à
`{u | S_𝒜(u) < s*}` (accessibilité de la région de réponse opposée). -/
theorem prefixed_isSwitch_iff_threshold (hf : EqOn f (Ωs ∘ SA) I) {sStar : ℝ}
    (hunique : ∀ s₀ ∈ I, Ωs (SA s₀) = closedThreshold sStar (SA s₀)) {b : ℝ}
    (hS : ContinuousWithinAt (fun u => (SA u : ℝ)) I b) :
    IsSwitch I f b ↔
      b ∈ I ∧ (SA b : ℝ) = sStar ∧ b ∈ closure ({u | (SA u : ℝ) < sStar} ∩ I) := by
  have hf' : EqOn f (closedThreshold sStar ∘ fun u => (SA u : ℝ)) I := fun u hu => by
    rw [hf hu, Function.comp_apply, hunique u hu]; rfl
  rw [isSwitch_congr hf', isSwitch_closedThreshold_iff hS]

/-- **`eq:annexe-H-seuil-translation`, forme corrigée.** Sous commutation unique, si l'écriture est
une translation `S_𝒜(s₀) = s₀ + δ` sur un **domaine intervalle** `I`, `b` est une bascule si et
seulement si `b ∈ I`, `b + δ = s*` et `b` n'est pas l'extrémité gauche de `I`. -/
theorem prefixed_isSwitch_iff_translation [I.OrdConnected] (hf : EqOn f (Ωs ∘ SA) I)
    {sStar δ : ℝ} (hunique : ∀ s₀ ∈ I, Ωs (SA s₀) = closedThreshold sStar (SA s₀))
    (htrans : ∀ s₀ ∈ I, (SA s₀ : ℝ) = s₀ + δ) {b : ℝ} :
    IsSwitch I f b ↔ b ∈ I ∧ b + δ = sStar ∧ ∃ u ∈ I, u < b := by
  have hf' : EqOn f (closedThreshold sStar ∘ fun u => u + δ) I := fun u hu => by
    rw [hf hu, Function.comp_apply, hunique u hu, htrans u hu]; rfl
  rw [isSwitch_congr hf', isSwitch_translation_iff]

end Switches

end IWS.AnnexH
