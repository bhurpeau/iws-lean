import IWS.AnnexG.Readouts
import IWS.AnnexG.Summaries
import IWS.Analysis.FactorThroughProj
import Mathlib.Dynamics.FixedPoints.Defs

/-!
# Annexe I, HK2 : état lent aligné, invariance et suffisance

Référence : `Volume_I/Annexes/IWS_ANNEXE_I.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
sections `annexe-I-cadre`, `annexe-I-hypotheses`, `lem:I-invariance-alignee`,
`prop:I-etat-lent-aligne` (`eq:annexe-I-injection`, `eq:annexe-I-inertie`,
`eq:annexe-I-definition-Omega`, `eq:annexe-I-proposition`). Dossier :
`docs/HIJK/HK0_conception.md`, § 3 et § 15.

## Traduction

* L'espace d'états `𝔛` est quelconque ; `Mal : Set 𝔛` est le sous-espace aligné `ℳ_al`.
* L'injection `ι : Z → C → 𝔛` (`eq:annexe-I-injection`) envoie un résumé lent `z` et une valeur
  `c` des variables omises (`ssc`) sur l'état aligné regrainé `ι(z; c)` ; (A4) est portée par la
  forme `ι z c` et, pour les histoires, par `IsAlignedRegraine`.
* **(A2)**, invariance de `ℳ_al` : `IsAlignedInvariant Φ Mal` (par épisode), étendue aux histoires
  (`histMap_mapsTo`) ; condition suffisante structurelle : l'**équivariance** sous une symétrie
  `σ` (`mapsTo_fixedPoints_of_equivariant`).
* **(A3)**, forme littérale (N3) relative à une classe déclarée de sondes : `A3Resp R 𝔓 ι`.
* **(A3)**, forme structurelle suffisante (N1) : `SummaryAutonomous Φ κ Ψ` (un résumé `κ` des états,
  oubliant les variables omises, a une dynamique autonome) et `κ ∘ ι` indépendant de `c` ; pont
  `a3Resp_of_autonomous` pour les lectures terminales factorisées par `κ`. Cette forme n'est **ni
  nécessaire ni équivalente** à la forme littérale.

`omegaHat` est la construction explicite de `eq:annexe-I-definition-Omega`, de référence `c₀`
visible. La factorisation (`response_eq_omegaHat`) n'utilise que (A3) et la forme `ι z c` ; (A2)
et le lemme d'invariance n'y interviennent pas (PR-I1). (A2) intervient pour garantir que les
états atteints restent alignés, donc dans le domaine de (A4) (`terminal_history_eq_omegaHat`).

L'unicité de `Ω̂` ne vaut que sur l'image du domaine atteint (`omegaHat_unique_on_image`, PD-I2).
-/

namespace IWS.AnnexI

open Set IWS.AnnexG IWS.Analysis

variable {E 𝔛 Z C W 𝒴 : Type*}

/-! ## Invariance alignée (A2, `lem:I-invariance-alignee`) -/

/-- **(A2)**, par épisode : chaque transition préserve `ℳ_al`. -/
def IsAlignedInvariant (Φ : E → 𝔛 → 𝔛) (Mal : Set 𝔛) : Prop := ∀ e, MapsTo (Φ e) Mal Mal

/-- **Invariance par histoire** : (A2) par épisode entraîne l'invariance par toute histoire
finie. -/
theorem histMap_mapsTo {Φ : E → 𝔛 → 𝔛} {Mal : Set 𝔛} (h : IsAlignedInvariant Φ Mal)
    (H : FreeMonoid E) : MapsTo (histMap Φ H) Mal Mal := by
  intro X hX
  simp only [histMap]
  induction H.toList generalizing X with
  | nil => exact hX
  | cons e l ih => exact ih (h e hX)

/-- Équivariance d'une transition sous une symétrie `σ`. -/
def IsEquivariant (σ : 𝔛 → 𝔛) (Φ : E → 𝔛 → 𝔛) : Prop := ∀ e x, σ (Φ e x) = Φ e (σ x)

/-- **Équivariance ⇒ préservation des points fixes.** Une transition qui commute avec `σ` envoie
les points fixes de `σ` sur des points fixes de `σ`. -/
theorem mapsTo_fixedPoints_of_equivariant {σ : 𝔛 → 𝔛} {Φ : E → 𝔛 → 𝔛}
    (h : IsEquivariant σ Φ) : IsAlignedInvariant Φ (Function.fixedPoints σ) := by
  intro e x hx
  show σ (Φ e x) = Φ e x
  rw [h, hx.eq]

/-- **`lem:I-invariance-alignee`, forme abstraite.** Sous équivariance, le sous-espace des points
fixes est invariant par toute histoire. Le passage du flot continu et des événements à
l'équivariance des transitions relève de l'instanciation (OI-I2). -/
theorem histMap_mapsTo_fixedPoints {σ : 𝔛 → 𝔛} {Φ : E → 𝔛 → 𝔛} (h : IsEquivariant σ Φ)
    (H : FreeMonoid E) : MapsTo (histMap Φ H) (Function.fixedPoints σ) (Function.fixedPoints σ) :=
  histMap_mapsTo (mapsTo_fixedPoints_of_equivariant h) H

/-! ## Suffisance comportementale (A3) -/

/-- **(A3), forme littérale** (`eq:annexe-I-inertie`), relative à la classe déclarée `𝔓`. -/
def A3Resp (R : 𝔛 → FreeMonoid E → 𝒴) (𝔓 : Set (FreeMonoid E)) (ι : Z → C → 𝔛) : Prop :=
  ∀ Pr ∈ 𝔓, ∀ (z : Z) (c c' : C), R (ι z c) Pr = R (ι z c') Pr

/-- **Autonomie dynamique d'un résumé** `κ : 𝔛 → W` : chaque transition induit une transition
`Ψ e` sur les résumés. -/
def SummaryAutonomous (Φ : E → 𝔛 → 𝔛) (κ : 𝔛 → W) (Ψ : E → W → W) : Prop :=
  ∀ e x, κ (Φ e x) = Ψ e (κ x)

/-- Semi-conjugaison des histoires par un résumé autonome. -/
theorem histMap_semiconj {Φ : E → 𝔛 → 𝔛} {κ : 𝔛 → W} {Ψ : E → W → W}
    (h : SummaryAutonomous Φ κ Ψ) (H : FreeMonoid E) (x : 𝔛) :
    κ (histMap Φ H x) = histMap Ψ H (κ x) := by
  simp only [histMap]
  induction H.toList generalizing x with
  | nil => rfl
  | cons e l ih => simp only [List.foldl_cons]; rw [ih, h]

/-- **Pont N1 → N3 pour (A3), lectures terminales.** Si un résumé `κ` a une dynamique autonome, si
`κ (ι z c)` ne dépend pas de `c`, et si la lecture terminale se factorise par `κ`, alors (A3)
littérale vaut sur toute classe de sondes. -/
theorem a3Resp_of_autonomous {Φ : E → 𝔛 → 𝔛} {κ : 𝔛 → W} {Ψ : E → W → W}
    (h : SummaryAutonomous Φ κ Ψ) {ι : Z → C → 𝔛} (hι : ∀ z c c', κ (ι z c) = κ (ι z c'))
    (τ : W → 𝒴) (𝔓 : Set (FreeMonoid E)) :
    A3Resp (terminalResponse Φ (τ ∘ κ)) 𝔓 ι := by
  intro Pr _ z c c'
  simp only [terminalResponse, Function.comp_apply, histMap_semiconj h, hι z c c']

/-! ## Carte lente `Ω̂` (`prop:I-etat-lent-aligne`) -/

/-- **`eq:annexe-I-definition-Omega`** : `Ω̂_𝒫(z) := 𝓡_{ι(z; c₀)}(𝒫)`, référence `c₀` explicite. -/
def omegaHat (R : 𝔛 → FreeMonoid E → 𝒴) (ι : Z → C → 𝔛) (c₀ : C) (Pr : FreeMonoid E) (z : Z) :
    𝒴 :=
  R (ι z c₀) Pr

/-- Sous (A3), `Ω̂` ne dépend pas de la référence omise, pour toute sonde de `𝔓`. -/
theorem omegaHat_indep {R : 𝔛 → FreeMonoid E → 𝒴} {𝔓 : Set (FreeMonoid E)} {ι : Z → C → 𝔛}
    (hA3 : A3Resp R 𝔓 ι) (c₀ c₁ : C) {Pr : FreeMonoid E} (hPr : Pr ∈ 𝔓) :
    omegaHat R ι c₀ Pr = omegaHat R ι c₁ Pr :=
  funext fun z => hA3 Pr hPr z c₀ c₁

/-- **`eq:annexe-I-proposition`.** Sous (A3), la réponse de tout état aligné regrainé `ι(z; c)` à
une sonde de `𝔓` est `Ω̂(z)`. Seules (A3) et la forme `ι z c` (A4) sont utilisées. -/
theorem response_eq_omegaHat {R : 𝔛 → FreeMonoid E → 𝒴} {𝔓 : Set (FreeMonoid E)}
    {ι : Z → C → 𝔛} (hA3 : A3Resp R 𝔓 ι) (c₀ : C) (z : Z) (c : C) {Pr : FreeMonoid E}
    (hPr : Pr ∈ 𝔓) : R (ι z c) Pr = omegaHat R ι c₀ Pr z :=
  hA3 Pr hPr z c c₀

/-- Deux états alignés regrainés de même résumé sont indiscernables par toute sonde de `𝔓`. -/
theorem obsEquiv_of_same_summary {R : 𝔛 → FreeMonoid E → 𝒴} {𝔓 : Set (FreeMonoid E)}
    {ι : Z → C → 𝔛} (hA3 : A3Resp R 𝔓 ι) (z : Z) (c c' : C) :
    ObsEquiv R 𝔓 (ι z c) (ι z c') :=
  fun Pr hPr => hA3 Pr hPr z c c'

/-- Raccord avec G9 : (A3) littérale équivaut à la suffisance du résumé `z` pour la réponse
transportée sur `Z × C`. -/
theorem a3Resp_iff_isSufficientSummary {R : 𝔛 → FreeMonoid E → 𝒴} {𝔓 : Set (FreeMonoid E)}
    {ι : Z → C → 𝔛} :
    A3Resp R 𝔓 ι ↔
      IsSufficientSummary (Prod.fst : Z × C → Z) (fun zc Pr => R (ι zc.1 zc.2) Pr) 𝔓 := by
  constructor
  · rintro h ⟨z, c⟩ ⟨z', c'⟩ (hz : z = z') Pr hPr
    subst hz
    exact h Pr hPr z c c'
  · intro h Pr hPr z c c'
    exact h (z, c) (z, c') rfl Pr hPr

/-! ## Histoires, (A4) et unicité sur le domaine atteint -/

/-- **(A4)** pour les histoires : sur les états alignés, la regraine `g` produit l'état aligné
regrainé de même résumé `ζ x`, pour une valeur `ω x` des variables omises. -/
def IsAlignedRegraine (Φ : E → 𝔛 → 𝔛) (g : E) (Mal : Set 𝔛) (ι : Z → C → 𝔛) (ζ : 𝔛 → Z)
    (ω : 𝔛 → C) : Prop :=
  ∀ x ∈ Mal, Φ g x = ι (ζ x) (ω x)

/-- **Réponse après une histoire.** Si l'état initial est aligné, (A2) garantit que l'état atteint
reste aligné ; (A4) le ramène à `ι(ζ x; ω x)` ; (A3) donne `Ω̂(ζ x)`. Lecture terminale ;
l'identité de transport de G4 relie la réponse à `𝒜 · g · 𝒫` à la réponse depuis l'état regrainé. -/
theorem terminal_history_eq_omegaHat {Φ : E → 𝔛 → 𝔛} {τ : 𝔛 → 𝒴} {𝔓 : Set (FreeMonoid E)}
    {Mal : Set 𝔛} {ι : Z → C → 𝔛} {ζ : 𝔛 → Z} {ω : 𝔛 → C} {g : E}
    (hA2 : IsAlignedInvariant Φ Mal) (hA4 : IsAlignedRegraine Φ g Mal ι ζ ω)
    (hA3 : A3Resp (terminalResponse Φ τ) 𝔓 ι) (c₀ : C) {X₀ : 𝔛} (hX₀ : X₀ ∈ Mal)
    (A : FreeMonoid E) {Pr : FreeMonoid E} (hPr : Pr ∈ 𝔓) :
    terminalResponse Φ τ X₀ (A * FreeMonoid.of g * Pr) =
      omegaHat (terminalResponse Φ τ) ι c₀ Pr (ζ (histMap Φ A X₀)) := by
  have h1 : terminalResponse Φ τ X₀ (A * FreeMonoid.of g * Pr) =
      terminalResponse Φ τ (Φ g (histMap Φ A X₀)) Pr := by
    simp only [terminalResponse, histMap_mul_apply, histMap_of]
  rw [h1, hA4 _ (histMap_mapsTo hA2 A hX₀)]
  exact response_eq_omegaHat hA3 c₀ _ _ hPr

/-- **PD-I2 : unicité sur le domaine atteint.** Deux cartes qui reproduisent la réponse sur un
ensemble `D` d'états alignés regrainés coïncident sur l'**image** `ζ '' D` du résumé, et seulement
là (`IWS.Analysis.factor_update_of_not_mem_image`). -/
theorem omegaHat_unique_on_image {f : 𝔛 → 𝒴} {ζ : 𝔛 → Z} {D : Set 𝔛} {F G : Z → 𝒴}
    (hF : ∀ x ∈ D, f x = F (ζ x)) (hG : ∀ x ∈ D, f x = G (ζ x)) : EqOn F G (ζ '' D) :=
  factor_eqOn_image hF hG

end IWS.AnnexI
