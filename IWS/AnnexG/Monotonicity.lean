import IWS.AnnexG.Equivalence
import IWS.AnnexG.Readouts

/-!
# Annexe G, G6 : monotonie bidimensionnelle de l'observabilité

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
section `annexe-histoires-monotonie`, `prop:G-monotonie-observabilite`,
`eq:annexe-G-monotonie`. Dossier de conception : `docs/AnnexG/G0_conception.md`, § 5 (G6).

## Énoncés

Si `𝔅₁ ⊆ 𝔅₂` et si `𝔯₂` raffine `𝔯₁` (`Refines R₁ R₂`, condition O3), alors
`∼_{𝔅₂,𝔯₂} ⊆ ∼_{𝔅₁,𝔯₁}` (`obsEquiv_mono`, `obsSetoid_mono`), avec les deux cas particuliers
« budget seul » et « résolution seule ».

**Sens de l'ordre.** Pour les setoïdes de Mathlib, `s ≤ t` signifie `∀ X Y, s X Y → t X Y` :
la relation la plus fine est la plus petite. L'enrichissement observationnel (plus d'histoires,
lecture plus fine) donne la relation **plus fine** `obsSetoid R₂ 𝔅₂`, qui est **incluse** dans
la relation plus grossière `obsSetoid R₁ 𝔅₁` : `obsSetoid R₂ 𝔅₂ ≤ obsSetoid R₁ 𝔅₁`
(`obsSetoid_le_iff` rend ce sens explicite).

## Hypothèses

* **Couche réponse.** Seules interviennent des familles de réponses `R₁ : 𝔛 → 𝔐 → 𝒴₁` et
  `R₂ : 𝔛 → 𝔐 → 𝒴₂`, à **codomaines distincts**, et des classes déclarées. Aucun `Φ`, aucun
  `Exec` n'est utilisé. Le module importe `Readouts` uniquement pour `Refines` (O3), qui ne porte
  aucune hypothèse dynamique ; il n'importe ni le transport (G4) ni Nerode (G5). Il dépend donc
  **techniquement** (par les modules) d'`Executions`, via `Readouts`, mais **logiquement** aucun
  théorème du module ne requiert d'hypothèse dynamique.
* **Classes.** Seule l'inclusion `𝔅₁ ⊆ 𝔅₂` est utilisée : ni fermeture, ni non-vacuité.
* **Résolutions.** Seule l'existence d'une projection de lecture `π : 𝒴₂ → 𝒴₁` (`Refines`) est
  utilisée : `π` n'est supposée ni injective ni surjective, ni unique ; ni l'antisymétrie du
  raffinement ni la cohérence O4 ne sont requises.

## Ce qui n'est pas affirmé

* La monotonie est **non stricte** : l'inclusion peut être une égalité ; aucune scission n'est
  garantie.
* **Aucune compensation** entre budget et résolution : les deux hypothèses sont requises
  séparément, et rien n'est affirmé lorsqu'on enrichit l'une en appauvrissant l'autre.
* Aucune extension aux équivalences ancrées (G4) ; aucune projection entre quotients ni système
  inverse (G7).
-/

namespace IWS.AnnexG

variable {E 𝔛 𝒴 𝒴₁ 𝒴₂ : Type*}

/-- **Monotonie par enrichissement du budget** : `𝔅₁ ⊆ 𝔅₂ ⇒ ∼_{𝔅₂,𝔯} ⊆ ∼_{𝔅₁,𝔯}`. -/
theorem obsEquiv_mono_budget {R : 𝔛 → FreeMonoid E → 𝒴} {𝔅₁ 𝔅₂ : Set (FreeMonoid E)}
    (h𝔅 : 𝔅₁ ⊆ 𝔅₂) {X Y : 𝔛} (h : ObsEquiv R 𝔅₂ X Y) : ObsEquiv R 𝔅₁ X Y :=
  fun H hH => h H (h𝔅 hH)

/-- **Monotonie par raffinement de la résolution** : `𝔯₁ ⪯ 𝔯₂ ⇒ ∼_{𝔅,𝔯₂} ⊆ ∼_{𝔅,𝔯₁}`. La
projection de lecture n'est supposée ni injective ni surjective. -/
theorem obsEquiv_mono_refines {R₁ : 𝔛 → FreeMonoid E → 𝒴₁} {R₂ : 𝔛 → FreeMonoid E → 𝒴₂}
    {𝔅 : Set (FreeMonoid E)} (hρ : Refines R₁ R₂) {X Y : 𝔛} (h : ObsEquiv R₂ 𝔅 X Y) :
    ObsEquiv R₁ 𝔅 X Y := by
  obtain ⟨π, hπ⟩ := hρ
  intro H hH
  rw [hπ X H, hπ Y H, h H hH]

/-- **`prop:G-monotonie-observabilite`, `eq:annexe-G-monotonie`** : si `𝔅₁ ⊆ 𝔅₂` et
`𝔯₁ ⪯ 𝔯₂`, alors `∼_{𝔅₂,𝔯₂} ⊆ ∼_{𝔅₁,𝔯₁}`. -/
theorem obsEquiv_mono {R₁ : 𝔛 → FreeMonoid E → 𝒴₁} {R₂ : 𝔛 → FreeMonoid E → 𝒴₂}
    {𝔅₁ 𝔅₂ : Set (FreeMonoid E)} (h𝔅 : 𝔅₁ ⊆ 𝔅₂) (hρ : Refines R₁ R₂) {X Y : 𝔛}
    (h : ObsEquiv R₂ 𝔅₂ X Y) : ObsEquiv R₁ 𝔅₁ X Y :=
  obsEquiv_mono_refines hρ (obsEquiv_mono_budget h𝔅 h)

/-! ## Inclusion des setoïdes -/

/-- Sens de l'ordre des setoïdes d'observation : `obsSetoid R₂ 𝔅₂ ≤ obsSetoid R₁ 𝔅₁` signifie
exactement `∼_{𝔅₂,𝔯₂} ⊆ ∼_{𝔅₁,𝔯₁}` (la relation la plus fine est la plus petite). -/
theorem obsSetoid_le_iff {R₁ : 𝔛 → FreeMonoid E → 𝒴₁} {R₂ : 𝔛 → FreeMonoid E → 𝒴₂}
    {𝔅₁ 𝔅₂ : Set (FreeMonoid E)} :
    obsSetoid R₂ 𝔅₂ ≤ obsSetoid R₁ 𝔅₁ ↔ ∀ X Y, ObsEquiv R₂ 𝔅₂ X Y → ObsEquiv R₁ 𝔅₁ X Y := by
  rw [Setoid.le_def]
  simp only [obsSetoid_r_iff]

/-- Cas particulier « budget seul », au niveau des setoïdes. -/
theorem obsSetoid_mono_budget {R : 𝔛 → FreeMonoid E → 𝒴} {𝔅₁ 𝔅₂ : Set (FreeMonoid E)}
    (h𝔅 : 𝔅₁ ⊆ 𝔅₂) : obsSetoid R 𝔅₂ ≤ obsSetoid R 𝔅₁ :=
  obsSetoid_le_iff.2 fun _ _ => obsEquiv_mono_budget h𝔅

/-- Cas particulier « résolution seule », au niveau des setoïdes. -/
theorem obsSetoid_mono_refines {R₁ : 𝔛 → FreeMonoid E → 𝒴₁} {R₂ : 𝔛 → FreeMonoid E → 𝒴₂}
    {𝔅 : Set (FreeMonoid E)} (hρ : Refines R₁ R₂) : obsSetoid R₂ 𝔅 ≤ obsSetoid R₁ 𝔅 :=
  obsSetoid_le_iff.2 fun _ _ => obsEquiv_mono_refines hρ

/-- **`eq:annexe-G-monotonie` au niveau des setoïdes** :
`𝔅₁ ⊆ 𝔅₂ ∧ 𝔯₁ ⪯ 𝔯₂ ⇒ obsSetoid R₂ 𝔅₂ ≤ obsSetoid R₁ 𝔅₁`. -/
theorem obsSetoid_mono {R₁ : 𝔛 → FreeMonoid E → 𝒴₁} {R₂ : 𝔛 → FreeMonoid E → 𝒴₂}
    {𝔅₁ 𝔅₂ : Set (FreeMonoid E)} (h𝔅 : 𝔅₁ ⊆ 𝔅₂) (hρ : Refines R₁ R₂) :
    obsSetoid R₂ 𝔅₂ ≤ obsSetoid R₁ 𝔅₁ :=
  obsSetoid_le_iff.2 fun _ _ => obsEquiv_mono h𝔅 hρ

end IWS.AnnexG
