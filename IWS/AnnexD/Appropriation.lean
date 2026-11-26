import IWS.AnnexD.ForcedSystem
import Mathlib.Dynamics.OmegaLimit
import Mathlib.Basic.ENNReal.Basic

/-!
# Annexe D, D9 : appropriation par les bassins et durée minimale d'exposition

Annexe D, `def:D-appropriation` et § « Durée minimale d'exposition ». L'appropriation n'est
pas une propriété instantanée de l'état. Elle dépend d'une **exposition** (intensité `g`,
durée `T`, protocole `𝒫`), d'un **découplage**, puis du comportement asymptotique qui suit,
sous la dynamique autonome.

## Définitions relationnelles

Aucun flot global n'est supposé. Tout est formulé par les trajectoires :
* `Protocol` : le profil d'intensité `t ↦ 𝒫(t)` pendant l'exposition. Le contact brusque
  d'intensité `g` est `fun _ => g` ;
* `IsExposure p w 𝒫 T z₀ z₁` : une trajectoire du système forcé par `𝒫` mène de `z₀` à `z₁`
  en temps `T` ;
* `HasAutonomousOmega p z A` : toute trajectoire autonome (`u = 0`) issue de `z` sur
  `[0, +∞)` a pour ensemble ω-limite `A` (au sens de `omegaLimit` de Mathlib) ;
* `IsAppropriated p w 𝒫 T z₀ A₀ A₁` : `z₀` relève de `A₀`, l'exposition le mène à un état qui
  relève de `A₁`, et `A₁ ≠ A₀` ;
* `minExposure` : `T*(g; z₀, 𝒫) = inf {T > 0 : appropriation}`, à valeurs dans `ℝ≥0∞`, de sorte
  que `T* = +∞` lorsque l'ensemble est vide (`minExposure_eq_top`).

La notion d'**attracteur** n'est pas formalisée : `A₀` et `A₁` sont des ensembles donnés, et
l'hypothèse qu'ils sont des attracteurs autonomes reste à la charge de l'utilisateur. La
définition exclut, comme le manuscrit, une réponse transitoire qui disparaît après
découplage (son ensemble ω-limite autonome est `A₀`).
-/

open Real Set Filter Topology
open scoped ENNReal

namespace IWS.AnnexD

open IWS.AnnexC

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Un protocole d'exposition : le profil d'intensité au cours du contact. -/
abbrev Protocol := ℝ → ℝ

/-- Le contact brusque, d'intensité constante `g`. -/
def abruptProtocol (g : ℝ) : Protocol := fun _ => g

/-- Le champ forcé à l'instant `t` sous le protocole `𝒫` : `u(t) = 𝒫(t) w`. -/
noncomputable def protocolField (p : ScalarParams) (w : ℝ) (P : Protocol) (t : ℝ) (z : ℝ³) : ℝ³ :=
  field { p with u := P t * w } z

/-- **Exposition** : une trajectoire du système forcé par `𝒫` mène de `z₀` à `z₁` en temps `T`. -/
def IsExposure (p : ScalarParams) (w : ℝ) (P : Protocol) (T : ℝ) (z₀ z₁ : ℝ³) : Prop :=
  ∃ γ : ℝ → ℝ³, IsIntegralCurveOn γ (protocolField p w P) (Icc 0 T) ∧ γ 0 = z₀ ∧ γ T = z₁

/-- **Ensemble ω-limite autonome** : toute trajectoire autonome (`u = 0`) issue de `z` sur
`[0, +∞)` a pour ensemble ω-limite `A`. -/
def HasAutonomousOmega (p : ScalarParams) (z : ℝ³) (A : Set ℝ³) : Prop :=
  ∀ γ : ℝ → ℝ³, IsIntegralCurveOn γ (fun _ => field { p with u := 0 }) (Ici 0) → γ 0 = z →
    omegaLimit atTop (fun t (_ : Unit) => γ t) univ = A

/-- **Appropriation** (`def:D-appropriation`) : l'interaction `(𝒫, T)` est appropriée depuis
`z₀`, de l'attracteur `A₀` vers l'attracteur `A₁ ≠ A₀`. -/
def IsAppropriated (p : ScalarParams) (w : ℝ) (P : Protocol) (T : ℝ) (z₀ : ℝ³)
    (A₀ A₁ : Set ℝ³) : Prop :=
  HasAutonomousOmega p z₀ A₀ ∧ A₁ ≠ A₀ ∧
    ∃ z₁, IsExposure p w P T z₀ z₁ ∧ HasAutonomousOmega p z₁ A₁

/-- **Durée minimale d'exposition** `T*(𝒫; z₀) = inf {T > 0 : appropriation}`, dans `ℝ≥0∞`. -/
noncomputable def minExposure (p : ScalarParams) (w : ℝ) (P : Protocol) (z₀ : ℝ³)
    (A₀ A₁ : Set ℝ³) : ℝ≥0∞ :=
  sInf {τ : ℝ≥0∞ | ∃ T : ℝ, 0 < T ∧ τ = ENNReal.ofReal T ∧ IsAppropriated p w P T z₀ A₀ A₁}

/-- **`T* = +∞` si aucune durée ne réalise l'appropriation.** -/
theorem minExposure_eq_top {p : ScalarParams} {w : ℝ} {P : Protocol} {z₀ : ℝ³}
    {A₀ A₁ : Set ℝ³} (h : ∀ T > 0, ¬ IsAppropriated p w P T z₀ A₀ A₁) :
    minExposure p w P z₀ A₀ A₁ = ⊤ := by
  unfold minExposure
  have hempty : {τ : ℝ≥0∞ | ∃ T : ℝ, 0 < T ∧ τ = ENNReal.ofReal T ∧
      IsAppropriated p w P T z₀ A₀ A₁} = ∅ := by
    ext τ
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun T hT _ ha => h T hT ha
  rw [hempty]; exact sInf_empty

/-- `T* ≤ T` dès que l'exposition de durée `T > 0` réalise l'appropriation. -/
theorem minExposure_le {p : ScalarParams} {w : ℝ} {P : Protocol} {z₀ : ℝ³} {A₀ A₁ : Set ℝ³}
    {T : ℝ} (hT : 0 < T) (h : IsAppropriated p w P T z₀ A₀ A₁) :
    minExposure p w P z₀ A₀ A₁ ≤ ENNReal.ofReal T :=
  sInf_le ⟨T, hT, rfl, h⟩

/-- `T* < +∞` si et seulement si une durée finie réalise l'appropriation. -/
theorem minExposure_lt_top_iff {p : ScalarParams} {w : ℝ} {P : Protocol} {z₀ : ℝ³}
    {A₀ A₁ : Set ℝ³} :
    minExposure p w P z₀ A₀ A₁ < ⊤ ↔ ∃ T > 0, IsAppropriated p w P T z₀ A₀ A₁ := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    rw [minExposure_eq_top hne] at h
    exact lt_irrefl _ h
  · rintro ⟨T, hT, h⟩
    exact (minExposure_le hT h).trans_lt ENNReal.ofReal_lt_top

/-- **Une réponse transitoire n'est pas une appropriation** : si l'état atteint après
l'exposition relève encore de `A₀`, l'appropriation vers `A₁ ≠ A₀` par cette exposition est
impossible, dès qu'un état n'a qu'un seul ensemble ω-limite autonome (ce que donne l'unicité
des trajectoires quand une trajectoire autonome existe). -/
theorem not_appropriated_of_transient {p : ScalarParams} {z₁ : ℝ³} {A₀ A₁ : Set ℝ³} (hex : ∃ γ : ℝ → ℝ³,
      IsIntegralCurveOn γ (fun _ => field { p with u := 0 }) (Ici 0) ∧ γ 0 = z₁)
    (h₁ : HasAutonomousOmega p z₁ A₀) (hne : A₁ ≠ A₀) :
    ¬ HasAutonomousOmega p z₁ A₁ := by
  intro h
  obtain ⟨γ, hγ, h0⟩ := hex
  exact hne ((h γ hγ h0).symm.trans (h₁ γ hγ h0))

end IWS.AnnexD
