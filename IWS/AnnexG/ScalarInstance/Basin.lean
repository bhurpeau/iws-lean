import IWS.Analysis.OmegaLimitCurve
import IWS.AnnexD.Appropriation
import IWS.AnnexD.RestInvariance
import IWS.AnnexG.Readouts
import IWS.AnnexG.ScalarInstance.Cocycle
import IWS.AnnexG.ScalarInstance.Exposure

/-!
# Annexe G, G10a, jalon P2b : lecture propositionnelle du bassin, (O2′), appropriation

Dossier `docs/AnnexG/G10a_faisabilite.md` (O9b, O10a, O10b, O10c, O12 ; § 6 et § 13.4 à 13.7) ;
rapport `docs/AnnexG/G10a_P2b_rapport.md`. Seule hypothèse de paramètre : `0 ≤ p.lam`, sauf pour
le contre-exemple O10c, qui déclare `p.β ≠ 0`.

## Lecture du bassin (O9b)

`basin p A` est la lecture terminale **propositionnelle** `ℝ³ → Prop`, à ensemble de référence
`A` **fixé** : `basin p A z := HasAutonomousOmega p z A`. Aucune seconde interface
observationnelle, à valeur ensemble ω-limite, n'est introduite : l'ensemble ω-limite de la
trajectoire globale n'apparaît que dans des énoncés de correspondance.

* `hasAutonomousOmega_iff_omegaLimit` : correspondance avec l'ensemble ω-limite de **la**
  trajectoire autonome globale (existence et unicité globales de P2a).
* **Élimination de la vérité par vacuité** : `exists_autonomousTrajectory` fournit une
  trajectoire autonome globale depuis **tout** état. Dès lors, la lecture n'est pas vraie pour
  tout `A` (`not_forall_hasAutonomousOmega`), et un état relève d'**exactement un** ensemble
  (`existsUnique_hasAutonomousOmega`).

**Existence n'est pas non-vacuité.** L'ensemble `A` dont l'existence est démontrée est
l'ensemble ω-limite de la trajectoire globale ; il peut être **vide** (trajectoire divergente).
Rien n'est affirmé ici sur sa non-vacuité, sa compacité, son invariance ou son caractère
d'attracteur : `A` n'est **pas** qualifié d'attracteur.

## (O2′)

* **Bassin, régime `ℝ³`** (O10a) : `basin_Phi_delay`, `terminalResponse_basin_mul_delay`, pour
  **tout** état. Preuve directe : redémarrage par translation (P2a), unicité globale, invariance
  de l'ensemble ω-limite par translation temporelle. Aucun recollement analytique.
* **Lectures d'état arbitraires, régime des équilibres autonomes** (O10b) :
  `terminalResponse_mul_delay_of_equilibrium`. Ce régime est **suffisant** ; il n'est présenté
  ni comme nécessaire ni comme maximal.
* **Contre-exemple pour une lecture d'état générale** (O10c) : `not_forall_readout_delay_eq`,
  avec la lecture `z ↦ z 2` (la trace), sous `p.β ≠ 0`.

## Appropriation (O12)

`isAppropriated_abrupt_iff` : pour une exposition **abrupte** d'intensité `g` et de durée
`T : ℝ≥0`, `IsAppropriated` équivaut à `basin A₀ z ∧ A₁ ≠ A₀ ∧ basin A₁ (Φ_{act g T} z)`. La
condition sur le bassin initial est conservée ; `A₀` et `A₁` restent distincts ; la condition
terminale est la lecture du bassin de l'état terminal, à référence `A₁` fixée. Rien n'est
affirmé pour un protocole temporel arbitraire, et aucune appropriation effective n'est établie.
-/

open Set Filter Topology
open scoped NNReal
open IWS.AnnexC IWS.AnnexD IWS.Analysis

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace IWS.AnnexG.ScalarInstance

variable {p : ScalarParams} {w : ℝ}

/-! ## Trajectoire autonome globale -/

/-- Le paramètre de la dynamique autonome (forçage nul) hérite de `0 ≤ λ`. -/
theorem autLam (hlam : 0 ≤ p.lam) : 0 ≤ ({ p with u := 0 } : ScalarParams).lam := hlam

/-- Le délai est la dynamique autonome : `epParams p w (delay T) = {p with u := 0}`. -/
theorem epParams_delay (T : ℝ≥0) : epParams p w (.delay T) = { p with u := 0 } := rfl

/-- **Une trajectoire autonome globale existe depuis tout état.** C'est l'hypothèse `hex` de
`IWS.AnnexD.not_appropriated_of_transient`, désormais démontrée. -/
theorem exists_autonomousTrajectory (hlam : 0 ≤ p.lam) (z : ℝ³) :
    ∃ γ : ℝ → ℝ³, IsIntegralCurveOn γ (fun _ => field { p with u := 0 }) (Ici 0) ∧ γ 0 = z :=
  ⟨_, isIntegralCurveOn_globalSol _ (autLam hlam) z, globalSol_zero _ (autLam hlam) z⟩

/-- Toute trajectoire autonome globale issue de `z` a le même ensemble ω-limite que la
trajectoire globale choisie. -/
theorem omegaLimit_eq_of_isIntegralCurveOn (hlam : 0 ≤ p.lam) {z : ℝ³} {γ : ℝ → ℝ³}
    (hγ : IsIntegralCurveOn γ (fun _ => field { p with u := 0 }) (Ici 0)) (h0 : γ 0 = z) :
    omegaLimit atTop (fun t (_ : Unit) => γ t) univ =
      omegaLimit atTop (fun t (_ : Unit) => globalSol { p with u := 0 } (autLam hlam) z t) univ :=
  omegaLimit_curve_congr_of_eqOn_Ici <|
    eqOn_Ici_field (autLam hlam) hγ (isIntegralCurveOn_globalSol _ (autLam hlam) z)
      (h0.trans (globalSol_zero _ (autLam hlam) z).symm)

/-- **Correspondance avec l'ensemble ω-limite de la trajectoire globale.** -/
theorem hasAutonomousOmega_iff_omegaLimit (hlam : 0 ≤ p.lam) (z : ℝ³) (A : Set ℝ³) :
    HasAutonomousOmega p z A ↔
      omegaLimit atTop (fun t (_ : Unit) => globalSol { p with u := 0 } (autLam hlam) z t) univ
        = A := by
  constructor
  · intro h
    exact h _ (isIntegralCurveOn_globalSol _ (autLam hlam) z) (globalSol_zero _ (autLam hlam) z)
  · intro h γ hγ h0
    rw [omegaLimit_eq_of_isIntegralCurveOn hlam hγ h0, h]

/-- **Existence et unicité** de l'ensemble `A` tel que `HasAutonomousOmega p z A`. Existence
n'est pas non-vacuité : cet ensemble peut être vide. -/
theorem existsUnique_hasAutonomousOmega (hlam : 0 ≤ p.lam) (z : ℝ³) :
    ∃! A : Set ℝ³, HasAutonomousOmega p z A :=
  ⟨_, (hasAutonomousOmega_iff_omegaLimit hlam z _).2 rfl,
    fun _ h => ((hasAutonomousOmega_iff_omegaLimit hlam z _).1 h).symm⟩

theorem HasAutonomousOmega.unique (hlam : 0 ≤ p.lam) {z : ℝ³} {A B : Set ℝ³}
    (hA : HasAutonomousOmega p z A) (hB : HasAutonomousOmega p z B) : A = B :=
  ((hasAutonomousOmega_iff_omegaLimit hlam z A).1 hA).symm.trans
    ((hasAutonomousOmega_iff_omegaLimit hlam z B).1 hB)

/-- **Élimination de la vérité par vacuité** : `HasAutonomousOmega p z` n'est pas vraie pour tout
ensemble de référence. -/
theorem not_forall_hasAutonomousOmega (hlam : 0 ≤ p.lam) (z : ℝ³) :
    ¬ ∀ A : Set ℝ³, HasAutonomousOmega p z A := fun h =>
  (empty_ne_univ (α := ℝ³)) (HasAutonomousOmega.unique hlam (h ∅) (h univ))

/-- Un état qui relève de `A₀` ne relève d'aucun `A₁ ≠ A₀`, sans hypothèse d'existence : c'est
`IWS.AnnexD.not_appropriated_of_transient`, dont l'hypothèse `hex` est déchargée. -/
theorem not_hasAutonomousOmega_of_ne (hlam : 0 ≤ p.lam) {z : ℝ³} {A₀ A₁ : Set ℝ³}
    (h : HasAutonomousOmega p z A₀) (hne : A₁ ≠ A₀) : ¬ HasAutonomousOmega p z A₁ :=
  not_appropriated_of_transient (exists_autonomousTrajectory hlam z) h hne

/-! ## Lecture du bassin -/

variable (p) in
/-- **Lecture du bassin** (O9b), à ensemble de référence `A` **fixé** : lecture terminale
propositionnelle `ℝ³ → Prop`. -/
def basin (A : Set ℝ³) (z : ℝ³) : Prop :=
  HasAutonomousOmega p z A

theorem basin_iff (A : Set ℝ³) (z : ℝ³) : basin p A z ↔ HasAutonomousOmega p z A :=
  Iff.rfl

/-- **(O2′) pour le flot autonome** : le bassin de `φ_T(z)` est celui de `z`. -/
theorem basin_flow (hlam : 0 ≤ p.lam) (A : Set ℝ³) (T : ℝ≥0) (z : ℝ³) :
    basin p A (flow { p with u := 0 } (autLam hlam) T z) ↔ basin p A z := by
  -- la translatée de la trajectoire globale issue de `z` est une trajectoire issue de `φ_T(z)`
  have hγ := isIntegralCurveOn_comp_add_Ici
    (isIntegralCurveOn_globalSol _ (autLam hlam) z) T.coe_nonneg
  have h0 : (fun τ => globalSol { p with u := 0 } (autLam hlam) z (τ + T)) 0 =
      flow { p with u := 0 } (autLam hlam) T z := by
    simp [flow]
  rw [basin_iff, basin_iff, hasAutonomousOmega_iff_omegaLimit hlam,
    hasAutonomousOmega_iff_omegaLimit hlam, ← omegaLimit_eq_of_isIntegralCurveOn hlam hγ h0,
    omegaLimit_curve_comp_add]

/-- **(O2′) pour la lecture du bassin** (O10a), régime `ℝ³` : pour **tout** état `z`. -/
theorem basin_Phi_delay (hlam : 0 ≤ p.lam) (A : Set ℝ³) (T : ℝ≥0) (z : ℝ³) :
    basin p A (Phi p w hlam (.delay T) z) ↔ basin p A z := by
  rw [Phi_eq_flow hlam]
  exact basin_flow hlam A T z

/-- Même invariance pour un épisode actif d'intensité nulle (`Φ (act 0 T) = Φ (delay T)`). -/
theorem basin_Phi_act_zero (hlam : 0 ≤ p.lam) (A : Set ℝ³) (T : ℝ≥0) (z : ℝ³) :
    basin p A (Phi p w hlam (.act 0 T) z) ↔ basin p A z := by
  rw [Phi_act_zero hlam]
  exact basin_Phi_delay hlam A T z

/-- **(O2′), forme terminale** : prolonger toute histoire par une relaxation ne change pas la
réponse terminale du bassin, depuis tout état initial. -/
theorem terminalResponse_basin_mul_delay (hlam : 0 ≤ p.lam) (A : Set ℝ³) (X : ℝ³)
    (H : FreeMonoid Episode) (T : ℝ≥0) :
    terminalResponse (Phi p w hlam) (basin p A) X (H * FreeMonoid.of (.delay T)) ↔
      terminalResponse (Phi p w hlam) (basin p A) X H := by
  simp only [terminalResponse, histMap_mul_apply, histMap_of]
  exact basin_Phi_delay hlam A T _

/-! ## Lectures d'état : régime des équilibres autonomes et contre-exemple -/

/-- Un équilibre autonome est fixé par toute relaxation. -/
theorem Phi_delay_of_field_eq_zero (hlam : 0 ≤ p.lam) {z : ℝ³}
    (hz : field { p with u := 0 } z = 0) (T : ℝ≥0) : Phi p w hlam (.delay T) z = z :=
  Phi_eq hlam (γ := fun _ => z) ⟨rfl, fun t _ => by
    simpa [epParams_delay, hz] using (hasDerivAt_const t z).hasDerivWithinAt⟩

/-- **(O2′) pour une lecture d'état arbitraire** (O10b), sur le régime **déclaré** des
équilibres autonomes `{z | field {p with u := 0} z = 0}`. Régime suffisant, ni nécessaire ni
maximal. -/
theorem readout_Phi_delay_of_equilibrium {𝒴 : Type*} (τ : ℝ³ → 𝒴) (hlam : 0 ≤ p.lam) {z : ℝ³}
    (hz : field { p with u := 0 } z = 0) (T : ℝ≥0) : τ (Phi p w hlam (.delay T) z) = τ z := by
  rw [Phi_delay_of_field_eq_zero hlam hz]

/-- **(O2′), forme terminale, régime des équilibres** : si l'état terminal de `𝓗` est un
équilibre autonome, toute lecture d'état est invariante par prolongation de `𝓗` par une
relaxation. -/
theorem terminalResponse_mul_delay_of_equilibrium {𝒴 : Type*} (τ : ℝ³ → 𝒴) (hlam : 0 ≤ p.lam)
    {X : ℝ³} {H : FreeMonoid Episode}
    (hH : field { p with u := 0 } (histMap (Phi p w hlam) H X) = 0) (T : ℝ≥0) :
    terminalResponse (Phi p w hlam) τ X (H * FreeMonoid.of (.delay T)) =
      terminalResponse (Phi p w hlam) τ X H := by
  simp only [terminalResponse, histMap_mul_apply, histMap_of]
  exact readout_Phi_delay_of_equilibrium τ hlam hH T

/-- Sur la variété de repos, la relaxation de durée `1` depuis `(0, 0, 1)` mène à
`(0, 0, e^{-β})`. -/
theorem Phi_delay_one_rest (hlam : 0 ≤ p.lam) (hβ : p.β ≠ 0) :
    Phi p w hlam (.delay 1) !₂[0, 0, 1] = !₂[0, 0, Real.exp (-p.β)] := by
  have hβ' : ({ p with u := 0 } : ScalarParams).β ≠ 0 := hβ
  have h := Phi_eq hlam (w := w) (e := .delay 1) (z := !₂[0, 0, 1])
    (γ := restState { p with u := 0 } 1 0) ⟨by simp [restState, restTrace_start], fun t _ =>
      (hasDerivAt_restState { p with u := 0 } hβ' 1 0 t).hasDerivWithinAt⟩
  rw [h]
  simp [restState, restTrace]

/-- **Contre-exemple à (O2′) pour une lecture d'état générale** (O10c) : la lecture de la trace
`z ↦ z 2` n'est pas invariante par relaxation sur `ℝ³` entier, dès que `β ≠ 0`. L'hypothèse
`p.β ≠ 0` est propre à ce contre-exemple. -/
theorem not_forall_readout_delay_eq (hlam : 0 ≤ p.lam) (hβ : p.β ≠ 0) :
    ¬ ∀ (z : ℝ³) (T : ℝ≥0), (Phi p w hlam (.delay T) z) 2 = z 2 := by
  intro h
  have := h !₂[0, 0, 1] 1
  rw [Phi_delay_one_rest hlam hβ] at this
  simp at this
  exact hβ (by simpa using this)

/-! ## Raccord avec l'appropriation (O12) -/

/-- **Raccord avec l'appropriation** pour une exposition **abrupte** de durée non négative, à
protocole `(g, T)`, état initial `z` et références `A₀`, `A₁` fixés. La condition sur le bassin
initial est conservée. Aucun énoncé pour un protocole temporel arbitraire. -/
theorem isAppropriated_abrupt_iff (hlam : 0 ≤ p.lam) (g : ℝ) (T : ℝ≥0) (z : ℝ³)
    (A₀ A₁ : Set ℝ³) :
    IsAppropriated p w (abruptProtocol g) T z A₀ A₁ ↔
      basin p A₀ z ∧ A₁ ≠ A₀ ∧ basin p A₁ (Phi p w hlam (.act g T) z) := by
  unfold IsAppropriated
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun ⟨z₁, hE, h₁⟩ => ?_, fun h => ?_⟩)
  · rwa [(isExposure_iff_eq_Phi hlam g T z z₁).1 hE] at h₁
  · exact ⟨_, (isExposure_iff_eq_Phi hlam g T z _).2 rfl, h⟩

/-- **Forme terminale** : la condition terminale est la réponse terminale du bassin, à référence
`A₁` fixée, pour l'histoire d'un seul épisode actif. -/
theorem isAppropriated_abrupt_iff_terminalResponse (hlam : 0 ≤ p.lam) (g : ℝ) (T : ℝ≥0)
    (z : ℝ³) (A₀ A₁ : Set ℝ³) :
    IsAppropriated p w (abruptProtocol g) T z A₀ A₁ ↔
      basin p A₀ z ∧ A₁ ≠ A₀ ∧
        terminalResponse (Phi p w hlam) (basin p A₁) z (FreeMonoid.of (.act g T)) := by
  rw [isAppropriated_abrupt_iff hlam]
  simp only [terminalResponse, histMap_of]

/-- **Forme ω-limite** : par la correspondance avec les ensembles ω-limites des trajectoires
autonomes globales issues de `z` et de l'état terminal. -/
theorem isAppropriated_abrupt_iff_omegaLimit (hlam : 0 ≤ p.lam) (g : ℝ) (T : ℝ≥0) (z : ℝ³)
    (A₀ A₁ : Set ℝ³) :
    IsAppropriated p w (abruptProtocol g) T z A₀ A₁ ↔
      omegaLimit atTop (fun t (_ : Unit) => globalSol { p with u := 0 } (autLam hlam) z t) univ
          = A₀ ∧ A₁ ≠ A₀ ∧
        omegaLimit atTop (fun t (_ : Unit) =>
          globalSol { p with u := 0 } (autLam hlam) (Phi p w hlam (.act g T) z) t) univ = A₁ := by
  rw [isAppropriated_abrupt_iff hlam, basin_iff, basin_iff, hasAutonomousOmega_iff_omegaLimit hlam,
    hasAutonomousOmega_iff_omegaLimit hlam]

end IWS.AnnexG.ScalarInstance
