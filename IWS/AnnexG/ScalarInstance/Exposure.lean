import IWS.AnnexD.Appropriation
import IWS.AnnexG.ScalarInstance.Transitions

/-!
# Annexe G, G10a, palier P1b : raccord avec l'exposition de l'annexe D

Obligation O11 du dossier `docs/AnnexG/G10a_faisabilite.md`. Un épisode actif `act g T` est une
**exposition** au sens de l'annexe D (`IsExposure`), sous le protocole abrupt d'intensité `g`.
Réciproquement, toute exposition abrupte de durée `T ≥ 0` aboutit à `Φ (act g T)` (unicité sur
`[0, T]`). L'appropriation (O12), les bassins et (O2′) ne sont **pas** traités ici (palier 2).

**Portée.** Toutes les correspondances de ce module portent sur le **protocole abrupt**
`abruptProtocol g` (intensité constante), une durée **non négative** (`T : ℝ≥0`, ou `0 ≤ T`) et
l'hypothèse `0 ≤ p.lam`. Elles ne sont pas généralisées aux protocoles temporels arbitraires
`𝒫 : ℝ → ℝ`, pour lesquels le champ n'est pas autonome et qui ne correspondent à aucune lettre de
l'alphabet.
-/

open Set
open scoped NNReal
open IWS.AnnexC IWS.AnnexD

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace IWS.AnnexG.ScalarInstance

variable {p : ScalarParams} {w : ℝ}

/-- Le champ forcé du protocole abrupt d'intensité `g` est le champ de l'épisode `act g T`. -/
theorem protocolField_abrupt (g : ℝ) (T : ℝ≥0) :
    protocolField p w (abruptProtocol g) = fun _ => field (epParams p w (.act g T)) := rfl

/-- Une exposition abrupte de durée `T` est exactement une solution de l'épisode `act g T`,
lue à son extrémité. -/
theorem isExposure_iff_exists_solves (g : ℝ) (T : ℝ≥0) (z z₁ : ℝ³) :
    IsExposure p w (abruptProtocol g) T z z₁ ↔
      ∃ γ, Solves p w (.act g T) z γ ∧ γ T = z₁ := by
  constructor
  · rintro ⟨γ, hγ, h0, h1⟩; exact ⟨γ, ⟨h0, hγ⟩, h1⟩
  · rintro ⟨γ, ⟨h0, hγ⟩, h1⟩; exact ⟨γ, hγ, h0, h1⟩

/-- **Raccord O11** : l'épisode actif `act g T` réalise une exposition de `z` à `Φ (act g T) z`. -/
theorem isExposure_Phi (hlam : 0 ≤ p.lam) (g : ℝ) (T : ℝ≥0) (z : ℝ³) :
    IsExposure p w (abruptProtocol g) T z (Phi p w hlam (.act g T) z) :=
  (isExposure_iff_exists_solves g T z _).2 ⟨_, sol_solves p w hlam (.act g T) z, rfl⟩

/-- **Toute exposition abrupte aboutit à `Φ`** : l'état final d'une exposition de durée `T ≥ 0`
est déterminé.

Portée : protocole **abrupt** d'intensité `g`, durée `T : ℝ≥0`, sous `0 ≤ p.lam`. Rien n'est
affirmé pour un protocole temporel arbitraire ni pour une durée négative. -/
theorem isExposure_iff_eq_Phi (hlam : 0 ≤ p.lam) (g : ℝ) (T : ℝ≥0) (z z₁ : ℝ³) :
    IsExposure p w (abruptProtocol g) T z z₁ ↔ z₁ = Phi p w hlam (.act g T) z := by
  constructor
  · intro h
    obtain ⟨γ, hγ, h1⟩ := (isExposure_iff_exists_solves g T z z₁).1 h
    rw [Phi_eq hlam hγ, Episode.dur_act, h1]
  · rintro rfl; exact isExposure_Phi hlam g T z

/-- Existence d'une exposition abrupte de toute durée `T ≥ 0`, depuis tout état. -/
theorem exists_isExposure (hlam : 0 ≤ p.lam) (g : ℝ) {T : ℝ} (hT : 0 ≤ T) (z : ℝ³) :
    ∃ z₁, IsExposure p w (abruptProtocol g) T z z₁ :=
  ⟨_, isExposure_Phi (T := ⟨T, hT⟩) hlam g z⟩

/-- Un délai `delay T` réalise l'exposition abrupte d'intensité nulle. -/
theorem isExposure_Phi_delay (hlam : 0 ≤ p.lam) (T : ℝ≥0) (z : ℝ³) :
    IsExposure p w (abruptProtocol 0) T z (Phi p w hlam (.delay T) z) := by
  rw [← Phi_act_zero hlam T]
  exact isExposure_Phi hlam 0 T z

end IWS.AnnexG.ScalarInstance
