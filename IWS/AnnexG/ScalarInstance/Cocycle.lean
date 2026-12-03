import IWS.AnnexG.ScalarInstance.ExecutionModel
import IWS.AnnexG.ScalarInstance.GlobalFlow

/-!
# Annexe G, G10a, jalon P2a : flot global, transitions d'épisodes et cocycle

Correspondance entre le flot global (`GlobalFlow`) et les transitions finies de P1b, et cocycle
des épisodes de même intensité (O6). Rapport `docs/AnnexG/G10a_P2a_rapport.md`.

## Contenu

* `Phi_eq_flow` : `Φ_e(z) = φ^{e}_{T}(z)`, où `φ^{e}` est le flot du champ de l'épisode `e`.
* `canonicalPath_eq_flow` : sur `[0, T]`, le chemin canonique est le flot.
* `Phi_act_add`, `Phi_delay_add` : `Φ (act g (s + t)) = Φ (act g t) ∘ Φ (act g s)`, et de même
  pour les délais.

## Égalité des transitions et identité des histoires

L'égalité `histMap Φ (act g s · act g t) = histMap Φ (act g (s + t))` (`histMap_act_add`) est une
égalité de **transformations**. Les histoires restent distinctes (`of_mul_of_ne_of`), et leurs
exécutions aussi (`exec_act_split_ne`) : deux épisodes successifs de même intensité ne sont pas
identifiés à un épisode unique. La représentation des exécutions de P1b n'est pas modifiée.
-/

open Set
open scoped NNReal
open IWS.AnnexC IWS.AnnexD

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace IWS.AnnexG.ScalarInstance

variable {p : ScalarParams} {w : ℝ}

theorem epParams_lam_nonneg (hlam : 0 ≤ p.lam) (e : Episode) : 0 ≤ (epParams p w e).lam := by
  simpa using hlam

/-- **Correspondance flot / transitions** : la transition d'un épisode est le flot de son champ,
évalué à sa durée. -/
theorem Phi_eq_flow (hlam : 0 ≤ p.lam) (e : Episode) (z : ℝ³) :
    Phi p w hlam e z = flow (epParams p w e) (epParams_lam_nonneg hlam e) e.dur z := by
  obtain ⟨h0, hγ⟩ := sol_solves p w hlam e z
  exact (flow_eq_of_Icc (epParams_lam_nonneg hlam e) h0 hγ le_rfl).symm

/-- Sur l'intervalle déclaré, le chemin canonique est le flot du champ de l'épisode. Hors de
`[0, T]`, le chemin canonique suit sa convention de représentation (P1b), et rien n'est affirmé. -/
theorem canonicalPath_eq_flow (hlam : 0 ≤ p.lam) (e : Episode) (z : ℝ³) {t : ℝ≥0}
    (ht : t ≤ e.dur) :
    canonicalPath p w hlam e z t = flow (epParams p w e) (epParams_lam_nonneg hlam e) t z := by
  obtain ⟨h0, hγ⟩ := canonicalPath_solves (w := w) hlam e z
  exact (flow_eq_of_Icc (epParams_lam_nonneg hlam e) h0 hγ (NNReal.coe_le_coe.2 ht)).symm

/-- **Cocycle des épisodes actifs** de même intensité. -/
theorem Phi_act_add (hlam : 0 ≤ p.lam) (g : ℝ) (s t : ℝ≥0) :
    Phi p w hlam (.act g (s + t)) = Phi p w hlam (.act g t) ∘ Phi p w hlam (.act g s) := by
  funext z
  simp only [Function.comp_apply, Phi_eq_flow hlam, Episode.dur_act]
  exact flow_add _ s t z

/-- **Cocycle des délais.** -/
theorem Phi_delay_add (hlam : 0 ≤ p.lam) (s t : ℝ≥0) :
    Phi p w hlam (.delay (s + t)) = Phi p w hlam (.delay t) ∘ Phi p w hlam (.delay s) := by
  funext z
  simp only [Function.comp_apply, Phi_eq_flow hlam, Episode.dur_delay]
  exact flow_add _ s t z

/-- Égalité de **transformations** : deux épisodes successifs de même intensité agissent comme un
épisode unique de durée cumulée. -/
theorem histMap_act_add (hlam : 0 ≤ p.lam) (g : ℝ) (s t : ℝ≥0) :
    histMap (Phi p w hlam) (FreeMonoid.of (.act g s) * FreeMonoid.of (.act g t)) =
      histMap (Phi p w hlam) (FreeMonoid.of (.act g (s + t))) := by
  rw [histMap_mul, histMap_of, histMap_of, histMap_of, Phi_act_add hlam]

theorem histMap_delay_add (hlam : 0 ≤ p.lam) (s t : ℝ≥0) :
    histMap (Phi p w hlam) (FreeMonoid.of (.delay s) * FreeMonoid.of (.delay t)) =
      histMap (Phi p w hlam) (FreeMonoid.of (.delay (s + t))) := by
  rw [histMap_mul, histMap_of, histMap_of, histMap_of, Phi_delay_add hlam]

/-- Un mot de deux lettres n'est pas un mot d'une lettre : les **histoires** restent distinctes. -/
theorem of_mul_of_ne_of (e₁ e₂ e : Episode) :
    FreeMonoid.of e₁ * FreeMonoid.of e₂ ≠ FreeMonoid.of e := by
  intro h
  have := congrArg (fun H : FreeMonoid Episode => H.toList.length) h
  simp at this

/-- Les **exécutions segmentées** restent distinctes : l'exécution découpée compte deux segments,
celle de l'épisode unique un seul.

Cette non-identité porte sur la **représentation segmentée** de l'exécution (nombre et découpage
des segments), non sur la trajectoire physique sous-jacente. Rien n'est affirmé ici sur une
différence entre les états parcourus ; l'état terminal est d'ailleurs le même
(`histMap_act_add`). -/
theorem exec_act_split_ne (hlam : 0 ≤ p.lam) (g : ℝ) (s t : ℝ≥0) (z : ℝ³) :
    (execModel p w hlam).Exec (FreeMonoid.of (.act g s) * FreeMonoid.of (.act g t)) z ≠
      (execModel p w hlam).Exec (FreeMonoid.of (.act g (s + t))) z := by
  intro h
  have := congrArg (fun r => r.segs.length) h
  simp [segments] at this

theorem exec_delay_split_ne (hlam : 0 ≤ p.lam) (s t : ℝ≥0) (z : ℝ³) :
    (execModel p w hlam).Exec (FreeMonoid.of (.delay s) * FreeMonoid.of (.delay t)) z ≠
      (execModel p w hlam).Exec (FreeMonoid.of (.delay (s + t))) z := by
  intro h
  have := congrArg (fun r => r.segs.length) h
  simp [segments] at this

end IWS.AnnexG.ScalarInstance
