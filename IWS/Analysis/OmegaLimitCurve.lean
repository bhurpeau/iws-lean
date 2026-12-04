import Mathlib.Dynamics.OmegaLimit
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Ensemble ω-limite d'une courbe : égalité à terme et translation temporelle

Lemmes génériques sur l'ensemble ω-limite `omegaLimit f (fun t (_ : Unit) => γ t) univ` d'une
courbe `γ : τ → β`, sous la forme utilisée par `IWS.AnnexD.HasAutonomousOmega` (Annexe G, G10a,
jalon P2b ; rapport `docs/AnnexG/G10a_P2b_rapport.md`).

## Contenu

* `omegaLimit_curve_congr` : deux courbes égales à terme (le long du filtre) ont le même
  ensemble ω-limite.
* `omegaLimit_curve_congr_of_eqOn_Ici` : cas de `atTop` sur `ℝ`, pour des courbes qui coïncident
  sur une demi-droite `[a, +∞)`.
* `omegaLimit_curve_comp_add` : **invariance par translation temporelle**,
  `ω(t ↦ γ (t + s)) = ω(γ)`, pour tout `s : ℝ`.

Aucune propriété de l'ensemble ω-limite (non-vacuité, compacité, invariance, attractivité) n'est
affirmée : seules ces deux égalités d'ensembles sont établies.
-/

open Set Filter Topology

namespace IWS.Analysis

variable {τ β : Type*} [TopologicalSpace β]

omit [TopologicalSpace β] in
private lemma unit_curve_nonempty_iff (x : β) (n : Set β) :
    (univ ∩ (fun _ : Unit => x) ⁻¹' n).Nonempty ↔ x ∈ n :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨(), trivial, h⟩⟩

/-- Appartenance à l'ensemble ω-limite d'une courbe : `y` est valeur d'adhérence de `γ` le long
de `f`. -/
theorem mem_omegaLimit_curve_iff {f : Filter τ} {γ : τ → β} (y : β) :
    y ∈ omegaLimit f (fun t (_ : Unit) => γ t) univ ↔ ∀ n ∈ 𝓝 y, ∃ᶠ t in f, γ t ∈ n := by
  simp only [mem_omegaLimit_iff_frequently, unit_curve_nonempty_iff]

/-- Deux courbes **égales à terme** le long de `f` ont le même ensemble ω-limite. -/
theorem omegaLimit_curve_congr {f : Filter τ} {γ₁ γ₂ : τ → β} (h : γ₁ =ᶠ[f] γ₂) :
    omegaLimit f (fun t (_ : Unit) => γ₁ t) univ = omegaLimit f (fun t (_ : Unit) => γ₂ t) univ := by
  ext y
  simp only [mem_omegaLimit_curve_iff]
  refine forall₂_congr fun n _ => frequently_congr ?_
  filter_upwards [h] with t ht
  rw [ht]

/-- Deux courbes réelles qui coïncident sur `[a, +∞)` ont le même ensemble ω-limite en `+∞`. -/
theorem omegaLimit_curve_congr_of_eqOn_Ici {γ₁ γ₂ : ℝ → β} {a : ℝ} (h : EqOn γ₁ γ₂ (Ici a)) :
    omegaLimit atTop (fun t (_ : Unit) => γ₁ t) univ =
      omegaLimit atTop (fun t (_ : Unit) => γ₂ t) univ :=
  omegaLimit_curve_congr (eventually_ge_atTop a |>.mono fun _ ht => h ht)

/-- **Invariance par translation temporelle** : `ω(t ↦ γ (t + s)) = ω(γ)`. -/
theorem omegaLimit_curve_comp_add (γ : ℝ → β) (s : ℝ) :
    omegaLimit atTop (fun t (_ : Unit) => γ (t + s)) univ =
      omegaLimit atTop (fun t (_ : Unit) => γ t) univ := by
  ext y
  simp only [mem_omegaLimit_curve_iff]
  refine forall₂_congr fun n _ => ?_
  conv_rhs => rw [← map_add_atTop_eq s]
  rw [frequently_map]

end IWS.Analysis
