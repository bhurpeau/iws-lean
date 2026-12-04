import IWS.Analysis.FactorThroughProj
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed

/-!
# Annexe I, HK2 : activité des coordonnées lentes et critère de factorisation par ablation

Référence : `Volume_I/Annexes/IWS_ANNEXE_I.tex` au tag `iws-notations-v1.0`, `annexe-I-activite`
et `cor:I-factorisation-ablation`.

## Cadre générique

`Ωh : Z → 𝒴` est la carte de réponse à sonde et résolution fixées ; la coordonnée testée est
oubliée par une projection `π : Z → Z'` : deux états « ne diffèrent que selon `z_i` » lorsque
`π z = π z'`. L'ablation déclarée est une application `abl : Z → Z` qui conserve les autres
coordonnées (`π (abl z) = π z`). Aucune structure de produit n'est imposée.

## Définitions (lecture du manuscrit)

* **ponctuelle** : `Ωh z ≠ Ωh (abl z)` (`IsActivePoint`) ;
* **globale sur `D`** : il existe une paire de `D` ne différant que selon `z_i` et séparée par la
  réponse (`IsActiveGlobal`) ;
* **locale** : le manuscrit en donne deux formulations, déclarées équivalentes :
  1. « il existe un voisinage `U ∋ z` sur lequel la carte ne se factorise pas par `π` »
     (`IsActiveLocalLit`) ;
  2. « dans tout voisinage suffisamment petit, une paire séparatrice ne différant que selon
     `z_i` » (`IsActiveLocal`).

## Correction définitionnelle nécessaire (CN-I-act)

Les deux formulations **ne sont pas équivalentes**. La formulation 1 est monotone en `U` et `Z`
lui-même est un voisinage de `z` : elle équivaut donc à l'activité globale sur `Z` et ne dépend pas
de `z` (`isActiveLocalLit_iff`). La formulation 2 l'implique (`IsActiveLocal.isActiveLocalLit`)
mais la réciproque est fausse (`activeLocalLit_not_activeLocal`). HK2 retient la formulation 2
comme définition de l'activité locale, seule à être effectivement locale ; la formulation 1 est
conservée et documentée.
-/

namespace IWS.AnnexI

open Set Filter Topology IWS.Analysis

section Generic

variable {Z Z' 𝒴 : Type*}

/-- **Activité ponctuelle** au point `z` pour l'intervention d'ablation `abl`. -/
def IsActivePoint (Ωh : Z → 𝒴) (abl : Z → Z) (z : Z) : Prop := Ωh z ≠ Ωh (abl z)

/-- **Activité globale sur la classe `D`** de la coordonnée oubliée par `π`. -/
def IsActiveGlobal (Ωh : Z → 𝒴) (π : Z → Z') (D : Set Z) : Prop :=
  ∃ z ∈ D, ∃ z' ∈ D, π z = π z' ∧ Ωh z ≠ Ωh z'

/-- **Activité locale**, formulation 1 du manuscrit (lecture littérale) : il existe un voisinage de
`z` sur lequel la réponse ne se factorise pas par `π`. -/
def IsActiveLocalLit [TopologicalSpace Z] (Ωh : Z → 𝒴) (π : Z → Z') (z : Z) : Prop :=
  ∃ U ∈ 𝓝 z, ¬ ∃ F : Z' → 𝒴, ∀ w ∈ U, Ωh w = F (π w)

/-- **Activité locale**, formulation 2 du manuscrit (retenue) : tout voisinage de `z` contient une
paire séparatrice ne différant que selon la coordonnée testée. -/
def IsActiveLocal [TopologicalSpace Z] (Ωh : Z → 𝒴) (π : Z → Z') (z : Z) : Prop :=
  ∀ U ∈ 𝓝 z, IsActiveGlobal Ωh π U

/-- **`cor:I-factorisation-ablation`, sens direct (et réciproque exacte).** La coordonnée est
globalement inactive sur `D` si et seulement si la réponse se factorise sur `D` par `π`
(codomaine `Z'`, `𝒴` non vide). -/
theorem not_isActiveGlobal_iff_factor [Nonempty 𝒴] (Ωh : Z → 𝒴) (π : Z → Z') (D : Set Z) :
    ¬ IsActiveGlobal Ωh π D ↔ ∃ F : Z' → 𝒴, ∀ z ∈ D, Ωh z = F (π z) := by
  rw [exists_factor_iff]
  unfold IsActiveGlobal
  constructor
  · intro h z hz z' hz' hzz'
    by_contra hne
    exact h ⟨z, hz, z', hz', hzz', hne⟩
  · rintro h ⟨z, hz, z', hz', hzz', hne⟩
    exact hne (h z hz z' hz' hzz')

/-- Variante sur l'**image** `π '' D`, sans hypothèse sur `𝒴`. -/
theorem not_isActiveGlobal_iff_factor_image (Ωh : Z → 𝒴) (π : Z → Z') (D : Set Z) :
    ¬ IsActiveGlobal Ωh π D ↔
      ∃ F : π '' D → 𝒴, ∀ z (hz : z ∈ D), Ωh z = F ⟨π z, mem_image_of_mem π hz⟩ := by
  rw [exists_factor_image_iff]
  unfold IsActiveGlobal
  constructor
  · intro h z hz z' hz' hzz'
    by_contra hne
    exact h ⟨z, hz, z', hz', hzz', hne⟩
  · rintro h ⟨z, hz, z', hz', hzz', hne⟩
    exact hne (h z hz z' hz' hzz')

/-- **`cor:I-factorisation-ablation`, paire séparatrice.** Toute paire de `D` ne différant que
selon la coordonnée testée et séparée par la réponse interdit la factorisation sur `D`. -/
theorem not_factor_of_isActiveGlobal {Ωh : Z → 𝒴} {π : Z → Z'} {D : Set Z}
    (h : IsActiveGlobal Ωh π D) : ¬ ∃ F : Z' → 𝒴, ∀ z ∈ D, Ωh z = F (π z) := by
  obtain ⟨z, hz, z', hz', hzz', hne⟩ := h
  exact not_exists_factor_of_witness D Ωh π hz hz' hzz' hne

/-- **L'ablation comme cas d'usage suffisant.** Si l'ablation conserve les autres coordonnées et
garde les deux états dans `D`, une activité ponctuelle est une activité globale sur `D`. -/
theorem IsActivePoint.isActiveGlobal {Ωh : Z → 𝒴} {abl : Z → Z} {π : Z → Z'} {D : Set Z} {z : Z}
    (habl : π (abl z) = π z) (hz : z ∈ D) (hzD : abl z ∈ D) (h : IsActivePoint Ωh abl z) :
    IsActiveGlobal Ωh π D :=
  ⟨z, hz, abl z, hzD, habl.symm, h⟩

/-- **Test par ablation.** Sous les mêmes conditions, l'activité ponctuelle interdit la
factorisation par `π` sur `D`. -/
theorem not_factor_of_ablation {Ωh : Z → 𝒴} {abl : Z → Z} {π : Z → Z'} {D : Set Z} {z : Z}
    (habl : π (abl z) = π z) (hz : z ∈ D) (hzD : abl z ∈ D) (h : IsActivePoint Ωh abl z) :
    ¬ ∃ F : Z' → 𝒴, ∀ w ∈ D, Ωh w = F (π w) :=
  not_factor_of_isActiveGlobal (h.isActiveGlobal habl hz hzD)

/-- L'activité globale est monotone en la classe. -/
theorem IsActiveGlobal.mono {Ωh : Z → 𝒴} {π : Z → Z'} {D D' : Set Z} (h : IsActiveGlobal Ωh π D)
    (hDD' : D ⊆ D') : IsActiveGlobal Ωh π D' := by
  obtain ⟨z, hz, z', hz', hzz', hne⟩ := h
  exact ⟨z, hDD' hz, z', hDD' hz', hzz', hne⟩

variable [TopologicalSpace Z]

/-- **Locale ⇒ globale.** Une activité locale en `z` est globale sur toute classe `D` voisinage
de `z`. -/
theorem IsActiveLocal.isActiveGlobal {Ωh : Z → 𝒴} {π : Z → Z'} {z : Z} {D : Set Z}
    (h : IsActiveLocal Ωh π z) (hD : D ∈ 𝓝 z) : IsActiveGlobal Ωh π D :=
  h D hD

/-- **Formulation 2 ⇒ formulation 1.** -/
theorem IsActiveLocal.isActiveLocalLit {Ωh : Z → 𝒴} {π : Z → Z'} {z : Z}
    (h : IsActiveLocal Ωh π z) : IsActiveLocalLit Ωh π z :=
  ⟨univ, univ_mem, not_factor_of_isActiveGlobal (h univ univ_mem)⟩

/-- **La formulation 1 n'est pas locale.** Elle équivaut à l'activité globale sur `Z` tout entier,
indépendamment du point `z` (`𝒴` non vide). -/
theorem isActiveLocalLit_iff [Nonempty 𝒴] (Ωh : Z → 𝒴) (π : Z → Z') (z : Z) :
    IsActiveLocalLit Ωh π z ↔ IsActiveGlobal Ωh π univ := by
  constructor
  · rintro ⟨U, -, hU⟩
    rw [← not_isActiveGlobal_iff_factor, not_not] at hU
    exact hU.mono (subset_univ U)
  · intro h
    exact ⟨univ, univ_mem, not_factor_of_isActiveGlobal h⟩

end Generic

/-! ## Exemples sur `ℝ × ℝ` : coordonnée testée `x`, `π = Prod.snd`, ablation `x := 0` -/

section Examples

/-- Ablation déclarée `x := 0`. -/
def ablX (p : ℝ × ℝ) : ℝ × ℝ := (0, p.2)

theorem snd_ablX (p : ℝ × ℝ) : (ablX p).2 = p.2 := rfl

/-- **CN-I-act : les deux formulations de l'activité locale diffèrent.** Pour
`Ωh (x, y) = 𝟏[1 ≤ x]` au point `(0, 0)`, la formulation 1 est satisfaite (paire `(0,0)`, `(1,0)`
dans le voisinage `ℝ²`), la formulation 2 ne l'est pas (la réponse est constante sur `{x < 1}`). -/
theorem activeLocalLit_not_activeLocal :
    IsActiveLocalLit (fun p : ℝ × ℝ => decide (1 ≤ p.1)) Prod.snd (0, 0) ∧
      ¬ IsActiveLocal (fun p : ℝ × ℝ => decide (1 ≤ p.1)) Prod.snd (0, 0) := by
  refine ⟨(isActiveLocalLit_iff _ _ _).2 ⟨(0, 0), mem_univ _, (1, 0), mem_univ _, rfl, by simp⟩, ?_⟩
  intro h
  have hU : {p : ℝ × ℝ | p.1 < 1} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds (by norm_num)
  obtain ⟨z, hz, z', hz', -, hne⟩ := h _ hU
  have h1 : z.1 < 1 := hz
  have h2 : z'.1 < 1 := hz'
  apply hne
  simp [not_le.2 h1, not_le.2 h2]

/-- **Ponctuelle ≠ locale.** Pour `Ωh (x, y) = 𝟏[x ≤ 0]` au point `(0, 0)`, l'ablation `x := 0`
laisse le point fixe (aucune activité ponctuelle), alors que la coordonnée est active localement. -/
theorem activeLocal_not_activePoint :
    ¬ IsActivePoint (fun p : ℝ × ℝ => decide (p.1 ≤ 0)) ablX (0, 0) ∧
      IsActiveLocal (fun p : ℝ × ℝ => decide (p.1 ≤ 0)) Prod.snd (0, 0) := by
  refine ⟨fun h => h rfl, fun U hU => ?_⟩
  have hc : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝[>] 0) (𝓝 ((0 : ℝ), (0 : ℝ))) :=
    ((continuous_id.prodMk continuous_const).tendsto' 0 (0, 0) rfl).mono_left nhdsWithin_le_nhds
  obtain ⟨t, htU, ht⟩ := ((hc.eventually hU).and self_mem_nhdsWithin).exists
  refine ⟨(0, 0), mem_of_mem_nhds hU, (t, 0), htU, rfl, ?_⟩
  have ht' : (0 : ℝ) < t := ht
  simp [not_le.2 ht']

end Examples

end IWS.AnnexI
