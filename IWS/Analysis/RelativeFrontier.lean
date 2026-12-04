import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Frontières relatives et niveau zéro (HK1a)

Lemmes génériques de topologie relative pour les annexes I et J (frontière de la section éteinte,
`cor:J-domaine-realisable`, `prop:J-pli-couture` (1)). Aucune structure différentielle, aucune
dépendance à l'annexe G.

* Trace d'une frontière sur un sous-espace `D` : inclusion sans hypothèse
  (`frontier_preimage_val_subset`), égalité sur un ouvert (`frontier_preimage_val_of_isOpen`),
  échec de l'égalité en cas de tangence (`tangency_frontier_preimage_val`).
* Niveau zéro d'une observable continue `g` sur un espace quelconque, en particulier une cellule
  `C` munie de la topologie induite (correction CN-J4) :
  `∂{g > 0} = {g = 0} ∩ adh{g > 0}` (`frontier_pos_eq`) ; égalité avec le niveau zéro si et
  seulement si tout zéro est adhérent à la région positive (`frontier_pos_eq_zero_iff`) ;
  l'accessibilité des deux signes stricts est suffisante (`frontier_pos_eq_zero_of_twoSided`)
  mais strictement plus forte (`sq_zero_accessible_not_twoSided`) ; l'absence d'ouvert
  d'annulation ne suffit pas (`neg_sq_frontier_pos`, correction CD-J2).
-/

open Set Filter Topology

namespace IWS.Analysis

section Trace

variable {α : Type*} [TopologicalSpace α]

/-- La frontière, relative à `D`, de la trace de `A` est **incluse** dans la trace de la frontière
ambiante. Aucune hypothèse. -/
theorem frontier_preimage_val_subset (D A : Set α) :
    frontier ((↑) ⁻¹' A : Set D) ⊆ (↑) ⁻¹' frontier A :=
  continuous_subtype_val.frontier_preimage_subset A

/-- Sur un ouvert `U`, la frontière relative de la trace est exactement la trace de la
frontière. -/
theorem frontier_preimage_val_of_isOpen {U : Set α} (hU : IsOpen U) (A : Set α) :
    frontier ((↑) ⁻¹' A : Set U) = (↑) ⁻¹' frontier A :=
  (hU.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage continuous_subtype_val A).symm

end Trace

/-- **L'égalité échoue en cas de tangence.** `D = {y = 0}`, `A = {y > x²}` : l'origine est dans la
frontière ambiante de `A`, mais la trace de `A` sur `D` est vide. -/
theorem tangency_frontier_preimage_val :
    ((0 : ℝ), (0 : ℝ)) ∈ frontier {p : ℝ × ℝ | p.1 ^ 2 < p.2} ∧
      ((↑) ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 < p.2} : Set {p : ℝ × ℝ | p.2 = 0}) = ∅ := by
  refine ⟨?_, ?_⟩
  · rw [frontier, Set.mem_sdiff]
    refine ⟨?_, fun hi => ?_⟩
    · rw [mem_closure_iff_seq_limit]
      refine ⟨fun n => (0, 1 / ((n : ℝ) + 1)), fun n => ?_, ?_⟩
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        simpa using this
      · exact tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    · have : ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 ^ 2 < p.2} := interior_subset hi
      simp at this
  · ext ⟨p, hp⟩
    simp only [mem_ofPred_eq] at hp
    simp [hp, sq_nonneg]

section Level

variable {X : Type*} [TopologicalSpace X] {g : X → ℝ}

/-- **Résultat fondamental de CN-J4.** Pour `g` continue, la frontière de la région positive est
l'ensemble des zéros adhérents à cette région. Appliqué à `X = C` (topologie induite), c'est
`∂_C{g > 0} = {g = 0} ∩ adh_C{g > 0}`. -/
theorem frontier_pos_eq (hg : Continuous g) :
    frontier {x | 0 < g x} = {x | g x = 0} ∩ closure {x | 0 < g x} := by
  have hopen : IsOpen {x | 0 < g x} := isOpen_lt continuous_const hg
  ext x
  rw [frontier, hopen.interior_eq, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq]
  constructor
  · rintro ⟨hc, hn⟩
    exact ⟨le_antisymm (not_lt.1 hn) ((closure_lt_subset_le continuous_const hg) hc), hc⟩
  · rintro ⟨h0, hc⟩
    exact ⟨hc, by rw [h0]; exact lt_irrefl 0⟩

/-- **Condition nécessaire et suffisante (CN-J4).** La frontière de la région positive est le
niveau zéro si et seulement si tout zéro est adhérent à la région positive. -/
theorem frontier_pos_eq_zero_iff (hg : Continuous g) :
    frontier {x | 0 < g x} = {x | g x = 0} ↔ ∀ z, g z = 0 → z ∈ closure {x | 0 < g x} := by
  rw [frontier_pos_eq hg, inter_eq_left]
  exact Iff.rfl

/-- L'accessibilité des **deux** signes stricts en tout zéro est suffisante. -/
theorem frontier_pos_eq_zero_of_twoSided (hg : Continuous g)
    (h : ∀ z, g z = 0 → z ∈ closure {x | 0 < g x} ∧ z ∈ closure {x | g x < 0}) :
    frontier {x | 0 < g x} = {x | g x = 0} :=
  (frontier_pos_eq_zero_iff hg).2 fun z hz => (h z hz).1

end Level

/-- **L'accessibilité des deux signes est strictement plus forte.** Pour `g = x²`, tout zéro est
adhérent à `{g > 0}` (donc `∂{g > 0} = {g = 0}`), mais `{g < 0}` est vide. -/
theorem sq_zero_accessible_not_twoSided :
    frontier {x : ℝ | 0 < x ^ 2} = {x : ℝ | x ^ 2 = 0} ∧
      (0 : ℝ) ∉ closure {x : ℝ | x ^ 2 < 0} := by
  refine ⟨(frontier_pos_eq_zero_iff (continuous_pow 2)).2 fun z hz => ?_, ?_⟩
  · have hz0 : z = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 hz
    subst hz0
    have hsub : Ioi (0 : ℝ) ⊆ {x : ℝ | 0 < x ^ 2} := fun x hx => by
      have : (0 : ℝ) < x := hx
      simp only [mem_ofPred_eq]; positivity
    exact closure_mono hsub (by rw [closure_Ioi]; exact mem_Ici.2 le_rfl)
  · have : {x : ℝ | x ^ 2 < 0} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; positivity
    rw [this, closure_empty]; exact notMem_empty _

/-- **Correction CD-J2.** `g = −x²` ne s'annule sur aucun ouvert non vide, mais son zéro n'est pas
dans la frontière de la région positive, qui est vide. -/
theorem neg_sq_frontier_pos :
    (∀ U : Set ℝ, IsOpen U → U.Nonempty → ∃ x ∈ U, -x ^ 2 ≠ 0) ∧
      frontier {x : ℝ | 0 < -x ^ 2} = ∅ ∧ {x : ℝ | -x ^ 2 = 0} = {0} := by
  have hpos : {x : ℝ | 0 < -x ^ 2} = ∅ := by
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    nlinarith [sq_nonneg x]
  refine ⟨fun U hU ⟨x, hx⟩ => ?_, by rw [hpos, frontier_empty], ?_⟩
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU x hx
    by_cases h0 : x = 0
    · refine ⟨ε / 2, hb ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, h0, sub_zero, abs_of_pos (by linarith)]; linarith
      · have : (ε / 2) ^ 2 > 0 := by positivity
        linarith
    · exact ⟨x, hx, by simp [h0]⟩
  · ext x; simp

end IWS.Analysis
