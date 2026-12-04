import IWS.AnnexJ.Relative
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Annexe J, HK3a : témoins topologiques

Exemples ad hoc, sans prétention sur le modèle canonique.

* **V-J1, complété** (`nonopen_cell`). `D_r = {0} ∪ {1/(n+1)}`, signature constante. Le singleton
  `{0}` est **effectivement une composante connexe** de `C = D_r`, donc une cellule, et il n'est
  **pas ouvert** dans `D_r`. Pour `A = {1/(2n+2)}`, `0 ∈ Σ` ; mais la frontière relative à la
  cellule de la trace de `A` est vide, et l'intérieur relatif de la cellule est vide. La
  restriction exacte des frontières vaut sur l'intérieur relatif (`frontier_interior_cell`), non
  sur la cellule.
* **Couture sans changement de signature** (`seam_without_switch`). Sur `ℝ²` avec
  `κ = 𝟏[0 ≤ y]`, le chemin `t ↦ (t, 0)` longe `K_κ = {y = 0}` sans que `κ ∘ γ` change :
  l'appartenance à `K_κ` est nécessaire, non suffisante, pour un changement de signature.
-/

namespace IWS.AnnexJ.Toy

open Set Filter Topology IWS.Analysis

/-! ## V-J1 -/

/-- Le domaine `{0} ∪ {1/(n+1)}`. -/
noncomputable def D : Set ℝ := insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1))

/-- Le point `0` de `D`. -/
def x₀ : D := ⟨0, mem_insert _ _⟩

/-- Signature constante. -/
def κ₀ : D → Unit := fun _ => ()

/-- `A = {1/(2n+2)}`. -/
def A : Set D := {q | ∃ n : ℕ, (q : ℝ) = 1 / (2 * (n : ℝ) + 2)}

/-- Lecture binaire `𝟏_A`. -/
noncomputable def Ω₀ : D → Bool := fun q => @decide (q ∈ A) (Classical.propDecidable _)

theorem Ω₀_preimage : Ω₀ ⁻¹' {true} = A := by
  ext q; simp [Ω₀]

theorem sigOpen_κ₀ : sigOpen κ₀ () = univ := by
  simp [sigOpen, κ₀]

/-- `{0}` est la composante connexe de `0` dans `D` (`D` dénombrable, donc totalement
discontinu). -/
theorem connectedComponent_x₀ : connectedComponent x₀ = {x₀} := by
  have hD : IsTotallyDisconnected D :=
    ((countable_range _).insert 0).isTotallyDisconnected
  have hpre : IsPreconnected (((↑) : D → ℝ) '' connectedComponent x₀) :=
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hsub := hD _ (by rintro _ ⟨y, -, rfl⟩; exact y.2) hpre
  ext y
  constructor
  · intro hy
    exact Subtype.ext (hsub ⟨y, hy, rfl⟩ ⟨x₀, mem_connectedComponent, rfl⟩)
  · rintro rfl
    exact mem_connectedComponent

/-- `{0}` est une cellule hybride. -/
theorem isCell_x₀ : IsCellOf κ₀ () {x₀} :=
  ⟨x₀, by rw [sigOpen_κ₀]; exact mem_univ _, by
    rw [sigOpen_κ₀, connectedComponentIn_univ, connectedComponent_x₀]⟩

/-- `{0}` n'est pas ouvert dans `D`. -/
theorem not_isOpen_x₀ : ¬ IsOpen ({x₀} : Set D) := by
  intro ho
  obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.1 ho
  have h0 : (0 : ℝ) ∈ U := by
    have : x₀ ∈ ((↑) : D → ℝ) ⁻¹' U := by rw [hpre]; rfl
    exact this
  obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (hU.mem_nhds h0)).exists
  have hmem : (⟨1 / ((n : ℝ) + 1), Or.inr ⟨n, rfl⟩⟩ : D) ∈ ((↑) : D → ℝ) ⁻¹' U := hn
  rw [hpre, mem_singleton_iff] at hmem
  have h1 := congrArg Subtype.val hmem
  have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  simp only [x₀] at h1
  linarith

theorem x₀_mem_respFront : x₀ ∈ respFront Ω₀ := by
  rw [respFront, Ω₀_preimage, frontier, Set.mem_sdiff]
  have hmemA : ∀ n : ℕ,
      (⟨1 / (2 * (n : ℝ) + 2), Or.inr ⟨2 * n + 1, by push_cast; ring_nf⟩⟩ : D) ∈ A :=
    fun n => ⟨n, rfl⟩
  constructor
  · rw [mem_closure_iff_seq_limit]
    refine ⟨fun n => ⟨1 / (2 * (n : ℝ) + 2), Or.inr ⟨2 * n + 1, by push_cast; ring_nf⟩⟩,
      hmemA, ?_⟩
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    have : Tendsto (fun n : ℕ => 1 / ((2 * n + 1 : ℕ) + (1 : ℝ))) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]; push_cast; ring_nf
  · intro hi
    obtain ⟨n, hn⟩ := interior_subset hi
    have : (0 : ℝ) < 1 / (2 * (n : ℝ) + 2) := by positivity
    simp only [x₀] at hn
    linarith

/-- **V-J1, témoin complet.** `{0}` est une cellule (composante connexe de `C_()`) non ouverte
dans `D_r` ; `0 ∈ Σ` ; la frontière, relative à la cellule, de la trace de `A` est vide alors que
la trace de `Σ` sur la cellule ne l'est pas ; l'intérieur relatif de la cellule est vide. -/
theorem nonopen_cell :
    IsCellOf κ₀ () {x₀} ∧ ¬ IsOpen ({x₀} : Set D) ∧ x₀ ∈ respFront Ω₀ ∧
      frontier ((↑) ⁻¹' (Ω₀ ⁻¹' {true}) : Set ({x₀} : Set D)) = ∅ ∧
      ((↑) ⁻¹' respFront Ω₀ : Set ({x₀} : Set D)).Nonempty ∧
      interior ({x₀} : Set D) = ∅ := by
  refine ⟨isCell_x₀, not_isOpen_x₀, x₀_mem_respFront, ?_, ⟨⟨x₀, rfl⟩, x₀_mem_respFront⟩, ?_⟩
  · have : ((↑) ⁻¹' (Ω₀ ⁻¹' {true}) : Set ({x₀} : Set D)) = ∅ := by
      rw [Ω₀_preimage]
      ext ⟨q, hq⟩
      rw [mem_singleton_iff] at hq
      subst hq
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / (2 * (n : ℝ) + 2) := by positivity
      simp only [x₀] at hn
      linarith
    rw [this, frontier_empty]
  · rcases (subset_singleton_iff_eq.1 (interior_subset (s := ({x₀} : Set D)))) with h | h
    · exact h
    · exact absurd (h ▸ isOpen_interior) not_isOpen_x₀

/-! ## Couture sans changement de signature -/

/-- Signature `𝟏[0 ≤ y]` sur `ℝ²`. -/
noncomputable def κ₁ : ℝ × ℝ → Bool := fun p => decide (0 ≤ p.2)

/-- `K_κ` contient la droite `y = 0`. -/
theorem mem_seam_κ₁ (t : ℝ) : (t, (0 : ℝ)) ∈ seam κ₁ := by
  rw [mem_seam_iff]
  intro h
  have hc : Tendsto (fun s : ℝ => (t, -s)) (𝓝[>] 0) (𝓝 (t, (0 : ℝ))) := by
    have : Tendsto (fun s : ℝ => (t, -s)) (𝓝 0) (𝓝 (t, -0)) :=
      (continuous_const.prodMk continuous_neg).tendsto 0
    rw [neg_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hpos⟩ := ((hc.eventually h).and self_mem_nhdsWithin).exists
  have hpos' : (0 : ℝ) < s := hpos
  simp [κ₁] at hs
  linarith

/-- **Couture sans changement de signature.** Le chemin `γ t = (t, 0)` reste dans `K_κ` et
`κ ∘ γ` n'a aucune bascule. -/
theorem seam_without_switch :
    (∀ t : ℝ, (t, (0 : ℝ)) ∈ seam κ₁) ∧
      ∀ t : ℝ, ¬ IsSwitch univ (κ₁ ∘ fun t : ℝ => (t, (0 : ℝ))) t := by
  refine ⟨mem_seam_κ₁, fun t h => h.2 (Eventually.of_forall fun u => ?_)⟩
  simp [κ₁]

end IWS.AnnexJ.Toy
