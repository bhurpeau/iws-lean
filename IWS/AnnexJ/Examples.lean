import IWS.AnnexJ.Transitions
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Annexe J, HK3b : exemples J7, J8 et type mixte

Référence : `Volume_I/Annexes/IWS_ANNEXE_J.tex` au tag `iws-notations-v1.0`, `cor:J-axe-type`
(J7), `annexe-J-independance` (J8) et `annexe-J-chemins` (type mixte). Exemples ad hoc, sans
prétention sur le modèle canonique.

## J8 : les quatre configurations (`j8_four_cases`)

Sur `D_r = ℝ`, signature `κ₈ x = (𝟏[0 ≤ x], 𝟏[−1 ≤ x])` (`K_κ = {−1, 0}`), lecture
`Ω₈ x = 𝟏[x ≤ −1 ∨ 1 ≤ x]` (`Σ = {−1, 1}`) :
* `5` : ni couture ni frontière ;
* `1` : frontière seule (pli C) ;
* `0` : couture seule (recomposition observationnellement neutre) ;
* `−1` : couture et frontière.

Le long de l'axe `γ = id` : transition C en `1`, transition K en `−1`, changement de signature sans
changement d'issue en `0` (`j8_along_axis`).

## J7 : la nature de l'axe ne décide pas le type (`j7_axis_both_types`)

Le **même** axe produit une transition C et une transition K. Quelle que soit l'étiquette portée par
l'axe (paramètre de protocole, durée, variable d'état), aucune implication générale « nature de
l'axe ⇒ type » ne peut donc valoir. L'étiquette n'est pas un objet mathématique : seul ce contenu
est formalisé.

## Type mixte (`ℝ²`, `κ₂ = 𝟏[0 ≤ x]`, `Ω₂ = 𝟏[0 ≤ y]`)

* `mixed_typeK` : le chemin diagonal réalise une transition K et mixte en `(0,0)` ;
* `mixed_typeC` : le chemin `t ↦ (0, t)` le long de la couture réalise une transition C et mixte ;
* `seam_front_fold_without_transition` : `(0,0)` est dans `K_κ ∩ Σ` et adhérent au pli
  cellulaire, mais le chemin `t ↦ (t, t²)` y change de signature **sans** changement d'issue :
  l'appartenance à l'intersection n'entraîne aucune transition mixte effective.
-/

namespace IWS.AnnexJ.Examples

open Set Filter Topology IWS.Analysis IWS.AnnexJ

/-! ## Outils -/

/-- Non-constance locale par approche le long d'un filtre non trivial. -/
theorem not_eventually_of_tendsto {X β : Type*} [TopologicalSpace X] {f : X → β} {q : X}
    {l : Filter ℝ} [l.NeBot] {φ : ℝ → X} (hφ : Tendsto φ l (𝓝 q))
    (h : ∀ᶠ s in l, f (φ s) ≠ f q) : ¬ ∀ᶠ y in 𝓝 q, f y = f q := fun hev => by
  obtain ⟨s, h1, h2⟩ := ((hφ.eventually hev).and h).exists
  exact h2 h1

theorem isSwitch_univ_iff {X β : Type*} [TopologicalSpace X] {f : X → β} {q : X} :
    IsSwitch univ f q ↔ ¬ ∀ᶠ y in 𝓝 q, f y = f q := by
  simp [IsSwitch, nhdsWithin_univ]

theorem tendsto_sub (a : ℝ) : Tendsto (fun s : ℝ => a - s) (𝓝[>] 0) (𝓝 a) := by
  have h : Continuous (fun s : ℝ => a - s) := by fun_prop
  exact (h.tendsto' 0 a (by simp)).mono_left nhdsWithin_le_nhds

theorem tendsto_add (a : ℝ) : Tendsto (fun s : ℝ => a + s) (𝓝[>] 0) (𝓝 a) := by
  have h : Continuous (fun s : ℝ => a + s) := by fun_prop
  exact (h.tendsto' 0 a (by simp)).mono_left nhdsWithin_le_nhds

theorem small (c : ℝ) (hc : 0 < c) : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < c := by
  filter_upwards [Ioo_mem_nhdsGT hc] with s hs using hs

/-! ## J8 -/

/-- Signature à deux événements. -/
noncomputable def κ₈ (x : ℝ) : Bool × Bool := (decide (0 ≤ x), decide (-1 ≤ x))

/-- Lecture binaire. -/
noncomputable def Ω₈ (x : ℝ) : Bool := decide (x ≤ -1 ∨ 1 ≤ x)

theorem not_mem_seam_5 : (5 : ℝ) ∉ seam κ₈ := by
  rw [mem_seam_iff, not_not]
  filter_upwards [Ioo_mem_nhds (by norm_num : (4 : ℝ) < 5) (by norm_num : (5 : ℝ) < 6)]
    with y hy
  obtain ⟨h1, -⟩ := hy
  simp only [κ₈, Prod.mk.injEq, decide_eq_decide]
  constructor <;> constructor <;> intro <;> linarith

theorem not_mem_respFront_5 : (5 : ℝ) ∉ respFront Ω₈ := by
  rw [mem_respFront_iff, not_not]
  filter_upwards [Ioo_mem_nhds (by norm_num : (4 : ℝ) < 5) (by norm_num : (5 : ℝ) < 6)]
    with y hy
  obtain ⟨h1, -⟩ := hy
  simp only [Ω₈, decide_eq_decide]
  constructor <;> intro <;> right <;> linarith

theorem not_mem_seam_1 : (1 : ℝ) ∉ seam κ₈ := by
  rw [mem_seam_iff, not_not]
  filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
    with y hy
  obtain ⟨h1, -⟩ := hy
  simp only [κ₈, Prod.mk.injEq, decide_eq_decide]
  constructor <;> constructor <;> intro <;> linarith

theorem ne_Ω₈_1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), Ω₈ (1 - s) ≠ Ω₈ 1 := by
  filter_upwards [small 2 (by norm_num)] with s hs
  obtain ⟨h1, h2⟩ := hs
  have ha : ¬ ((1 - s) ≤ -1 ∨ 1 ≤ 1 - s) := by
    rintro (h | h) <;> linarith
  simp only [Ω₈, ne_eq, decide_eq_decide]
  intro h
  exact ha (h.2 (Or.inr le_rfl))

theorem mem_respFront_1 : (1 : ℝ) ∈ respFront Ω₈ :=
  mem_respFront_iff.2 (not_eventually_of_tendsto (tendsto_sub 1) ne_Ω₈_1)

theorem ne_κ₈_0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), κ₈ (0 - s) ≠ κ₈ 0 := by
  filter_upwards [small 1 (by norm_num)] with s hs
  obtain ⟨h1, h2⟩ := hs
  simp only [κ₈, ne_eq, Prod.mk.injEq, not_and, decide_eq_decide]
  intro h
  exact absurd (h.2 (le_refl 0)) (by linarith)

theorem mem_seam_0 : (0 : ℝ) ∈ seam κ₈ :=
  mem_seam_iff.2 (not_eventually_of_tendsto (tendsto_sub 0) ne_κ₈_0)

theorem eventually_Ω₈_0 : ∀ᶠ y in 𝓝 (0 : ℝ), Ω₈ y = Ω₈ 0 := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
    with y hy
  obtain ⟨h1, h2⟩ := hy
  have ha : ¬ (y ≤ -1 ∨ 1 ≤ y) := by rintro (h | h) <;> linarith
  simp [Ω₈, ha]

theorem not_mem_respFront_0 : (0 : ℝ) ∉ respFront Ω₈ := by
  rw [mem_respFront_iff, not_not]
  exact eventually_Ω₈_0

theorem ne_κ₈_m1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), κ₈ (-1 - s) ≠ κ₈ (-1) := by
  filter_upwards [small 1 (by norm_num)] with s hs
  obtain ⟨h1, h2⟩ := hs
  simp only [κ₈, ne_eq, Prod.mk.injEq, not_and, decide_eq_decide]
  intro _ h
  exact absurd (h.2 (le_refl (-1))) (by linarith)

theorem mem_seam_m1 : (-1 : ℝ) ∈ seam κ₈ :=
  mem_seam_iff.2 (not_eventually_of_tendsto (tendsto_sub (-1)) ne_κ₈_m1)

theorem ne_Ω₈_m1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), Ω₈ (-1 + s) ≠ Ω₈ (-1) := by
  filter_upwards [small 2 (by norm_num)] with s hs
  obtain ⟨h1, h2⟩ := hs
  have ha : ¬ ((-1 + s) ≤ -1 ∨ 1 ≤ -1 + s) := by rintro (h | h) <;> linarith
  simp only [Ω₈, ne_eq, decide_eq_decide]
  intro h
  exact ha (h.2 (Or.inl le_rfl))

theorem mem_respFront_m1 : (-1 : ℝ) ∈ respFront Ω₈ :=
  mem_respFront_iff.2 (not_eventually_of_tendsto (tendsto_add (-1)) ne_Ω₈_m1)

/-- **J8, les quatre configurations** : ni couture ni frontière (`5`), frontière seule (`1`),
couture seule (`0`), couture et frontière (`−1`). -/
theorem j8_four_cases :
    ((5 : ℝ) ∉ seam κ₈ ∧ (5 : ℝ) ∉ respFront Ω₈) ∧
      ((1 : ℝ) ∉ seam κ₈ ∧ (1 : ℝ) ∈ respFront Ω₈) ∧
      ((0 : ℝ) ∈ seam κ₈ ∧ (0 : ℝ) ∉ respFront Ω₈) ∧
      ((-1 : ℝ) ∈ seam κ₈ ∧ (-1 : ℝ) ∈ respFront Ω₈) :=
  ⟨⟨not_mem_seam_5, not_mem_respFront_5⟩, ⟨not_mem_seam_1, mem_respFront_1⟩,
    ⟨mem_seam_0, not_mem_respFront_0⟩, ⟨mem_seam_m1, mem_respFront_m1⟩⟩

/-- **J8 le long de l'axe `γ = id`** : transition C en `1` ; transition K en `−1` ; en `0`,
changement de signature sans changement d'issue. -/
theorem j8_along_axis :
    IsTypeC univ Ω₈ κ₈ id 1 ∧ IsTypeK univ Ω₈ κ₈ id (-1) ∧
      (IsSwitch univ (κ₈ ∘ id) 0 ∧ ¬ IsSwitch univ (Ω₈ ∘ id) 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact isSwitch_univ_iff.2 (not_eventually_of_tendsto (tendsto_sub 1) ne_Ω₈_1)
  · rw [nhdsWithin_univ]
    have := not_mem_seam_1
    rw [mem_seam_iff, not_not] at this
    exact this
  · exact isSwitch_univ_iff.2 (not_eventually_of_tendsto (tendsto_add (-1)) ne_Ω₈_m1)
  · exact isSwitch_univ_iff.2 (not_eventually_of_tendsto (tendsto_sub (-1)) ne_κ₈_m1)
  · exact isSwitch_univ_iff.2 (not_eventually_of_tendsto (tendsto_sub 0) ne_κ₈_0)
  · rw [isSwitch_univ_iff, not_not]
    exact eventually_Ω₈_0

/-- **J7.** Le même axe (`γ = id`) produit une transition C et une transition K : le type n'est
pas déterminé par l'axe. -/
theorem j7_axis_both_types :
    ∃ t₁ t₂ : ℝ, IsTypeC univ Ω₈ κ₈ id t₁ ∧ IsTypeK univ Ω₈ κ₈ id t₂ :=
  ⟨1, -1, j8_along_axis.1, j8_along_axis.2.1⟩

/-! ## Type mixte dans `ℝ²` -/

/-- Signature `𝟏[0 ≤ x]`. -/
noncomputable def κ₂ (p : ℝ × ℝ) : Bool := decide (0 ≤ p.1)

/-- Lecture `𝟏[0 ≤ y]`. -/
noncomputable def Ω₂ (p : ℝ × ℝ) : Bool := decide (0 ≤ p.2)

/-- La cellule `{x > 0}` (composante de `C_true` contenant `(1, 0)`). -/
noncomputable def Cr : Set (ℝ × ℝ) := connectedComponentIn (sigOpen κ₂ true) (1, 0)

theorem mem_sigOpen_κ₂ {p : ℝ × ℝ} (hp : 0 < p.1) : p ∈ sigOpen κ₂ true := by
  rw [mem_sigOpen_iff]
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
    (show p ∈ {b : ℝ × ℝ | (0 : ℝ) < b.1} from hp)] with q hq
  have : (0 : ℝ) < q.1 := hq
  simp [κ₂, this.le]

theorem isCellOf_Cr : IsCellOf κ₂ true Cr := ⟨(1, 0), mem_sigOpen_κ₂ one_pos, rfl⟩

theorem halfplane_subset_Cr : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ⊆ Cr :=
  (isPreconnected_Ioi.prod isPreconnected_univ).subset_connectedComponentIn
    (by simp) (fun p hp => mem_sigOpen_κ₂ hp.1)

theorem mem_respFront_Ω₂ (x : ℝ) : (x, (0 : ℝ)) ∈ respFront Ω₂ := by
  rw [mem_respFront_iff]
  have hc : Tendsto (fun s : ℝ => (x, -s)) (𝓝[>] 0) (𝓝 (x, (0 : ℝ))) := by
    have h : Continuous (fun s : ℝ => (x, -s)) := by fun_prop
    exact (h.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine not_eventually_of_tendsto hc ?_
  filter_upwards [small 1 (by norm_num)] with s hs
  obtain ⟨h1, -⟩ := hs
  have : ¬ (0 : ℝ) ≤ -s := by linarith
  simp [Ω₂, this]

theorem mem_seam_κ₂ : ((0 : ℝ), (0 : ℝ)) ∈ seam κ₂ := by
  rw [mem_seam_iff]
  have hc : Tendsto (fun s : ℝ => (-s, (0 : ℝ))) (𝓝[>] 0) (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    have h : Continuous (fun s : ℝ => (-s, (0 : ℝ))) := by fun_prop
    exact (h.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine not_eventually_of_tendsto hc ?_
  filter_upwards [small 1 (by norm_num)] with s hs
  obtain ⟨h1, -⟩ := hs
  have : ¬ (0 : ℝ) ≤ -s := by linarith
  simp [κ₂, this]

/-- `(0, 0)` est adhérent au pli cellulaire `Σ ∩ C` de la cellule `{x > 0}`. -/
theorem mem_closure_fold : ((0 : ℝ), (0 : ℝ)) ∈ closure (respFront Ω₂ ∩ Cr) := by
  have hc : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝[>] 0) (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    have h : Continuous (fun s : ℝ => (s, (0 : ℝ))) := by fun_prop
    exact (h.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto hc
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ⟨mem_respFront_Ω₂ s, halfplane_subset_Cr ⟨hs, mem_univ _⟩⟩

/-- Bascule en `0` d'une fonction `𝟏[0 ≤ φ t]` dès que `φ t < 0` pour `t < 0` proche. -/
theorem isSwitch_decide_nonneg {φ : ℝ → ℝ} (h0 : 0 ≤ φ 0)
    (hneg : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ (0 - s) < 0) :
    IsSwitch univ (fun t => decide (0 ≤ φ t)) 0 := by
  refine isSwitch_univ_iff.2 (not_eventually_of_tendsto (tendsto_sub 0) ?_)
  filter_upwards [hneg] with s hs
  simp only [zero_sub] at hs ⊢
  simp [not_le.2 hs, h0]

theorem neg_side : ∀ᶠ s in 𝓝[>] (0 : ℝ), (0 : ℝ) - s < 0 := by
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  linarith

/-- **Transition K et mixte** le long de la diagonale `t ↦ (t, t)`. -/
theorem mixed_typeK :
    IsTypeK univ Ω₂ κ₂ (fun t : ℝ => (t, t)) 0 ∧ IsMixed univ Ω₂ κ₂ (fun t : ℝ => (t, t)) 0 := by
  have hΩ : IsSwitch univ (Ω₂ ∘ fun t : ℝ => (t, t)) 0 :=
    isSwitch_decide_nonneg (φ := id) le_rfl neg_side
  have hκ : IsSwitch univ (κ₂ ∘ fun t : ℝ => (t, t)) 0 :=
    isSwitch_decide_nonneg (φ := id) le_rfl neg_side
  exact ⟨⟨hΩ, hκ⟩, hΩ, mem_seam_κ₂, Cr, ⟨true, isCellOf_Cr⟩, mem_closure_fold⟩

/-- **Transition C et mixte** le long de la couture `t ↦ (0, t)` : la signature y est constante. -/
theorem mixed_typeC :
    IsTypeC univ Ω₂ κ₂ (fun t : ℝ => ((0 : ℝ), t)) 0 ∧
      IsMixed univ Ω₂ κ₂ (fun t : ℝ => ((0 : ℝ), t)) 0 := by
  have hΩ : IsSwitch univ (Ω₂ ∘ fun t : ℝ => ((0 : ℝ), t)) 0 :=
    isSwitch_decide_nonneg (φ := id) le_rfl neg_side
  refine ⟨⟨hΩ, Eventually.of_forall fun u => by simp [κ₂]⟩, hΩ, mem_seam_κ₂, Cr,
    ⟨true, isCellOf_Cr⟩, mem_closure_fold⟩

/-- **L'intersection ne suffit pas.** `(0, 0) ∈ K_κ ∩ Σ`, adhérent au pli cellulaire ; le chemin
`t ↦ (t, t²)` y change de signature, mais l'issue ne bascule pas : aucune transition (ni C, ni K,
ni mixte) n'a lieu en `0`. -/
theorem seam_front_fold_without_transition :
    ((0 : ℝ), (0 : ℝ)) ∈ seam κ₂ ∧ ((0 : ℝ), (0 : ℝ)) ∈ respFront Ω₂ ∧
      ((0 : ℝ), (0 : ℝ)) ∈ closure (respFront Ω₂ ∩ Cr) ∧
      IsSwitch univ (κ₂ ∘ fun t : ℝ => (t, t ^ 2)) 0 ∧
      ¬ IsSwitch univ (Ω₂ ∘ fun t : ℝ => (t, t ^ 2)) 0 ∧
      ¬ IsMixed univ Ω₂ κ₂ (fun t : ℝ => (t, t ^ 2)) 0 := by
  have hno : ¬ IsSwitch univ (Ω₂ ∘ fun t : ℝ => (t, t ^ 2)) 0 := by
    rw [isSwitch_univ_iff, not_not]
    exact Eventually.of_forall fun u => by simp [Ω₂, sq_nonneg]
  exact ⟨mem_seam_κ₂, mem_respFront_Ω₂ 0, mem_closure_fold,
    isSwitch_decide_nonneg (φ := id) le_rfl neg_side, hno, fun h => hno h.1⟩

end IWS.AnnexJ.Examples
