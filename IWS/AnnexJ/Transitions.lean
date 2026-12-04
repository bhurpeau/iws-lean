import IWS.AnnexJ.Relative
import IWS.AnnexI.Switches

/-!
# Annexe J, HK3b : transitions de type C, K et mixte

Référence : `Volume_I/Annexes/IWS_ANNEXE_J.tex` au tag `iws-notations-v1.0`, `annexe-J-chemins`
et `prop:J-pli-couture` (2) et (3).

## Notion de bascule

Le manuscrit appelle « bascule effective » un point où la lecture binaire prend des valeurs
différentes de part et d'autre de `t*`. HK3b utilise la notion de bascule de H et I,
`IsSwitch I (Ω̂ ∘ γ) t` (non-constance de l'issue sur tout voisinage relatif de `t`), qui est
**plus faible** : une bascule effective au sens du manuscrit en est une. Les résultats ci-dessous
qui supposent une bascule valent donc a fortiori pour les bascules effectives.

## Définitions (`annexe-J-chemins`)

* **type C** : bascule de l'issue et `κ ∘ γ` constante sur un voisinage relatif de `t`
  (`IsTypeC`) ;
* **type K** : bascule de l'issue et `κ ∘ γ` non localement constante en `t` (`IsTypeK`) ;
* **type mixte** : bascule de l'issue, `γ t ∈ K_κ` et `γ t` adhérent à un pli cellulaire
  `Σ ∩ C` (`IsMixed`).

Quatre notions restent distinctes : `γ t ∈ K_κ` ; `γ t ∈ Σ` ; changement effectif de signature
(`IsSwitch I (κ ∘ γ) t`) ; changement effectif d'issue (`IsSwitch I (Ω̂ ∘ γ) t`).

## Résultats

* C et K sont exclusifs et épuisent les bascules (`isTypeC_or_isTypeK`, `not_isTypeC_and_isTypeK`).
* Sous continuité de `γ` en `t` relativement à `I` : une bascule est dans `Σ`
  (`mem_respFront_of_isSwitch`) ; une transition K est dans `K_κ` (`IsTypeK.mem_seam`) ; une
  transition C hors de `K_κ` est portée par un pli cellulaire (`IsTypeC.mem_cellFold`).
* Point (2) : le long d'un chemin dans une cellule, toute bascule est de type C, sans continuité
  (`isTypeC_of_mapsTo_cell`).
* Le type mixte n'est exclusif ni de C ni de K ; l'appartenance de `γ t` à `K_κ ∩ Σ` n'entraîne
  aucune transition effective (`IWS.AnnexJ.Examples`).

La classification n'est pas présentée comme exhaustive au-delà de ces définitions.
-/

namespace IWS.AnnexJ

open Set Filter Topology IWS.Analysis

variable {X 𝒦 α : Type*} [TopologicalSpace X] [TopologicalSpace α]

/-- `Σ` est exactement le lieu de non-constance locale de la lecture binaire. -/
theorem mem_respFront_iff {Ω : X → Bool} {q : X} :
    q ∈ respFront Ω ↔ ¬ ∀ᶠ q' in 𝓝 q, Ω q' = Ω q := by
  constructor
  · intro hq hev
    rw [respFront, frontier, Set.mem_sdiff] at hq
    apply hq.2
    rcases hb : Ω q
    · exfalso
      have hc : q ∈ closure (Ω ⁻¹' {true}) := hq.1
      obtain ⟨y, hy, hyt⟩ := mem_closure_iff_nhds.1 hc _ hev
      have h1 : Ω y = true := hyt
      rw [hy, hb] at h1
      exact Bool.false_ne_true h1
    · refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [hev] with y hy
      show Ω y = true
      rw [hy, hb]
  · intro h
    by_contra hq
    exact h (IWS.AnnexI.eventually_eq_of_not_mem_frontier hq)

variable {I : Set α} {Ω : X → Bool} {κ : X → 𝒦} {γ : α → X} {t : α}

/-- **Type C** : bascule de l'issue, signature constante sur un voisinage relatif de `t`. -/
def IsTypeC (I : Set α) (Ω : X → Bool) (κ : X → 𝒦) (γ : α → X) (t : α) : Prop :=
  IsSwitch I (Ω ∘ γ) t ∧ ∀ᶠ u in 𝓝[I] t, κ (γ u) = κ (γ t)

/-- **Type K** : bascule de l'issue, signature non localement constante en `t`. -/
def IsTypeK (I : Set α) (Ω : X → Bool) (κ : X → 𝒦) (γ : α → X) (t : α) : Prop :=
  IsSwitch I (Ω ∘ γ) t ∧ IsSwitch I (κ ∘ γ) t

/-- **Type mixte** : bascule de l'issue en un point de `K_κ` adhérent à un pli cellulaire. -/
def IsMixed (I : Set α) (Ω : X → Bool) (κ : X → 𝒦) (γ : α → X) (t : α) : Prop :=
  IsSwitch I (Ω ∘ γ) t ∧ γ t ∈ seam κ ∧ ∃ C, IsCell κ C ∧ γ t ∈ closure (respFront Ω ∩ C)

omit [TopologicalSpace X] in
/-- Toute bascule est de type C ou de type K. -/
theorem isTypeC_or_isTypeK (h : IsSwitch I (Ω ∘ γ) t) :
    IsTypeC I Ω κ γ t ∨ IsTypeK I Ω κ γ t := by
  by_cases hk : ∀ᶠ u in 𝓝[I] t, κ (γ u) = κ (γ t)
  · exact Or.inl ⟨h, hk⟩
  · exact Or.inr ⟨h, h.1, hk⟩

omit [TopologicalSpace X] in
/-- Les types C et K sont exclusifs. -/
theorem not_isTypeC_and_isTypeK : ¬ (IsTypeC I Ω κ γ t ∧ IsTypeK I Ω κ γ t) :=
  fun ⟨hC, hK⟩ => hK.2.2 hC.2

/-- Sous continuité de `γ` en `t` relativement à `I`, une bascule de l'issue est dans `Σ`. -/
theorem mem_respFront_of_isSwitch (hγ : ContinuousWithinAt γ I t) (h : IsSwitch I (Ω ∘ γ) t) :
    γ t ∈ respFront Ω :=
  switch_mem_frontier hγ h

/-- **`prop:J-pli-couture` (3).** Une transition de type K, pour `γ` continue en `t`, est dans
`K_κ`. -/
theorem IsTypeK.mem_seam (hγ : ContinuousWithinAt γ I t) (h : IsTypeK I Ω κ γ t) :
    γ t ∈ seam κ :=
  mem_seam_of_isSwitch hγ h.2

/-- Une transition de type C hors de `K_κ`, pour `γ` continue en `t`, est portée par le pli
cellulaire `Σ ∩ C` de l'unique cellule contenant `γ t`. -/
theorem IsTypeC.mem_cellFold (hγ : ContinuousWithinAt γ I t) (h : IsTypeC I Ω κ γ t)
    (hs : γ t ∉ seam κ) : ∃ C, IsCell κ C ∧ γ t ∈ respFront Ω ∩ C := by
  obtain ⟨C, hC, hq⟩ := not_mem_seam_iff.1 hs
  exact ⟨C, hC, mem_respFront_of_isSwitch hγ h.1, hq⟩

/-- **`prop:J-pli-couture` (2).** Le long d'un chemin qui reste dans une cellule, toute bascule de
l'issue est de type C. Aucune continuité n'est requise. -/
theorem isTypeC_of_mapsTo_cell {C : Set X} {k : 𝒦} (hC : IsCellOf κ k C) (hγ : MapsTo γ I C)
    (h : IsSwitch I (Ω ∘ γ) t) : IsTypeC I Ω κ γ t :=
  (isTypeC_or_isTypeK h).resolve_right fun hK => not_isSwitch_of_mapsTo_cell hC hγ hK.2

end IWS.AnnexJ
