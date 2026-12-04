import IWS.AnnexJ.Cells
import IWS.AnnexI.Switches

/-!
# Annexe J, HK3a : propriétés relatives, factorisation cellulaire déclarée, localisation

Référence : `Volume_I/Annexes/IWS_ANNEXE_J.tex` au tag `iws-notations-v1.0`,
`annexe-J-reponse-cellule` (`eq:annexe-J-factorisation-cellule`), `prop:J-pli-couture`
(point (1), première phrase ; points (2) et (3)) et `cor:J-domaine-realisable`.

## Contenu

* **Restriction des frontières sur l'intérieur relatif** (PD-J1) : sur `int_{D_r} C`, et plus
  généralement sur tout ouvert de `D_r` (dont les `C_k`), la frontière relative de la trace de
  `A` est exactement la trace de `Σ` (`frontier_interior_cell`, `frontier_sigOpen`). Sur la
  cellule elle-même, l'égalité peut échouer (`IWS.AnnexJ.Toy.nonopen_cell`).
* **J2 comme hypothèse déclarée** : `CellFactorization Ω C L E`. Sous J2, la frontière sur
  `int_{D_r} C` est déterminée par `L_C ∘ E_C` (`frontier_interior_cell_of_factor`).
* **Localisation des changements de signature** (point (3)) : un point de bascule de `κ ∘ γ`, pour
  `γ` continue au point relativement au domaine du chemin, est dans `K_κ`
  (`mem_seam_of_isSwitch`). La réciproque est fausse (`IWS.AnnexJ.Toy.seam_without_switch`).
* **Chemin dans une cellule** (point (2)) : la signature y est constante, sans continuité
  (`not_isSwitch_of_mapsTo_cell`).
* **Raccord avec I** (`cor:J-domaine-realisable`) : la frontière observable est la frontière
  relative à `D_r` de la restriction ; inclusion générale dans la trace de la frontière ambiante ;
  égalité si et seulement si les deux régions de réponse sont accessibles dans `D_r`.

La rencontre de `K_κ`, le changement de signature et le changement d'issue sont trois notions
distinctes ; aucun énoncé de ce module ne relie la couture à un changement d'issue.
-/

namespace IWS.AnnexJ

open Set Filter Topology IWS.Analysis

variable {X 𝒦 : Type*} [TopologicalSpace X] {κ : X → 𝒦} {k : 𝒦} {C : Set X}

/-! ## Restriction des frontières -/

/-- **PD-J1, intérieur relatif d'une cellule.** Sur `int_{D_r} C`, la frontière relative de la
trace de `A = Ω̂⁻¹{1}` est la trace de `Σ`. Vrai pour toute partie `C`. -/
theorem frontier_interior_cell (Ω : X → Bool) (C : Set X) :
    frontier ((↑) ⁻¹' (Ω ⁻¹' {true}) : Set (interior C)) = (↑) ⁻¹' respFront Ω :=
  frontier_preimage_val_of_isOpen isOpen_interior _

/-- Sur `C_k` (ouvert), la frontière relative de la trace de `A` est la trace de `Σ`. -/
theorem frontier_sigOpen (Ω : X → Bool) (κ : X → 𝒦) (k : 𝒦) :
    frontier ((↑) ⁻¹' (Ω ⁻¹' {true}) : Set (sigOpen κ k)) = (↑) ⁻¹' respFront Ω :=
  frontier_preimage_val_of_isOpen isOpen_sigOpen _

/-- L'intérieur relatif d'une cellule de signature `k` est contenu dans `C_k`. -/
theorem IsCellOf.interior_subset_sigOpen (h : IsCellOf κ k C) : interior C ⊆ sigOpen κ k :=
  interior_subset.trans h.subset

/-! ## Factorisation cellulaire J2 (hypothèse déclarée) -/

/-- **J2 (`eq:annexe-J-factorisation-cellule`), hypothèse déclarée** : sur `C`, la réponse est
`L_C ∘ E_C` pour une carte d'état de coupure `E_C : C → 𝒳` et une lecture cellulaire
`L_C : 𝒳 → Bool`. Ni injectivité de `E_C` ni continuité de `L_C` ne sont supposées. -/
def CellFactorization {𝒳 : Type*} (Ω : X → Bool) (C : Set X) (L : 𝒳 → Bool) (E : C → 𝒳) :
    Prop :=
  ∀ q : C, Ω q = L (E q)

/-- **`prop:J-pli-couture` (1), première phrase, lecture PD-J1.** Sous J2 sur `C`, la trace de
`Σ` sur `int_{D_r} C` est la frontière relative de l'ensemble où la lecture cellulaire vaut `1` :
dans l'intérieur relatif d'une cellule, la frontière est déterminée par `L_C ∘ E_C`. -/
theorem frontier_interior_cell_of_factor {𝒳 : Type*} {Ω : X → Bool} {L : 𝒳 → Bool} {E : C → 𝒳}
    (hJ2 : CellFactorization Ω C L E) :
    (↑) ⁻¹' respFront Ω =
      frontier {q : interior C | L (E ⟨q, interior_subset q.2⟩) = true} := by
  rw [← frontier_interior_cell Ω C]
  congr 1
  ext q
  simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  rw [hJ2 ⟨q, interior_subset q.2⟩]

/-! ## Chemins : localisation des changements de signature -/

variable {α : Type*} [TopologicalSpace α] {I : Set α} {γ : α → X} {t : α}

/-- **`prop:J-pli-couture` (3), nécessité.** Si `γ` est continue en `t` relativement à `I` et que
`κ ∘ γ` n'est pas localement constante en `t` (bascule de la signature), alors `γ t ∈ K_κ`. -/
theorem mem_seam_of_isSwitch (hγ : ContinuousWithinAt γ I t) (h : IsSwitch I (κ ∘ γ) t) :
    γ t ∈ seam κ := by
  by_contra hs
  exact h.2 (hγ.eventually (eventually_eq_of_not_mem_seam hs))

/-- **`prop:J-pli-couture` (2).** Un chemin qui reste dans une cellule (plus généralement dans
`C_k`) ne change pas de signature. Aucune continuité n'est requise. -/
theorem not_isSwitch_of_mapsTo_sigOpen (hγ : MapsTo γ I (sigOpen κ k)) :
    ¬ IsSwitch I (κ ∘ γ) t := by
  rintro ⟨ht, h⟩
  apply h
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [Function.comp_apply, sig_eq_of_mem_sigOpen (hγ hu), sig_eq_of_mem_sigOpen (hγ ht)]

theorem not_isSwitch_of_mapsTo_cell (hC : IsCellOf κ k C) (hγ : MapsTo γ I C) :
    ¬ IsSwitch I (κ ∘ γ) t :=
  not_isSwitch_of_mapsTo_sigOpen (hγ.mono_right hC.subset)

/-! ## Raccord avec les frontières relatives de I (`cor:J-domaine-realisable`) -/

section Realizable

variable {Q : Type*} [TopologicalSpace Q]

/-- La frontière observable (relative à `D_r`, de la restriction de la réponse) est toujours
incluse dans la trace de la frontière ambiante. -/
theorem respFront_restrict_subset (Dr : Set Q) (Ω : Q → Bool) :
    respFront (Ω ∘ ((↑) : Dr → Q)) ⊆ (↑) ⁻¹' respFront Ω :=
  frontier_preimage_val_subset Dr (Ω ⁻¹' {true})

/-- **`cor:J-domaine-realisable`, forme exacte.** La frontière observable est égale à la trace de
la frontière ambiante si et seulement si tout point de `D_r ∩ ∂A` est adhérent, dans `D_r`, aux
deux régions de réponse (`IWS.AnnexI.frontier_preimage_val_eq_iff`). Cette condition remplace
« transversalité et non-coïncidence » ; elle n'est pas une transversalité différentielle. -/
theorem respFront_restrict_eq_iff (Dr : Set Q) (Ω : Q → Bool) :
    respFront (Ω ∘ ((↑) : Dr → Q)) = (↑) ⁻¹' respFront Ω ↔
      ∀ z : Dr, (z : Q) ∈ respFront Ω →
        z ∈ closure ((↑) ⁻¹' (Ω ⁻¹' {true}) : Set Dr) ∧
          z ∈ closure ((↑) ⁻¹' (Ω ⁻¹' {true})ᶜ : Set Dr) :=
  IWS.AnnexI.frontier_preimage_val_eq_iff Dr (Ω ⁻¹' {true})

end Realizable

end IWS.AnnexJ
