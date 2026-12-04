import Mathlib.Topology.Connected.Basic
import IWS.Analysis.SwitchLocalization

/-!
# Annexe J, HK3a : signatures, cellules hybrides, couture et décomposition de la frontière

Référence : `Volume_I/Annexes/IWS_ANNEXE_J.tex` au tag `iws-notations-v1.0`, sections
`annexe-J-domaines`, `annexe-J-signature` (`eq:annexe-J-K`), `annexe-J-reponse-cellule` et
`annexe-J-decomposition` (`eq:annexe-J-decomposition`), et point (4) de `prop:J-pli-couture` (J6).
Dossier : `docs/HIJK/HK0_conception.md`, § 4.

## Traduction

L'espace topologique `X` est le domaine réalisable `D_r` **muni de sa topologie relative**
(instanciation : `X = ↥D_r`, sous-type d'un espace ambiant `Q`). Aucune hypothèse n'est faite sur
`X` : ni connexité locale, ni variété, ni stratification, ni définissabilité.

| Manuscrit | Lean |
|---|---|
| signature `κ : D_r → 𝒦` | `κ : X → 𝒦`, type `𝒦` quelconque |
| `C_k = int_{D_r} {κ = k}` | `sigOpen κ k`, ouvert par construction |
| cellules hybrides : composantes connexes non vides des `C_k` | `IsCellOf κ k C`, `IsCell κ C` ; **non supposées ouvertes** |
| `K_κ = D_r ∖ ⋃ₖ C_k` | `seam κ` |
| `Σ = ∂_{D_r} A`, `A = Ω̂⁻¹{1}` | `respFront Ω` |

## Résultats

* `mem_seam_iff` : `K_κ` est **exactement** l'ensemble des points où `κ` n'est pas localement
  constante. L'hypothèse (2) de `prop:J-pli-couture` est donc une conséquence de la définition de
  `K_κ` (`eventually_eq_of_not_mem_seam`).
* Partition `D_r = K_κ ⊔ ⨆_C C` (`not_mem_seam_iff`, `existsUnique_cell_of_not_mem_seam`,
  `disjoint_seam_cell`, `IsCell.disjoint_of_ne`), d'où la décomposition disjointe
  `Σ = Σ_K ⊔ ⨆_C Σ_C` (`eq_seam_union_cells`, `respFront_decomposition`).
* Cellule, intérieur relatif et adhérence sont distingués : l'adhérence d'une cellule ne sort
  de la cellule que sur `K_κ` (`IsCellOf.closure_subset`) ; une cellule n'est pas ouverte en
  général (`IWS.AnnexJ.Toy`).
* **J6** : pour deux cellules de **signatures différentes**,
  `adh C ∩ adh C' ⊆ K_κ` (`closure_inter_closure_subset_seam`), et de même pour les morceaux
  de frontière (`closure_respFront_pieces_subset_seam`). Rien n'est affirmé pour deux cellules
  de même signature.
-/

namespace IWS.AnnexJ

open Set Filter Topology

variable {X 𝒦 : Type*} [TopologicalSpace X]

/-- **`C_k`** : intérieur, relatif au domaine, du lieu de signature `k`. -/
def sigOpen (κ : X → 𝒦) (k : 𝒦) : Set X := interior {q | κ q = k}

/-- **Lieu de recomposition (couture)** `K_κ = D_r ∖ ⋃ₖ C_k` (`eq:annexe-J-K`). -/
def seam (κ : X → 𝒦) : Set X := (⋃ k, sigOpen κ k)ᶜ

/-- **Cellule hybride de signature `k`** : composante connexe non vide de `C_k`. -/
def IsCellOf (κ : X → 𝒦) (k : 𝒦) (C : Set X) : Prop :=
  ∃ q ∈ sigOpen κ k, C = connectedComponentIn (sigOpen κ k) q

/-- **Cellule hybride.** -/
def IsCell (κ : X → 𝒦) (C : Set X) : Prop := ∃ k, IsCellOf κ k C

/-- **Frontière de réponse** `Σ = ∂_{D_r} A`, `A = Ω̂⁻¹{1}`, pour une lecture binaire. -/
def respFront (Ω : X → Bool) : Set X := frontier (Ω ⁻¹' {true})

variable {κ : X → 𝒦} {k k' j : 𝒦} {q : X} {C C' : Set X}

theorem isOpen_sigOpen : IsOpen (sigOpen κ k) := isOpen_interior

theorem mem_sigOpen_iff : q ∈ sigOpen κ k ↔ ∀ᶠ q' in 𝓝 q, κ q' = k :=
  mem_interior_iff_mem_nhds

theorem sig_eq_of_mem_sigOpen (h : q ∈ sigOpen κ k) : κ q = k := interior_subset h

/-- Les `C_k` de signatures différentes sont disjoints. -/
theorem disjoint_sigOpen (h : k ≠ k') : Disjoint (sigOpen κ k) (sigOpen κ k') :=
  Set.disjoint_left.2 fun _ hq hq' =>
    h ((sig_eq_of_mem_sigOpen hq).symm.trans (sig_eq_of_mem_sigOpen hq'))

theorem not_mem_seam_iff_exists : q ∉ seam κ ↔ ∃ k, q ∈ sigOpen κ k := by
  simp [seam]

/-- **`K_κ` est exactement le lieu où la signature n'est pas localement constante.** -/
theorem mem_seam_iff : q ∈ seam κ ↔ ¬ ∀ᶠ q' in 𝓝 q, κ q' = κ q := by
  rw [← not_iff_not, not_not, not_mem_seam_iff_exists]
  constructor
  · rintro ⟨k, hk⟩
    rw [sig_eq_of_mem_sigOpen hk]
    exact mem_sigOpen_iff.1 hk
  · intro h
    exact ⟨κ q, mem_sigOpen_iff.2 h⟩

/-- Hors de `K_κ`, la signature est localement constante : l'hypothèse (2) de
`prop:J-pli-couture` découle de la définition de `K_κ`. -/
theorem eventually_eq_of_not_mem_seam (h : q ∉ seam κ) : ∀ᶠ q' in 𝓝 q, κ q' = κ q := by
  rwa [mem_seam_iff, not_not] at h

/-- `K_κ` est l'ensemble des points de bascule de la signature, relativement à `D_r` entier. -/
theorem seam_eq_setOf_isSwitch : seam κ = {q | IWS.Analysis.IsSwitch univ κ q} := by
  ext q
  simp only [mem_seam_iff, IWS.Analysis.IsSwitch, nhdsWithin_univ, mem_univ, true_and]
  rfl

theorem isClosed_seam : IsClosed (seam κ) :=
  isOpen_compl_iff.1 (by rw [seam, compl_compl]; exact isOpen_iUnion fun _ => isOpen_sigOpen)

/-! ## Cellules -/

theorem IsCellOf.subset (h : IsCellOf κ k C) : C ⊆ sigOpen κ k := by
  obtain ⟨q, -, rfl⟩ := h
  exact connectedComponentIn_subset _ _

theorem IsCellOf.nonempty (h : IsCellOf κ k C) : C.Nonempty := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, mem_connectedComponentIn hq⟩

theorem IsCellOf.isConnected (h : IsCellOf κ k C) : IsConnected C := by
  refine ⟨h.nonempty, ?_⟩
  obtain ⟨q, -, rfl⟩ := h
  exact isPreconnected_connectedComponentIn

/-- La signature est constante, égale à `k`, sur une cellule de signature `k`. -/
theorem IsCellOf.sig_eq (h : IsCellOf κ k C) (hq : q ∈ C) : κ q = k :=
  sig_eq_of_mem_sigOpen (h.subset hq)

/-- La signature d'une cellule est unique. -/
theorem IsCellOf.unique (h : IsCellOf κ k C) (h' : IsCellOf κ k' C) : k = k' := by
  obtain ⟨q, hq⟩ := h.nonempty
  exact (h.sig_eq hq).symm.trans (h'.sig_eq hq)

theorem IsCellOf.eq_of_mem (h : IsCellOf κ k C) (hq : q ∈ C) :
    C = connectedComponentIn (sigOpen κ k) q := by
  obtain ⟨x, -, rfl⟩ := h
  exact connectedComponentIn_eq hq

/-- Deux cellules qui se rencontrent sont égales. -/
theorem IsCell.eq_of_mem (h : IsCell κ C) (h' : IsCell κ C') (hq : q ∈ C) (hq' : q ∈ C') :
    C = C' := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  obtain rfl : k = k' := (hk.sig_eq hq).symm.trans (hk'.sig_eq hq')
  rw [hk.eq_of_mem hq, hk'.eq_of_mem hq']

theorem IsCell.disjoint_of_ne (h : IsCell κ C) (h' : IsCell κ C') (hne : C ≠ C') :
    Disjoint C C' :=
  Set.disjoint_left.2 fun _ hq hq' => hne (h.eq_of_mem h' hq hq')

/-- Un point est hors de `K_κ` si et seulement s'il appartient à une cellule. -/
theorem not_mem_seam_iff : q ∉ seam κ ↔ ∃ C, IsCell κ C ∧ q ∈ C := by
  rw [not_mem_seam_iff_exists]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, ⟨k, q, hk, rfl⟩, mem_connectedComponentIn hk⟩
  · rintro ⟨C, ⟨k, hk⟩, hq⟩
    exact ⟨k, hk.subset hq⟩

theorem disjoint_seam_cell (h : IsCell κ C) : Disjoint (seam κ) C :=
  Set.disjoint_left.2 fun _ hs hq => (not_mem_seam_iff.2 ⟨C, h, hq⟩) hs

/-- **Partition** : hors de `K_κ`, chaque point appartient à une unique cellule. -/
theorem existsUnique_cell_of_not_mem_seam (h : q ∉ seam κ) : ∃! C, IsCell κ C ∧ q ∈ C := by
  obtain ⟨C, hC, hq⟩ := not_mem_seam_iff.1 h
  exact ⟨C, ⟨hC, hq⟩, fun C' ⟨hC', hq'⟩ => (hC.eq_of_mem hC' hq hq').symm⟩

/-- **Décomposition de toute partie** selon `D_r = K_κ ⊔ ⨆_C C`. -/
theorem eq_seam_union_cells (κ : X → 𝒦) (S : Set X) :
    S = (S ∩ seam κ) ∪ ⋃ (C : Set X) (_ : IsCell κ C), S ∩ C := by
  ext q
  constructor
  · intro hq
    by_cases hs : q ∈ seam κ
    · exact Or.inl ⟨hq, hs⟩
    · obtain ⟨C, hC, hqC⟩ := not_mem_seam_iff.1 hs
      exact Or.inr (mem_iUnion₂.2 ⟨C, hC, hq, hqC⟩)
  · rintro (⟨hq, -⟩ | hq)
    · exact hq
    · obtain ⟨C, -, hq, -⟩ := mem_iUnion₂.1 hq
      exact hq

/-- **`eq:annexe-J-decomposition`** : `Σ = Σ_K ∪ ⋃_C Σ_C`, union disjointe
(`disjoint_seam_cell`, `IsCell.disjoint_of_ne`). Identité ensembliste, sans régularité. -/
theorem respFront_decomposition (κ : X → 𝒦) (Ω : X → Bool) :
    respFront Ω = (respFront Ω ∩ seam κ) ∪ ⋃ (C : Set X) (_ : IsCell κ C), respFront Ω ∩ C :=
  eq_seam_union_cells κ (respFront Ω)

/-! ## Adhérences et J6 -/

/-- Un point adhérent à une partie de `C_k` et situé dans un `C_j` vérifie `j = k`. -/
theorem sig_eq_of_mem_closure (hC : C ⊆ sigOpen κ k) (hq : q ∈ closure C)
    (hj : q ∈ sigOpen κ j) : j = k := by
  by_contra hne
  obtain ⟨y, hyj, hyC⟩ := mem_closure_iff.1 hq _ isOpen_sigOpen hj
  exact Set.disjoint_left.1 (disjoint_sigOpen hne) hyj (hC hyC)

/-- Une cellule est fermée dans son `C_k`. -/
theorem IsCellOf.closure_inter_sigOpen (h : IsCellOf κ k C) :
    closure C ∩ sigOpen κ k ⊆ C := by
  rintro q ⟨hqc, hqO⟩
  obtain ⟨x, hx, rfl⟩ := h
  have hpre : IsPreconnected (insert q (connectedComponentIn (sigOpen κ k) x)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hqc subset_closure)
  exact hpre.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx))
    (insert_subset hqO (connectedComponentIn_subset _ _)) (mem_insert _ _)

/-- **Cellule et adhérence.** L'adhérence d'une cellule ne la déborde que sur `K_κ`. -/
theorem IsCellOf.closure_subset (h : IsCellOf κ k C) : closure C ⊆ C ∪ seam κ := by
  intro q hq
  by_cases hs : q ∈ seam κ
  · exact Or.inr hs
  · obtain ⟨j, hj⟩ := not_mem_seam_iff_exists.1 hs
    obtain rfl := sig_eq_of_mem_closure h.subset hq hj
    exact Or.inl (h.closure_inter_sigOpen ⟨hq, hj⟩)

/-- **J6 (`prop:J-pli-couture` (4)), signatures différentes.** Les adhérences de deux cellules
de signatures différentes ne se rencontrent que sur `K_κ`. Aucune connexité locale. -/
theorem closure_inter_closure_subset_seam (h : IsCellOf κ k C) (h' : IsCellOf κ k' C')
    (hne : k ≠ k') : closure C ∩ closure C' ⊆ seam κ := by
  rintro q ⟨hq, hq'⟩
  by_contra hs
  obtain ⟨j, hj⟩ := not_mem_seam_iff_exists.1 hs
  exact hne ((sig_eq_of_mem_closure h.subset hq hj).symm.trans
    (sig_eq_of_mem_closure h'.subset hq' hj))

/-- **J6, morceaux de frontière.** Les morceaux `S ∩ C` et `S ∩ C'` (par exemple `Σ_C`, `Σ_{C'}`)
issus de cellules de signatures différentes ne se raccordent qu'à travers leurs adhérences sur
`K_κ`. -/
theorem closure_respFront_pieces_subset_seam (S : Set X) (h : IsCellOf κ k C)
    (h' : IsCellOf κ k' C') (hne : k ≠ k') :
    closure (S ∩ C) ∩ closure (S ∩ C') ⊆ seam κ :=
  (inter_subset_inter (closure_mono inter_subset_right) (closure_mono inter_subset_right)).trans
    (closure_inter_closure_subset_seam h h' hne)

end IWS.AnnexJ
