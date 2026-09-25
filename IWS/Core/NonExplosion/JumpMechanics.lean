import IWS.Core.NonExplosion.MaxEnergyAndPressure

set_option linter.style.header false

namespace IWS

open MeasureTheory Set Filter Topology
open scoped Matrix NNReal RealInnerProductSpace

variable {N d : ℕ}

/-! ## Premier instant de saut

Formalise `annexe-existence-premier-saut` : sous l'hypothèse d'admissibilité initiale
`0 ≤ P_i(t0) ≤ Θ` pour tout `i`, deux cas sont possibles. Si aucune pression n'atteint jamais `Θ`
après `t0`, la solution continue se poursuit indéfiniment (rien à prouver — c'est le cas où
`jumpTimeSet` ci-dessous est vide). Sinon, l'instant
`t1 = inf{t≥t0 : max_i P_i(t)=Θ}` est bien défini : il est atteint (par continuité de chaque `P_i`,
donc fermeture de `jumpTimeSet`, combinée au fait que cet ensemble est minoré par `t0`) et au moins
un indice y réalise `P_i(t1)=Θ` (le maximum, sur un ensemble fini, est toujours atteint). -/

section FirstJumpTime

variable [NeZero N]

/-- Le maximum des pressions `P_i` à l'instant `t` (analogue scalaire de `Y` pour `H`/`V`). -/
noncomputable def PMax (z : ℝ → ContinuousState N d) (t : ℝ) : ℝ :=
  Finset.univ.sup' finUniv_nonempty (fun i => (z t).P i)

theorem le_PMax (z : ℝ → ContinuousState N d) (t : ℝ) (i : Fin N) :
    (z t).P i ≤ PMax z t :=
  Finset.le_sup' _ (Finset.mem_univ i)

/-- Le maximum d'un ensemble fini de pressions est atteint par au moins un indice. -/
theorem exists_eq_PMax (z : ℝ → ContinuousState N d) (t : ℝ) :
    ∃ i, (z t).P i = PMax z t := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' finUniv_nonempty (fun i => (z t).P i)
  exact ⟨i, hi.symm⟩

theorem continuous_PMax (z : ℝ → ContinuousState N d)
    (hzP : ∀ i, Continuous (fun s => (z s).P i)) :
    Continuous (fun t => PMax z t) :=
  Continuous.finset_sup'_apply finUniv_nonempty (fun i _ => hzP i)

/-- L'ensemble des instants postérieurs à `t0` où le maximum des pressions atteint le seuil `Θ`. -/
def jumpTimeSet (z : ℝ → ContinuousState N d) (t0 Θ : ℝ) : Set ℝ :=
  {t | t0 ≤ t ∧ PMax z t = Θ}

theorem isClosed_jumpTimeSet (z : ℝ → ContinuousState N d) (t0 Θ : ℝ)
    (hzP : ∀ i, Continuous (fun s => (z s).P i)) :
    IsClosed (jumpTimeSet z t0 Θ) := by
  have heq : jumpTimeSet z t0 Θ = Set.Ici t0 ∩ {t | PMax z t = Θ} := by
    ext t
    simp only [jumpTimeSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici]
  rw [heq]
  exact isClosed_Ici.inter (isClosed_eq (continuous_PMax z hzP) continuous_const)

theorem bddBelow_jumpTimeSet (z : ℝ → ContinuousState N d) (t0 Θ : ℝ) :
    BddBelow (jumpTimeSet z t0 Θ) :=
  ⟨t0, fun _ ht => ht.1⟩

/-- **Le premier instant de saut est bien défini** (Annexe A, `annexe-existence-premier-saut`) :
si au moins une pression atteint le seuil `Θ` après `t0` (`jumpTimeSet` non vide), l'instant
`t1 := inf(jumpTimeSet)` en est le plus petit élément — en particulier il est atteint. -/
theorem isLeast_firstJumpTime (z : ℝ → ContinuousState N d) (t0 Θ : ℝ)
    (hzP : ∀ i, Continuous (fun s => (z s).P i))
    (hne : (jumpTimeSet z t0 Θ).Nonempty) :
    IsLeast (jumpTimeSet z t0 Θ) (sInf (jumpTimeSet z t0 Θ)) :=
  (isClosed_jumpTimeSet z t0 Θ hzP).isLeast_csInf hne (bddBelow_jumpTimeSet z t0 Θ)

/-- Au premier instant de saut, au moins un indice réalise `P_i(t1) = Θ` — exactement l'énoncé du
.tex : « par continuité, ce temps est atteint et au moins un indice vérifie `P_i(t1)=Θ` ». -/
theorem exists_index_eq_Theta_at_firstJumpTime (z : ℝ → ContinuousState N d) (t0 Θ : ℝ)
    (hzP : ∀ i, Continuous (fun s => (z s).P i))
    (hne : (jumpTimeSet z t0 Θ).Nonempty) :
    ∃ i, (z (sInf (jumpTimeSet z t0 Θ))).P i = Θ := by
  have hmem := (isLeast_firstJumpTime z t0 Θ hzP hne).1
  obtain ⟨i, hi⟩ := exists_eq_PMax z (sInf (jumpTimeSet z t0 Θ))
  exact ⟨i, hi.trans hmem.2⟩

end FirstJumpTime

/-! ## Le saut est bien défini

Formalise `annexe-existence-saut-bien-defini` (Annexe A) et la règle précise de recâblage donnée
en `t1-recablage-conservatif` (Partie I) : à l'instant d'un saut, le nœud sélectionné est
`i* = min{i : P_i=Θ}` ; la similarité entre deux traces est `s(i,j)=⟨τ_i,τ_j⟩/(‖τ_i‖‖τ_j‖)` (et `0`
si l'une des deux traces est nulle) ; le saut retire les `m` arêtes reliant `i*` à ses voisins de
plus faible similarité et ajoute `m` arêtes vers ses non-voisins de plus forte similarité, les
égalités étant départagées par l'indice. Puisque `Graph N` est une pure abréviation pour
`SimpleGraph (Fin N)`, « le graphe reste simple et non orienté » est automatique dès que le graphe
recâblé est construit comme un terme `SimpleGraph` : il ne reste à établir que le déterminisme du
choix et la conservation du nombre d'arêtes. Construction en plusieurs étapes ; cette première
tranche couvre le nœud sélectionné `i*` et la similarité `s(i,j)`. -/

section JumpWellDefined

attribute [local instance] Classical.propDecidable

/-- La similarité cosinus entre deux traces (Annexe A / Partie I, `s(i,j)`), nulle si l'une des
deux traces est nulle. -/
noncomputable def traceSimilarity (z : ContinuousState N d) (i j : Fin N) : ℝ :=
  if z.tau i = 0 ∨ z.tau j = 0 then 0 else ⟪z.tau i, z.tau j⟫ / (‖z.tau i‖ * ‖z.tau j‖)

/-- Le nœud sélectionné au moment du saut : le plus petit indice atteignant le seuil `Θ`
(Annexe A : `i^* = min{i : P_i=Θ}`). -/
noncomputable def jumpNode (z : ContinuousState N d) (Θ : ℝ) (hne : ∃ i, z.P i = Θ) : Fin N :=
  (Finset.univ.filter (fun i => z.P i = Θ)).min'
    (by obtain ⟨i, hi⟩ := hne; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

/-- Le nœud sélectionné réalise bien `P_{i^*} = Θ`. -/
theorem jumpNode_eq_Theta (z : ContinuousState N d) (Θ : ℝ) (hne : ∃ i, z.P i = Θ) :
    z.P (jumpNode z Θ hne) = Θ := by
  have hne' : (Finset.univ.filter (fun i => z.P i = Θ)).Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have heq : jumpNode z Θ hne = (Finset.univ.filter (fun i => z.P i = Θ)).min' hne' := rfl
  rw [heq]
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun i => z.P i = Θ)) hne')).2

/-- `i^*` est bien le PLUS PETIT indice atteignant `Θ` (départage déterministe). -/
theorem jumpNode_le (z : ContinuousState N d) (Θ : ℝ) (hne : ∃ i, z.P i = Θ)
    (i : Fin N) (hi : z.P i = Θ) : jumpNode z Θ hne ≤ i := by
  have hne' : (Finset.univ.filter (fun i => z.P i = Θ)).Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have heq : jumpNode z Θ hne = (Finset.univ.filter (fun i => z.P i = Θ)).min' hne' := rfl
  rw [heq]
  exact Finset.min'_le (Finset.univ.filter (fun i => z.P i = Θ)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Le voisinage (fini) du nœud sélectionné dans le graphe courant (Annexe A : `N(i^*)`). -/
noncomputable def jumpNeighbors (G : Graph N) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => G.Adj i j)

theorem mem_jumpNeighbors (G : Graph N) (i j : Fin N) :
    j ∈ jumpNeighbors G i ↔ G.Adj i j := by
  unfold jumpNeighbors
  simp

/-- Les non-voisins de `i`, `i` exclu (Annexe A : `N^c(i^*)`). -/
noncomputable def jumpNonNeighbors (G : Graph N) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => j ≠ i ∧ ¬ G.Adj i j)

theorem mem_jumpNonNeighbors (G : Graph N) (i j : Fin N) :
    j ∈ jumpNonNeighbors G i ↔ j ≠ i ∧ ¬ G.Adj i j := by
  unfold jumpNonNeighbors
  simp

/-- `i` n'appartient pas à son propre voisinage (graphe simple, sans boucle). -/
theorem jumpNode_not_mem_jumpNeighbors (G : Graph N) (i : Fin N) : i ∉ jumpNeighbors G i := by
  rw [mem_jumpNeighbors]
  exact G.loopless.irrefl i

/-- `i` n'appartient pas à l'ensemble de ses propres non-voisins (exclu par construction). -/
theorem jumpNode_not_mem_jumpNonNeighbors (G : Graph N) (i : Fin N) :
    i ∉ jumpNonNeighbors G i := by
  rw [mem_jumpNonNeighbors]
  exact fun h => h.1 rfl

/-- Voisins et non-voisins de `i` sont disjoints. -/
theorem disjoint_jumpNeighbors_jumpNonNeighbors (G : Graph N) (i : Fin N) :
    Disjoint (jumpNeighbors G i) (jumpNonNeighbors G i) := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  rw [mem_jumpNeighbors] at hj
  rw [mem_jumpNonNeighbors] at hj'
  exact hj'.2 hj

/-- Le nombre d'arêtes modifiées lors d'un saut au nœud `i` (Annexe A / Partie I) :
`m = min(2, |N(i^*)|, |N^c(i^*)|)`. -/
noncomputable def jumpEdgeCount (G : Graph N) (i : Fin N) : ℕ :=
  min 2 (min (jumpNeighbors G i).card (jumpNonNeighbors G i).card)

theorem jumpEdgeCount_le_card_jumpNeighbors (G : Graph N) (i : Fin N) :
    jumpEdgeCount G i ≤ (jumpNeighbors G i).card :=
  le_trans (min_le_right _ _) (min_le_left _ _)

theorem jumpEdgeCount_le_card_jumpNonNeighbors (G : Graph N) (i : Fin N) :
    jumpEdgeCount G i ≤ (jumpNonNeighbors G i).card :=
  le_trans (min_le_right _ _) (min_le_right _ _)

theorem jumpEdgeCount_le_two (G : Graph N) (i : Fin N) : jumpEdgeCount G i ≤ 2 :=
  min_le_left _ _

/-- Clé de tri : similarité à `i` (ordre croissant), puis indice `j` (ordre croissant) comme
départage — exactement la règle du .tex : « les égalités de similarité sont départagées par
l'indice ». -/
private noncomputable def simRank (z : ContinuousState N d) (i j : Fin N) : Lex (ℝ × Fin N) :=
  toLex (traceSimilarity z i j, j)

private theorem simRank_injective (z : ContinuousState N d) (i : Fin N) :
    Function.Injective (simRank z i) := by
  intro j k h
  have h' : (traceSimilarity z i j, j) = (traceSimilarity z i k, k) := h
  exact congrArg Prod.snd h'

/-- Ordre total AUXILIAIRE sur `Fin N`, tiré en arrière de l'ordre lexicographique
`(similarité à i, indice)` le long de `simRank z i` (injective, donc l'ordre obtenu est bien
total). Volontairement un simple `def`, PAS une `instance` globale : il ne doit remplacer nulle
part l'ordre standard de `Fin N` utilisé ailleurs dans ce fichier — il n'est activé que localement,
via `letI`, au moment du tri. -/
@[instance_reducible]
private noncomputable def simOrder (z : ContinuousState N d) (i : Fin N) : LinearOrder (Fin N) :=
  LinearOrder.lift' (simRank z i) (simRank_injective z i)

/-- Les `m` voisins de `i` de plus faible similarité (Annexe A / Partie I : « les arêtes reliant
`i^*` aux voisins de plus faible similarité ») — retirés lors du saut. -/
noncomputable def jumpRemovedNodes (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    Finset (Fin N) := by
  let _ := simOrder z i
  exact (((jumpNeighbors G i).sort (· ≤ ·)).take (jumpEdgeCount G i)).toFinset

/-- Les `m` non-voisins de `i` de plus forte similarité (Annexe A / Partie I : « les non-voisins de
plus forte similarité ») — ajoutés lors du saut. -/
noncomputable def jumpAddedNodes (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    Finset (Fin N) := by
  letI := simOrder z i
  exact ((((jumpNonNeighbors G i).sort (· ≤ ·)).reverse).take (jumpEdgeCount G i)).toFinset

theorem card_jumpRemovedNodes (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    (jumpRemovedNodes G z i).card = jumpEdgeCount G i := by
  unfold jumpRemovedNodes
  let := simOrder z i
  have hnodup : (((jumpNeighbors G i).sort (· ≤ ·)).take (jumpEdgeCount G i)).Nodup :=
    List.Nodup.sublist (List.take_sublist _ _) (Finset.sort_nodup _ _)
  rw [List.toFinset_card_of_nodup hnodup, List.length_take, Finset.length_sort]
  exact min_eq_left (jumpEdgeCount_le_card_jumpNeighbors G i)

theorem card_jumpAddedNodes (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    (jumpAddedNodes G z i).card = jumpEdgeCount G i := by
  unfold jumpAddedNodes
  let := simOrder z i
  have hnodup :
      ((((jumpNonNeighbors G i).sort (· ≤ ·)).reverse).take (jumpEdgeCount G i)).Nodup :=
    List.Nodup.sublist (List.take_sublist _ _) (List.nodup_reverse.mpr (Finset.sort_nodup _ _))
  rw [List.toFinset_card_of_nodup hnodup, List.length_take, List.length_reverse,
    Finset.length_sort]
  exact min_eq_left (jumpEdgeCount_le_card_jumpNonNeighbors G i)

theorem jumpRemovedNodes_subset (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    jumpRemovedNodes G z i ⊆ jumpNeighbors G i := by
  unfold jumpRemovedNodes
  let := simOrder z i
  intro j hj
  rw [List.mem_toFinset] at hj
  have hj' : j ∈ (jumpNeighbors G i).sort (· ≤ ·) := List.take_subset _ _ hj
  rwa [Finset.mem_sort] at hj'

theorem jumpAddedNodes_subset (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    jumpAddedNodes G z i ⊆ jumpNonNeighbors G i := by
  unfold jumpAddedNodes
  let := simOrder z i
  intro j hj
  rw [List.mem_toFinset] at hj
  have hj' : j ∈ ((jumpNonNeighbors G i).sort (· ≤ ·)).reverse := List.take_subset _ _ hj
  rw [List.mem_reverse] at hj'
  rwa [Finset.mem_sort] at hj'

/-- `i` n'est jamais retiré de son propre voisinage par erreur (il n'y était pas). -/
theorem jumpNode_not_mem_jumpRemovedNodes (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    i ∉ jumpRemovedNodes G z i :=
  fun h => jumpNode_not_mem_jumpNeighbors G i (jumpRemovedNodes_subset G z i h)

/-- `i` ne s'ajoute jamais lui-même. -/
theorem jumpNode_not_mem_jumpAddedNodes (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    i ∉ jumpAddedNodes G z i :=
  fun h => jumpNode_not_mem_jumpNonNeighbors G i (jumpAddedNodes_subset G z i h)

/-- Les nœuds retirés et les nœuds ajoutés sont disjoints (l'un provient des voisins, l'autre des
non-voisins). -/
theorem disjoint_jumpRemovedNodes_jumpAddedNodes (G : Graph N) (z : ContinuousState N d)
    (i : Fin N) : Disjoint (jumpRemovedNodes G z i) (jumpAddedNodes G z i) := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  have h1 := jumpRemovedNodes_subset G z i hj
  have h2 := jumpAddedNodes_subset G z i hj'
  exact (Finset.disjoint_left.mp (disjoint_jumpNeighbors_jumpNonNeighbors G i)) h1 h2

/-- Les arêtes retirées lors du saut (paires non ordonnées `{i^*, j}` pour `j` voisin de plus
faible similarité). -/
noncomputable def jumpRemovedEdges (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    Finset (Sym2 (Fin N)) :=
  (jumpRemovedNodes G z i).image (fun j => s(i, j))

/-- Les arêtes ajoutées lors du saut (paires non ordonnées `{i^*, j}` pour `j` non-voisin de plus
forte similarité). -/
noncomputable def jumpAddedEdges (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    Finset (Sym2 (Fin N)) :=
  (jumpAddedNodes G z i).image (fun j => s(i, j))

/-- `j ↦ s(i,j)` est injective sur tout ensemble de nœuds `≠ i` (nécessaire pour que retirer/ajouter
`m` nœuds retire/ajoute bien `m` arêtes, sans collision). -/
private theorem injOn_mkSym2_of_ne {i : Fin N} {s : Finset (Fin N)} (hs : ∀ j ∈ s, j ≠ i) :
    Set.InjOn (fun j => (s(i, j) : Sym2 (Fin N))) (↑s) := by
  intro j hj k hk hjk
  rw [Finset.mem_coe] at hj hk
  rw [Sym2.eq_iff] at hjk
  rcases hjk with ⟨-, h⟩ | ⟨hik, -⟩
  · exact h
  · exact absurd hik.symm (hs k hk)

theorem card_jumpRemovedEdges (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    (jumpRemovedEdges G z i).card = jumpEdgeCount G i := by
  unfold jumpRemovedEdges
  have hinj : Set.InjOn (fun j => (s(i, j) : Sym2 (Fin N))) (↑(jumpRemovedNodes G z i)) := by
    apply injOn_mkSym2_of_ne
    intro j hj hij
    subst j
    exact jumpNode_not_mem_jumpNeighbors G i (jumpRemovedNodes_subset G z i hj)
  rw [Finset.card_image_of_injOn hinj]
  exact card_jumpRemovedNodes G z i

theorem card_jumpAddedEdges (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    (jumpAddedEdges G z i).card = jumpEdgeCount G i := by
  unfold jumpAddedEdges
  have hinj : Set.InjOn (fun j => (s(i, j) : Sym2 (Fin N))) (↑(jumpAddedNodes G z i)) := by
    apply injOn_mkSym2_of_ne
    intro j hj hij
    subst j
    exact jumpNode_not_mem_jumpNonNeighbors G i (jumpAddedNodes_subset G z i hj)
  rw [Finset.card_image_of_injOn hinj]
  exact card_jumpAddedNodes G z i

theorem jumpRemovedEdges_subset_edgeFinset (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    jumpRemovedEdges G z i ⊆ G.edgeFinset := by
  unfold jumpRemovedEdges
  intro e he
  rw [Finset.mem_image] at he
  obtain ⟨j, hj, rfl⟩ := he
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact (mem_jumpNeighbors G i j).mp (jumpRemovedNodes_subset G z i hj)

theorem jumpAddedEdges_disjoint_edgeFinset (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    Disjoint (jumpAddedEdges G z i) G.edgeFinset := by
  rw [Finset.disjoint_left]
  intro e he he'
  unfold jumpAddedEdges at he
  rw [Finset.mem_image] at he
  obtain ⟨j, hj, rfl⟩ := he
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
  exact ((mem_jumpNonNeighbors G i j).mp (jumpAddedNodes_subset G z i hj)).2 he'

theorem not_isDiag_of_mem_jumpAddedEdges (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    ∀ e ∈ jumpAddedEdges G z i, ¬ e.IsDiag := by
  unfold jumpAddedEdges
  intro e he
  rw [Finset.mem_image] at he
  obtain ⟨j, hj, rfl⟩ := he
  rw [Sym2.mk_isDiag_iff]
  exact fun h => ((mem_jumpNonNeighbors G i j).mp (jumpAddedNodes_subset G z i hj)).1 h.symm

/-- **Le graphe recâblé après le saut** (Annexe A / Partie I) : `i^*` et ses voisins de plus
faible similarité perdent leur arête, `i^*` et ses non-voisins de plus forte similarité en
gagnent une. Puisque c'est un terme `SimpleGraph`, la simplicité et la non-orientation sont
AUTOMATIQUES (garanties par le type) — seule la conservation du nombre d'arêtes reste à établir
(`card_edgeFinset_rewiredGraph` ci-dessous). -/
noncomputable def rewiredGraph (G : Graph N) (z : ContinuousState N d) (i : Fin N) : Graph N :=
  (G.deleteEdges ↑(jumpRemovedEdges G z i)) ⊔ SimpleGraph.fromEdgeSet ↑(jumpAddedEdges G z i)

private theorem deleteEdges_adj (G : Graph N) (s : Set (Sym2 (Fin N))) (v w : Fin N) :
    (G.deleteEdges s).Adj v w ↔ G.Adj v w ∧ s(v, w) ∉ s := by
  unfold SimpleGraph.deleteEdges
  rw [SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨hadj, hn⟩
    exact ⟨hadj, fun hs => hn ⟨hs, G.ne_of_adj hadj⟩⟩
  · rintro ⟨hadj, hn⟩
    exact ⟨hadj, fun ⟨hs, _⟩ => hn hs⟩

theorem rewiredGraph_adj (G : Graph N) (z : ContinuousState N d) (i : Fin N) (v w : Fin N) :
    (rewiredGraph G z i).Adj v w ↔
      (G.Adj v w ∧ s(v, w) ∉ (jumpRemovedEdges G z i : Set (Sym2 (Fin N)))) ∨
        (s(v, w) ∈ (jumpAddedEdges G z i : Set (Sym2 (Fin N))) ∧ v ≠ w) := by
  unfold rewiredGraph
  rw [SimpleGraph.sup_adj, deleteEdges_adj, SimpleGraph.fromEdgeSet_adj]

/-- Les arêtes de `rewiredGraph` sont exactement celles de `G` privées des arêtes retirées, plus
les arêtes ajoutées. -/
theorem edgeFinset_rewiredGraph (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    (rewiredGraph G z i).edgeFinset =
      (G.edgeFinset \ jumpRemovedEdges G z i) ∪ jumpAddedEdges G z i := by
  ext e
  refine Sym2.ind (fun v w => ?_) e
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, rewiredGraph_adj,
    Finset.mem_union, Finset.mem_sdiff, Finset.mem_coe]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h1
  · rintro (⟨h1, h2⟩ | h1)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, fun h => not_isDiag_of_mem_jumpAddedEdges G z i _ h1
        (Sym2.mk_isDiag_iff.mpr h)⟩

/-- **Conservation du nombre d'arêtes** (Annexe A / Partie I) : le saut retire `m` arêtes et en
ajoute `m`, donc `rewiredGraph` a exactement le même nombre d'arêtes que `G`. Avec le fait — automa-
tique, car `rewiredGraph` est un terme `SimpleGraph` — que le graphe reste simple et non orienté,
ceci établit exactement l'énoncé encadré du .tex : « le graphe reste simple, non orienté et
conserve son nombre d'arêtes ». -/
theorem card_edgeFinset_rewiredGraph (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    (rewiredGraph G z i).edgeFinset.card = G.edgeFinset.card := by
  rw [edgeFinset_rewiredGraph]
  have hsub : jumpRemovedEdges G z i ⊆ G.edgeFinset := jumpRemovedEdges_subset_edgeFinset G z i
  have hdisj : Disjoint (G.edgeFinset \ jumpRemovedEdges G z i) (jumpAddedEdges G z i) := by
    rw [Finset.disjoint_left]
    intro e he he'
    exact (Finset.disjoint_left.mp (jumpAddedEdges_disjoint_edgeFinset G z i) he'
      (Finset.mem_sdiff.mp he).1)
  have hinter : jumpRemovedEdges G z i ∩ G.edgeFinset = jumpRemovedEdges G z i :=
    Finset.inter_eq_left.mpr hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff, hinter, card_jumpRemovedEdges,
    card_jumpAddedEdges]
  have hm_le : jumpEdgeCount G i ≤ G.edgeFinset.card := by
    rw [← card_jumpRemovedEdges G z i]
    exact Finset.card_le_card hsub
  omega

end JumpWellDefined

/-! ## Événements simultanés

Formalise `annexe-existence-evenements-simultanes` (Annexe A) : plusieurs pressions peuvent
atteindre `Θ` au même instant, auquel cas les sauts élémentaires sont appliqués successivement
sans faire avancer le temps continu (`t1-evenements-simultanes`, Partie I). Après le saut du nœud
sélectionné `i* = jumpNode z Θ h`, `P_{i^\ast}^+=r_P\Theta<\Theta` tandis que les pressions des
autres nœuds sont inchangées : le nœud sélectionné sort donc de l'ensemble des indices au seuil et
aucun nouvel indice n'y entre. En itérant ce saut élémentaire par récursion structurelle sur `ℕ`
(`cascadeState`, qui s'arrête dès que l'ensemble au seuil est vide), ce cardinal décroît
strictement à chaque étape tant que l'ensemble est non vide, d'où la borne encadrée du .tex : au
plus `N` sauts dans une cascade instantanée (`thresholdSet_cascadeState_eq_empty_of_le_N`). -/

section SimultaneousEvents

attribute [local instance] Classical.propDecidable

/-- **L'ensemble des indices au seuil** : les nœuds dont la pression vaut exactement `Θ`. -/
noncomputable def thresholdSet (z : ContinuousState N d) (Θ : ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => z.P i = Θ)

theorem mem_thresholdSet (z : ContinuousState N d) (Θ : ℝ) (i : Fin N) :
    i ∈ thresholdSet z Θ ↔ z.P i = Θ := by
  unfold thresholdSet
  simp

theorem thresholdSet_nonempty_iff (z : ContinuousState N d) (Θ : ℝ) :
    (thresholdSet z Θ).Nonempty ↔ ∃ i, z.P i = Θ := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (mem_thresholdSet z Θ i).mp hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (mem_thresholdSet z Θ i).mpr hi⟩

theorem card_thresholdSet_le (z : ContinuousState N d) (Θ : ℝ) :
    (thresholdSet z Θ).card ≤ N := by
  have h := Finset.card_le_univ (thresholdSet z Θ)
  simpa only [Fintype.card_fin] using h

theorem jumpNode_mem_thresholdSet (z : ContinuousState N d) (Θ : ℝ) (h : ∃ i, z.P i = Θ) :
    jumpNode z Θ h ∈ thresholdSet z Θ :=
  (mem_thresholdSet z Θ (jumpNode z Θ h)).mpr (jumpNode_eq_Theta z Θ h)

/-- **Saut élémentaire de pression** (`P_{i^\ast}^+=r_P\Theta`,
`annexe-existence-saut-bien-defini`) : si un indice est au seuil, le nœud sélectionné
`jumpNode z Θ h` voit sa pression remplacée par `r_P Θ` tandis que les pressions des autres nœuds
sont inchangées. Si aucun indice n'est au seuil, l'état est laissé inchangé (convention de
stabilisation utilisée par `cascadeState`). -/
noncomputable def jumpStep (z : ContinuousState N d) (Θ rP : ℝ) : ContinuousState N d :=
  if h : ∃ i, z.P i = Θ then
    { z with P := fun i => if i = jumpNode z Θ h then rP * Θ else z.P i }
  else z

theorem jumpStep_eq_of_exists (z : ContinuousState N d) (Θ rP : ℝ) (h : ∃ i, z.P i = Θ) :
    jumpStep z Θ rP
      = { z with P := fun i => if i = jumpNode z Θ h then rP * Θ else z.P i } := by
  unfold jumpStep
  rw [dif_pos h]

theorem jumpStep_eq_self_of_not_exists (z : ContinuousState N d) (Θ rP : ℝ)
    (h : ¬ ∃ i, z.P i = Θ) :
    jumpStep z Θ rP = z := by
  unfold jumpStep
  rw [dif_neg h]

theorem jumpStep_P_jumpNode (z : ContinuousState N d) (Θ rP : ℝ) (h : ∃ i, z.P i = Θ) :
    (jumpStep z Θ rP).P (jumpNode z Θ h) = rP * Θ := by
  rw [jumpStep_eq_of_exists z Θ rP h]
  show (if jumpNode z Θ h = jumpNode z Θ h then rP * Θ else z.P (jumpNode z Θ h)) = rP * Θ
  rw [if_pos rfl]

theorem jumpStep_P_eq_self (z : ContinuousState N d) (Θ rP : ℝ) (h : ∃ i, z.P i = Θ)
    (j : Fin N) (hj : j ≠ jumpNode z Θ h) :
    (jumpStep z Θ rP).P j = z.P j := by
  rw [jumpStep_eq_of_exists z Θ rP h]
  show (if j = jumpNode z Θ h then rP * Θ else z.P j) = z.P j
  rw [if_neg hj]

/-- **`P_{i^\ast}^+=r_P\Theta<\Theta`.** Nécessite `Θ>0` (le seuil est strictement positif) et
`r_P<1`, conformément à l'hypothèse `0≤r_P,r_V<1` du .tex. -/
theorem jumpStep_P_jumpNode_lt {Θ rP : ℝ} (hΘ : 0 < Θ) (hrP : rP < 1)
    (z : ContinuousState N d) (h : ∃ i, z.P i = Θ) :
    (jumpStep z Θ rP).P (jumpNode z Θ h) < Θ := by
  rw [jumpStep_P_jumpNode z Θ rP h]
  have hlt : rP * Θ < 1 * Θ := mul_lt_mul_of_pos_right hrP hΘ
  rwa [one_mul] at hlt

/-- **Le nœud sélectionné sort de l'ensemble au seuil, et aucun nouvel indice n'y entre.**
Traduction exacte du .tex : « le nœud sélectionné sort donc de l'ensemble des indices au seuil,
tandis qu'aucun nouvel indice n'y entre sans écoulement du temps ». -/
theorem thresholdSet_jumpStep {Θ rP : ℝ} (hΘ : 0 < Θ) (hrP : rP < 1)
    (z : ContinuousState N d) (h : ∃ i, z.P i = Θ) :
    thresholdSet (jumpStep z Θ rP) Θ = (thresholdSet z Θ).erase (jumpNode z Θ h) := by
  ext i
  rw [mem_thresholdSet, Finset.mem_erase, mem_thresholdSet]
  by_cases hij : i = jumpNode z Θ h
  · subst hij
    have hlt := jumpStep_P_jumpNode_lt hΘ hrP z h
    constructor
    · intro hi
      exact absurd hi (ne_of_lt hlt)
    · intro hi
      exact absurd rfl hi.1
  · have heq := jumpStep_P_eq_self z Θ rP h i hij
    rw [heq]
    constructor
    · intro hi
      exact ⟨hij, hi⟩
    · intro hi
      exact hi.2

/-- Le cardinal de l'ensemble au seuil baisse d'exactement `1` à chaque saut élémentaire. -/
theorem card_thresholdSet_jumpStep {Θ rP : ℝ} (hΘ : 0 < Θ) (hrP : rP < 1)
    (z : ContinuousState N d) (h : ∃ i, z.P i = Θ) :
    (thresholdSet (jumpStep z Θ rP) Θ).card = (thresholdSet z Θ).card - 1 := by
  rw [thresholdSet_jumpStep hΘ hrP z h,
    Finset.card_erase_of_mem (jumpNode_mem_thresholdSet z Θ h)]

/-- **Cascade instantanée** : itération du saut élémentaire par récursion structurelle sur `ℕ`, à
temps continu fixé. La récursion s'arrête d'elle-même dès que l'ensemble au seuil est vide
(`jumpStep_eq_self_of_not_exists`), ce qui traduit « les sauts sont appliqués successivement sans
faire avancer le temps continu » : `cascadeState z Θ rP k` est l'état obtenu après `k` sauts
élémentaires (ou moins, si la cascade s'est arrêtée avant). -/
noncomputable def cascadeState (z : ContinuousState N d) (Θ rP : ℝ) : ℕ → ContinuousState N d
  | 0 => z
  | (k + 1) => jumpStep (cascadeState z Θ rP k) Θ rP

theorem cascadeState_succ (z : ContinuousState N d) (Θ rP : ℝ) (k : ℕ) :
    cascadeState z Θ rP (k + 1) = jumpStep (cascadeState z Θ rP k) Θ rP := rfl

/-- **Décroissance du cardinal le long de la cascade** : après `k` sauts élémentaires, il reste au
plus `card(ensemble au seuil initial) - k` indices au seuil. -/
theorem card_thresholdSet_cascadeState_le {Θ rP : ℝ} (hΘ : 0 < Θ) (hrP : rP < 1)
    (z : ContinuousState N d) (k : ℕ) :
    (thresholdSet (cascadeState z Θ rP k) Θ).card ≤ (thresholdSet z Θ).card - k := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    by_cases hnm : (thresholdSet (cascadeState z Θ rP k) Θ).Nonempty
    · have hex : ∃ i, (cascadeState z Θ rP k).P i = Θ :=
        (thresholdSet_nonempty_iff (cascadeState z Θ rP k) Θ).mp hnm
      rw [cascadeState_succ, card_thresholdSet_jumpStep hΘ hrP (cascadeState z Θ rP k) hex]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hnm
      have hnex : ¬ ∃ i, (cascadeState z Θ rP k).P i = Θ := by
        rintro ⟨i, hi⟩
        have hmem : i ∈ thresholdSet (cascadeState z Θ rP k) Θ :=
          (mem_thresholdSet _ Θ i).mpr hi
        rw [hnm] at hmem
        exact absurd hmem (Finset.notMem_empty i)
      have heq : cascadeState z Θ rP (k + 1) = cascadeState z Θ rP k := by
        rw [cascadeState_succ,
          jumpStep_eq_self_of_not_exists (cascadeState z Θ rP k) Θ rP hnex]
      rw [heq, hnm, Finset.card_empty]
      exact Nat.zero_le _

/-- **Une cascade instantanée compte au plus `card(ensemble au seuil initial)` sauts** : dès que
`k` atteint ce cardinal, l'ensemble au seuil est vide et la cascade est stabilisée. -/
theorem thresholdSet_cascadeState_eq_empty_of_le {Θ rP : ℝ} (hΘ : 0 < Θ) (hrP : rP < 1)
    (z : ContinuousState N d) {k : ℕ} (hk : (thresholdSet z Θ).card ≤ k) :
    thresholdSet (cascadeState z Θ rP k) Θ = ∅ := by
  have hle := card_thresholdSet_cascadeState_le hΘ hrP z k
  have hzero : (thresholdSet (cascadeState z Θ rP k) Θ).card = 0 := by omega
  exact Finset.card_eq_zero.mp hzero

/-- **Il y a au plus `N` sauts dans une cascade instantanée** (`annexe-existence-evenements-
simultanes`, énoncé encadré du .tex) : dès que `k ≥ N`, la cascade issue de `z` à seuil `Θ` avec
taux de relaxation `r_P` est stabilisée. -/
theorem thresholdSet_cascadeState_eq_empty_of_le_N {Θ rP : ℝ} (hΘ : 0 < Θ) (hrP : rP < 1)
    (z : ContinuousState N d) {k : ℕ} (hk : N ≤ k) :
    thresholdSet (cascadeState z Θ rP k) Θ = ∅ :=
  thresholdSet_cascadeState_eq_empty_of_le hΘ hrP z (le_trans (card_thresholdSet_le z Θ) hk)

end SimultaneousEvents

/-! ## Borne sur un horizon fini malgré les sauts (ingrédient local)

Formalise l'ingrédient local de `annexe-existence-borne-horizon-fini` (Annexe A) : « lors d'un
saut, `H^+=H^-`, et `‖V_{i^\ast}^+‖_2=r_V‖V_{i^\ast}^-‖_2\leq\|V_{i^\ast}^-\|_2`. La quantité
`Y=\max_i(\|H_i\|_2+\|V_i\|_2)` ne peut donc pas augmenter lors d'un saut. » Conformément à ce qui
a été décidé pour « Événements simultanés », cette section ne couvre que ce lemme local
(`stateY_jumpStepV_le`) : la borne complète `Y(t,j)\leq(Y(0,0)+B)e^T-B=:R_T` sur toute une
exécution hybride sera assemblée à la section finale « Existence et unicité de l'exécution
hybride », une fois la structure d'exécution hybride elle-même formalisée. -/

section JumpEnergyMonotone

attribute [local instance] Classical.propDecidable
variable [NeZero N]

/-- **Analogue ponctuel de `Y`** pour un état isolé (et non une trajectoire) :
`stateY z = max_i(‖H_i‖+‖V_i‖)`. Permet d'énoncer la monotonie du saut sans construire de
trajectoire ad hoc ; `Y_eq_stateY` relie les deux. -/
noncomputable def stateY (z : ContinuousState N d) : ℝ :=
  Finset.univ.sup' finUniv_nonempty (fun i => ‖z.H i‖ + ‖z.V i‖)

theorem le_stateY (z : ContinuousState N d) (i : Fin N) :
    ‖z.H i‖ + ‖z.V i‖ ≤ stateY z := by
  show ‖z.H i‖ + ‖z.V i‖ ≤ Finset.univ.sup' finUniv_nonempty (fun i => ‖z.H i‖ + ‖z.V i‖)
  exact Finset.le_sup' (fun i => ‖z.H i‖ + ‖z.V i‖) (Finset.mem_univ i)

theorem exists_eq_stateY (z : ContinuousState N d) :
    ∃ i, ‖z.H i‖ + ‖z.V i‖ = stateY z := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' finUniv_nonempty (fun i => ‖z.H i‖ + ‖z.V i‖)
  exact ⟨i, hi.symm⟩

theorem Y_eq_stateY (z : ℝ → ContinuousState N d) (t : ℝ) : Y z t = stateY (z t) := rfl

/-- **Saut élémentaire de vitesse** (`V_{i^\ast}^+=r_V V_{i^\ast}^-`,
`annexe-existence-borne-horizon-fini`) : mise à jour de `V` au saut, sur le même modèle que
`jumpStep` pour `P` (§ « Événements simultanés »). Le saut physique réel combine les deux
simultanément ; ils sont formalisés séparément ici car ils portent sur des composantes
indépendantes de `ContinuousState`, ce qui suffit pour l'énoncé de monotonie de `Y` visé par cette
section (qui ne dépend que de `H` et `V`). -/
noncomputable def jumpStepV (z : ContinuousState N d) (Θ rV : ℝ) : ContinuousState N d :=
  if h : ∃ i, z.P i = Θ then
    { z with V := fun i => if i = jumpNode z Θ h then rV • z.V i else z.V i }
  else z

omit [NeZero N] in
theorem jumpStepV_eq_of_exists (z : ContinuousState N d) (Θ rV : ℝ) (h : ∃ i, z.P i = Θ) :
    jumpStepV z Θ rV
      = { z with V := fun i => if i = jumpNode z Θ h then rV • z.V i else z.V i } := by
  unfold jumpStepV
  rw [dif_pos h]

omit [NeZero N] in
theorem jumpStepV_eq_self_of_not_exists (z : ContinuousState N d) (Θ rV : ℝ)
    (h : ¬ ∃ i, z.P i = Θ) :
    jumpStepV z Θ rV = z := by
  unfold jumpStepV
  rw [dif_neg h]

omit [NeZero N] in
/-- **`H^+=H^-`** : le saut de vitesse ne modifie pas `H`. -/
theorem jumpStepV_H (z : ContinuousState N d) (Θ rV : ℝ) (h : ∃ i, z.P i = Θ) (i : Fin N) :
    (jumpStepV z Θ rV).H i = z.H i := by
  rw [jumpStepV_eq_of_exists z Θ rV h]

omit [NeZero N] in
theorem jumpStepV_V_jumpNode (z : ContinuousState N d) (Θ rV : ℝ) (h : ∃ i, z.P i = Θ) :
    (jumpStepV z Θ rV).V (jumpNode z Θ h) = rV • z.V (jumpNode z Θ h) := by
  rw [jumpStepV_eq_of_exists z Θ rV h]
  show (if jumpNode z Θ h = jumpNode z Θ h then rV • z.V (jumpNode z Θ h)
      else z.V (jumpNode z Θ h)) = rV • z.V (jumpNode z Θ h)
  rw [if_pos rfl]

omit [NeZero N] in
theorem jumpStepV_V_eq_self (z : ContinuousState N d) (Θ rV : ℝ) (h : ∃ i, z.P i = Θ)
    (j : Fin N) (hj : j ≠ jumpNode z Θ h) :
    (jumpStepV z Θ rV).V j = z.V j := by
  rw [jumpStepV_eq_of_exists z Θ rV h]
  show (if j = jumpNode z Θ h then rV • z.V j else z.V j) = z.V j
  rw [if_neg hj]

omit [NeZero N] in
/-- **`‖V_{i^\ast}^+‖\leq\|V_{i^\ast}^-\|`.** Nécessite `0\leq r_V\leq1`, conformément à
l'hypothèse `0\leq r_V<1` du .tex (`\leq` suffit ici, `<` n'est pas nécessaire). -/
theorem norm_jumpStepV_V_jumpNode_le (z : ContinuousState N d) (Θ rV : ℝ) (h : ∃ i, z.P i = Θ)
    (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1) :
    ‖(jumpStepV z Θ rV).V (jumpNode z Θ h)‖ ≤ ‖z.V (jumpNode z Θ h)‖ := by
  rw [jumpStepV_V_jumpNode z Θ rV h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hrV0]
  calc rV * ‖z.V (jumpNode z Θ h)‖
      ≤ 1 * ‖z.V (jumpNode z Θ h)‖ := mul_le_mul_of_nonneg_right hrV1 (norm_nonneg _)
    _ = ‖z.V (jumpNode z Θ h)‖ := one_mul _

/-- **Le saut ne peut pas augmenter `Y`** (Annexe A, `annexe-existence-borne-horizon-fini`) :
traduction exacte de « lors d'un saut, `H^+=H^-` et `‖V_{i^\ast}^+‖\leq\|V_{i^\ast}^-\|` [...] la
quantité `Y` ne peut donc pas augmenter lors d'un saut ». -/
theorem stateY_jumpStepV_le (z : ContinuousState N d) (Θ rV : ℝ) (h : ∃ i, z.P i = Θ)
    (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1) :
    stateY (jumpStepV z Θ rV) ≤ stateY z := by
  obtain ⟨i, hi⟩ := exists_eq_stateY (jumpStepV z Θ rV)
  rw [← hi, jumpStepV_H z Θ rV h i]
  by_cases hij : i = jumpNode z Θ h
  · subst hij
    have hle := norm_jumpStepV_V_jumpNode_le z Θ rV h hrV0 hrV1
    have hle2 := le_stateY z (jumpNode z Θ h)
    linarith
  · rw [jumpStepV_V_eq_self z Θ rV h i hij]
    exact le_stateY z i

end JumpEnergyMonotone

/-! ## Absence d'accumulation de sauts en temps fini (ingrédient local)

Formalise l'ingrédient calculatoire de `annexe-existence-non-zenon` (Annexe A) : après un saut,
`P_i^+=r_P\Theta`; si sa dérivée à droite reste bornée par une constante `K>0` pendant au moins
`\delta_T=(1-r_P)\Theta/K` de temps continu à partir de `t_0`, il faut au moins `\delta_T` de
temps continu avant de pouvoir revenir à `\Theta`. Comme convenu, cette section ne formalise que
ce fait de calcul pur — un énoncé sur une fonction `f:\R\to\R` quelconque munie d'une borne sur
sa dérivée, indépendant de toute structure d'exécution hybride, qui n'existe pas encore dans le
développement.
Le comptage global sur `[0,T]` (`N(1+T/\delta_T)` sauts au maximum) attend la section d'assemblage
finale, où `f` sera instanciée sur la vraie trajectoire `P_i` munie de sa borne
`K_T=\kappa_1R_T+\kappa_2R_T`. -/

section AntiZenoDelay

/-- **`\delta_T=(1-r_P)\Theta/K>0`.** -/
theorem deltaT_pos {Θ rP K : ℝ} (hΘ : 0 < Θ) (hrP1 : rP < 1) (hK : 0 < K) :
    0 < (1 - rP) * Θ / K :=
  div_pos (mul_pos (by linarith) hΘ) hK

/-- **Délai minimal avant un nouveau franchissement du seuil** (Annexe A,
`annexe-existence-non-zenon`) : si `f` (destinée à représenter `P_i`) part de `r_P\Theta` en `t_0`
et que sa dérivée à droite reste bornée par `K` pendant `\delta_T` de temps continu à partir de
`t_0`, alors `f` reste strictement en dessous de `\Theta` sur tout cet intervalle. Traduction
directe de « pour atteindre
à nouveau `\Theta`, il doit gagner au moins `(1-r_P)\Theta` [...] le temps continu séparant deux
sauts successifs du même nœud est donc au moins `\delta_T` ». S'appuie sur le théorème de
comparaison de mathlib `image_le_of_deriv_right_le_deriv_boundary`
(`Analysis/Calculus/MeanValue.lean`), appliqué à la fonction affine majorante
`B(x)=r_P\Theta+K(x-t_0)`. -/
theorem lt_Theta_of_hasDerivWithinAt_le {Θ rP K : ℝ} (hΘ : 0 < Θ) (hrP1 : rP < 1) (hK : 0 < K)
    (t0 : ℝ) (f f' : ℝ → ℝ)
    (hcont : ContinuousOn f (Icc t0 (t0 + (1 - rP) * Θ / K)))
    (hderiv : ∀ x ∈ Ico t0 (t0 + (1 - rP) * Θ / K), HasDerivWithinAt f (f' x) (Ici x) x)
    (hbound : ∀ x ∈ Ico t0 (t0 + (1 - rP) * Θ / K), f' x ≤ K)
    (hf0 : f t0 = rP * Θ) :
    ∀ t ∈ Ico t0 (t0 + (1 - rP) * Θ / K), f t < Θ := by
  set B : ℝ → ℝ := fun x => (rP * Θ - K * t0) + K * x with hBdef
  have hBderiv : ∀ x, HasDerivAt B K x := by
    intro x
    show HasDerivAt (fun y => (rP * Θ - K * t0) + K * y) K x
    have h1 : HasDerivAt (fun y : ℝ => K * y) K x := by
      simpa using (hasDerivAt_id x).const_mul K
    simpa using h1.const_add (rP * Θ - K * t0)
  have hBcont : ContinuousOn B (Icc t0 (t0 + (1 - rP) * Θ / K)) :=
    fun x _ => (hBderiv x).continuousAt.continuousWithinAt
  have hBderivWithin : ∀ x ∈ Ico t0 (t0 + (1 - rP) * Θ / K), HasDerivWithinAt B K (Ici x) x :=
    fun x _ => (hBderiv x).hasDerivWithinAt
  have hBt0 : B t0 = rP * Θ := by
    show (rP * Θ - K * t0) + K * t0 = rP * Θ
    ring
  have ha : f t0 ≤ B t0 := by rw [hBt0, hf0]
  have hfB := image_le_of_deriv_right_le_deriv_boundary hcont hderiv ha hBcont hBderivWithin hbound
  intro t ht
  have htIcc : t ∈ Icc t0 (t0 + (1 - rP) * Θ / K) := ⟨ht.1, ht.2.le⟩
  have hle : f t ≤ B t := hfB htIcc
  have ht2 : t - t0 < (1 - rP) * Θ / K := by linarith [ht.2]
  have hmul : (t - t0) * K < (1 - rP) * Θ := (lt_div_iff₀ hK).mp ht2
  have hBtΘ : B t < Θ := by
    show (rP * Θ - K * t0) + K * t < Θ
    have hexpand : (t - t0) * K = K * t - K * t0 := by ring
    have hexpand2 : (1 - rP) * Θ = Θ - rP * Θ := by ring
    linarith [hmul, hexpand, hexpand2]
  linarith

end AntiZenoDelay

/-! ## Cardinal d'une suite séparée dans un intervalle (ingrédient combinatoire pur)

Premier maillon de l'étape 0.e (`prop:A-absence-zenon`) : le fait purement combinatoire — aucun
contenu ODE — qui transforme un délai minimal `δ` entre événements consécutifs en une borne sur
LEUR NOMBRE total dans un intervalle `[a,b]` : au plus `1+(b-a)/δ`. C'est exactement le calcul
« chaque nœud saute au plus `1+T/δ_T` fois » du .tex, isolé de son instanciation physique (qui
viendra ensuite via `lt_Theta_of_hasDerivWithinAt_le`). Preuve par injection dans les
`⌊(b-a)/δ⌋+1` "cases" de largeur `δ` : deux points de la même case sont à distance `<δ`, donc le
séparateur minimal `δ` force des cases distinctes, d'où `Finset.card_le_card_of_injOn`. -/

section SeparatedSequenceCard

theorem card_le_one_add_div_of_pairwise_sep {s : Finset ℝ} {a b δ : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hs : ∀ x ∈ s, a ≤ x ∧ x ≤ b)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |x - y|) :
    (s.card : ℝ) ≤ 1 + (b - a) / δ := by
  have hbnn : (0 : ℝ) ≤ (b - a) / δ := div_nonneg (by linarith) hδ.le
  set f : ℝ → ℕ := fun x => ⌊(x - a) / δ⌋₊ with hfdef
  have hmaps : ∀ x ∈ s, f x ∈ Finset.range (⌊(b - a) / δ⌋₊ + 1) := by
    intro x hx
    obtain ⟨hxa, hxb⟩ := hs x hx
    rw [Finset.mem_range]
    show ⌊(x - a) / δ⌋₊ < ⌊(b - a) / δ⌋₊ + 1
    have hle : (x - a) / δ ≤ (b - a) / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
    have hle2 : ⌊(x - a) / δ⌋₊ ≤ ⌊(b - a) / δ⌋₊ := Nat.floor_mono hle
    omega
  have hinj : Set.InjOn f s := by
    intro x hx y hy hfxy
    by_contra hne
    have hsepxy := hsep x hx y hy hne
    have hxa0 : (0 : ℝ) ≤ (x - a) / δ := div_nonneg (by linarith [(hs x hx).1]) hδ.le
    have hya0 : (0 : ℝ) ≤ (y - a) / δ := div_nonneg (by linarith [(hs y hy).1]) hδ.le
    have hn1 : ((f x : ℕ) : ℝ) ≤ (x - a) / δ := Nat.floor_le hxa0
    have hn2 : (x - a) / δ < ((f x : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm1 : ((f y : ℕ) : ℝ) ≤ (y - a) / δ := Nat.floor_le hya0
    have hm2 : (y - a) / δ < ((f y : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hfxy] at hn1 hn2
    have heq1 : (x - a) / δ - (y - a) / δ = (x - y) / δ := by ring
    have heq2 : (y - a) / δ - (x - a) / δ = (y - x) / δ := by ring
    have hxy1 : (x - y) / δ < 1 := by rw [← heq1]; linarith
    have hxy2 : (y - x) / δ < 1 := by rw [← heq2]; linarith
    have hxy1' : x - y < δ := (div_lt_one hδ).mp hxy1
    have hxy2' : y - x < δ := (div_lt_one hδ).mp hxy2
    have hlt' : |x - y| < δ := by
      rw [abs_lt]
      exact ⟨by linarith, hxy1'⟩
    linarith [hsepxy]
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_range] at hcard
  have hcardR : (s.card : ℝ) ≤ ((⌊(b - a) / δ⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  have hfloorR : ((⌊(b - a) / δ⌋₊ : ℕ) : ℝ) ≤ (b - a) / δ := Nat.floor_le hbnn
  push_cast at hcardR
  linarith [hcardR, hfloorR]

end SeparatedSequenceCard

/-! ## Instanciation physique du délai anti-Zénon

Deuxième maillon de l'étape 0.e (`prop:A-absence-zenon`) : applique le lemme de comparaison pur
`lt_Theta_of_hasDerivWithinAt_le` (`AntiZenoDelay` ci-dessus) à la VRAIE trajectoire `P_i`, en
utilisant `P_nonneg` pour justifier `Ṗ_i≤(κ₁+κ₂)R_T` (en laissant tomber `-κ₃P_i≤0`) et une borne
`R_T` sur `‖H_i‖,‖V_i‖` (fournie ici comme hypothèse — son instanciation concrète via
`exists_norm_stateVec_le_uniform` viendra à l'assemblage final). -/

section AntiZenoInstantiation

theorem P_lt_Theta_on_delay_window (kappa1 kappa2 kappa3 Theta rP RT : ℝ)
    (hTheta : 0 < Theta) (hrP0 : 0 ≤ rP) (hrP1 : rP < 1)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (hK : 0 < (kappa1 + kappa2) * RT)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hf0 : (z t0).P i = rP * Theta)
    (hzH : Continuous (fun s => (z s).H i)) (hzV : Continuous (fun s => (z s).V i))
    (hzP : Continuous (fun s => (z s).P i))
    (hvolterra : ∀ s, (z s).P i
      = (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i)
    (hRT : ∀ s ∈ Set.Ico t0 (t0 + (1 - rP) * Theta / ((kappa1 + kappa2) * RT)),
      ‖(z s).H i‖ ≤ RT ∧ ‖(z s).V i‖ ≤ RT) :
    ∀ t ∈ Set.Ico t0 (t0 + (1 - rP) * Theta / ((kappa1 + kappa2) * RT)), (z t).P i < Theta := by
  set K : ℝ := (kappa1 + kappa2) * RT with hKdef
  have hP0nn : 0 ≤ (z t0).P i := by rw [hf0]; exact mul_nonneg hrP0 hTheta.le
  have hcont : ContinuousOn (fun s => (z s).P i)
      (Set.Icc t0 (t0 + (1 - rP) * Theta / K)) :=
    hzP.continuousOn
  have hderiv : ∀ x ∈ Set.Ico t0 (t0 + (1 - rP) * Theta / K),
      HasDerivWithinAt (fun s => (z s).P i) (F_A_P kappa1 kappa2 kappa3 (z x) i)
        (Set.Ici x) x :=
    fun x _ =>
      (hasDerivAt_P_of_volterra kappa1 kappa2 kappa3 z i t0 hzH hzV hzP hvolterra x)
        |>.hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico t0 (t0 + (1 - rP) * Theta / K),
      F_A_P kappa1 kappa2 kappa3 (z x) i ≤ K := by
    intro x hx
    have hRTx := hRT x hx
    have hPnn : 0 ≤ (z x).P i :=
      P_nonneg kappa1 kappa2 kappa3 hkappa1 hkappa2 z i t0 x hx.1 hP0nn hzH hzV hzP hvolterra
    show kappa1 * ‖(z x).H i‖ + kappa2 * ‖(z x).V i‖ - kappa3 * (z x).P i ≤ K
    have h1 : kappa1 * ‖(z x).H i‖ ≤ kappa1 * RT := mul_le_mul_of_nonneg_left hRTx.1 hkappa1
    have h2 : kappa2 * ‖(z x).V i‖ ≤ kappa2 * RT := mul_le_mul_of_nonneg_left hRTx.2 hkappa2
    have h3 : 0 ≤ kappa3 * (z x).P i := mul_nonneg hkappa3 hPnn
    rw [hKdef]
    have hdist : (kappa1 + kappa2) * RT = kappa1 * RT + kappa2 * RT := by ring
    rw [hdist]
    linarith [h1, h2, h3]
  exact lt_Theta_of_hasDerivWithinAt_le hTheta hrP1 hK t0 (fun s => (z s).P i)
    (fun s => F_A_P kappa1 kappa2 kappa3 (z s) i) hcont hderiv hbound hf0

end AntiZenoInstantiation

end IWS
