import IWS.AnnexL.Depth
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Annexe L, L2 : géométrie ultramétrique de séparabilité

Référence : `Volume_I/Annexes/IWS_ANNEXE_L.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
`annexe-L-distance`, `eq:annexe-L-distance`, `cor:L-geometrie-ultrametrique`,
`cor:L-boules-budgets`, `annexe-L-arbre`. Dossier : `docs/AnnexL/L0_conception.md` (V-L4, V-L8,
§ 11) ; correction candidate CN-L-arbre : `docs/AnnexL/L0_propositions.md`.

## Traduction

* **Jauge** `φ : [0,+∞] → ℝ` strictement décroissante avec `φ(+∞) = 0` (`Gauge`). Elle est à
  valeurs dans `[0,+∞)` (`Gauge.nonneg`). Aucune continuité n'est exigée. Choix canonique
  `expNeg`, `φ(r) = e^{-r}`.
* **Distance** `d = φ ∘ ℓ` (`sepDist`), avec `ℓ = sepDepth` (G8).
* **Synonyme de type** `SepSpace φ c R 𝔅 := 𝔛`. Il porte les instances `PseudoMetricSpace` et
  `IsUltrametricDist`. **Aucune instance n'est posée sur `𝔛`** : des géométries de jauges, coûts,
  réponses ou budgets distincts coexistent sur un même domaine.
* **Quotient métrique** : `SeparationQuotient (SepSpace φ c R 𝔅)`, muni de la structure
  `MetricSpace` de Mathlib. `ObsQuotient R 𝔅` (G3) reste **inchangé et sans structure
  métrique**. Il est relié au quotient métrique par une **équivalence de types**
  (`quotientEquiv`), qui ne lui attribue aucune métrique.

## Résultats

* Inégalité ultramétrique `d(X,Z) ≤ max(d(X,Y), d(Y,Z))` pour toute jauge ;
  `d(X,Y) = 0 ⇔ X ∼ Y`.
* Instances `PseudoMetricSpace` et `IsUltrametricDist` sur `SepSpace` ; `Inseparable ⇔ ObsEquiv`.
* Quotient : ultramétrique (`IsUltrametricDist`), distances transportées, équivalence canonique
  avec `ObsQuotient`.
* **Boules et budgets** (`cor:L-boules-budgets`) : la boule fermée de rayon `φ(b)` est la classe
  de `≡_b`, pour toute jauge puis pour `e^{-b}`. Budgets `0` (boule pleine) et `+∞` (rayon nul :
  classe de `∼` dans le pseudo-espace, singleton dans le quotient).
* **Dichotomie** des boules : de même rayon, égales ou disjointes ; de rayons quelconques,
  emboîtées ou disjointes. Aucun type d'arbre n'est construit.
* **Portée topologique** :
  - les comparaisons de distances ne dépendent pas de la jauge (`sepDist_le_sepDist_iff`) ;
  - une jauge à saut en `+∞` (`Gauge.jump`) rend le quotient **discret**
    (`discreteTopology_of_gap`).

## Ce qui n'est pas affirmé

* Aucune théorie de l'équivalence topologique des jauges. Deux jauges ont mêmes comparaisons et
  même filtration, pas nécessairement même topologie.
* Aucune compatibilité avec les topologies déclarées en I et J.
* Aucune dépendance envers K. Invariance, résumés, regraduation et autres témoins relèvent de L3.
-/

open scoped ENNReal NNReal
open Set Metric IWS.AnnexG

namespace IWS.AnnexL

/-! ## Jauges -/

/-- **Jauge** `φ : [0,+∞] → [0,+∞)` strictement décroissante, `φ(+∞) = 0`
(`annexe-L-distance`). Aucune continuité n'est exigée. -/
structure Gauge where
  /-- La fonction de jauge. -/
  toFun : ℝ≥0∞ → ℝ
  strictAnti : StrictAnti toFun
  map_top : toFun ⊤ = 0

namespace Gauge

variable (φ : Gauge)

theorem nonneg (r : ℝ≥0∞) : 0 ≤ φ.toFun r := by
  rcases eq_or_lt_of_le (le_top : r ≤ ⊤) with h | h
  · rw [h, φ.map_top]
  · rw [← φ.map_top]; exact (φ.strictAnti h).le

theorem injective : Function.Injective φ.toFun := φ.strictAnti.injective

theorem eq_zero_iff (r : ℝ≥0∞) : φ.toFun r = 0 ↔ r = ⊤ := by
  rw [← φ.map_top]; exact φ.injective.eq_iff

theorem pos_iff (r : ℝ≥0∞) : 0 < φ.toFun r ↔ r ≠ ⊤ := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, φ.eq_zero_iff, and_iff_right (φ.nonneg r)]

/-- Comparaison : `φ(r) ≤ φ(s) ⇔ s ≤ r`. -/
theorem le_iff (r s : ℝ≥0∞) : φ.toFun r ≤ φ.toFun s ↔ s ≤ r := by
  constructor
  · intro h
    by_contra hlt
    exact absurd h (not_le.2 (φ.strictAnti (not_le.1 hlt)))
  · intro h
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (φ.strictAnti hlt).le

theorem lt_iff (r s : ℝ≥0∞) : φ.toFun r < φ.toFun s ↔ s < r := by
  rw [← not_le, le_iff, not_le]

/-- **Jauge canonique** `φ(r) = e^{-r}`, `φ(+∞) = 0`. -/
noncomputable def expNeg : Gauge where
  toFun r := if r = ⊤ then 0 else Real.exp (-r.toReal)
  strictAnti := by
    intro a b hab
    have ha : a ≠ ⊤ := ne_top_of_lt hab
    by_cases hb : b = ⊤
    · simp only [ha, hb, ite_true, ite_false]; exact Real.exp_pos _
    · simp only [ha, hb, ite_false]
      exact Real.exp_lt_exp.2 (neg_lt_neg ((ENNReal.toReal_lt_toReal ha hb).2 hab))
  map_top := ite_eq_left_iff.2 fun h => (h rfl).elim

theorem expNeg_coe (r : ℝ≥0) : expNeg.toFun r = Real.exp (-(r : ℝ)) := by
  simp [expNeg]

theorem expNeg_zero : expNeg.toFun 0 = 1 := by
  simpa using expNeg_coe 0

/-- **Jauge à saut en `+∞`** : `φ(r) = 1 + e^{-r}` pour `r` fini, `φ(+∞) = 0`. Strictement
décroissante, discontinue en `+∞`. -/
noncomputable def jump : Gauge where
  toFun r := if r = ⊤ then 0 else 1 + Real.exp (-r.toReal)
  strictAnti := by
    intro a b hab
    have ha : a ≠ ⊤ := ne_top_of_lt hab
    by_cases hb : b = ⊤
    · simp only [ha, hb, ite_true, ite_false]; positivity
    · simp only [ha, hb, ite_false]
      have := Real.exp_lt_exp.2 (neg_lt_neg ((ENNReal.toReal_lt_toReal ha hb).2 hab))
      linarith
  map_top := ite_eq_left_iff.2 fun h => (h rfl).elim

theorem one_le_jump {r : ℝ≥0∞} (hr : r ≠ ⊤) : 1 ≤ jump.toFun r := by
  simp only [jump, hr, ite_false]
  linarith [Real.exp_pos (-r.toReal)]

end Gauge

/-! ## Distance de séparabilité -/

variable {E 𝔛 𝒴 : Type*}

/-- **`eq:annexe-L-distance`** : `d_{c,𝔅,𝔯} = φ ∘ ℓ_{c,𝔅,𝔯}`. -/
noncomputable def sepDist (φ : Gauge) (c : FreeMonoid E → ℝ≥0) (R : 𝔛 → FreeMonoid E → 𝒴)
    (𝔅 : Set (FreeMonoid E)) (X Y : 𝔛) : ℝ :=
  φ.toFun (sepDepth c R 𝔅 X Y)

variable (φ : Gauge) {c : FreeMonoid E → ℝ≥0} {R : 𝔛 → FreeMonoid E → 𝒴}
  {𝔅 : Set (FreeMonoid E)}

theorem sepDist_nonneg (X Y : 𝔛) : 0 ≤ sepDist φ c R 𝔅 X Y := φ.nonneg _

theorem sepDist_comm (X Y : 𝔛) : sepDist φ c R 𝔅 X Y = sepDist φ c R 𝔅 Y X :=
  congrArg φ.toFun sepDepth_comm

/-- **Inégalité ultramétrique** (`cor:L-geometrie-ultrametrique`), pour toute jauge, sans
continuité. -/
theorem sepDist_le_max (X Y Z : 𝔛) :
    sepDist φ c R 𝔅 X Z ≤ max (sepDist φ c R 𝔅 X Y) (sepDist φ c R 𝔅 Y Z) := by
  unfold sepDist
  rcases le_total (sepDepth c R 𝔅 X Y) (sepDepth c R 𝔅 Y Z) with h | h
  · rw [max_eq_left ((φ.le_iff _ _).2 h)]
    exact (φ.le_iff _ _).2 ((min_eq_left h).symm ▸ min_sepDepth_le X Y Z)
  · rw [max_eq_right ((φ.le_iff _ _).2 h)]
    exact (φ.le_iff _ _).2 ((min_eq_right h).symm ▸ min_sepDepth_le X Y Z)

/-- **Distance nulle ⇔ équivalence observationnelle.** -/
theorem sepDist_eq_zero_iff {X Y : 𝔛} : sepDist φ c R 𝔅 X Y = 0 ↔ ObsEquiv R 𝔅 X Y := by
  rw [sepDist, φ.eq_zero_iff, sepDepth_eq_top_iff]

theorem sepDist_self (X : 𝔛) : sepDist φ c R 𝔅 X X = 0 :=
  (sepDist_eq_zero_iff φ).2 fun _ _ => rfl

/-- **Comparaisons indépendantes de la jauge** : l'ordre des distances est l'ordre inverse des
profondeurs. Deux jauges induisent donc les mêmes comparaisons, mais pas nécessairement les mêmes
valeurs ni la même topologie. -/
theorem sepDist_le_sepDist_iff {X Y X' Y' : 𝔛} :
    sepDist φ c R 𝔅 X Y ≤ sepDist φ c R 𝔅 X' Y' ↔
      sepDepth c R 𝔅 X' Y' ≤ sepDepth c R 𝔅 X Y :=
  φ.le_iff _ _

/-- Deux jauges induisent les mêmes comparaisons de distances. -/
theorem sepDist_le_sepDist_iff_gauge (ψ : Gauge) {X Y X' Y' : 𝔛} :
    sepDist φ c R 𝔅 X Y ≤ sepDist φ c R 𝔅 X' Y' ↔
      sepDist ψ c R 𝔅 X Y ≤ sepDist ψ c R 𝔅 X' Y' := by
  rw [sepDist_le_sepDist_iff, sepDist_le_sepDist_iff]

/-! ## Le pseudo-espace `SepSpace` -/

/-- **Synonyme de type** : les réalisations munies de la géométrie `(φ, c, 𝔅, 𝔯)`. Les instances
métriques sont posées sur ce synonyme, jamais sur `𝔛`. -/
@[nolint unusedArguments]
def SepSpace (_φ : Gauge) (_c : FreeMonoid E → ℝ≥0) (_R : 𝔛 → FreeMonoid E → 𝒴)
    (_𝔅 : Set (FreeMonoid E)) : Type _ := 𝔛

/-- Passage d'une réalisation à son point de `SepSpace` (identité). -/
def toSep (φ : Gauge) (c : FreeMonoid E → ℝ≥0) (R : 𝔛 → FreeMonoid E → 𝒴)
    (𝔅 : Set (FreeMonoid E)) (X : 𝔛) : SepSpace φ c R 𝔅 := X

/-- Retour d'un point de `SepSpace` à la réalisation sous-jacente (identité). -/
def ofSep (X : SepSpace φ c R 𝔅) : 𝔛 := X

@[simp] theorem ofSep_toSep (X : 𝔛) : ofSep φ (toSep φ c R 𝔅 X) = X := rfl

@[simp] theorem toSep_ofSep (X : SepSpace φ c R 𝔅) : toSep φ c R 𝔅 (ofSep φ X) = X := rfl

noncomputable instance : PseudoMetricSpace (SepSpace φ c R 𝔅) where
  dist X Y := sepDist φ c R 𝔅 (ofSep φ X) (ofSep φ Y)
  dist_self X := sepDist_self φ _
  dist_comm X Y := sepDist_comm φ _ _
  dist_triangle X Y Z := (sepDist_le_max φ _ _ _).trans
    (max_le_add_of_nonneg (sepDist_nonneg φ _ _) (sepDist_nonneg φ _ _))

theorem dist_toSep (X Y : 𝔛) :
    dist (toSep φ c R 𝔅 X) (toSep φ c R 𝔅 Y) = sepDist φ c R 𝔅 X Y := rfl

/-- **`cor:L-geometrie-ultrametrique`** : `SepSpace` est pseudo-ultramétrique. -/
instance : IsUltrametricDist (SepSpace φ c R 𝔅) :=
  ⟨fun X Y Z => sepDist_le_max φ (ofSep φ X) (ofSep φ Y) (ofSep φ Z)⟩

/-- **Indiscernabilité topologique ⇔ équivalence observationnelle.** -/
theorem inseparable_toSep_iff {X Y : 𝔛} :
    Inseparable (toSep φ c R 𝔅 X) (toSep φ c R 𝔅 Y) ↔ ObsEquiv R 𝔅 X Y := by
  rw [Metric.inseparable_iff, dist_toSep]; exact sepDist_eq_zero_iff φ

/-! ## Quotient métrique -/

/-- Projection d'une réalisation sur le quotient métrique `SeparationQuotient (SepSpace …)`. -/
noncomputable def sepMk (φ : Gauge) (c : FreeMonoid E → ℝ≥0) (R : 𝔛 → FreeMonoid E → 𝒴)
    (𝔅 : Set (FreeMonoid E)) (X : 𝔛) : SeparationQuotient (SepSpace φ c R 𝔅) :=
  SeparationQuotient.mk (toSep φ c R 𝔅 X)

theorem sepMk_surjective : Function.Surjective (sepMk φ c R 𝔅) := fun q => by
  obtain ⟨X, rfl⟩ := SeparationQuotient.surjective_mk q
  exact ⟨ofSep φ X, rfl⟩

theorem dist_sepMk (X Y : 𝔛) :
    dist (sepMk φ c R 𝔅 X) (sepMk φ c R 𝔅 Y) = sepDist φ c R 𝔅 X Y := rfl

theorem sepMk_eq_iff {X Y : 𝔛} : sepMk φ c R 𝔅 X = sepMk φ c R 𝔅 Y ↔ ObsEquiv R 𝔅 X Y :=
  SeparationQuotient.mk_eq_mk.trans (inseparable_toSep_iff φ)

/-- **Le quotient métrique est ultramétrique** (`cor:L-geometrie-ultrametrique`, seconde partie).
-/
instance : IsUltrametricDist (SeparationQuotient (SepSpace φ c R 𝔅)) := by
  refine ⟨fun x y z => ?_⟩
  obtain ⟨X, rfl⟩ := sepMk_surjective φ x
  obtain ⟨Y, rfl⟩ := sepMk_surjective φ y
  obtain ⟨Z, rfl⟩ := sepMk_surjective φ z
  simp only [dist_sepMk]
  exact sepDist_le_max φ X Y Z

/-- **Équivalence canonique de types** entre le quotient métrique et le quotient d'observation de
G3. `ObsQuotient R 𝔅` ne reçoit aucune structure métrique. -/
noncomputable def quotientEquiv :
    SeparationQuotient (SepSpace φ c R 𝔅) ≃ ObsQuotient R 𝔅 where
  toFun := SeparationQuotient.lift (fun X : SepSpace φ c R 𝔅 => obsMk R 𝔅 (ofSep φ X))
    fun X Y h => obsMk_eq_iff.2 ((inseparable_toSep_iff φ).1 h)
  invFun := Quotient.lift (sepMk φ c R 𝔅) fun _ _ h => (sepMk_eq_iff φ).2 (obsSetoid_r_iff.1 h)
  left_inv q := by
    obtain ⟨X, rfl⟩ := SeparationQuotient.surjective_mk q
    rfl
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h X => rfl

@[simp] theorem quotientEquiv_sepMk (X : 𝔛) :
    quotientEquiv φ (sepMk φ c R 𝔅 X) = obsMk R 𝔅 X := rfl

@[simp] theorem quotientEquiv_symm_obsMk (X : 𝔛) :
    (quotientEquiv φ).symm (obsMk R 𝔅 X) = sepMk φ c R 𝔅 X := rfl

/-! ## Boules fermées et budgets stricts -/

/-- **`cor:L-boules-budgets`, jauge générale** : `d(X,Y) ≤ φ(b) ⇔ X ≡_b Y`, pour tout
`b ∈ [0,+∞]`. -/
theorem sepDist_le_gauge_iff {X Y : 𝔛} (b : ℝ≥0∞) :
    sepDist φ c R 𝔅 X Y ≤ φ.toFun b ↔ ObsEquiv R (budgetLT c 𝔅 b) X Y := by
  rw [sepDist, φ.le_iff, obsEquiv_budgetLT_iff]

/-- **Classe de `≡_b` = boule fermée** de rayon `φ(b)` dans `SepSpace`. -/
theorem toSep_preimage_closedBall (X : 𝔛) (b : ℝ≥0∞) :
    toSep φ c R 𝔅 ⁻¹' closedBall (toSep φ c R 𝔅 X) (φ.toFun b) =
      {Y | ObsEquiv R (budgetLT c 𝔅 b) X Y} := by
  ext Y
  simp only [mem_preimage, mem_closedBall, mem_ofPred_eq, dist_toSep, sepDist_comm φ Y X]
  exact sepDist_le_gauge_iff φ b

/-- Même identification dans le quotient métrique. -/
theorem sepMk_preimage_closedBall (X : 𝔛) (b : ℝ≥0∞) :
    sepMk φ c R 𝔅 ⁻¹' closedBall (sepMk φ c R 𝔅 X) (φ.toFun b) =
      {Y | ObsEquiv R (budgetLT c 𝔅 b) X Y} := by
  ext Y
  simp only [mem_preimage, mem_closedBall, mem_ofPred_eq, dist_sepMk, sepDist_comm φ Y X]
  exact sepDist_le_gauge_iff φ b

/-- **Spécialisation exponentielle** : `d(X,Y) ≤ e^{-b} ⇔ X ≡_b Y`, pour `b ≥ 0` fini. -/
theorem sepDist_expNeg_le_iff {X Y : 𝔛} (b : ℝ≥0) :
    sepDist Gauge.expNeg c R 𝔅 X Y ≤ Real.exp (-(b : ℝ)) ↔
      ObsEquiv R (budgetLT c 𝔅 b) X Y := by
  rw [← Gauge.expNeg_coe]; exact sepDist_le_gauge_iff _ _

theorem toSep_preimage_closedBall_expNeg (X : 𝔛) (b : ℝ≥0) :
    toSep Gauge.expNeg c R 𝔅 ⁻¹' closedBall (toSep Gauge.expNeg c R 𝔅 X) (Real.exp (-(b : ℝ))) =
      {Y | ObsEquiv R (budgetLT c 𝔅 b) X Y} := by
  rw [← Gauge.expNeg_coe]; exact toSep_preimage_closedBall _ X b

/-- **Budget nul** : la boule de rayon `φ(0)` est l'espace entier. -/
theorem closedBall_gauge_zero (X : SepSpace φ c R 𝔅) : closedBall X (φ.toFun 0) = univ := by
  refine eq_univ_of_forall fun Y => ?_
  rw [mem_closedBall]
  exact (sepDist_le_gauge_iff φ 0).2 (obsEquiv_budgetLT_zero _ _)

/-- **Budget infini, pseudo-espace** : la boule de rayon nul est la classe de `∼_{𝔅,𝔯}`, non un
singleton en général. -/
theorem toSep_preimage_closedBall_zero (X : 𝔛) :
    toSep φ c R 𝔅 ⁻¹' closedBall (toSep φ c R 𝔅 X) 0 = {Y | ObsEquiv R 𝔅 X Y} := by
  rw [← φ.map_top, toSep_preimage_closedBall]
  ext Y; exact obsEquiv_budgetLT_top

/-- **Budget infini, quotient** : la boule de rayon nul est un singleton. -/
theorem closedBall_sepMk_zero (X : 𝔛) :
    closedBall (sepMk φ c R 𝔅 X) 0 = {sepMk φ c R 𝔅 X} :=
  closedBall_zero

/-! ## Dichotomie des boules (`annexe-L-arbre`) -/

/-- **Même rayon** : deux classes de `≡_b` sont égales ou disjointes. -/
theorem closedBall_gauge_eq_or_disjoint (X Y : SepSpace φ c R 𝔅) (b : ℝ≥0∞) :
    closedBall X (φ.toFun b) = closedBall Y (φ.toFun b) ∨
      Disjoint (closedBall X (φ.toFun b)) (closedBall Y (φ.toFun b)) :=
  IsUltrametricDist.closedBall_eq_or_disjoint X Y _

/-- **Rayons quelconques** : deux boules sont emboîtées ou disjointes. -/
theorem closedBall_gauge_trichotomy (X Y : SepSpace φ c R 𝔅) (b₁ b₂ : ℝ≥0∞) :
    closedBall X (φ.toFun b₁) ⊆ closedBall Y (φ.toFun b₂) ∨
      closedBall Y (φ.toFun b₂) ⊆ closedBall X (φ.toFun b₁) ∨
      Disjoint (closedBall X (φ.toFun b₁)) (closedBall Y (φ.toFun b₂)) :=
  IsUltrametricDist.closedBall_subset_trichotomy X Y _ _

/-- Même dichotomie dans le quotient métrique. -/
theorem closedBall_sepMk_trichotomy (x y : SeparationQuotient (SepSpace φ c R 𝔅))
    (b₁ b₂ : ℝ≥0∞) :
    closedBall x (φ.toFun b₁) ⊆ closedBall y (φ.toFun b₂) ∨
      closedBall y (φ.toFun b₂) ⊆ closedBall x (φ.toFun b₁) ∨
      Disjoint (closedBall x (φ.toFun b₁)) (closedBall y (φ.toFun b₂)) :=
  IsUltrametricDist.closedBall_subset_trichotomy x y _ _

/-! ## Portée topologique : jauge à saut -/

/-- **Jauge à saut ⇒ quotient discret.** Si la jauge est minorée par `δ > 0` sur `[0,+∞)`, deux
classes distinctes sont à distance au moins `δ`, et le quotient métrique est discret. -/
theorem discreteTopology_of_gap {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ r : ℝ≥0∞, r ≠ ⊤ → δ ≤ φ.toFun r) :
    DiscreteTopology (SeparationQuotient (SepSpace φ c R 𝔅)) := by
  refine DiscreteTopology.of_forall_le_dist hδ fun x y hxy => ?_
  obtain ⟨X, rfl⟩ := sepMk_surjective φ x
  obtain ⟨Y, rfl⟩ := sepMk_surjective φ y
  rw [dist_sepMk]
  refine hgap _ fun htop => hxy ((sepMk_eq_iff φ).2 (sepDepth_eq_top_iff.1 htop))

/-- La jauge `Gauge.jump` rend discret le quotient métrique, pour tous `c`, `R`, `𝔅`. -/
theorem discreteTopology_jump :
    DiscreteTopology (SeparationQuotient (SepSpace Gauge.jump c R 𝔅)) :=
  discreteTopology_of_gap _ one_pos fun _ hr => Gauge.one_le_jump hr

end IWS.AnnexL
