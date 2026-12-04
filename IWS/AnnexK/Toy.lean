import IWS.AnnexK.Presentations
import IWS.AnnexHIJK.Trace
import Mathlib.Data.Rat.Init
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Annexe K, HK4 : modèles jouets

Modèles ad hoc ; ils ne constituent **pas** une démonstration du lemme dynamique K3 pour le modèle
hybride canonique (OI-K1).

* **Positif** (`toy_correspond`, `toy_response_eq`) : présentation plastique `modelPl`, dont
  l'exécution est un **couple de traces** (état `x`, loi `γ`), et présentation figée
  `traceModel phiPl`, dont l'exécution est la **trace de l'état augmenté**. Types d'exécution
  distincts ; la correspondance est démontrée **dans ce jouet** par un lemme de listes
  (`jp = zip`, `jf = id`).
* **Négatif** (`toy_not_correspond`) : avec `γ` gelée, les réponses diffèrent ; la correspondance
  n'est pas automatique.
* **Comparaison non fidèle** (`trivial_comparison`) : une comparaison triviale vers `Unit` fait
  « correspondre » des exécutions différentes ; l'égalité dans `Cm` n'est pas l'identité intégrale.
* **Cinquième coordonnée** (`toy_fifth`) : dans la présentation figée, deux états de même `x` et de
  `γ` différents donnent des réponses différentes ; aucune carte sur `x` seul ne reproduit la
  réponse.
* **Correspondance restreinte** (`restricted_correspondence`) : une correspondance sur `D = [0, ∞)`
  seulement laisse les frontières ambiantes différer, alors que les frontières relatives se
  correspondent.
-/

namespace IWS.AnnexK.Toy

open Set IWS.AnnexG IWS.AnnexHIJK IWS.AnnexK

/-! ## Présentations plastique et figée -/

/-- Mécanisme commun : `x ← x + γ u`, `γ ← γ + x`. -/
def phiPl (u : ℚ) (X : ℚ × ℚ) : ℚ × ℚ := (X.1 + X.2 * u, X.2 + X.1)

/-- **Présentation plastique** : l'exécution sépare la trace de l'état `x` et celle de la loi `γ`. -/
def modelPl : ExecModel phiPl (List ℚ × List ℚ) where
  Exec H X :=
    ((traceList phiPl H.toList X).map Prod.fst, (traceList phiPl H.toList X).map Prod.snd)
  Compat _ _ := True
  concat a b _ := (a.1 ++ b.1, a.2 ++ b.2)
  exec_compat _ _ _ := trivial
  exec_mul H₁ H₂ X := by simp [FreeMonoid.toList_mul, traceList_append, histMap]

theorem zip_map_fst_snd {α β : Type*} (L : List (α × β)) :
    List.zip (L.map Prod.fst) (L.map Prod.snd) = L := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [ih]

/-- **Correspondance dans le jouet** (présentation figée `traceModel phiPl`, `ι = id`,
`jp = zip`, `jf = id`). Fait sur ce jouet ; n'établit pas K3. -/
theorem toy_correspond :
    ExecCorrespond modelPl (traceModel phiPl) id (fun p => List.zip p.1 p.2) id univ univ :=
  fun _ _ _ _ => zip_map_fst_snd _

/-- **K4 dans le jouet** : pour toute lecture `ω'` des traces augmentées, les deux présentations
ont la même réponse. -/
theorem toy_response_eq {𝒴 : Type*} (ω' : List (ℚ × ℚ) → 𝒴) (X : ℚ × ℚ) (H : FreeMonoid ℚ) :
    pathResponse modelPl (ω' ∘ fun p => List.zip p.1 p.2) X H =
      pathResponse (traceModel phiPl) ω' X H :=
  response_eq_of_correspond toy_correspond ⟨ω', rfl, rfl⟩ (mem_univ X) (mem_univ H)

/-- Présentation figée **non correspondante** : `γ` gelée. -/
def phiFrozen (u : ℚ) (X : ℚ × ℚ) : ℚ × ℚ := (X.1 + X.2 * u, X.2)

/-- **La correspondance n'est pas automatique**, et sa violation se voit dans les réponses. -/
theorem toy_not_correspond :
    pathResponse modelPl (fun p => List.zip p.1 p.2) ((1 : ℚ), (1 : ℚ))
        (FreeMonoid.of 1 * FreeMonoid.of 1) ≠
      pathResponse (traceModel phiFrozen) id ((1 : ℚ), (1 : ℚ))
        (FreeMonoid.of 1 * FreeMonoid.of 1) := by
  simp [pathResponse, modelPl, traceModel, traceList, phiPl, phiFrozen]

/-- **Comparaison non fidèle.** La comparaison triviale vers `Unit` fait « correspondre »
`modelPl` et la présentation gelée, dont les exécutions diffèrent : l'égalité dans `Cm` n'est pas
l'identité intégrale des exécutions, et seules les lectures constantes vérifient alors (P5). -/
theorem trivial_comparison :
    ExecCorrespond modelPl (traceModel phiFrozen) id (fun _ => ()) (fun _ => ()) univ univ ∧
      List.zip (modelPl.Exec (FreeMonoid.of 1 * FreeMonoid.of 1) ((1 : ℚ), (1 : ℚ))).1
          (modelPl.Exec (FreeMonoid.of 1 * FreeMonoid.of 1) ((1 : ℚ), (1 : ℚ))).2 ≠
        (traceModel phiFrozen).Exec (FreeMonoid.of 1 * FreeMonoid.of 1) ((1 : ℚ), (1 : ℚ)) :=
  ⟨fun _ _ _ _ => rfl, toy_not_correspond⟩

/-! ## Cinquième coordonnée -/

/-- Lecture : composante `x` du premier état visité (`none` pour une histoire vide). -/
def ωx (L : List (ℚ × ℚ)) : Option ℚ := L.head?.map Prod.fst

/-- Réponse à la sonde `u = 1` dans la présentation figée, vue comme carte sur `Z₄ × Γ = ℚ × ℚ`. -/
def Ω5 (z : ℚ × ℚ) : Option ℚ := pathResponse (traceModel phiPl) ωx z (FreeMonoid.of 1)

/-- **K6 dans le jouet.** `(0, 0)` et `(0, 1)` ont même `x` mais des réponses différentes : aucune
carte sur `x` seul ne reproduit la réponse, et `x` n'est pas un résumé suffisant. La coordonnée
`γ` est **détectée** comme active ; K4 interdit de décider si elle relève de la loi ou de l'état. -/
theorem toy_fifth :
    (¬ ∃ Ω4 : ℚ → Option ℚ, ∀ w ∈ (univ : Set (ℚ × ℚ)), Ω5 w = Ω4 w.1) ∧
      ¬ IsSufficientSummary (Prod.fst : ℚ × ℚ → ℚ) (pathResponse (traceModel phiPl) ωx)
        {FreeMonoid.of 1} := by
  have hne : Ω5 ((0 : ℚ), (0 : ℚ)) ≠ Ω5 ((0 : ℚ), (1 : ℚ)) := by
    simp [Ω5, ωx, pathResponse, traceModel, traceList, phiPl]
  exact ⟨not_factor_fifth (z := ((0 : ℚ), (0 : ℚ))) (z' := ((0 : ℚ), (1 : ℚ))) (mem_univ _) (mem_univ _) rfl hne,
    not_isSufficientSummary_of_witness (X := ((0 : ℚ), (0 : ℚ))) (Y := ((0 : ℚ), (1 : ℚ))) rfl
      rfl hne⟩

/-! ## Correspondance restreinte et frontières -/

/-- Modèle d'exécution statique sur `ℝ` : l'exécution est l'état initial. -/
def staticModel : ExecModel (fun (_ : Unit) (x : ℝ) => x) ℝ where
  Exec _ X := X
  Compat _ _ := True
  concat a _ _ := a
  exec_compat _ _ _ := trivial
  exec_mul _ _ _ := rfl

/-- Lecture commune `𝟏[0 ≤ ·]`. -/
noncomputable def ωc (x : ℝ) : Bool := decide (0 ≤ x)

/-- **Correspondance restreinte.** `jp = id`, `jf = max · 0`, correspondance sur `D = [0, ∞)`
seulement. Les frontières **relatives** se correspondent (`relFrontier_eq_of_correspond`), mais les
frontières **ambiantes** diffèrent : `0` est dans la frontière plastique, la frontière figée est
vide. -/
theorem restricted_correspondence :
    ExecCorrespond staticModel staticModel (Homeomorph.refl ℝ) id (fun x => max x 0) (Ici 0)
        univ ∧
      (0 : ℝ) ∈ frontier {X | pathResponse staticModel (ωc ∘ id) X 1 = true} ∧
      frontier {Z | pathResponse staticModel (ωc ∘ fun x => max x 0) Z 1 = true} = ∅ := by
  refine ⟨fun X hX _ _ => (max_eq_left hX).symm, ?_, ?_⟩
  · have : {X : ℝ | pathResponse staticModel (ωc ∘ id) X 1 = true} = Ici 0 := by
      ext X; simp [pathResponse, staticModel, ωc]
    rw [this, frontier_Ici]
    rfl
  · have : {Z : ℝ | pathResponse staticModel (ωc ∘ fun x => max x 0) Z 1 = true} = univ := by
      ext Z; simp [pathResponse, staticModel, ωc]
    rw [this, frontier_univ]

/-- **Frontières relatives dans le jouet restreint** : instance de `relFrontier_eq_of_correspond`
sur `D = [0, ∞)`. -/
theorem restricted_relFrontier :
    (Homeomorph.refl ℝ).image (Ici 0) ⁻¹'
        frontier {Z : (Homeomorph.refl ℝ) '' Ici 0 |
          pathResponse staticModel (ωc ∘ fun x => max x 0) Z 1 = true} =
      frontier {X : Ici (0 : ℝ) | pathResponse staticModel (ωc ∘ id) X 1 = true} :=
  relFrontier_eq_of_correspond (Homeomorph.refl ℝ) restricted_correspondence.1 ⟨ωc, rfl, rfl⟩
    (mem_univ _)

end IWS.AnnexK.Toy
