import IWS.Vendor.Caratheodory
import LeanForControl.Stability.Continuous.Defs

/-!
# Interopérabilité IWS ↔ LeanForControl (C1)

Ce module raccorde deux notions de solution :

* **IWS** (`IWS/Vendor/Caratheodory.lean`) : une solution de Carathéodory est une courbe qui
  vérifie l'équation intégrale `γ t = x₀ + ∫ τ in t₀..t, f τ (γ τ)` ;
* **LeanForControl** : une trajectoire (`ContinuousSystem.IsTrajectoryOn`) est une
  `IsIntegralCurveOn` de Mathlib, c'est-à-dire une courbe qui admet une dérivée relative
  `HasDerivWithinAt` en **tout** point de l'intervalle.

Les théorèmes de stabilité de LeanForControl quantifient sur les trajectoires. Il suffit donc de
savoir qu'une solution de Carathéodory d'un champ à intégrande continue en est une : leurs
conclusions s'appliquent alors directement aux solutions construites dans l'Annexe A.

## Résultats principaux

* `isIntegralCurveOn_Icc_of_isCaratheodorySolutionOn` : le pont primitif. Si `τ ↦ f τ (γ τ)`
  est continue sur `[a,b]`, une solution intégrale sur `[a,b]` est une courbe intégrale en tout
  point de `[a,b]`, avec des dérivées relatives aux extrémités. C'est le théorème fondamental
  de l'analyse.
* `isTrajectoryOn_Icc_of_isCaratheodorySolutionOn` et `isTrajectoryOn_Ici_of_isCaratheodorySolutionOn` :
  les versions pour un système autonome `ẋ = g(x)` à champ `g` continu.
* `ContinuousSystem.mapEquiv`, `isTrajectoryOn_mapEquiv_iff`, puis `stable_mapEquiv_iff`,
  `unstable_mapEquiv_iff` et `locallyExponentiallyStable_mapEquiv_iff` : le changement d'espace
  d'état par une équivalence linéaire continue `L : E ≃L[ℝ] F`. On s'en servira pour passer de
  l'état réduit d'IWS à l'espace `EuclideanSpace ℝ (Fin n)` qu'utilise LeanForControl. Comme
  les normes diffèrent, les constantes sont modifiées par `‖L‖` et `‖L⁻¹‖`.

Aucune définition de l'Annexe A n'est modifiée.
-/

open Set Filter Topology MeasureTheory

namespace IWS.Interop

variable {E F Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Solutions de Carathéodory ⇒ courbes intégrales -/

/-- **Pont primitif.** Une solution de Carathéodory sur `[a,b]` dont l'intégrande
`τ ↦ f τ (γ τ)` est continue sur `[a,b]` est une courbe intégrale (au sens de Mathlib) sur
`[a,b]`. Aux extrémités, la dérivée est relative à `[a,b]`. -/
theorem isIntegralCurveOn_Icc_of_isCaratheodorySolutionOn [CompleteSpace E]
    {γ : ℝ → E} {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {a b : ℝ}
    (hsol : IsCaratheodorySolutionOn γ f t₀ x₀ (Icc a b)) (ht₀ : t₀ ∈ Icc a b)
    (hcont : ContinuousOn (fun τ => f τ (γ τ)) (Icc a b)) :
    IsIntegralCurveOn γ f (Icc a b) := by
  intro t ht
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  have hsub : uIcc t₀ t ⊆ Icc a b := uIcc_subset_Icc ht₀ ht
  have hint : IntervalIntegrable (fun τ => f τ (γ τ)) volume t₀ t :=
    (hcont.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun τ => f τ (γ τ)) (𝓝[Icc a b] t) volume :=
    hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have hderiv : HasDerivWithinAt (fun u => ∫ τ in t₀..u, f τ (γ τ)) (f t (γ t)) (Icc a b) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hint hmeas (hcont t ht)
  exact (hderiv.const_add x₀).congr (fun s hs => hsol s hs) (hsol t ht)

/-- Variante sur `[t₀, ∞)` : une solution de Carathéodory sur `Ici t₀` dont l'intégrande est
continue sur `Ici t₀` est une courbe intégrale sur `Ici t₀`. -/
theorem isIntegralCurveOn_Ici_of_isCaratheodorySolutionOn [CompleteSpace E]
    {γ : ℝ → E} {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E}
    (hsol : IsCaratheodorySolutionOn γ f t₀ x₀ (Ici t₀))
    (hcont : ContinuousOn (fun τ => f τ (γ τ)) (Ici t₀)) :
    IsIntegralCurveOn γ f (Ici t₀) := by
  intro t ht
  have hIcc : IsIntegralCurveOn γ f (Icc t₀ (t + 1)) :=
    isIntegralCurveOn_Icc_of_isCaratheodorySolutionOn
      (fun s hs => hsol s hs.1) ⟨le_rfl, by linarith [mem_Ici.mp ht]⟩
      (hcont.mono Icc_subset_Ici_self)
  have hmem : Icc t₀ (t + 1) ∈ 𝓝[Ici t₀] t := by
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin (Ici t₀) (Iic_mem_nhds (by linarith))
  exact (hIcc t ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- **Pont pour un système autonome à champ continu.** Soit `s` un système de LeanForControl
d'équation d'état `ẋ = g(x)` avec `g` continue. Toute solution de Carathéodory continue de
`ẋ = g(x)` sur `[a,b]` est une trajectoire de `s` sur `[a,b]`. -/
theorem isTrajectoryOn_Icc_of_isCaratheodorySolutionOn [CompleteSpace E]
    {s : ContinuousSystem E Unit Y} {g : E → E} (hF : ∀ t x, s.F t x () = g x)
    (hg : Continuous g) {γ : ℝ → E} {t₀ : ℝ} {x₀ : E} {a b : ℝ}
    (hsol : IsCaratheodorySolutionOn γ (fun _ x => g x) t₀ x₀ (Icc a b)) (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContinuousOn γ (Icc a b)) :
    s.IsTrajectoryOn (fun _ => ()) γ (Icc a b) := by
  have h := isIntegralCurveOn_Icc_of_isCaratheodorySolutionOn hsol ht₀
    (hg.comp_continuousOn hγ)
  intro t ht
  simpa [ContinuousSystem.vectorField, hF] using h t ht

/-- Variante du pont autonome sur `[t₀, ∞)`. -/
theorem isTrajectoryOn_Ici_of_isCaratheodorySolutionOn [CompleteSpace E]
    {s : ContinuousSystem E Unit Y} {g : E → E} (hF : ∀ t x, s.F t x () = g x)
    (hg : Continuous g) {γ : ℝ → E} {t₀ : ℝ} {x₀ : E}
    (hsol : IsCaratheodorySolutionOn γ (fun _ x => g x) t₀ x₀ (Ici t₀))
    (hγ : ContinuousOn γ (Ici t₀)) :
    s.IsTrajectoryOn (fun _ => ()) γ (Ici t₀) := by
  have h := isIntegralCurveOn_Ici_of_isCaratheodorySolutionOn hsol (hg.comp_continuousOn hγ)
  intro t ht
  simpa [ContinuousSystem.vectorField, hF] using h t ht

/-! ## Changement d'espace d'état par équivalence linéaire continue -/

/-- Image d'une courbe intégrale par une application linéaire continue `A`. Si `v'` est
`A`-reliée à `v` le long de `γ`, c'est-à-dire `v' t (A (γ t)) = A (v t (γ t))`, alors `A ∘ γ`
est une courbe intégrale de `v'`. -/
theorem IsIntegralCurveOn.map_clm {γ : ℝ → E} {v : ℝ → E → E} {v' : ℝ → F → F} {I : Set ℝ}
    (A : E →L[ℝ] F) (h : IsIntegralCurveOn γ v I)
    (hrel : ∀ t ∈ I, v' t (A (γ t)) = A (v t (γ t))) :
    IsIntegralCurveOn (fun t => A (γ t)) v' I := by
  intro t ht
  rw [hrel t ht]
  exact A.hasFDerivAt.comp_hasDerivWithinAt t (h t ht)

end IWS.Interop

namespace ContinuousSystem

open IWS.Interop

variable {E F U Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Transport d'un système par une équivalence linéaire continue `L : E ≃L[ℝ] F`. L'équation
d'état devient `ẏ = L (F(t, L⁻¹ y, u))` et la sortie `h(t, L⁻¹ y, u)`. -/
def mapEquiv (s : ContinuousSystem E U Y) (L : E ≃L[ℝ] F) : ContinuousSystem F U Y where
  F t y u := L (s.F t (L.symm y) u)
  h t y u := s.h t (L.symm y) u

@[simp] lemma mapEquiv_F (s : ContinuousSystem E U Y) (L : E ≃L[ℝ] F) (t : ℝ) (y : F) (u : U) :
    (s.mapEquiv L).F t y u = L (s.F t (L.symm y) u) := rfl

/-- Les trajectoires de `s` sont envoyées par `L` sur celles de `s.mapEquiv L`. -/
theorem IsTrajectoryOn.mapEquiv {s : ContinuousSystem E U Y} (L : E ≃L[ℝ] F) {u : ℝ → U}
    {γ : ℝ → E} {I : Set ℝ} (h : s.IsTrajectoryOn u γ I) :
    (s.mapEquiv L).IsTrajectoryOn u (fun t => L (γ t)) I :=
  IsIntegralCurveOn.map_clm (L : E →L[ℝ] F) h (fun t _ => by simp [vectorField])

/-- Réciproque : les trajectoires de `s.mapEquiv L` sont envoyées par `L⁻¹` sur celles de `s`. -/
theorem IsTrajectoryOn.of_mapEquiv {s : ContinuousSystem E U Y} (L : E ≃L[ℝ] F) {u : ℝ → U}
    {η : ℝ → F} {I : Set ℝ} (h : (s.mapEquiv L).IsTrajectoryOn u η I) :
    s.IsTrajectoryOn u (fun t => L.symm (η t)) I :=
  IsIntegralCurveOn.map_clm (L.symm : F →L[ℝ] E) h (fun t _ => by simp [vectorField])

/-- Les trajectoires de `s.mapEquiv L` sont exactement les images par `L` de celles de `s`. -/
theorem isTrajectoryOn_mapEquiv_iff {s : ContinuousSystem E U Y} (L : E ≃L[ℝ] F) {u : ℝ → U}
    {η : ℝ → F} {I : Set ℝ} :
    (s.mapEquiv L).IsTrajectoryOn u η I ↔ s.IsTrajectoryOn u (fun t => L.symm (η t)) I := by
  refine ⟨IsTrajectoryOn.of_mapEquiv L, fun h => ?_⟩
  simpa using h.mapEquiv L

/-! ### Transfert des notions de stabilité

Le schéma est commun aux deux transferts. Soient deux systèmes `s₁` sur `E` et `s₂` sur `F`,
et deux applications linéaires continues `A : F → E` et `B : E → F` avec `B ∘ A = id`, qui
échangent les équilibres. On suppose que `A` envoie chaque trajectoire de `s₂` sur une
trajectoire de `s₁`. Alors les propriétés de stabilité passent de `s₁` à `s₂`. -/

private lemma norm_clm_succ_pos (A : F →L[ℝ] E) : 0 < ‖A‖ + 1 := by positivity

private lemma norm_le_succ_mul (A : F →L[ℝ] E) (y : F) : ‖A y‖ ≤ (‖A‖ + 1) * ‖y‖ :=
  (A.le_opNorm y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Transfert de la stabilité de Lyapunov. -/
theorem stable_of_transfer {s₁ : ContinuousSystem E Unit Y} {s₂ : ContinuousSystem F Unit Y}
    (A : F →L[ℝ] E) (B : E →L[ℝ] F) (hBA : ∀ y, B (A y) = y) {x₁ : E} {x₂ : F}
    (hA : A x₂ = x₁) (hB : B x₁ = x₂)
    (htraj : ∀ (I : Set ℝ) (η : ℝ → F), s₂.IsTrajectoryOn (fun _ => ()) η I →
      s₁.IsTrajectoryOn (fun _ => ()) (fun t => A (η t)) I)
    (h : s₁.Stable x₁) : s₂.Stable x₂ := by
  intro ε hε t₀ ht₀
  set CA := ‖A‖ + 1
  set CB := ‖B‖ + 1
  have hCA : 0 < CA := norm_clm_succ_pos A
  have hCB : 0 < CB := norm_clm_succ_pos B
  obtain ⟨δ, hδ, hδε⟩ := h (ε / CB) (div_pos hε hCB) t₀ ht₀
  refine ⟨δ / CA, div_pos hδ hCA, fun t₁ η hη h0 t ht => ?_⟩
  have hdiffA : ∀ τ, A (η τ) - x₁ = A (η τ - x₂) := fun τ => by rw [map_sub, hA]
  have hdiffB : ∀ τ, η τ - x₂ = B (A (η τ) - x₁) := fun τ => by rw [map_sub, hBA, hB]
  have h0' : ‖A (η t₀) - x₁‖ < δ := by
    rw [hdiffA]
    calc ‖A (η t₀ - x₂)‖ ≤ CA * ‖η t₀ - x₂‖ := norm_le_succ_mul A _
      _ < CA * (δ / CA) := by gcongr
      _ = δ := by field_simp
  have hbound := hδε t₁ _ (htraj _ η hη) h0' t ht
  rw [hdiffB]
  calc ‖B (A (η t) - x₁)‖ ≤ CB * ‖A (η t) - x₁‖ := norm_le_succ_mul B _
    _ < CB * (ε / CB) := by gcongr
    _ = ε := by field_simp

/-- Transfert de la stabilité exponentielle locale. Le rayon est divisé par `‖A‖ + 1` et le
gain multiplié par `(‖A‖ + 1)(‖B‖ + 1)`. Le taux de décroissance est conservé. -/
theorem locallyExponentiallyStable_of_transfer {s₁ : ContinuousSystem E Unit Y}
    {s₂ : ContinuousSystem F Unit Y}
    (A : F →L[ℝ] E) (B : E →L[ℝ] F) (hBA : ∀ y, B (A y) = y) {x₁ : E} {x₂ : F}
    (hA : A x₂ = x₁) (hB : B x₁ = x₂)
    (htraj : ∀ (I : Set ℝ) (η : ℝ → F), s₂.IsTrajectoryOn (fun _ => ()) η I →
      s₁.IsTrajectoryOn (fun _ => ()) (fun t => A (η t)) I)
    (h : s₁.LocallyExponentiallyStable x₁) : s₂.LocallyExponentiallyStable x₂ := by
  obtain ⟨c, hc, k, hk, γ, hγ, hest⟩ := h
  set CA := ‖A‖ + 1
  set CB := ‖B‖ + 1
  have hCA : 0 < CA := norm_clm_succ_pos A
  have hCB : 0 < CB := norm_clm_succ_pos B
  refine ⟨c / CA, div_pos hc hCA, CB * k * CA, by positivity, γ, hγ,
    fun t₀ ht₀ t₁ η hη h0 t ht => ?_⟩
  have hdiffA : ∀ τ, A (η τ) - x₁ = A (η τ - x₂) := fun τ => by rw [map_sub, hA]
  have hdiffB : ∀ τ, η τ - x₂ = B (A (η τ) - x₁) := fun τ => by rw [map_sub, hBA, hB]
  have hA0 : ‖A (η t₀) - x₁‖ ≤ CA * ‖η t₀ - x₂‖ := by
    rw [hdiffA]; exact norm_le_succ_mul A _
  have h0' : ‖A (η t₀) - x₁‖ < c :=
    calc ‖A (η t₀) - x₁‖ ≤ CA * ‖η t₀ - x₂‖ := hA0
      _ < CA * (c / CA) := by gcongr
      _ = c := by field_simp
  have hbound := hest t₀ ht₀ t₁ _ (htraj _ η hη) h0' t ht
  have hexp : 0 ≤ Real.exp (-γ * (t - t₀)) := (Real.exp_pos _).le
  rw [hdiffB]
  calc ‖B (A (η t) - x₁)‖ ≤ CB * ‖A (η t) - x₁‖ := norm_le_succ_mul B _
    _ ≤ CB * (k * ‖A (η t₀) - x₁‖ * Real.exp (-γ * (t - t₀))) := by gcongr
    _ ≤ CB * (k * (CA * ‖η t₀ - x₂‖) * Real.exp (-γ * (t - t₀))) := by gcongr
    _ = CB * k * CA * ‖η t₀ - x₂‖ * Real.exp (-γ * (t - t₀)) := by ring

/-- La stabilité est invariante par changement d'espace d'état linéaire continu. -/
theorem stable_mapEquiv_iff {s : ContinuousSystem E Unit Y} (L : E ≃L[ℝ] F) {x_eq : E} :
    (s.mapEquiv L).Stable (L x_eq) ↔ s.Stable x_eq := by
  constructor
  · intro h
    refine stable_of_transfer (L : E →L[ℝ] F) (L.symm : F →L[ℝ] E) (fun y => by simp)
      rfl (by simp) (fun I γ hγ => ?_) h
    exact hγ.mapEquiv L
  · intro h
    refine stable_of_transfer (L.symm : F →L[ℝ] E) (L : E →L[ℝ] F) (fun y => by simp)
      (by simp) rfl (fun I η hη => hη.of_mapEquiv L) h

/-- L'instabilité est invariante par changement d'espace d'état linéaire continu. -/
theorem unstable_mapEquiv_iff {s : ContinuousSystem E Unit Y} (L : E ≃L[ℝ] F) {x_eq : E} :
    (s.mapEquiv L).Unstable (L x_eq) ↔ s.Unstable x_eq :=
  not_congr (stable_mapEquiv_iff L)

/-- La stabilité exponentielle locale est invariante par changement d'espace d'état linéaire
continu. -/
theorem locallyExponentiallyStable_mapEquiv_iff {s : ContinuousSystem E Unit Y}
    (L : E ≃L[ℝ] F) {x_eq : E} :
    (s.mapEquiv L).LocallyExponentiallyStable (L x_eq) ↔ s.LocallyExponentiallyStable x_eq := by
  constructor
  · intro h
    refine locallyExponentiallyStable_of_transfer (L : E →L[ℝ] F) (L.symm : F →L[ℝ] E)
      (fun y => by simp) rfl (by simp) (fun I γ hγ => ?_) h
    exact hγ.mapEquiv L
  · intro h
    refine locallyExponentiallyStable_of_transfer (L.symm : F →L[ℝ] E) (L : E →L[ℝ] F)
      (fun y => by simp) (by simp) rfl (fun I η hη => hη.of_mapEquiv L) h

end ContinuousSystem
