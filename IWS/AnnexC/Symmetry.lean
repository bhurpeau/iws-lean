import IWS.AnnexC.PlanarSystem
import IWS.Interop.LeanForControl

/-!
# Annexe C, C4 (compléments) : symétries du système planaire

Le champ planaire `field6` est **équivariant** sous le groupe engendré par deux types de
symétries.
* **Changements de signe** `S = diag(ε₁, ε₂)`, `εᵢ ∈ {±1}`, appliqués simultanément à `h`, `v`
  et `θ`. On a `tanh(Sh) = S tanh h`, `‖Sθ‖ = ‖θ‖`, `(Sθ)·(Sh) = θ·h`, donc
  `M(Sθ)(Sh) = S M(θ) h` (`field6_signFlip`).
* **Échange des deux composantes** `(1, 2) ↦ (2, 1)` (`field6_swap`).

Un champ équivariant transporte la stabilité : si `field6 ∘ L = L ∘ field6`, l'équilibre `x` et
son image `L x` ont la même stabilité (`stability_iff_of_equivariant`).

## Conséquences pour le paysage autonome

* `locallyExponentiallyStable_diagPt_signs` : les **quatre** points `(±x, ±x)`, `(±ϑ, ±ϑ)` ont la
  stabilité du point `(x, x)`. Avec `locallyExponentiallyStable_diagPt` (C4b), la stabilité de
  la racine haute s'étend aux quatre régimes actifs (Annexe C, § « Paysage autonome aux
  paramètres de référence »).
* `unstable_axisPt_swap_signs` : l'instabilité d'un point d'axe `(x, 0)` se transporte aux
  quatre points d'axe `(±x, 0)` et `(0, ±x)`.

On ne recalcule aucune jacobienne : tout passe par le changement d'espace d'état de C1
(`ContinuousSystem.mapEquiv`).
-/

open Set

namespace ContinuousSystem

variable {E Y Y' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Deux systèmes de même équation d'état ont les mêmes trajectoires. -/
lemma isTrajectoryOn_congr {s₁ : ContinuousSystem E Unit Y} {s₂ : ContinuousSystem E Unit Y'}
    (h : ∀ t x, s₁.F t x () = s₂.F t x ()) {γ : ℝ → E} {I : Set ℝ} :
    s₁.IsTrajectoryOn (fun _ => ()) γ I ↔ s₂.IsTrajectoryOn (fun _ => ()) γ I := by
  unfold IsTrajectoryOn
  simp only [IsIntegralCurveOn, vectorField, h]

/-- Deux systèmes de même équation d'état ont la même stabilité. -/
lemma stable_congr {s₁ s₂ : ContinuousSystem E Unit Y}
    (h : ∀ t x, s₁.F t x () = s₂.F t x ()) {x : E} : s₁.Stable x ↔ s₂.Stable x := by
  constructor
  · exact stable_of_transfer (s₁ := s₁) (s₂ := s₂) (ContinuousLinearMap.id ℝ E)
      (ContinuousLinearMap.id ℝ E) (fun _ => rfl) rfl rfl
      (fun I η hη => by simpa using (isTrajectoryOn_congr h).mpr hη)
  · exact stable_of_transfer (s₁ := s₂) (s₂ := s₁) (ContinuousLinearMap.id ℝ E)
      (ContinuousLinearMap.id ℝ E) (fun _ => rfl) rfl rfl
      (fun I η hη => by simpa using (isTrajectoryOn_congr h).mp hη)

/-- Deux systèmes de même équation d'état ont la même stabilité exponentielle locale. -/
lemma locallyExponentiallyStable_congr {s₁ s₂ : ContinuousSystem E Unit Y} (h : ∀ t x, s₁.F t x () = s₂.F t x ()) {x : E} :
    s₁.LocallyExponentiallyStable x ↔ s₂.LocallyExponentiallyStable x := by
  constructor
  · exact locallyExponentiallyStable_of_transfer (s₁ := s₁) (s₂ := s₂)
      (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E) (fun _ => rfl) rfl rfl
      (fun I η hη => by simpa using (isTrajectoryOn_congr h).mpr hη)
  · exact locallyExponentiallyStable_of_transfer (s₁ := s₂) (s₂ := s₁)
      (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E) (fun _ => rfl) rfl rfl
      (fun I η hη => by simpa using (isTrajectoryOn_congr h).mp hη)

/-- **Transport de la stabilité par une symétrie.** Si l'équation d'état `ẋ = f(x)` est
équivariante sous `L` (`f ∘ L = L ∘ f`), alors `x` et `L x` ont la même stabilité, la même
stabilité exponentielle locale et la même instabilité. -/
theorem stability_iff_of_equivariant {s : ContinuousSystem E Unit Y} {f : E → E}
    (hF : ∀ t x, s.F t x () = f x) (L : E ≃L[ℝ] E) (hL : ∀ x, f (L x) = L (f x)) (x : E) :
    (s.Stable (L x) ↔ s.Stable x) ∧
      (s.LocallyExponentiallyStable (L x) ↔ s.LocallyExponentiallyStable x) ∧
      (s.Unstable (L x) ↔ s.Unstable x) := by
  have hsame : ∀ t y, (s.mapEquiv L).F t y () = s.F t y () := by
    intro t y
    rw [mapEquiv_F, hF, hF, ← hL, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [← stable_congr hsame]; exact stable_mapEquiv_iff L
  · rw [← locallyExponentiallyStable_congr hsame]; exact locallyExponentiallyStable_mapEquiv_iff L
  · unfold Unstable
    rw [← stable_congr hsame]; exact not_congr (stable_mapEquiv_iff L)

end ContinuousSystem

namespace IWS.AnnexC

local notation "ℝ⁶" => EuclideanSpace ℝ (Fin 6)

/-! ## Changements de signe -/

/-- `S = diag(ε₁, ε₂)` appliqué simultanément à `h`, `v` et `θ`. -/
noncomputable def signFlipFun (e₁ e₂ : ℝ) (z : ℝ⁶) : ℝ⁶ :=
  !₂[e₁ * z 0, e₂ * z 1, e₁ * z 2, e₂ * z 3, e₁ * z 4, e₂ * z 5]

/-- Le changement de signe comme équivalence linéaire continue (c'est une involution). -/
noncomputable def signFlip (e₁ e₂ : ℝ) (h₁ : e₁ * e₁ = 1) (h₂ : e₂ * e₂ = 1) : ℝ⁶ ≃L[ℝ] ℝ⁶ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := signFlipFun e₁ e₂
      invFun := signFlipFun e₁ e₂
      map_add' := fun x y => by ext i; fin_cases i <;> simp [signFlipFun] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [signFlipFun] <;> ring
      left_inv := fun x => by
        ext i; fin_cases i <;> simp [signFlipFun, ← mul_assoc, h₁, h₂]
      right_inv := fun x => by
        ext i; fin_cases i <;> simp [signFlipFun, ← mul_assoc, h₁, h₂] }

@[simp] lemma signFlip_apply (e₁ e₂ : ℝ) (h₁ : e₁ * e₁ = 1) (h₂ : e₂ * e₂ = 1) (z : ℝ⁶) :
    signFlip e₁ e₂ h₁ h₂ z = signFlipFun e₁ e₂ z := rfl

private lemma tanh_mul_sign {e : ℝ} (he : e * e = 1) (x : ℝ) : Real.tanh (e * x) = e * Real.tanh x := by
  rcases mul_self_eq_one_iff.mp he with rfl | rfl
  · simp
  · simp [Real.tanh_neg]

/-- **`field6` est équivariant sous les changements de signe.** -/
theorem field6_signFlip (p : PlanarParams) {e₁ e₂ : ℝ} (h₁ : e₁ * e₁ = 1) (h₂ : e₂ * e₂ = 1)
    (z : ℝ⁶) : field6 p (signFlipFun e₁ e₂ z) = signFlipFun e₁ e₂ (field6 p z) := by
  have hS : sqθ (signFlipFun e₁ e₂ z) = sqθ z := by
    simp only [sqθ, signFlipFun]
    simp
    linear_combination (z 4 ^ 2) * h₁ + (z 5 ^ 2) * h₂
  have hP : dotθh (signFlipFun e₁ e₂ z) = dotθh z := by
    simp only [dotθh, signFlipFun]
    simp
    linear_combination (z 4 * z 0) * h₁ + (z 5 * z 1) * h₂
  ext i
  fin_cases i <;> simp only [field6, Fin.isValue] <;> rw [hS, hP] <;>
    simp [signFlipFun, tanh_mul_sign h₁, tanh_mul_sign h₂] <;> ring

/-! ## Échange des composantes -/

/-- L'échange `(h₁, h₂, v₁, v₂, θ₁, θ₂) ↦ (h₂, h₁, v₂, v₁, θ₂, θ₁)`. -/
noncomputable def swapFun (z : ℝ⁶) : ℝ⁶ := !₂[z 1, z 0, z 3, z 2, z 5, z 4]

/-- L'échange comme équivalence linéaire continue (c'est une involution). -/
noncomputable def swapEquiv : ℝ⁶ ≃L[ℝ] ℝ⁶ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := swapFun
      invFun := swapFun
      map_add' := fun x y => by ext i; fin_cases i <;> simp [swapFun]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [swapFun]
      left_inv := fun x => by ext i; fin_cases i <;> simp [swapFun]
      right_inv := fun x => by ext i; fin_cases i <;> simp [swapFun] }

@[simp] lemma swapEquiv_apply (z : ℝ⁶) : swapEquiv z = swapFun z := rfl

/-- **`field6` est équivariant sous l'échange des composantes.** -/
theorem field6_swap (p : PlanarParams) (z : ℝ⁶) : field6 p (swapFun z) = swapFun (field6 p z) := by
  have hS : sqθ (swapFun z) = sqθ z := by simp [sqθ, swapFun]; ring
  have hP : dotθh (swapFun z) = dotθh z := by simp [dotθh, swapFun]; ring
  ext i
  fin_cases i <;> simp only [field6, Fin.isValue] <;> rw [hS, hP] <;> simp [swapFun]

/-! ## Conséquences -/

/-- **Les quatre points diagonaux ont la même stabilité.** Pour `ε₁, ε₂ ∈ {±1}`, le point
`(ε₁x, ε₂x)`, `(ε₁ϑ, ε₂ϑ)` est localement exponentiellement stable si et seulement si `(x, x)`,
`(ϑ, ϑ)` l'est (respectivement instable). -/
theorem locallyExponentiallyStable_diagPt_signs {Y : Type*} (p : PlanarParams)
    {sys : ContinuousSystem ℝ⁶ Unit Y} (hF : ∀ t z, sys.F t z () = field6 p z)
    {e₁ e₂ : ℝ} (h₁ : e₁ * e₁ = 1) (h₂ : e₂ * e₂ = 1) (x ϑ : ℝ) :
    (sys.LocallyExponentiallyStable !₂[e₁ * x, e₂ * x, 0, 0, e₁ * ϑ, e₂ * ϑ] ↔
      sys.LocallyExponentiallyStable (diagPt x ϑ)) ∧
    (sys.Unstable !₂[e₁ * x, e₂ * x, 0, 0, e₁ * ϑ, e₂ * ϑ] ↔ sys.Unstable (diagPt x ϑ)) := by
  have hpt : signFlip e₁ e₂ h₁ h₂ (diagPt x ϑ) = !₂[e₁ * x, e₂ * x, 0, 0, e₁ * ϑ, e₂ * ϑ] := by
    ext i; fin_cases i <;> simp [signFlipFun, diagPt]
  obtain ⟨-, hLES, hU⟩ := ContinuousSystem.stability_iff_of_equivariant hF (signFlip e₁ e₂ h₁ h₂)
    (fun z => field6_signFlip p h₁ h₂ z) (diagPt x ϑ)
  rw [hpt] at hLES hU
  exact ⟨hLES, hU⟩

/-- **Les quatre points d'axe ont la même stabilité.** Le point d'axe `(x, 0)`, `(ϑ, 0)` et ses
images `(±x, 0)` et `(0, ±x)` sont simultanément instables (respectivement stables). -/
theorem stability_axisPt_images {Y : Type*} (p : PlanarParams)
    {sys : ContinuousSystem ℝ⁶ Unit Y} (hF : ∀ t z, sys.F t z () = field6 p z)
    {e : ℝ} (he : e * e = 1) (x ϑ : ℝ) :
    (sys.Unstable !₂[e * x, 0, 0, 0, e * ϑ, 0] ↔ sys.Unstable (axisPt x ϑ)) ∧
    (sys.Unstable !₂[0, e * x, 0, 0, 0, e * ϑ] ↔ sys.Unstable (axisPt x ϑ)) := by
  have h1 : (1 : ℝ) * 1 = 1 := by norm_num
  have hsign : signFlip e 1 he h1 (axisPt x ϑ) = !₂[e * x, 0, 0, 0, e * ϑ, 0] := by
    ext i; fin_cases i <;> simp [signFlipFun, axisPt]
  have hswap : swapEquiv (!₂[e * x, 0, 0, 0, e * ϑ, 0] : ℝ⁶) = !₂[0, e * x, 0, 0, 0, e * ϑ] := by
    ext i; fin_cases i <;> simp [swapFun]
  obtain ⟨-, -, hU₁⟩ := ContinuousSystem.stability_iff_of_equivariant hF (signFlip e 1 he h1)
    (fun z => field6_signFlip p he h1 z) (axisPt x ϑ)
  obtain ⟨-, -, hU₂⟩ := ContinuousSystem.stability_iff_of_equivariant hF swapEquiv
    (fun z => field6_swap p z) !₂[e * x, 0, 0, 0, e * ϑ, 0]
  rw [hsign] at hU₁
  rw [hswap] at hU₂
  exact ⟨hU₁, hU₂.trans hU₁⟩

end IWS.AnnexC
