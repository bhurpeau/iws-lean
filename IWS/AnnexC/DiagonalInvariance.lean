import IWS.AnnexC.Reduction
import IWS.AnnexC.Symmetry
import IWS.Analysis.ODEUniqueness

/-!
# Annexe C, C-F1 : unicité des trajectoires de `field6` et invariance de `𝒟`

C1d (`isTrajectoryOn_field6_ιD`) donne le sens direct : une trajectoire scalaire relevée par
`ιD` est une trajectoire de `field6`. On démontre ici la réciproque, qui fait de
`𝒟 = range ιD` un ensemble **invariant** du système planaire.

1. `locallyLipschitz_field6` : `field6` est localement lipschitzien, origine comprise. Le seul
   terme non lisse est `γ₁ ‖θ‖ v`. On écrit `field6 = Φ ∘ (z ↦ (z, ‖θ‖))` avec `Φ` lisse, et
   `z ↦ ‖θ‖` est `1`-lipschitzienne.
2. `eqOn_of_isTrajectoryOn_field6` : unicité des trajectoires sur un segment
   (`ODE_solution_unique_of_mem_Icc_right`, via le lemme générique
   `eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz`).
3. `mem_range_ιD_of_isTrajectoryOn_field6` : une trajectoire issue de `𝒟` reste dans `𝒟`.
   L'argument n'utilise **aucun** théorème d'existence : l'échange `swapFun` laisse `field6`
   invariant (`field6_swap`) et fixe exactement `𝒟`. Si `γ` part de `𝒟`, `swapFun ∘ γ` est une
   autre trajectoire de même donnée initiale ; par unicité, `swapFun ∘ γ = γ`.
4. `exists_scalar_of_isTrajectoryOn_field6` : une telle trajectoire est le relevé `ιD ∘ ψ`
   d'une trajectoire `ψ` du système scalaire (`c = √2`, `u = 0`).

**Périmètre.** Ce sont des énoncés sur le flot planaire `field6`. Pour le réseau, ils
s'appliquent entre deux événements, via `isTrajectoryOn_field6_of_network` (C1c).
-/

open Set Real

namespace IWS.AnnexC

local notation "ℝ⁶" => EuclideanSpace ℝ (Fin 6)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ## `field6` est localement lipschitzien -/

/-- `field6` où la norme `‖θ‖` est remplacée par une variable indépendante `n`. -/
private noncomputable def field6Aux (p : PlanarParams) (q : ℝ⁶ × ℝ) : ℝ⁶ :=
  !₂[q.1 2, q.1 3,
    -(p.γ₀ + p.γ₁ * q.2) * q.1 2 - (q.1 0 - kap p.lam (sqθ q.1) * dotθh q.1 * q.1 4)
      + p.ζ * tanh (q.1 0),
    -(p.γ₀ + p.γ₁ * q.2) * q.1 3 - (q.1 1 - kap p.lam (sqθ q.1) * dotθh q.1 * q.1 5)
      + p.ζ * tanh (q.1 1),
    p.α * tanh (q.1 0) - p.β * q.1 4,
    p.α * tanh (q.1 1) - p.β * q.1 5]

private lemma field6_eq_field6Aux (p : PlanarParams) :
    field6 p = field6Aux p ∘ (fun z => (id z, √(sqθ z))) := rfl

private lemma contDiff_field6Aux (p : PlanarParams) (hlam : 0 ≤ p.lam) :
    ContDiff ℝ 1 (field6Aux p) := by
  rw [contDiff_piLp]
  have hc : ∀ i : Fin 6, ContDiff ℝ 1 (fun q : ℝ⁶ × ℝ => q.1 i) := fun i =>
    ((contDiff_piLp _).mp contDiff_id i).comp contDiff_fst
  have hn : ContDiff ℝ 1 (fun q : ℝ⁶ × ℝ => q.2) := contDiff_snd
  have hS : ContDiff ℝ 1 (fun q : ℝ⁶ × ℝ => sqθ q.1) := ((hc 4).pow 2).add ((hc 5).pow 2)
  have hP : ContDiff ℝ 1 (fun q : ℝ⁶ × ℝ => dotθh q.1) :=
    ((hc 4).mul (hc 0)).add ((hc 5).mul (hc 1))
  have hden : ∀ q : ℝ⁶ × ℝ, (1 : ℝ) + (1 + p.lam) * sqθ q.1 ≠ 0 := by
    intro q
    have h0 : 0 ≤ sqθ q.1 := by unfold sqθ; positivity
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + p.lam) h0
    exact ne_of_gt (by linarith)
  have hκ : ContDiff ℝ 1 (fun q : ℝ⁶ × ℝ => kap p.lam (sqθ q.1)) :=
    contDiff_const.div (contDiff_const.add (contDiff_const.mul hS)) hden
  have ht : ∀ i : Fin 6, ContDiff ℝ 1 (fun q : ℝ⁶ × ℝ => tanh (q.1 i)) := fun i =>
    Real.contDiff_tanh.comp (hc i)
  intro i
  fin_cases i
  · exact hc 2
  · exact hc 3
  · exact (((contDiff_const.add (contDiff_const.mul hn)).neg.mul (hc 2)).sub
      ((hc 0).sub ((hκ.mul hP).mul (hc 4)))).add (contDiff_const.mul (ht 0))
  · exact (((contDiff_const.add (contDiff_const.mul hn)).neg.mul (hc 3)).sub
      ((hc 1).sub ((hκ.mul hP).mul (hc 5)))).add (contDiff_const.mul (ht 1))
  · exact (contDiff_const.mul (ht 0)).sub (contDiff_const.mul (hc 4))
  · exact (contDiff_const.mul (ht 1)).sub (contDiff_const.mul (hc 5))

/-- `‖θ‖ ≤ ‖z‖`. -/
lemma norm_θPart_le (z : ℝ⁶) : ‖θPart z‖ ≤ ‖z‖ := by
  rw [norm_θPart, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [sqθ, Fin.sum_univ_six, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]

/-- `z ↦ ‖θ‖ = √(θ₁² + θ₂²)` est `1`-lipschitzienne. -/
lemma lipschitzWith_sqrt_sqθ : LipschitzWith 1 (fun z : ℝ⁶ => √(sqθ z)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hθ : θPart x - θPart y = θPart (x - y) := by
    ext i; fin_cases i <;> simp [θPart]
  rw [Real.dist_eq, ← norm_θPart, ← norm_θPart, NNReal.coe_one, one_mul, dist_eq_norm]
  calc |‖θPart x‖ - ‖θPart y‖| ≤ ‖θPart x - θPart y‖ := abs_norm_sub_norm_le _ _
    _ = ‖θPart (x - y)‖ := by rw [hθ]
    _ ≤ ‖x - y‖ := norm_θPart_le _

/-- **`field6` est localement lipschitzien** (pour `λ ≥ 0`), y compris en `θ = 0` où il
n'est pas différentiable. -/
theorem locallyLipschitz_field6 (p : PlanarParams) (hlam : 0 ≤ p.lam) :
    LocallyLipschitz (field6 p) := by
  rw [field6_eq_field6Aux]
  exact (contDiff_field6Aux p hlam).locallyLipschitz.comp
    (LocallyLipschitz.id.prodMk lipschitzWith_sqrt_sqθ.locallyLipschitz)

/-! ## Unicité des trajectoires -/

private lemma isIntegralCurveOn_of_isTrajectoryOn {p : PlanarParams} {Y : Type*}
    {s₆ : ContinuousSystem ℝ⁶ Unit Y} (hF₆ : ∀ t z, s₆.F t z () = field6 p z)
    {γ : ℝ → ℝ⁶} {I : Set ℝ} (h : s₆.IsTrajectoryOn (fun _ => ()) γ I) :
    IsIntegralCurveOn γ (fun _ => field6 p) I := by
  intro t ht
  simpa [ContinuousSystem.vectorField, hF₆] using h t ht

/-- **Unicité des trajectoires de `field6`** sur un segment `[a, b]`. -/
theorem eqOn_of_isTrajectoryOn_field6 (p : PlanarParams) (hlam : 0 ≤ p.lam) {Y : Type*}
    {s₆ : ContinuousSystem ℝ⁶ Unit Y} (hF₆ : ∀ t z, s₆.F t z () = field6 p z)
    {γ₁ γ₂ : ℝ → ℝ⁶} {a b : ℝ} (h₁ : s₆.IsTrajectoryOn (fun _ => ()) γ₁ (Icc a b))
    (h₂ : s₆.IsTrajectoryOn (fun _ => ()) γ₂ (Icc a b)) (ha : γ₁ a = γ₂ a) :
    EqOn γ₁ γ₂ (Icc a b) :=
  IWS.Analysis.eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz (locallyLipschitz_field6 p hlam)
    (isIntegralCurveOn_of_isTrajectoryOn hF₆ h₁) (isIntegralCurveOn_of_isTrajectoryOn hF₆ h₂) ha

/-! ## Invariance de `𝒟` -/

/-- `𝒟` est exactement l'ensemble des points fixes de l'échange. -/
theorem swapFun_eq_self_iff (z : ℝ⁶) : swapFun z = z ↔ z ∈ range ιD := by
  constructor
  · intro h
    have h0 : z 1 = z 0 := by simpa [swapFun] using congrFun (congrArg (⇑) h) 0
    have h2 : z 3 = z 2 := by simpa [swapFun] using congrFun (congrArg (⇑) h) 2
    have h4 : z 5 = z 4 := by simpa [swapFun] using congrFun (congrArg (⇑) h) 4
    refine ⟨!₂[z 0, z 2, z 4], ?_⟩
    ext i; fin_cases i <;> simp [ιD, h0, h2, h4]
  · rintro ⟨w, rfl⟩
    ext i; fin_cases i <;> simp [ιD, swapFun]

/-- **`𝒟` est invariant par le flot de `field6`.** Une trajectoire sur `[a, b]` issue d'un
point de `𝒟` reste dans `𝒟`. -/
theorem mem_range_ιD_of_isTrajectoryOn_field6 (p : PlanarParams) (hlam : 0 ≤ p.lam) {Y : Type*}
    {s₆ : ContinuousSystem ℝ⁶ Unit Y} (hF₆ : ∀ t z, s₆.F t z () = field6 p z)
    {γ : ℝ → ℝ⁶} {a b : ℝ} (h : s₆.IsTrajectoryOn (fun _ => ()) γ (Icc a b))
    (ha : γ a ∈ range ιD) : ∀ t ∈ Icc a b, γ t ∈ range ιD := by
  have hγ := isIntegralCurveOn_of_isTrajectoryOn hF₆ h
  have hswap : IsIntegralCurveOn (fun t => (swapEquiv : ℝ⁶ →L[ℝ] ℝ⁶) (γ t))
      (fun _ => field6 p) (Icc a b) :=
    IWS.Interop.IsIntegralCurveOn.map_clm (swapEquiv : ℝ⁶ →L[ℝ] ℝ⁶) hγ
      (fun t _ => by simp [field6_swap])
  have heq := IWS.Analysis.eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz
    (locallyLipschitz_field6 p hlam) hswap hγ (by simpa using (swapFun_eq_self_iff _).mpr ha)
  intro t ht
  exact (swapFun_eq_self_iff _).mp (by simpa using heq ht)

/-- La projection `𝒟 → ℝ³`, `(h, v, θ) ↦ (h₁, v₁, θ₁)`, inverse à gauche de `ιD`. -/
noncomputable def πD (z : ℝ⁶) : ℝ³ := !₂[z 0, z 2, z 4]

/-- `πD` comme application linéaire continue. -/
noncomputable def πDL : ℝ⁶ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := πD
      map_add' := fun x y => by ext i; fin_cases i <;> simp [πD]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [πD] }

@[simp] lemma πDL_apply (z : ℝ⁶) : πDL z = πD z := rfl

@[simp] lemma πD_ιD (w : ℝ³) : πD (ιD w) = w := by
  ext i; fin_cases i <;> simp [πD, ιD]

/-- **Réciproque de C1d.** Toute trajectoire de `field6` sur `[a, b]` issue de `𝒟` est le relevé
`ιD ∘ ψ` d'une trajectoire `ψ` du système scalaire (`c = √2`, `u = 0`). On peut prendre
`ψ = πD ∘ γ`. -/
theorem exists_scalar_of_isTrajectoryOn_field6 (p : PlanarParams) (hlam : 0 ≤ p.lam)
    {Y Y' : Type*} {s₃ : ContinuousSystem ℝ³ Unit Y}
    (hF₃ : ∀ t z, s₃.F t z () = field (p.toScalar √2) z)
    {s₆ : ContinuousSystem ℝ⁶ Unit Y'} (hF₆ : ∀ t z, s₆.F t z () = field6 p z)
    {γ : ℝ → ℝ⁶} {a b : ℝ} (h : s₆.IsTrajectoryOn (fun _ => ()) γ (Icc a b))
    (ha : γ a ∈ range ιD) :
    s₃.IsTrajectoryOn (fun _ => ()) (fun t => πD (γ t)) (Icc a b) ∧
      EqOn γ (fun t => ιD (πD (γ t))) (Icc a b) := by
  have hD := mem_range_ιD_of_isTrajectoryOn_field6 p hlam hF₆ h ha
  have hlift : EqOn γ (fun t => ιD (πD (γ t))) (Icc a b) := by
    intro t ht
    obtain ⟨w, hw⟩ := hD t ht
    simp [← hw]
  refine ⟨?_, hlift⟩
  have hγ := isIntegralCurveOn_of_isTrajectoryOn hF₆ h
  have hψ := IWS.Interop.IsIntegralCurveOn.map_clm (v' := s₃.vectorField (fun _ => ())) πDL hγ
    (fun t ht => by
      obtain ⟨w, hw⟩ := hD t ht
      simp [ContinuousSystem.vectorField, hF₃, ← hw, field6_ιD p hlam])
  simpa [ContinuousSystem.IsTrajectoryOn] using hψ

end IWS.AnnexC
