import IWS.AnnexD.ForcedSystem
import IWS.AnnexC.ScalarSymmetry
import IWS.Interop.LeanForControl

/-!
# Annexe D, D8a : réductions exactes sous couplage mutuel

Annexe D, § « Réductions exactes sous couplage mutuel ». Deux copies identiques du système
scalaire sont couplées symétriquement par leur trace : chacune reçoit dans sa trace l'écriture
`g tanh x` de l'autre. Sur `ℝ³ × ℝ³`, le champ couplé est

  `F(z_A, z_B) = (field(z_A) + (0, 0, g tanh x_B), field(z_B) + (0, 0, g tanh x_A))`
  (`coupledField`).

C'est le modèle **défini ici**, conforme au manuscrit (« deux systèmes identiques,
symétriquement couplés ») : il n'est pas dérivé du réseau de l'Annexe A.

## Résultats

Les sous-espaces sont définis sur l'**état complet** `(h, v, θ)` :
* sous-espace **aligné** `z_B = z_A` : invariant (`mem_aligned_of_isTrajectoryOn`) et réduit
  exactement au système scalaire avec `α_eff = α + g` (`coupledField_aligned`) ;
* sous-espace **antipodal** `z_B = -z_A` : invariant (`mem_antipodal_of_isTrajectoryOn`) et réduit
  exactement au système scalaire avec `α_eff = α - g` (`coupledField_antipodal`). Pour `g > α`,
  `α_eff < 0` : le champ l'accepte, puisque `ScalarParams` ne contraint pas le signe de `α`.

L'invariance s'obtient sans théorème d'existence : l'échange `(z_A, z_B) ↦ (z_B, z_A)` et
l'antiéchange `(z_A, z_B) ↦ (-z_B, -z_A)` laissent le champ invariant et fixent exactement ces
sous-espaces. On conclut par l'unicité (`locallyLipschitz_coupledField`).
-/

open Real Set

namespace IWS.AnnexD

open IWS.AnnexC

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- L'écriture `(0, 0, c)` dans la trace. -/
noncomputable def traceInput (c : ℝ) : ℝ³ := !₂[0, 0, c]

lemma field_add_traceInput (p : ScalarParams) (c : ℝ) (z : ℝ³) :
    field p z + traceInput c = field { p with u := p.u + c } z := by
  ext i; fin_cases i <;> simp [field, traceInput]
  ring

/-- Le champ de deux copies couplées symétriquement par la trace. -/
noncomputable def coupledField (p : ScalarParams) (g : ℝ) (q : ℝ³ × ℝ³) : ℝ³ × ℝ³ :=
  (field p q.1 + traceInput (g * tanh (q.2 0)), field p q.2 + traceInput (g * tanh (q.1 0)))

/-- **Réduction alignée** : `F(z, z) = (f_{α+g}(z), f_{α+g}(z))`, sans forçage. -/
theorem coupledField_aligned (p : ScalarParams) (hu : p.u = 0) (g : ℝ) (z : ℝ³) :
    coupledField p g (z, z) =
      (field { p with α := p.α + g } z, field { p with α := p.α + g } z) := by
  have h : field p z + traceInput (g * tanh (z 0)) = field { p with α := p.α + g } z := by
    ext i; fin_cases i <;> simp [field, traceInput, hu]
    ring
  simp [coupledField, h]

/-- **Réduction antipodale** : `F(z, -z) = (f_{α-g}(z), -f_{α-g}(z))`, sans forçage. -/
theorem coupledField_antipodal (p : ScalarParams) (hu : p.u = 0) (g : ℝ) (z : ℝ³) :
    coupledField p g (z, -z) =
      (field { p with α := p.α - g } z, -field { p with α := p.α - g } z) := by
  have h1 : field p z + traceInput (g * tanh ((-z) 0)) = field { p with α := p.α - g } z := by
    ext i; fin_cases i <;> simp [field, traceInput, hu, Real.tanh_neg]
    ring
  have h2 : field p (-z) + traceInput (g * tanh (z 0)) = -field { p with α := p.α - g } z := by
    rw [← field_neg { p with α := p.α - g } hu z]
    ext i; fin_cases i <;> simp [field, traceInput, hu, Real.tanh_neg, abs_neg, mul_neg,
      mpar_neg]
    ring
  simp only [coupledField, h1, h2]

/-! ## Symétries et invariance -/

/-- L'échange `(z_A, z_B) ↦ (z_B, z_A)`. -/
noncomputable def swapL : (ℝ³ × ℝ³) →L[ℝ] (ℝ³ × ℝ³) :=
  (ContinuousLinearMap.snd ℝ ℝ³ ℝ³).prod (ContinuousLinearMap.fst ℝ ℝ³ ℝ³)

/-- L'antiéchange `(z_A, z_B) ↦ (-z_B, -z_A)`. -/
noncomputable def antiSwapL : (ℝ³ × ℝ³) →L[ℝ] (ℝ³ × ℝ³) := -swapL

@[simp] lemma swapL_apply (q : ℝ³ × ℝ³) : swapL q = (q.2, q.1) := rfl
@[simp] lemma antiSwapL_apply (q : ℝ³ × ℝ³) : antiSwapL q = (-q.2, -q.1) := rfl

lemma coupledField_swap (p : ScalarParams) (g : ℝ) (q : ℝ³ × ℝ³) :
    coupledField p g (swapL q) = swapL (coupledField p g q) := rfl

/-- `field_{u = -c}(-z) = -field_{u = c}(z)`. -/
private lemma field_neg_traceInput (p : ScalarParams) (hu : p.u = 0) (c : ℝ) (z : ℝ³) :
    field p (-z) + traceInput (-c) = -(field p z + traceInput c) := by
  ext i; fin_cases i <;> simp [field, traceInput, hu, Real.tanh_neg, abs_neg, mul_neg, mpar_neg]
    <;> ring

lemma coupledField_antiSwap (p : ScalarParams) (hu : p.u = 0) (g : ℝ) (q : ℝ³ × ℝ³) :
    coupledField p g (antiSwapL q) = antiSwapL (coupledField p g q) := by
  simp only [antiSwapL_apply, coupledField]
  have h1 := field_neg_traceInput p hu (g * tanh (q.1 0)) q.2
  have h2 := field_neg_traceInput p hu (g * tanh (q.2 0)) q.1
  rw [show g * tanh ((-q.1) 0) = -(g * tanh (q.1 0)) by simp [Real.tanh_neg],
    show g * tanh ((-q.2) 0) = -(g * tanh (q.2 0)) by simp [Real.tanh_neg], h1, h2]

/-- Le champ couplé est localement lipschitzien. -/
theorem locallyLipschitz_coupledField (p : ScalarParams) (hlam : 0 ≤ p.lam) (g : ℝ) :
    LocallyLipschitz (coupledField p g) := by
  have hf := locallyLipschitz_field p hlam
  have hT : ContDiff ℝ 1 (fun q : ℝ³ × ℝ³ =>
      (traceInput (g * tanh (q.2 0)), traceInput (g * tanh (q.1 0)))) := by
    have h0 : ContDiff ℝ 1 (fun z : ℝ³ => z 0) := (contDiff_piLp _).mp contDiff_id 0
    have hti : ContDiff ℝ 1 (fun c : ℝ => traceInput c) := by
      rw [contDiff_piLp]; intro i; fin_cases i <;> simp [traceInput] <;> fun_prop
    exact (hti.comp (contDiff_const.mul (Real.contDiff_tanh.comp (h0.comp contDiff_snd)))).prodMk
      (hti.comp (contDiff_const.mul (Real.contDiff_tanh.comp (h0.comp contDiff_fst))))
  have hF : LocallyLipschitz (fun q : ℝ³ × ℝ³ => (field p q.1, field p q.2)) :=
    (hf.comp LipschitzWith.prod_fst.locallyLipschitz).prodMk
      (hf.comp LipschitzWith.prod_snd.locallyLipschitz)
  have hfun : coupledField p g = fun q => (field p q.1, field p q.2) +
      (traceInput (g * tanh (q.2 0)), traceInput (g * tanh (q.1 0))) := by
    funext q; rfl
  rw [hfun]
  exact hF.add hT.locallyLipschitz

/-- Une trajectoire du système couplé. -/
private lemma isIntegralCurveOn_of_traj {p : ScalarParams} {g : ℝ} {Y : Type*}
    {sys : ContinuousSystem (ℝ³ × ℝ³) Unit Y} (hF : ∀ t q, sys.F t q () = coupledField p g q)
    {γ : ℝ → ℝ³ × ℝ³} {I : Set ℝ} (h : sys.IsTrajectoryOn (fun _ => ()) γ I) :
    IsIntegralCurveOn γ (fun _ => coupledField p g) I := by
  intro t ht
  simpa [ContinuousSystem.vectorField, hF] using h t ht

private lemma mem_fix_of_equivariant {p : ScalarParams} (hlam : 0 ≤ p.lam) {g : ℝ}
    (L : (ℝ³ × ℝ³) →L[ℝ] (ℝ³ × ℝ³)) (hL : ∀ q, coupledField p g (L q) = L (coupledField p g q))
    {γ : ℝ → ℝ³ × ℝ³} {a b : ℝ} (hγ : IsIntegralCurveOn γ (fun _ => coupledField p g) (Icc a b))
    (ha : L (γ a) = γ a) : ∀ t ∈ Icc a b, L (γ t) = γ t := by
  have hLγ : IsIntegralCurveOn (fun t => L (γ t)) (fun _ => coupledField p g) (Icc a b) :=
    IWS.Interop.IsIntegralCurveOn.map_clm L hγ (fun t _ => hL _)
  exact IWS.Analysis.eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz
    (locallyLipschitz_coupledField p hlam g) hLγ hγ ha

/-- **Le sous-espace aligné `z_B = z_A` est invariant.** -/
theorem mem_aligned_of_isTrajectoryOn (p : ScalarParams) (hlam : 0 ≤ p.lam) (g : ℝ) {Y : Type*}
    {sys : ContinuousSystem (ℝ³ × ℝ³) Unit Y} (hF : ∀ t q, sys.F t q () = coupledField p g q)
    {γ : ℝ → ℝ³ × ℝ³} {a b : ℝ} (hγ : sys.IsTrajectoryOn (fun _ => ()) γ (Icc a b))
    (ha : (γ a).2 = (γ a).1) : ∀ t ∈ Icc a b, (γ t).2 = (γ t).1 := by
  intro t ht
  have h := mem_fix_of_equivariant hlam swapL (coupledField_swap p g)
    (isIntegralCurveOn_of_traj hF hγ) (by simp [Prod.ext_iff, ha]) t ht
  simp only [swapL_apply, Prod.ext_iff] at h
  exact h.1

/-- **Le sous-espace antipodal `z_B = -z_A` est invariant** (sans forçage). -/
theorem mem_antipodal_of_isTrajectoryOn (p : ScalarParams) (hlam : 0 ≤ p.lam) (hu : p.u = 0)
    (g : ℝ) {Y : Type*} {sys : ContinuousSystem (ℝ³ × ℝ³) Unit Y}
    (hF : ∀ t q, sys.F t q () = coupledField p g q)
    {γ : ℝ → ℝ³ × ℝ³} {a b : ℝ} (hγ : sys.IsTrajectoryOn (fun _ => ()) γ (Icc a b))
    (ha : (γ a).2 = -(γ a).1) : ∀ t ∈ Icc a b, (γ t).2 = -(γ t).1 := by
  intro t ht
  have h := mem_fix_of_equivariant hlam antiSwapL (coupledField_antiSwap p hu g)
    (isIntegralCurveOn_of_traj hF hγ) (by simp [Prod.ext_iff, ha]) t ht
  simp only [antiSwapL_apply, Prod.ext_iff] at h
  rw [← h.1, neg_neg]

/-- **Réduction des trajectoires alignées** : une trajectoire couplée issue du sous-espace
aligné est `(ψ, ψ)`, où `ψ` est une trajectoire du système scalaire avec `α_eff = α + g`. -/
theorem isTrajectoryOn_aligned (p : ScalarParams) (hlam : 0 ≤ p.lam) (hu : p.u = 0) (g : ℝ)
    {Y Y' : Type*} {sys : ContinuousSystem (ℝ³ × ℝ³) Unit Y}
    (hF : ∀ t q, sys.F t q () = coupledField p g q)
    {s₃ : ContinuousSystem ℝ³ Unit Y'} (hF₃ : ∀ t z, s₃.F t z () = field { p with α := p.α + g } z)
    {γ : ℝ → ℝ³ × ℝ³} {a b : ℝ} (hγ : sys.IsTrajectoryOn (fun _ => ()) γ (Icc a b))
    (ha : (γ a).2 = (γ a).1) :
    s₃.IsTrajectoryOn (fun _ => ()) (fun t => (γ t).1) (Icc a b) ∧
      ∀ t ∈ Icc a b, (γ t).2 = (γ t).1 := by
  have hal := mem_aligned_of_isTrajectoryOn p hlam g hF hγ ha
  refine ⟨?_, hal⟩
  have h := IWS.Interop.IsIntegralCurveOn.map_clm (v' := s₃.vectorField (fun _ => ()))
    (ContinuousLinearMap.fst ℝ ℝ³ ℝ³) (isIntegralCurveOn_of_traj hF hγ) (fun t ht => by
      have hq : γ t = ((γ t).1, (γ t).1) := Prod.ext rfl (hal t ht)
      simp only [ContinuousSystem.vectorField, hF₃, ContinuousLinearMap.coe_fst']
      rw [hq, coupledField_aligned p hu])
  simpa [ContinuousSystem.IsTrajectoryOn] using h

/-- **Réduction des trajectoires antipodales** : une trajectoire couplée issue du sous-espace
antipodal est `(ψ, -ψ)`, où `ψ` est une trajectoire du système scalaire avec
`α_eff = α - g`. -/
theorem isTrajectoryOn_antipodal (p : ScalarParams) (hlam : 0 ≤ p.lam) (hu : p.u = 0) (g : ℝ)
    {Y Y' : Type*} {sys : ContinuousSystem (ℝ³ × ℝ³) Unit Y}
    (hF : ∀ t q, sys.F t q () = coupledField p g q)
    {s₃ : ContinuousSystem ℝ³ Unit Y'} (hF₃ : ∀ t z, s₃.F t z () = field { p with α := p.α - g } z)
    {γ : ℝ → ℝ³ × ℝ³} {a b : ℝ} (hγ : sys.IsTrajectoryOn (fun _ => ()) γ (Icc a b))
    (ha : (γ a).2 = -(γ a).1) :
    s₃.IsTrajectoryOn (fun _ => ()) (fun t => (γ t).1) (Icc a b) ∧
      ∀ t ∈ Icc a b, (γ t).2 = -(γ t).1 := by
  have hap := mem_antipodal_of_isTrajectoryOn p hlam hu g hF hγ ha
  refine ⟨?_, hap⟩
  have h := IWS.Interop.IsIntegralCurveOn.map_clm (v' := s₃.vectorField (fun _ => ()))
    (ContinuousLinearMap.fst ℝ ℝ³ ℝ³) (isIntegralCurveOn_of_traj hF hγ) (fun t ht => by
      have hq : γ t = ((γ t).1, -(γ t).1) := Prod.ext rfl (hap t ht)
      simp only [ContinuousSystem.vectorField, hF₃, ContinuousLinearMap.coe_fst']
      rw [hq, coupledField_antipodal p hu])
  simpa [ContinuousSystem.IsTrajectoryOn] using h

end IWS.AnnexD
