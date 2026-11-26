import IWS.AnnexD.ForcedSystem

/-!
# Annexe D, D1 : le repos exact reste invariant

Annexe D, `prop:D-repos-invariant`. Si `x(0) = 0` et `v(0) = 0`, alors, quelle que soit la
trace, `ẋ = 0` et `v̇ = 0`. Par unicité, `x ≡ 0` et `v ≡ 0`, et la trace suit l'équation
autonome `θ̇ = gw - βθ`, de solution explicite

  `θ(t) = gw/β + (θ(t₀) - gw/β) e^{-β(t - t₀)}`   (`restTrace`).

* `eq_restState_of_isTrajectoryOn` : une trajectoire issue de `{x = 0, v = 0}` est exactement
  `(0, 0, restTrace)` ;
* `isForwardInvariant_rest` : `{x = 0, v = 0}` est positivement invariant, **pour toute
  intensité** `g` ;
* `tendsto_rest` : si `β > 0`, la trajectoire converge vers `(0, 0, gw/β)`.

Les énoncés valent pour tout `ScalarParams` (donc pour tout `g`, `w` et `c`). L'unicité vient de
`locallyLipschitz_field` (D0).
-/

open Real Set Filter Topology

namespace IWS.AnnexD

open IWS.AnnexC

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- La trace sur le repos : `θ(t) = u/β + (θ₀ - u/β) e^{-β(t - t₀)}`. -/
noncomputable def restTrace (p : ScalarParams) (θ₀ t₀ t : ℝ) : ℝ :=
  p.u / p.β + (θ₀ - p.u / p.β) * Real.exp (-p.β * (t - t₀))

lemma restTrace_start (p : ScalarParams) (θ₀ t₀ : ℝ) : restTrace p θ₀ t₀ t₀ = θ₀ := by
  simp [restTrace]

lemma hasDerivAt_restTrace (p : ScalarParams) (hβ : p.β ≠ 0) (θ₀ t₀ t : ℝ) :
    HasDerivAt (restTrace p θ₀ t₀) (p.u - p.β * restTrace p θ₀ t₀ t) t := by
  have h1 : HasDerivAt (fun s => -p.β * (s - t₀)) (-p.β) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-p.β)
  have h2 := (h1.exp.const_mul (θ₀ - p.u / p.β)).const_add (p.u / p.β)
  have hf : restTrace p θ₀ t₀ =
      fun s => p.u / p.β + (θ₀ - p.u / p.β) * Real.exp (-p.β * (s - t₀)) := rfl
  rw [hf]
  refine h2.congr_deriv ?_
  field_simp
  ring

private lemma hasDerivAt_vec3 {f : ℝ → ℝ³} {f' : ℝ³} {x : ℝ}
    (h : ∀ k, HasDerivAt (fun t => f t k) (f' k) x) : HasDerivAt f f' x := by
  have hpi : HasDerivAt (fun t => (WithLp.ofLp (f t) : Fin 3 → ℝ)) (WithLp.ofLp f') x :=
    hasDerivAt_pi.2 h
  have := (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt x hpi
  convert this using 1
  · funext t; simp
  · simp

/-- L'état de repos `(0, 0, restTrace)`. -/
noncomputable def restState (p : ScalarParams) (θ₀ t₀ t : ℝ) : ℝ³ := !₂[0, 0, restTrace p θ₀ t₀ t]

lemma hasDerivAt_restState (p : ScalarParams) (hβ : p.β ≠ 0) (θ₀ t₀ t : ℝ) :
    HasDerivAt (restState p θ₀ t₀) (field p (restState p θ₀ t₀ t)) t := by
  refine hasDerivAt_vec3 fun k => ?_
  fin_cases k
  · simpa [restState, field] using hasDerivAt_const t (0 : ℝ)
  · simpa [restState, field] using hasDerivAt_const t (0 : ℝ)
  · simpa [restState, field] using hasDerivAt_restTrace p hβ θ₀ t₀ t

/-- **Le repos exact est conservé** (`prop:D-repos-invariant`). Une trajectoire sur `[a, b]`
avec `x(a) = 0` et `v(a) = 0` est `(0, 0, restTrace)`. -/
theorem eq_restState_of_isTrajectoryOn (p : ScalarParams) (hlam : 0 ≤ p.lam) (hβ : p.β ≠ 0)
    {Y : Type*} {sys : ContinuousSystem ℝ³ Unit Y} (hF : ∀ t z, sys.F t z () = field p z)
    {γ : ℝ → ℝ³} {a b : ℝ} (hγ : sys.IsTrajectoryOn (fun _ => ()) γ (Icc a b))
    (h0 : γ a 0 = 0) (h1 : γ a 1 = 0) :
    EqOn γ (restState p (γ a 2) a) (Icc a b) := by
  have hψ : IsIntegralCurveOn (restState p (γ a 2) a) (fun _ => field p) (Icc a b) :=
    fun t _ => (hasDerivAt_restState p hβ (γ a 2) a t).hasDerivWithinAt
  have hstart : γ a = restState p (γ a 2) a a := by
    ext k; fin_cases k <;> simp [restState, restTrace_start, h0, h1]
  exact IWS.Analysis.eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz
    (locallyLipschitz_field p hlam) (isIntegralCurveOn_field_of_isTrajectoryOn hF hγ) hψ hstart

/-- **`{x = 0, v = 0}` est positivement invariant, pour toute intensité `g`.** -/
theorem isForwardInvariant_rest (p : ScalarParams) (hlam : 0 ≤ p.lam) (hβ : p.β ≠ 0)
    {Y : Type*} {sys : ContinuousSystem ℝ³ Unit Y} (hF : ∀ t z, sys.F t z () = field p z) :
    sys.IsForwardInvariant (fun _ => ()) {z : ℝ³ | z 0 = 0 ∧ z 1 = 0} := by
  intro a b γ hγ ha t ht
  rw [eq_restState_of_isTrajectoryOn p hlam hβ hF hγ ha.1 ha.2 ht]
  simp [restState]

/-- **La trace se charge vers `gw/β`** : une trajectoire sur `[a, +∞)` issue du repos converge
vers `(0, 0, u/β)` si `β > 0`. -/
theorem tendsto_rest (p : ScalarParams) (hlam : 0 ≤ p.lam) (hβ : 0 < p.β)
    {Y : Type*} {sys : ContinuousSystem ℝ³ Unit Y} (hF : ∀ t z, sys.F t z () = field p z)
    {γ : ℝ → ℝ³} {a : ℝ} (hγ : sys.IsTrajectoryOn (fun _ => ()) γ (Ici a))
    (h0 : γ a 0 = 0) (h1 : γ a 1 = 0) :
    Tendsto γ atTop (𝓝 !₂[0, 0, p.u / p.β]) := by
  have heq : ∀ t ≥ a, γ t = restState p (γ a 2) a t := fun t ht =>
    eq_restState_of_isTrajectoryOn p hlam hβ.ne' hF (hγ.mono Icc_subset_Ici_self) h0 h1
      ⟨ht, le_rfl⟩
  have hexp : Tendsto (fun t => Real.exp (-p.β * (t - a))) atTop (𝓝 0) := by
    have h0' : Tendsto (fun t : ℝ => t - a) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-a) tendsto_id
    exact Real.tendsto_exp_atBot.comp (h0'.const_mul_atTop_of_neg (by linarith))
  have htr : Tendsto (restTrace p (γ a 2) a) atTop (𝓝 (p.u / p.β)) := by
    have hf : restTrace p (γ a 2) a =
        fun t => p.u / p.β + (γ a 2 - p.u / p.β) * Real.exp (-p.β * (t - a)) := rfl
    rw [hf]
    simpa using (hexp.const_mul (γ a 2 - p.u / p.β)).const_add (p.u / p.β)
  have hcont : Continuous (fun r : ℝ => (!₂[0, 0, r] : ℝ³)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop
  have := (hcont.tendsto _).comp htr
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop a] with t ht
  simp [heq t ht, restState]

end IWS.AnnexD
