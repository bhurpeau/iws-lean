import LeanForControl.Stability.Continuous.Chetaev
import LeanForControl.Stability.Continuous.Linearization
import IWS.Analysis.BlockDiagonalization
import IWS.Analysis.LocalLinearization

/-!
# Chetaev et méthode indirecte instable sous régularité minimale (C3 bis)

Le pendant instable de `LocalLinearization.lean`. Le théorème de Chetaev de LeanForControl
(`unstable_of_exponential_chetaev`) et la branche instable de la méthode indirecte
(`unstable_of_exists_complex_eigenvalue_re_pos`) supposent `ContDiff ℝ 1 f` **globalement**.
La démonstration n'en utilise que trois conséquences.

1. **L'existence d'une trajectoire tronquée.** Le champ `b • f`, où `b` est une fonction
   plateau à support dans `B̄(x_eq, 2ρ)`, doit être globalement lipschitzien pour appliquer
   Picard–Lindelöf. Il suffit que `f` soit continu et lipschitzien sur `B̄(x_eq, 2ρ)`, d'après
   le lemme `lipschitzWith_smul_of_lipschitzOnWith` de LeanForControl.
2. **La continuité de la dérivée de Lie** `x ↦ DV(x) f(x)` : la continuité de `f` suffit.
3. **Le contrôle du reste de linéarisation** dans le certificat quadratique : la
   différentiabilité de Fréchet de `f` au point d'équilibre suffit.

On obtient ainsi le résultat symétrique de la branche stable :

  `Re σ(A) < 0` ⟹ stabilité exponentielle locale,
  `∃ μ ∈ σ(A), Re μ > 0` ⟹ instabilité,

sans jamais supposer `f` de classe `C¹` au voisinage de l'équilibre.

Pour IWS, cela traite l'origine lorsque `ζ > 1`. Le champ y est lipschitzien et
Fréchet-différentiable, mais il n'est `C¹` sur aucun voisinage, à cause du terme `γ₁‖θ‖v`.

**Provenance.** Les preuves `exists_cutoff_forward_segment` (modifiée), puis
`unstable_of_cutoff_segment_escape`, `curve_stays_in_open_of_nonneg_certificate_deriv`,
`exists_pos_lieDerivative_lower_bound_on_superlevel`,
`solution_stays_in_region_and_above_initial_certificate`,
`exists_cutoff_segment_reaching_radius_of_geometric_chetaev`, `unstable_of_geometric_chetaev`
et `unstable_of_exponential_chetaev` viennent de
`LeanForControl/Stability/Continuous/Chetaev.lean`. `exists_centered_quadratic_seed` et
`unstable_of_quadratic_certificate` viennent de
`LeanForControl/Stability/Continuous/Linearization.lean`. Toutes sont tirées de
AnandGokhale/LeanForControl (Apache-2.0, commit `21cb162`) et ne diffèrent de l'original que
par les hypothèses de régularité du champ. Ce sont de bons candidats de contribution en amont.
-/

open Filter Function Metric Set Topology ContinuousSystem
open scoped ContDiff NNReal Topology

namespace IWS

section Chetaev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Trajectoire tronquée sous hypothèse lipschitzienne locale.** Si `f` est continu et
lipschitzien sur `B̄(x_eq, 2ρ)`, il existe, pour tout `T` et tout `x₀`, une courbe issue de
`x₀`, continue sur `[0, T]`, dont la dérivée vaut `f(φ t)` tant que `φ t ∈ B̄(x_eq, ρ)`. -/
private theorem exists_cutoff_forward_segment
    (f : E → E) (hf_cont : Continuous f) (x_eq : E)
    {ρ T : ℝ} (hρ : 0 < ρ) {K : ℝ≥0} (hf_lip : LipschitzOnWith K f (closedBall x_eq (2 * ρ)))
    (x₀ : E) :
    ∃ φ : ℝ → E, φ 0 = x₀ ∧ ContinuousOn φ (Icc 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ‖φ t - x_eq‖ ≤ ρ →
        HasDerivWithinAt φ (f (φ t)) (Icc 0 T) t := by
  let b : ContDiffBump x_eq := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  let g : E → E := fun x ↦ b x • f x
  obtain ⟨M, hM⟩ := (b.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport
    b.hasCompactSupport (by norm_num)
  obtain ⟨B, hB⟩ := (isCompact_closedBall x_eq (2 * ρ)).exists_bound_of_continuousOn
    hf_cont.continuousOn
  have hB' : ∀ y ∈ closedBall x_eq (2 * ρ), ‖f y‖ ≤ (B.toNNReal : ℝ) :=
    fun y hy => (hB y hy).trans (Real.le_coe_toNNReal B)
  have hχ_le : ∀ y, |b y| ≤ 1 := fun y => abs_le.mpr ⟨by linarith [b.nonneg (x := y)], b.le_one⟩
  have hχ_zero : ∀ y ∉ closedBall x_eq (2 * ρ), b y = 0 := by
    intro y hy
    apply Function.notMem_support.mp
    rw [b.support_eq]
    exact fun h => hy (ball_subset_closedBall h)
  have hg_lip : LipschitzWith (K + M * B.toNNReal) g :=
    lipschitzWith_smul_of_lipschitzOnWith hM hχ_le hχ_zero hf_lip hB'
  obtain ⟨φ, hφ0, hφg⟩ :=
    exists_isIntegralCurveOn_Icc (f := fun _ x ↦ g x) (K := K + M * B.toNNReal)
      (hg_lip.continuous.comp continuous_snd) (fun _ ↦ hg_lip) 0 T x₀
  refine ⟨φ, hφ0, hφg.continuousOn, ?_⟩
  intro t ht hball
  have hb_one : b (φ t) = 1 := by
    apply b.one_of_mem_closedBall
    simpa [Metric.mem_closedBall, dist_eq_norm] using hball
  simpa [g, hb_one] using hφg t ht

omit [FiniteDimensional ℝ E] in
/-- For an input-free system with `s.F t x () = f x`, cutoff curves starting arbitrarily
close to the base point and reaching a fixed positive radius imply `s.Unstable x_eq`.

Restrict to the first sphere hit to obtain a system trajectory on `[0, τ]`. -/
private theorem unstable_of_cutoff_segment_escape {Y : Type*} {s : ContinuousSystem E Unit Y}
    {f : E → E} (hF : ∀ t x, s.F t x () = f x) {x_eq : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hsegments : ∀ δ > 0, ∃ (T : ℝ) (φ : ℝ → E) (t : ℝ),
      ‖φ 0 - x_eq‖ < min δ ρ ∧
      ContinuousOn φ (Icc (0 : ℝ) T) ∧
      (∀ s ∈ Icc (0 : ℝ) T, ‖φ s - x_eq‖ ≤ ρ →
        HasDerivWithinAt φ (f (φ s)) (Icc 0 T) s) ∧
      t ∈ Icc (0 : ℝ) T ∧ ρ ≤ ‖φ t - x_eq‖) :
    s.Unstable x_eq := by
  apply ContinuousSystem.unstable_of_escape hρ
  intro δ hδ
  obtain ⟨T, φ, t₁, hφ0, hφcont, hφderiv, ht₁, hfar⟩ := hsegments δ hδ
  have hφ0δ : ‖φ 0 - x_eq‖ < δ := hφ0.trans_le (min_le_left _ _)
  have hφ0ρ : ‖φ 0 - x_eq‖ < ρ := hφ0.trans_le (min_le_right _ _)
  obtain ⟨τ, hτT, hτeq, hstay⟩ :=
    exists_first_sphere_hit hφcont hφ0ρ ht₁ hfar
  have hφf : s.IsTrajectoryOn (fun _ => ()) φ (Icc 0 τ) := by
    intro t ht
    rw [ContinuousSystem.vectorField_apply, hF]
    exact (hφderiv t ⟨ht.1, ht.2.trans hτT.2⟩ (hstay t ht)).mono
      (Icc_subset_Icc_right hτT.2)
  exact ⟨τ, φ, τ, hφf, hφ0δ, ⟨hτT.1, le_rfl⟩, hτeq.ge⟩

/-- A continuous curve starting in an open region `D` with `V(φ t₀) > 0` stays
in `D` on `[t₀, T]` if `V ∘ φ` is continuous, vanishes at every boundary point
visited on that interval, and has nonnegative derivative at interior times while
the curve is in `D`. It cannot first exit through a zero-value boundary while
the certificate remains at least its positive initial value. No ODE assumption is needed. -/
private theorem curve_stays_in_open_of_nonneg_certificate_deriv
    {E : Type*} [TopologicalSpace E]
    {D : Set E} (hD : IsOpen D) {V : E → ℝ} {φ : ℝ → E} {t₀ T : ℝ}
    (hφ : ContinuousOn φ (Icc t₀ T))
    (hVφ : ContinuousOn (V ∘ φ) (Icc t₀ T))
    (hstart : φ t₀ ∈ D) (hVstart : 0 < V (φ t₀))
    (hboundary_zero : ∀ t ∈ Icc t₀ T, φ t ∈ frontier D → V (φ t) = 0)
    (hderiv : ∀ t ∈ Ioo t₀ T, φ t ∈ D →
      ∃ d : ℝ, HasDerivAt (V ∘ φ) d t ∧ 0 ≤ d) :
    ∀ t ∈ Icc t₀ T, φ t ∈ D := by
  intro t htI
  by_contra hout
  obtain ⟨τ, hτI, hτfront, hstay⟩ :=
    exists_first_boundary_hit_of_exit hD hφ hstart htI hout
  -- Up to the first boundary hit, the certificate is nondecreasing.
  have hderiv_before_exit : ∀ s ∈ Ioo t₀ τ,
      ∃ d : ℝ, HasDerivAt (V ∘ φ) d s ∧ 0 ≤ d := by
    intro s hs
    exact hderiv s ⟨hs.1, hs.2.trans_le (hτI.2.trans htI.2)⟩
      (hstay s ⟨hs.1.le, hs.2⟩)
  have hmono : MonotoneOn (V ∘ φ) (Icc t₀ τ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t₀ τ)
      (hVφ.mono (Icc_subset_Icc_right (hτI.2.trans htI.2)))
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨d, hd, _⟩ := hderiv_before_exit s hs
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨d, hd, hd0⟩ := hderiv_before_exit s hs
      simpa [hd.deriv] using hd0
  have hle : V (φ t₀) ≤ V (φ τ) :=
    hmono (left_mem_Icc.mpr hτI.1) (right_mem_Icc.mpr hτI.1) hτI.1
  rw [hboundary_zero τ ⟨hτI.1, hτI.2.trans htI.2⟩ hτfront] at hle
  linarith

/-- A positive seed `x₀ ∈ D` in the closed `ρ`-ball determines a uniform constant
`γ > 0` such that `γ ≤ DV(x) f(x)` for every
`x ∈ closure D ∩ closedBall x_eq ρ` with `V x₀ ≤ V x`.
Assume global `C¹` regularity of `f` and `V`, boundary vanishing in the ball,
and strict positivity of the Lie derivative on `D` in the ball. The superlevel
set is compact and excludes `∂D` because its certificate values are positive. -/
private theorem exists_pos_lieDerivative_lower_bound_on_superlevel
    {f : E → E} {V : E → ℝ} {x_eq x₀ : E} {D : Set E}
    (hf_cont : Continuous f) (hV : ContDiff ℝ 1 V)
    {ρ : ℝ} (hx₀D : x₀ ∈ D) (hx₀ρ : ‖x₀ - x_eq‖ ≤ ρ)
    (hVx₀ : 0 < V x₀)
    (hboundary : ∀ x ∈ frontier D, ‖x - x_eq‖ ≤ ρ → V x = 0)
    (hLie_pos : ∀ x ∈ D, ‖x - x_eq‖ ≤ ρ →
      0 < fderiv ℝ V x (f x)) :
    ∃ γ > 0, ∀ x ∈ closure D, ‖x - x_eq‖ ≤ ρ → V x₀ ≤ V x →
      γ ≤ fderiv ℝ V x (f x) := by
  let lieDerivative : E → ℝ := fun x ↦ fderiv ℝ V x (f x)
  let superlevel : Set E := closure D ∩ closedBall x_eq ρ ∩ {x | V x₀ ≤ V x}
  have hsuperlevel_compact : IsCompact superlevel := by
    exact ((isCompact_closedBall x_eq ρ).inter_left isClosed_closure).inter_right
      (isClosed_le continuous_const hV.continuous)
  have hx₀_superlevel : x₀ ∈ superlevel := by
    refine ⟨⟨subset_closure hx₀D,
      by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hx₀ρ⟩, ?_⟩
    exact (show V x₀ ≤ V x₀ from le_rfl)
  -- A positive superlevel cannot contain a boundary point, where V would be zero.
  have hsuperlevel_in_region : superlevel ⊆ D := by
    intro x hx
    by_contra hxD
    have hx_boundary : x ∈ frontier D := by
      rw [frontier, Set.mem_sdiff]
      exact ⟨hx.1.1, fun hxint ↦ hxD (interior_subset hxint)⟩
    have hxzero : V x = 0 := hboundary x hx_boundary (by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hx.1.2)
    have hle : V x₀ ≤ V x := hx.2
    rw [hxzero] at hle
    linarith
  -- The continuous Lie derivative attains a strictly positive minimum there.
  have hLie_cont : Continuous lieDerivative := by
    exact (hV.continuous_fderiv (by norm_num)).clm_apply hf_cont
  obtain ⟨x_min, hx_min_superlevel, hLie_min⟩ :=
    hsuperlevel_compact.exists_isMinOn ⟨x₀, hx₀_superlevel⟩ hLie_cont.continuousOn
  let γ : ℝ := lieDerivative x_min
  have hγ : 0 < γ := by
    apply hLie_pos x_min (hsuperlevel_in_region hx_min_superlevel)
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hx_min_superlevel.1.2
  refine ⟨γ, hγ, ?_⟩
  intro x hx_closure hx_ball hx_value
  apply hLie_min
  exact ⟨⟨hx_closure,
    by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hx_ball⟩, hx_value⟩

omit [FiniteDimensional ℝ E] in
/-- A solution segment of `ẋ = f(x)` starting in an open region `D` with positive
certificate value stays in `D`, and its certificate never falls below its initial
value, if the certificate vanishes at boundary points visited by the segment and
has nonnegative Lie derivative in `D` along the segment. Assume `V` is globally `C¹`.
Boundary retention is proved first, then the chain rule gives nondecrease. -/
private theorem solution_stays_in_region_and_above_initial_certificate
    {f : E → E} {V : E → ℝ} {D : Set E} {φ : ℝ → E} {T : ℝ}
    (hD : IsOpen D) (hV : ContDiff ℝ 1 V)
    (hφ : IsIntegralCurveOn φ (fun _ x ↦ f x) (Icc (0 : ℝ) T))
    (hstart : φ 0 ∈ D) (hVstart : 0 < V (φ 0))
    (hboundary_zero : ∀ t ∈ Icc (0 : ℝ) T, φ t ∈ frontier D → V (φ t) = 0)
    (hLie_nonneg : ∀ t ∈ Icc (0 : ℝ) T, φ t ∈ D →
      0 ≤ fderiv ℝ V (φ t) (f (φ t))) :
    (∀ t ∈ Icc (0 : ℝ) T, φ t ∈ D) ∧
      ∀ t ∈ Icc (0 : ℝ) T, V (φ 0) ≤ V (φ t) := by
  have hstay_region : ∀ t ∈ Icc (0 : ℝ) T, φ t ∈ D := by
    apply curve_stays_in_open_of_nonneg_certificate_deriv hD hφ.continuousOn
      (hV.continuous.comp_continuousOn hφ.continuousOn) hstart hVstart hboundary_zero
    intro t ht htD
    have hcertificate_deriv := hφ.hasDerivWithinAt_lieDerivative
      (V := fun _ ↦ V)
      (fun τ _ => (hV.differentiable one_ne_zero (φ τ)).comp (τ, φ τ) differentiableAt_snd)
      (Ioo_subset_Icc_self ht)
    rw [lieDerivative_const (hV.differentiable one_ne_zero (φ t))] at hcertificate_deriv
    have hcertificate_deriv := hcertificate_deriv.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact ⟨_, hcertificate_deriv, hLie_nonneg t (Ioo_subset_Icc_self ht) htD⟩
  refine ⟨hstay_region, ?_⟩
  have hanti := hφ.antitoneOn_of_lieDerivative_nonpos (V := fun _ x ↦ -V x)
    (convex_Icc 0 T)
    (fun τ _ => ((hV.differentiable one_ne_zero (φ τ)).comp (τ, φ τ) differentiableAt_snd).neg)
    (by
      intro t ht
      rw [interior_Icc] at ht
      rw [lieDerivative_const (V := fun x ↦ -V x)
        (hV.differentiable one_ne_zero (φ t)).neg, fderiv_fun_neg]
      simp only [neg_apply]
      exact neg_nonpos.mpr (hLie_nonneg t (Ioo_subset_Icc_self ht)
        (hstay_region t (Ioo_subset_Icc_self ht))))
  intro t ht
  have hvalue := hanti (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  dsimp only at hvalue
  linarith

/-- For a positive seed `x₀ ∈ D` strictly inside the `ρ`-ball, `ρ > 0`,
there is a finite continuous cutoff curve starting at `x₀` that reaches distance
at least `ρ` from `x_eq`. Its derivative agrees with `f` whenever it is in the
closed ball. Assume globally `C¹` field and certificate, open `D`, boundary
vanishing in the ball, and strictly positive Lie derivative in `D` in the ball.

Choose a uniform positive Lie-derivative bound on the seed's compact superlevel
and a certificate ceiling on the ball. If the cutoff curve stayed in the ball,
boundary retention would keep it in that superlevel, and linear growth would
exceed the ceiling on a sufficiently long finite interval. -/
private theorem exists_cutoff_segment_reaching_radius_of_geometric_chetaev
    {f : E → E} {V : E → ℝ} {x_eq x₀ : E} {D : Set E}
    (hf_cont : Continuous f) (hV : ContDiff ℝ 1 V) (hD : IsOpen D)
    {ρ : ℝ} (hρ : 0 < ρ) {K : ℝ≥0} (hf_lip : LipschitzOnWith K f (closedBall x_eq (2 * ρ)))
    (hx₀D : x₀ ∈ D) (hx₀ρ : ‖x₀ - x_eq‖ < ρ)
    (hVx₀ : 0 < V x₀)
    (hboundary : ∀ x ∈ frontier D, ‖x - x_eq‖ ≤ ρ → V x = 0)
    (hLie_pos : ∀ x ∈ D, ‖x - x_eq‖ ≤ ρ →
      0 < fderiv ℝ V x (f x)) :
    ∃ (T : ℝ) (φ : ℝ → E) (t : ℝ),
      φ 0 = x₀ ∧ ContinuousOn φ (Icc (0 : ℝ) T) ∧
      (∀ s ∈ Icc (0 : ℝ) T, ‖φ s - x_eq‖ ≤ ρ →
        HasDerivWithinAt φ (f (φ s)) (Icc 0 T) s) ∧
      t ∈ Icc (0 : ℝ) T ∧ ρ ≤ ‖φ t - x_eq‖ := by
  -- Fix the derivative floor on the seed's superlevel and a ceiling on the ball.
  obtain ⟨γ, hγ, hLie_lower⟩ :=
    exists_pos_lieDerivative_lower_bound_on_superlevel hf_cont hV hx₀D hx₀ρ.le
      hVx₀ hboundary hLie_pos
  obtain ⟨x_max, hx_max_ball, hx_max⟩ :=
    (isCompact_closedBall x_eq ρ).exists_isMaxOn
      ⟨x_eq, Metric.mem_closedBall_self hρ.le⟩ hV.continuous.continuousOn
  -- Linear growth exceeds that ceiling by time T.
  let T : ℝ := (V x_max - V x₀ + 1) / γ
  have hx₀_ball : x₀ ∈ closedBall x_eq ρ := by
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hx₀ρ.le
  have hnum : 0 < V x_max - V x₀ + 1 := by
    have := hx_max hx₀_ball
    change V x₀ ≤ V x_max at this
    linarith
  have hT : 0 ≤ T := (div_pos hnum hγ).le
  obtain ⟨φ, hφ0, hφcont, hφderiv⟩ :=
    exists_cutoff_forward_segment f hf_cont x_eq hρ hf_lip (T := T) x₀
  by_cases hexit : ∃ t ∈ Icc (0 : ℝ) T, ρ ≤ ‖φ t - x_eq‖
  · obtain ⟨t, ht, hfar⟩ := hexit
    exact ⟨T, φ, t, hφ0, hφcont, hφderiv, ht, hfar⟩
  · push Not at hexit
    have hinside : ∀ t ∈ Icc (0 : ℝ) T, ‖φ t - x_eq‖ ≤ ρ :=
      fun t ht ↦ (hexit t ht).le
    have htraj : IsIntegralCurveOn φ (fun _ x ↦ f x) (Icc (0 : ℝ) T) :=
      fun t ht ↦ hφderiv t ht (hinside t ht)
    -- Without sphere escape, this is an original-field solution that stays in D
    -- and above the seed value, so the derivative floor applies at every time.
    obtain ⟨hstay_region, hV_nondecrease⟩ :=
      solution_stays_in_region_and_above_initial_certificate hD hV htraj
        (by simpa [hφ0] using hx₀D) (by simpa [hφ0] using hVx₀)
        (fun t ht ht_boundary ↦ hboundary (φ t) ht_boundary (hinside t ht))
        (fun t ht htD ↦ (hLie_pos (φ t) htD (hinside t ht)).le)
    have hLie_γ : ∀ t ∈ Icc (0 : ℝ) T,
        γ ≤ fderiv ℝ V (φ t) (f (φ t)) := by
      intro t ht
      apply hLie_lower (φ t) (subset_closure (hstay_region t ht)) (hinside t ht)
      simpa [hφ0] using hV_nondecrease t ht
    -- Apply the shared monotonicity theorem to W(t,x) = γ t - V(x).
    have hlinear_growth := htraj.antitoneOn_of_lieDerivative_nonpos
      (V := fun t x ↦ -V x + γ * t) (convex_Icc 0 T)
      (fun τ _ => ((hV.differentiable one_ne_zero (φ τ)).comp (τ, φ τ)
        differentiableAt_snd).neg.add (differentiableAt_fst.const_mul γ)) (by
          intro t ht
          rw [interior_Icc] at ht
          rw [lieDerivative_add_mul (V := fun x ↦ -V x) γ
              (hV.differentiable one_ne_zero (φ t)).neg,
            fderiv_fun_neg]
          simp only [neg_apply]
          linarith [hLie_γ t (Ioo_subset_Icc_self ht)])
    have hlin := hlinear_growth (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
    dsimp only at hlin
    rw [hφ0] at hlin
    have hterminal_ball : φ T ∈ closedBall x_eq ρ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using
        hinside T (right_mem_Icc.mpr hT)
    have hVTmax : V (φ T) ≤ V x_max := hx_max hterminal_ball
    have hγT : γ * T = V x_max - V x₀ + 1 := by
      dsimp [T]
      field_simp
    linarith

/-- A Chetaev certificate on a fixed closed ball implies instability for an input-free
system with globally `C¹`, time-independent state equation `f`.

Reference: Khalil, *Nonlinear Systems*, 3rd ed., Theorem 4.3, p. 125, for the
positive-superlevel escape argument. -/
theorem unstable_of_geometric_chetaev_of_lipschitzOnWith {Y : Type*}
    {s : ContinuousSystem E Unit Y}
    {f : E → E} (hF : ∀ t x, s.F t x () = f x)
    {V : E → ℝ} {x_eq : E} {D : Set E} {ρ : ℝ}
    (hf_cont : Continuous f) {K : ℝ≥0} (hf_lip : LipschitzOnWith K f (closedBall x_eq (2 * ρ)))
    (hC : s.IsChetaevFunction V x_eq D ρ) :
    s.Unstable x_eq := by
  apply unstable_of_cutoff_segment_escape hF hC.hradius
  intro δ hδ
  have hmin : 0 < min δ ρ := lt_min hδ hC.hradius
  obtain ⟨x₀, hx₀D, hdist⟩ :=
    Metric.mem_closure_iff.mp (frontier_subset_closure hC.hmem_boundary)
      (min δ ρ) hmin
  have hx₀ρ : ‖x₀ - x_eq‖ < ρ := by
    rw [dist_eq_norm] at hdist
    exact (norm_sub_rev x_eq x₀ ▸ hdist).trans_le (min_le_right _ _)
  have hVx₀ : 0 < V x₀ := hC.hpos x₀ hx₀D hx₀ρ.le
  have hLie_pos : ∀ x ∈ D, ‖x - x_eq‖ ≤ ρ →
      0 < fderiv ℝ V x (f x) := by
    intro x hxD hx_ball
    have hpositive := hC.hLie_pos 0 le_rfl x hxD hx_ball
    simpa only [ContinuousSystem.lieDerivative,
      lieDerivative_const (hC.hV_c1.differentiable one_ne_zero x), hF] using hpositive
  obtain ⟨T, φ, t, hφ0, hφcont, hφderiv, ht, hfar⟩ :=
    exists_cutoff_segment_reaching_radius_of_geometric_chetaev hf_cont hC.hV_c1
      hC.hD_open hC.hradius hf_lip hx₀D hx₀ρ hVx₀ hC.hboundary_zero hLie_pos
  refine ⟨T, φ, t, ?_, hφcont, hφderiv, ht, hfar⟩
  rw [hφ0]
  rw [dist_eq_norm] at hdist
  simpa [norm_sub_rev] using hdist


/-- A quadratic certificate bound, positive values arbitrarily near the base point, and
`DV(x) f(x) ≥ 2 α V(x)` with `α > 0` imply instability. Apply the geometric criterion
to the open positive set of `V`.

Reference: Khalil, *Nonlinear Systems*, 3rd ed., Theorem 4.3, p. 125. -/
theorem unstable_of_exponential_chetaev_of_lipschitzOnWith {Y : Type*}
    {s : ContinuousSystem E Unit Y}
    {f : E → E} (hF : ∀ t x, s.F t x () = f x) {V : E → ℝ} {x_eq : E}
    (hf_cont : Continuous f) (hV : ContDiff ℝ 1 V)
    {ρ α C : ℝ} (hρ : 0 < ρ) {K : ℝ≥0} (hf_lip : LipschitzOnWith K f (closedBall x_eq (2 * ρ)))
    (hα : 0 < α) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖x - x_eq‖ ≤ ρ →
      |V x| ≤ C * ‖x - x_eq‖ ^ 2)
    (hgrowth : ∀ x, ‖x - x_eq‖ ≤ ρ →
      2 * α * V x ≤ fderiv ℝ V x (f x))
    (hseed : ∀ δ > 0, ∃ x, ‖x - x_eq‖ < min δ ρ ∧ 0 < V x) :
    s.Unstable x_eq := by
  let D : Set E := {x | 0 < V x}
  have hD_open : IsOpen D := isOpen_lt continuous_const hV.continuous
  have hVzero : V x_eq = 0 := by
    apply abs_nonpos_iff.mp
    calc
      |V x_eq| ≤ C * ‖x_eq - x_eq‖ ^ 2 := hbound x_eq (by simpa using hρ.le)
      _ ≤ C * 0 := mul_le_mul_of_nonneg_left (by simp) hC
      _ = 0 := mul_zero C
  have hclosure : x_eq ∈ closure D := Metric.mem_closure_iff.mpr (by
    intro ε hε
    obtain ⟨x, hx, hVx⟩ := hseed ε hε
    refine ⟨x, hVx, ?_⟩
    simpa [dist_eq_norm, norm_sub_rev] using hx.trans_le (min_le_left ε ρ))
  have hmem_boundary : x_eq ∈ frontier D := by
    rw [hD_open.frontier_eq]
    refine ⟨hclosure, ?_⟩
    change ¬ 0 < V x_eq
    simp [hVzero]
  have hboundary_zero : ∀ x ∈ frontier D, V x = 0 := by
    intro x hx
    exact (frontier_lt_subset_eq continuous_const hV.continuous hx).symm
  apply unstable_of_geometric_chetaev_of_lipschitzOnWith hF hf_cont hf_lip
  refine {
    hradius := hρ
    hD_open := hD_open
    hmem_boundary := hmem_boundary
    hV_c1 := hV
    hpos := fun _ hx _ ↦ hx
    hboundary_zero := fun x hx _ ↦ hboundary_zero x hx
    hLie_pos := ?_
  }
  intro t _ x hx hball
  rw [ContinuousSystem.lieDerivative, lieDerivative_const (hV.differentiable one_ne_zero x), hF]
  exact (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hα) hx).trans_le (hgrowth x hball)


end Chetaev

section Linearization

open Matrix

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- A positive value of a quadratic form gives positive points arbitrarily
close to its center by scaling the witnessing direction.

Supplies the seed point of the Chetaev cone: the certificate is positive somewhere in every
neighbourhood of the equilibrium. -/
private theorem exists_centered_quadratic_seed
    (H : Matrix (Fin n) (Fin n) ℝ) (x_eq w : ℝⁿ) (hw : w ≠ 0)
    (hHw : 0 < Matrix.quadraticForm H w)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ x, ‖x - x_eq‖ < min δ ρ ∧
      0 < Matrix.centeredQuadraticForm H x_eq x := by
  let d := min δ ρ
  have hd : 0 < d := lt_min hδ hρ
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let s := d / (2 * ‖w‖)
  have hs : 0 < s := div_pos hd (by positivity)
  refine ⟨x_eq + s • w, ?_, ?_⟩
  · simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    have hs_norm : s * ‖w‖ = d / 2 := by
      dsimp [s]
      field_simp
    rw [hs_norm]
    linarith
  · rw [Matrix.centeredQuadraticForm]
    simp only [add_sub_cancel_left]
    rw [Matrix.quadraticForm_smul]
    positivity

/-- A quadratic Chetaev certificate for the shifted linearization implies
forward instability of the nonlinear equilibrium.

The positive-definite shifted Lie matrix supplies strict growth on the cone
where the quadratic form is positive.  The `C¹` remainder is absorbed
on a sufficiently small ball.

Reference: Hahn, *Stability of Motion* (quadratic Chetaev construction).
-/
theorem unstable_of_quadratic_certificate_of_hasFDerivAt {Y : Type*}
    {s : ContinuousSystem ℝⁿ Unit Y}
    {f : ℝⁿ → ℝⁿ} (hF : ∀ t x, s.F t x () = f x) {x_eq : ℝⁿ}
    (A H : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (hf_cont : Continuous f) {r_lip : ℝ} (hr_lip : 0 < r_lip) {K : ℝ≥0}
    (hf_lip : LipschitzOnWith K f (closedBall x_eq r_lip)) (heq : f x_eq = 0)
    (hderiv : HasFDerivAt f (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A) x_eq)
    (hα : 0 < α)
    (hshift : (H * A + Aᵀ * H - (2 * α) • H).PosDef)
    (w : ℝⁿ) (hw : w ≠ 0)
    (hHw : 0 < Matrix.quadraticForm H w) :
    s.Unstable x_eq := by
  have hn : n ≠ 0 := by
    intro hnzero
    subst n
    exact hw (Subsingleton.elim w 0)
  let : NeZero n := ⟨hn⟩
  let G : Matrix (Fin n) (Fin n) ℝ := H * A + Aᵀ * H - (2 * α) • H
  have hG : G.PosDef := by simpa [G] using hshift
  obtain ⟨m, hm, hm_lower⟩ :=
    Matrix.exists_pos_mul_norm_sq_le_quadraticForm G hG
  let p : ℝⁿ →L[ℝ] ℝⁿ :=
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H
  have hp_nonneg : 0 ≤ ‖p‖ := norm_nonneg p
  obtain ⟨r, hr, hrem⟩ :=
    exists_abs_fderiv_centeredQuadraticForm_remainder_le_of_hasFDerivAt A H hderiv
      (c := m / 2) (by linarith)
  let ρ : ℝ := min (r / 2) (r_lip / 2)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hlip2 : LipschitzOnWith K f (closedBall x_eq (2 * ρ)) :=
    hf_lip.mono (closedBall_subset_closedBall (by dsimp [ρ]; linarith [min_le_right (r / 2) (r_lip / 2)]))
  let V : ℝⁿ → ℝ := Matrix.centeredQuadraticForm H x_eq
  apply unstable_of_exponential_chetaev_of_lipschitzOnWith hF hf_cont
    ((Matrix.centeredQuadraticForm_contDiff H x_eq).of_le (by norm_num))
      hρ hlip2 hα hp_nonneg
  · intro x hx
    simpa [V, Matrix.centeredQuadraticForm, p] using
      Matrix.abs_quadraticForm_le H (x - x_eq)
  · intro x hx
    let y : ℝⁿ := x - x_eq
    let e : ℝⁿ := f x - f x_eq -
      A • y
    have hy_r : ‖y‖ < r := by
      have : ‖x - x_eq‖ ≤ r / 2 := hx.trans (min_le_left _ _)
      dsimp [y]
      linarith
    have herror_bound : |fderiv ℝ V x e| ≤ (m / 2) * ‖y‖ ^ 2 := hrem x hy_r
    have hf_split : f x =
        A • y + e := by
      dsimp [e]
      rw [heq]
      abel
    have hmatrix : H * A + Aᵀ * H = G + (2 * α) • H := by
      dsimp [G]
      abel
    have hlinear :
        fderiv ℝ V x
            (A • y) =
          Matrix.quadraticForm G y + 2 * α * V x := by
      rw [show V = Matrix.centeredQuadraticForm H x_eq by rfl]
      rw [Matrix.fderiv_centeredQuadraticForm_apply_matrix]
      rw [hmatrix]
      rw [Matrix.quadraticForm_matrix_add,
        Matrix.quadraticForm_matrix_smul]
      rfl
    have hG_lower : m * ‖y‖ ^ 2 ≤ Matrix.quadraticForm G y :=
      hm_lower y
    rw [hf_split, map_add, hlinear]
    have herr_lower : -(m / 2 * ‖y‖ ^ 2) ≤ fderiv ℝ V x e :=
      (neg_le_of_abs_le herror_bound)
    nlinarith [sq_nonneg ‖y‖]
  · intro δ hδ
    exact exists_centered_quadratic_seed H x_eq w hw hHw hρ hδ


/-- **Méthode indirecte de Lyapunov, branche instable, sous régularité minimale.** Soit
`f : ℝⁿ → ℝⁿ` continu, lipschitzien sur une boule autour de `x_eq`, avec `f x_eq = 0`, et
Fréchet-différentiable en `x_eq` de jacobienne `A`. Si `A` a une valeur propre complexe de
partie réelle strictement positive, alors `x_eq` est instable pour tout système d'équation
d'état `ẋ = f(x)`.

Aucune régularité `C¹` n'est demandée au voisinage de `x_eq`. C'est le pendant de
`locallyExponentiallyStable_of_hasFDerivAt_of_isHurwitz`. L'hypothèse lipschitzienne locale
sert seulement à construire les trajectoires qui s'échappent. -/
theorem unstable_of_hasFDerivAt_of_hasEigenvalueRePos {Y : Type*}
    {s : ContinuousSystem ℝⁿ Unit Y} {f : ℝⁿ → ℝⁿ} (hF : ∀ t x, s.F t x () = f x)
    {x_eq : ℝⁿ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hf_cont : Continuous f) {r_lip : ℝ} (hr_lip : 0 < r_lip) {K : ℝ≥0}
    (hf_lip : LipschitzOnWith K f (closedBall x_eq r_lip)) (heq : f x_eq = 0)
    (hderiv : HasFDerivAt f (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A) x_eq)
    (hA : HasEigenvalueRePos A) : s.Unstable x_eq := by
  obtain ⟨μ, v, hv, heig, hμ⟩ := hA
  obtain ⟨α, H, w, hα, _hH, hw, hHw, hshift⟩ :=
    LinearSystems.exists_instability_quadratic_certificate_of_complex_eigenvalue_re_pos
      A hv heig hμ
  exact unstable_of_quadratic_certificate_of_hasFDerivAt hF A H α hf_cont hr_lip hf_lip heq
    hderiv hα hshift w hw hHw

end Linearization

end IWS
