import IWS.AnnexD.ExchangeStability
import IWS.Analysis.TaylorBigO

/-!
# Annexe D, D10 : le terme quadratique de la branche résistante

Annexe D, § « Développement à l'ordre deux ». Le manuscrit écrit
`xRes(g) = c₁ δ + c₂ δ² + O(δ³)`, avec `δ = g - g_c`, `c₁ = -B/A = -w/α` et

  `c₂ = -(a_xx c₁² + a_xg c₁ + a_gg)/a₂`,
  `a₂ = m₁ A`, `a_xx = m₂A²/2 + ζ/3`, `a_xg = m₂ A B`, `a_gg = m₂ B²/2`.

Notation (précision du 1er décembre 2026, sans effet sur les énoncés) : `a₂ = m₁ A` est le
coefficient en `x` du développement de `G`, c'est-à-dire `GxCrit` (`ResistantBranch.lean`) ;
il est noté `a_x` dans le manuscrit harmonisé. Il est distinct du coefficient `a₂` du
polynôme caractéristique de Routh–Hurwitz (`ForcedBranch.lean`). Aucun identifiant n'est
renommé.

## Résultats

* `quad_cancel` : identité algébrique sur `ℝ`, sous la seule hypothèse `A c₁ + B = 0` : les
  termes en `m₂ = m''(r_c)` s'annulent, `a_xx c₁² + a_xg c₁ + a_gg = ζ c₁²/3` ;
* `c2_eq_closed` : sous `α > 0`, `β > 0` et `GxCrit ≠ 0`, la formule du manuscrit égale la forme
  close `c₂ = -ζ c₁²/(3 m₁ A)` ;
* `c2_pos` : `c₂ > 0` sous `ζ > 0`, `w ≠ 0`, `α > 0` et `GxCrit < 0` ;
* `hasDerivAt_deriv_xRes` : `xRes''(g_c) = 2 c₂`. La preuve dérive deux fois `G(g, xRes g) = 0`.
  Le long de la branche, la norme de trace a une dérivée **nulle** en `g_c`
  (`r'(g_c) = √2/β · (α c₁ + w) = 0`), ce qui élimine `m''` ;
* `isLittleO_xRes` : `xRes(g) - c₁δ - c₂δ² = o(δ²)` ;
* `isBigO_xRes` : `xRes(g) - c₁δ - c₂δ² = O(δ³)`, la forme exacte du manuscrit. On utilise la
  régularité `C³` de la branche et deux fois le lemme de la moyenne en grand O
  (`IWS.Analysis.isBigO_pow_succ_of_hasDerivAt`).

La valeur numérique `0.3220` relève de `[PROP-NUM]`.
-/

open Real Filter Topology Set Asymptotics

namespace IWS.AnnexD

open IWS.AnnexC

variable {lam α β ζ w : ℝ}

/-- `m''(r) = -2λ(1 - 3(1+λ)r²)/(1 + (1+λ)r²)³`. -/
noncomputable def mparDeriv2 (lam r : ℝ) : ℝ :=
  -(2 * lam * (1 - 3 * (1 + lam) * r ^ 2)) / (1 + (1 + lam) * r ^ 2) ^ 3

theorem hasDerivAt_mparDeriv (hlam : 0 ≤ lam) (r : ℝ) :
    HasDerivAt (mparDeriv lam) (mparDeriv2 lam r) r := by
  have hD := mpar_den_pos hlam r
  have hfun : mparDeriv lam = fun r => (-(2 * lam)) * r / (1 + (1 + lam) * r ^ 2) ^ 2 := by
    funext r; unfold mparDeriv; ring
  rw [hfun]
  have hnum : HasDerivAt (fun r : ℝ => (-(2 * lam)) * r) (-(2 * lam) * 1) r :=
    (hasDerivAt_id' r).const_mul (-(2 * lam))
  have h1 : HasDerivAt (fun r : ℝ => 1 + (1 + lam) * r ^ 2) ((1 + lam) * (↑2 * r ^ (2 - 1))) r :=
    ((hasDerivAt_pow 2 r).const_mul (1 + lam)).const_add 1
  have hd := h1.fun_pow' 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.pred_eq_sub_one] at hd
  refine (hnum.div hd (pow_pos hD 2).ne').congr_deriv ?_
  unfold mparDeriv2
  field_simp
  ring

/-! ## L'annulation algébrique -/

/-- **Annulation des termes en `m₂`.** Si `A c₁ + B = 0`, alors
`(m₂A²/2 + ζ/3) c₁² + m₂AB c₁ + m₂B²/2 = ζ c₁²/3`. -/
theorem quad_cancel (m₂ A B ζ c₁ : ℝ) (h : A * c₁ + B = 0) :
    (m₂ * A ^ 2 / 2 + ζ / 3) * c₁ ^ 2 + m₂ * A * B * c₁ + m₂ * B ^ 2 / 2 = ζ * c₁ ^ 2 / 3 := by
  have hB : B = -(A * c₁) := by linarith
  subst hB
  ring

/-- Le coefficient quadratique sous la forme close `c₂ = -ζ c₁²/(3 m₁ A)`, avec `c₁ = -w/α`. -/
noncomputable def c2 (lam α β ζ w : ℝ) : ℝ := -(ζ * (-w / α) ^ 2) / (3 * GxCrit lam α β ζ)

/-- **La formule du manuscrit et la forme close coïncident.** -/
theorem c2_eq_closed (hα : 0 < α) (hβ : 0 < β) (hGx : GxCrit lam α β ζ ≠ 0) :
    let A := √2 * α / β
    let B := √2 * w / β
    let m₂ := mparDeriv2 lam (tauIgn lam ζ)
    let c₁ := -w / α
    (-((m₂ * A ^ 2 / 2 + ζ / 3) * c₁ ^ 2 + m₂ * A * B * c₁ + m₂ * B ^ 2 / 2) /
        GxCrit lam α β ζ = c2 lam α β ζ w) := by
  intro A B m₂ c₁
  have hc : A * c₁ + B = 0 := by
    simp only [A, B, c₁]; field_simp; ring
  rw [quad_cancel m₂ A B ζ c₁ hc]
  unfold c2
  simp only [c₁]
  field_simp

/-- `c₂ > 0` sous `ζ > 0`, `w ≠ 0`, `α > 0` et `GxCrit < 0` (`∂ₓG < 0` au point critique). -/
theorem c2_pos (hζ : 0 < ζ) (hw : w ≠ 0) (hα : 0 < α) (hGx : GxCrit lam α β ζ < 0) :
    0 < c2 lam α β ζ w := by
  unfold c2
  have hne : -w / α ≠ 0 := div_ne_zero (neg_ne_zero.mpr hw) hα.ne'
  have : 0 < ζ * (-w / α) ^ 2 :=
    mul_pos hζ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne)))
  exact div_pos_of_neg_of_neg (by linarith) (by linarith)

/-! ## Les dérivées partielles en un point quelconque -/

/-- `∂ₓG(g, x) = m'(r) (√2/β) α sech² x - ζ tanhc'(x)`. -/
lemma Gx_eq (hlam : 0 ≤ lam) (g x : ℝ) :
    Gx lam α β ζ w (g, x) = mparDeriv lam (√2 / β * (α * tanh x + g * w)) *
      (√2 / β * (α * (1 - tanh x ^ 2))) - ζ * deriv tanhc x := by
  have h1 := hasDerivAt_Gres_x (α := α) (β := β) (ζ := ζ) (w := w) hlam g x
  have hr : HasDerivAt (fun t : ℝ => √2 / β * (α * tanh t + g * w))
      (√2 / β * (α * (1 - tanh x ^ 2))) x :=
    (((Real.hasDerivAt_tanh x).const_mul α).add_const (g * w)).const_mul (√2 / β)
  have hm := HasDerivAt.comp (h := fun t : ℝ => √2 / β * (α * tanh t + g * w)) (h₂ := mpar lam) x
    (hasDerivAt_mpar hlam _) hr
  have h2 := hm.sub ((differentiable_tanhc x).hasDerivAt.const_mul ζ)
  exact h1.unique h2

/-- `∂_g G(g, x) = m'(r) (√2/β) w`. -/
noncomputable def Gg (lam α β ζ w : ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ (Gres lam α β ζ w) q (1, 0)

lemma Gg_eq (hlam : 0 ≤ lam) (g x : ℝ) :
    Gg lam α β ζ w (g, x) = mparDeriv lam (√2 / β * (α * tanh x + g * w)) * (√2 / β * w) := by
  have hL := ((contDiff_Gres (α := α) (β := β) (ζ := ζ) (w := w) hlam (n := 1)).differentiable
    one_ne_zero (g, x)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (t, x)) ((1 : ℝ), (0 : ℝ)) g :=
    (hasDerivAt_id g).prodMk (hasDerivAt_const g x)
  have h1 := hL.comp_hasDerivAt (x := g) hline
  have hr : HasDerivAt (fun t : ℝ => √2 / β * (α * tanh x + t * w)) (√2 / β * (1 * w)) g :=
    (((hasDerivAt_id g).mul_const w).const_add (α * tanh x)).const_mul (√2 / β)
  have hm := HasDerivAt.comp (h := fun t : ℝ => √2 / β * (α * tanh x + t * w)) (h₂ := mpar lam) g
    (hasDerivAt_mpar hlam _) hr
  have h2 := hm.sub_const (ζ * tanhc x)
  have := h1.unique h2
  unfold Gg
  rw [this]; ring

/-! ## La dérivée seconde de la branche -/

variable (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hα : 0 < α) (hβ : 0 < β)
  (hw : 0 < w)

include hlam hlow hhigh hα hβ hw

open scoped ContDiff

private lemma eventually_differentiable_xRes :
    ∀ᶠ g in 𝓝 (gCrit lam β ζ w),
      DifferentiableAt ℝ (xRes lam α β ζ w hlam hlow hhigh hα hβ hw) g := by
  have h2 : ContDiffAt ℝ 2 (xRes lam α β ζ w hlam hlow hhigh hα hβ hw) (gCrit lam β ζ w) :=
    (contDiffAt_xRes hlam hlow hhigh hα hβ hw).of_le (by norm_cast)
  filter_upwards [h2.eventually (by simp)] with g hg
  exact hg.differentiableAt (by norm_num)

/-- `G_g + G_x · xRes' = 0` près de `g_c`. -/
private lemma eventually_first_order :
    ∀ᶠ g in 𝓝 (gCrit lam β ζ w),
      Gg lam α β ζ w (g, xRes lam α β ζ w hlam hlow hhigh hα hβ hw g) +
        Gx lam α β ζ w (g, xRes lam α β ζ w hlam hlow hhigh hα hβ hw g) *
          deriv (xRes lam α β ζ w hlam hlow hhigh hα hβ hw) g = 0 := by
  set ψ := xRes lam α β ζ w hlam hlow hhigh hα hβ hw
  have hT := tendsto_branch hlam hlow hhigh hα hβ hw
  have hzero : (fun g => Gres lam α β ζ w (g, ψ g)) =ᶠ[𝓝 (gCrit lam β ζ w)] fun _ => 0 := by
    filter_upwards [hT.eventually (eventually_Gres_eq_zero_iff hlam hlow hhigh hα hβ hw)]
      with g hg
    exact hg.mpr rfl
  have hd0 := hzero.eventuallyEq_nhds
  filter_upwards [hd0, eventually_differentiable_xRes hlam hlow hhigh hα hβ hw] with g hg hdg
  have hL := ((contDiff_Gres (α := α) (β := β) (ζ := ζ) (w := w) hlam (n := 1)).differentiable
    one_ne_zero (g, ψ g)).hasFDerivAt
  have hline : HasDerivAt (fun t => (t, ψ t)) ((1 : ℝ), deriv ψ g) g :=
    (hasDerivAt_id g).prodMk hdg.hasDerivAt
  have hH := hL.comp_hasDerivAt (x := g) hline
  have hH0 : HasDerivAt (fun g => Gres lam α β ζ w (g, ψ g)) 0 g := by
    have := (hasDerivAt_const g (0 : ℝ)).congr_of_eventuallyEq hg
    exact this
  have := hH.unique hH0
  have hsplit : ((1 : ℝ), deriv ψ g) = ((1 : ℝ), (0 : ℝ)) + deriv ψ g • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul] at this
  unfold Gg Gx
  linarith

/-- **`xRes''(g_c) = 2 c₂`.** -/
theorem hasDerivAt_deriv_xRes :
    HasDerivAt (deriv (xRes lam α β ζ w hlam hlow hhigh hα hβ hw)) (2 * c2 lam α β ζ w)
      (gCrit lam β ζ w) := by
  set ψ := xRes lam α β ζ w hlam hlow hhigh hα hβ hw
  set gc := gCrit lam β ζ w
  have hψ0 : ψ gc = 0 := xRes_crit hlam hlow hhigh hα hβ hw
  have hψ1 := hasDerivAt_xRes hlam hlow hhigh hα hβ hw
  have hd1 : deriv ψ gc = -w / α := hψ1.deriv
  -- `deriv ψ` est dérivable en `g_c`
  have hC1 : ContDiffAt ℝ 1 (deriv ψ) gc :=
    (contDiffAt_xRes hlam hlow hhigh hα hβ hw).derivWithin (m := 1) (by norm_cast)
  have hψ2 := (hC1.differentiableAt (by norm_num)).hasDerivAt
  set ψ₂ := deriv (deriv ψ) gc
  -- la norme de trace le long de la branche, de dérivée nulle en `g_c`
  have hr : HasDerivAt (fun g => √2 / β * (α * tanh (ψ g) + g * w)) 0 gc := by
    have h := ((((Real.hasDerivAt_tanh (ψ gc)).comp gc hψ1).const_mul α).add
      ((hasDerivAt_id gc).mul_const w)).const_mul (√2 / β)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun g => ?_)).congr_deriv ?_
    · rfl
    · have hαw : α * (-w / α) = -w := by field_simp
      rw [hψ0]; simp [hαw]
  have hrc : √2 / β * (α * tanh (ψ gc) + gc * w) = tauIgn lam ζ := by
    rw [hψ0]; exact r_crit hβ hw
  -- `g ↦ G_g(g, ψ g)` a une dérivée nulle en `g_c`
  have hGg : HasDerivAt (fun g => Gg lam α β ζ w (g, ψ g)) 0 gc := by
    have h := (HasDerivAt.comp (h := fun g => √2 / β * (α * tanh (ψ g) + g * w))
      (h₂ := mparDeriv lam) gc (hasDerivAt_mparDeriv hlam _) hr).mul_const (√2 / β * w)
    simp only [mul_zero, zero_mul] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun g => ?_)
    simp only [Function.comp_apply]
    exact Gg_eq hlam g (ψ g)
  -- `g ↦ G_x(g, ψ g)` a pour dérivée `2ζ c₁/3` en `g_c`
  have hGx : HasDerivAt (fun g => Gx lam α β ζ w (g, ψ g)) (ζ * (2 / 3) * (-w / α)) gc := by
    have hm := HasDerivAt.comp (h := fun g => √2 / β * (α * tanh (ψ g) + g * w))
      (h₂ := mparDeriv lam) gc (hasDerivAt_mparDeriv hlam _) hr
    have hs : HasDerivAt (fun g => √2 / β * (α * (1 - tanh (ψ g) ^ 2)))
        (√2 / β * (α * (-(2 * tanh (ψ gc) * ((1 - tanh (ψ gc) ^ 2) * (-w / α)))))) gc := by
      have := (((Real.hasDerivAt_tanh (ψ gc)).comp gc hψ1).pow 2).const_sub 1
      exact (this.const_mul α).const_mul (√2 / β) |>.congr_deriv (by simp)
    have htc : HasDerivAt (fun g => deriv tanhc (ψ g)) (-2 / 3 * (-w / α)) gc := by
      have h0 : HasDerivAt (deriv tanhc) (-2 / 3) (ψ gc) := by
        rw [hψ0]; exact hasDerivAt_deriv_tanhc_zero
      exact h0.comp gc hψ1
    have h := (hm.mul hs).sub (htc.const_mul ζ)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun g => ?_)).congr_deriv ?_
    · rw [Gx_eq hlam g (ψ g)]; rfl
    · rw [hψ0]; simp; ring
  -- dériver l'identité du premier ordre
  have hK : HasDerivAt (fun g => Gg lam α β ζ w (g, ψ g) + Gx lam α β ζ w (g, ψ g) * deriv ψ g)
      (0 + (ζ * (2 / 3) * (-w / α) * deriv ψ gc + Gx lam α β ζ w (gc, ψ gc) * ψ₂)) gc :=
    hGg.add (hGx.mul hψ2)
  have hK0 : HasDerivAt
      (fun g => Gg lam α β ζ w (g, ψ g) + Gx lam α β ζ w (g, ψ g) * deriv ψ g) 0 gc :=
    (hasDerivAt_const gc (0 : ℝ)).congr_of_eventuallyEq
      (eventually_first_order hlam hlow hhigh hα hβ hw)
  have hEq := hK.unique hK0
  have hGxc : Gx lam α β ζ w (gc, ψ gc) = GxCrit lam α β ζ := by
    rw [hψ0]; exact Gx_crit hlam hβ hw
  rw [hd1, hGxc] at hEq
  have hne := (GxCrit_neg hlam hlow hhigh hα hβ).ne
  have : ψ₂ = 2 * c2 lam α β ζ w := by
    unfold c2
    field_simp
    field_simp at hEq
    linarith
  rw [← this]
  exact hψ2

/-- **Développement à l'ordre deux** : `xRes(g) - c₁ δ - c₂ δ² = o(δ²)`, `δ = g - g_c`. -/
theorem isLittleO_xRes :
    (fun g => xRes lam α β ζ w hlam hlow hhigh hα hβ hw g - (-w / α) * (g - gCrit lam β ζ w)
        - c2 lam α β ζ w * (g - gCrit lam β ζ w) ^ 2) =o[𝓝 (gCrit lam β ζ w)]
      fun g => (g - gCrit lam β ζ w) ^ 2 := by
  set ψ := xRes lam α β ζ w hlam hlow hhigh hα hβ hw
  set gc := gCrit lam β ζ w
  set c₂ := c2 lam α β ζ w
  have hψ0 : ψ gc = 0 := xRes_crit hlam hlow hhigh hα hβ hw
  have hd1 : deriv ψ gc = -w / α := (hasDerivAt_xRes hlam hlow hhigh hα hβ hw).deriv
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_differentiable_xRes hlam hlow hhigh hα hβ hw)
  set s := Metric.ball gc ε
  set e := fun g => ψ g - (-w / α) * (g - gc) - c₂ * (g - gc) ^ 2
  set e' := fun g => deriv ψ g - (-w / α) - 2 * c₂ * (g - gc)
  have hde : ∀ g ∈ s, HasDerivWithinAt e (e' g) s g := fun g hg => by
    have := (((hball g hg).hasDerivAt.sub (((hasDerivAt_id g).sub_const gc).const_mul (-w / α))).sub
      ((((hasDerivAt_id g).sub_const gc).pow 2).const_mul c₂))
    refine (this.congr_deriv ?_).hasDerivWithinAt
    simp [e']; ring
  have he' : e' =o[𝓝[s] gc] fun g => (g - gc) ^ 1 := by
    have h : (fun x' => deriv ψ x' - deriv ψ gc - (x' - gc) • (2 * c₂)) =o[𝓝 gc]
        fun x' => x' - gc := (hasDerivAt_deriv_xRes hlam hlow hhigh hα hβ hw).isLittleO
    rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds gc hε)]
    simp only [pow_one]
    refine h.congr_left fun g => ?_
    simp [e', hd1, smul_eq_mul]; ring
  have h := Convex.isLittleO_pow_succ_real (convex_ball gc ε) (Metric.mem_ball_self hε) hde he'
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds gc hε)] at h
  refine h.congr_left fun g => ?_
  simp [e, hψ0]

/-- **Développement à l'ordre deux avec reste `O(δ³)`** (forme exacte du manuscrit) :
`xRes(g) = c₁ δ + c₂ δ² + O(δ³)`. On utilise la régularité `C³` de la branche et deux fois le
lemme de la moyenne en grand O (`isBigO_pow_succ_of_hasDerivAt`). -/
theorem isBigO_xRes :
    (fun g => xRes lam α β ζ w hlam hlow hhigh hα hβ hw g - (-w / α) * (g - gCrit lam β ζ w)
        - c2 lam α β ζ w * (g - gCrit lam β ζ w) ^ 2) =O[𝓝 (gCrit lam β ζ w)]
      fun g => (g - gCrit lam β ζ w) ^ 3 := by
  set ψ := xRes lam α β ζ w hlam hlow hhigh hα hβ hw
  set gc := gCrit lam β ζ w
  set c₂ := c2 lam α β ζ w
  have hψ0 : ψ gc = 0 := xRes_crit hlam hlow hhigh hα hβ hw
  have hd1 : deriv ψ gc = -w / α := (hasDerivAt_xRes hlam hlow hhigh hα hβ hw).deriv
  have hd2 : deriv (deriv ψ) gc = 2 * c₂ := (hasDerivAt_deriv_xRes hlam hlow hhigh hα hβ hw).deriv
  have hinf := contDiffAt_xRes hlam hlow hhigh hα hβ hw
  have h3 : ContDiffAt ℝ 3 ψ gc := hinf.of_le (by norm_cast)
  -- dérivabilité de `ψ` et de `ψ'` près de `g_c`
  have hnear : ∀ᶠ g in 𝓝 gc,
      HasDerivAt ψ (deriv ψ g) g ∧ HasDerivAt (deriv ψ) (deriv (deriv ψ) g) g := by
    filter_upwards [h3.eventually (by simp)] with g hg
    refine ⟨(hg.differentiableAt (by norm_num)).hasDerivAt, ?_⟩
    have : ContDiffAt ℝ 2 (deriv ψ) g := hg.derivWithin (m := 2) (by norm_num)
    exact (this.differentiableAt (by norm_num)).hasDerivAt
  -- `ψ''` est dérivable en `g_c`
  have hC1 : ContDiffAt ℝ 1 (deriv (deriv ψ)) gc :=
    (hinf.derivWithin (m := ∞) (by simp)).derivWithin (m := 1) (by norm_cast)
  have he'' : (fun g => deriv (deriv ψ) g - 2 * c₂) =O[𝓝 gc] fun g => (g - gc) ^ 1 := by
    have := (hC1.differentiableAt (by norm_num)).hasDerivAt.isBigO_sub
    rw [hd2] at this
    simpa using this
  have he' : (fun g => deriv ψ g - (-w / α) - 2 * c₂ * (g - gc)) =O[𝓝 gc]
      fun g => (g - gc) ^ (1 + 1) := by
    refine IWS.Analysis.isBigO_pow_succ_of_hasDerivAt (f' := fun g => deriv (deriv ψ) g - 2 * c₂)
      ?_ (by simp [hd1]) he''
    filter_upwards [hnear] with g hg
    have := (hg.2.sub_const (-w / α)).fun_sub
      (((hasDerivAt_id g).sub_const gc).const_mul (2 * c₂))
    simpa using this
  refine IWS.Analysis.isBigO_pow_succ_of_hasDerivAt
    (f' := fun g => deriv ψ g - (-w / α) - 2 * c₂ * (g - gc)) ?_ (by simp [hψ0]) he'
  filter_upwards [hnear] with g hg
  have := (hg.1.fun_sub (((hasDerivAt_id g).sub_const gc).const_mul (-w / α))).fun_sub
    ((((hasDerivAt_id g).sub_const gc).fun_pow' 2).const_mul c₂)
  refine this.congr_deriv ?_
  simp [Finset.sum_range_succ]; ring

end IWS.AnnexD
