import IWS.AnnexD.ResistantBranch

/-!
# Annexe D, D6 : échange de stabilité et naissance transcritique

Sur la branche non triviale, `G(g, xRes g) = 0`, donc la dérivée du résidu complet `F = x G`
vaut `F_x = xRes · ∂ₓG`. L'identité de C3, `a₀ = β F_x` (`charCoeff₀_jac_eq_beta_mul_deriv`),
et le signe `∂ₓG < 0` près du seuil donnent :

| région | `xRes` | `a₀` | branche résistante | repos (D2) |
|---|---|---|---|---|
| `g < g_c` | `> 0` | `< 0` | instable | stable |
| `g > g_c` | `< 0` | `> 0` | stable | instable |

À droite, les autres conditions de Routh–Hurwitz restent strictes par continuité : en `g_c`,
`κ = 0` et `b = 0`, donc l'écart `a₂a₁ - a₀` vaut `Γ_c²β + Γ_cβ² > 0`.

## Résultats

* `unstable_branch_of_lt` : pour `g < g_c` proche, le point de branche est instable ;
* `locallyExponentiallyStable_branch_of_gt` : pour `g > g_c` proche, il est localement
  exponentiellement stable ;
* `transcritical_bifurcation` : énoncé assemblé. Près de `(g_c, 0)`, les équilibres sont
  exactement les deux branches `x = 0` et `x = xRes(g)`, qui se croisent en `g_c` avec la pente
  `-w/α`, et la stabilité s'échange de part et d'autre du seuil.

**Portée.** « Transcritique » s'entend ici au sens de la structure locale des équilibres et de
leur stabilité linéarisée, sans théorie des variétés centrales et sans forme normale.

## Hypothèses

`λ ≥ 0`, `1/(1+λ) < ζ < 1`, `α, β, w > 0`, et une friction positive (`γ₀ > 0`, `γ₁ ≥ 0`).
-/

open Real Filter Topology Set

namespace IWS.AnnexD

open IWS.AnnexC

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {lam α β ζ w : ℝ}

lemma continuous_mparDeriv (hlam : 0 ≤ lam) : Continuous (mparDeriv lam) := by
  unfold mparDeriv
  exact (continuous_const.mul continuous_id).neg.div ((continuous_const.add
    (continuous_const.mul (continuous_id.pow 2))).pow 2)
    fun r => (pow_pos (mpar_den_pos hlam r) 2).ne'

lemma continuous_mpar (hlam : 0 ≤ lam) : Continuous (mpar lam) :=
  (contDiff_mpar hlam (n := 0)).continuous

/-- La dérivée partielle `∂ₓG(g, x)`. -/
noncomputable def Gx (lam α β ζ w : ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ (Gres lam α β ζ w) q (0, 1)

lemma continuous_Gx (hlam : 0 ≤ lam) : Continuous (Gx lam α β ζ w) := by
  have h := (contDiff_Gres (α := α) (β := β) (ζ := ζ) (w := w) hlam (n := 1)).continuous_fderiv
    one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp h

lemma hasDerivAt_Gres_x (hlam : 0 ≤ lam) (g x : ℝ) :
    HasDerivAt (fun y => Gres lam α β ζ w (g, y)) (Gx lam α β ζ w (g, x)) x := by
  have hL := ((contDiff_Gres (α := α) (β := β) (ζ := ζ) (w := w) hlam (n := 1)).differentiable
    one_ne_zero (g, x)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (g, t)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x g).prodMk (hasDerivAt_id x)
  exact hL.comp_hasDerivAt (x := x) hline

/-- `F_x = G + x ∂ₓG` pour le résidu complet `F = Gfun`. -/
lemma deriv_Gfun_forced (hlam : 0 ≤ lam) (γ₀ γ₁ g x : ℝ) :
    deriv (Gfun (forcedParams lam γ₀ γ₁ α β ζ g w)) x =
      Gres lam α β ζ w (g, x) + x * Gx lam α β ζ w (g, x) := by
  have hfun : Gfun (forcedParams lam γ₀ γ₁ α β ζ g w) = fun y => y * Gres lam α β ζ w (g, y) :=
    funext fun y => Gfun_forced_eq γ₀ γ₁ g y
  rw [hfun]
  have := (hasDerivAt_id' x).fun_mul
    (hasDerivAt_Gres_x (α := α) (β := β) (ζ := ζ) (w := w) hlam g x)
  rw [this.deriv]; simp

lemma Gx_crit (hlam : 0 ≤ lam) (hβ : 0 < β) (hw : 0 < w) :
    Gx lam α β ζ w (critPt lam β ζ w) = GxCrit lam α β ζ := by
  have := fderiv_inr (α := α) (ζ := ζ) hlam hβ hw
  unfold Gx
  simpa using this

variable (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hα : 0 < α) (hβ : 0 < β)
  (hw : 0 < w)

include hlam hlow hhigh hα hβ hw

/-- La trace d'équilibre le long de la branche, `θ*(g) = (α tanh xRes(g) + g w)/β`. -/
noncomputable def thetaRes (g : ℝ) : ℝ :=
  (α * tanh (xRes lam α β ζ w hlam hlow hhigh hα hβ hw g) + g * w) / β

/-- Le point de la branche résistante `(xRes g, 0, θ*(g))`. -/
noncomputable def branchPt (g : ℝ) : ℝ³ :=
  !₂[xRes lam α β ζ w hlam hlow hhigh hα hβ hw g, 0, thetaRes hlam hlow hhigh hα hβ hw g]

lemma continuousAt_xRes :
    ContinuousAt (xRes lam α β ζ w hlam hlow hhigh hα hβ hw) (gCrit lam β ζ w) :=
  (contDiffAt_xRes hlam hlow hhigh hα hβ hw).continuousAt

lemma tendsto_branch :
    Tendsto (fun g => (g, xRes lam α β ζ w hlam hlow hhigh hα hβ hw g)) (𝓝 (gCrit lam β ζ w))
      (𝓝 (critPt lam β ζ w)) := by
  have h := (continuousAt_id.prodMk (continuousAt_xRes hlam hlow hhigh hα hβ hw)).tendsto
  simpa [critPt, xRes_crit hlam hlow hhigh hα hβ hw] using h

omit hα in
lemma gCrit_pos : 0 < gCrit lam β ζ w := by
  unfold gCrit
  have := (mpar_tauIgn hlam hlow hhigh).1
  have := sqrt2_pos
  positivity

lemma continuousAt_thetaRes :
    ContinuousAt (thetaRes hlam hlow hhigh hα hβ hw) (gCrit lam β ζ w) := by
  unfold thetaRes
  exact ((continuousAt_const.mul (Real.continuous_tanh.continuousAt.comp
    (continuousAt_xRes hlam hlow hhigh hα hβ hw))).add
    (continuousAt_id.mul continuousAt_const)).div_const β

lemma thetaRes_crit : thetaRes hlam hlow hhigh hα hβ hw (gCrit lam β ζ w) = gCrit lam β ζ w * w / β := by
  simp [thetaRes, xRes_crit hlam hlow hhigh hα hβ hw]

/-- Les propriétés qui valent près de `g_c` le long de la branche. -/
private lemma eventually_branch :
    ∀ᶠ g in 𝓝 (gCrit lam β ζ w),
      Gres lam α β ζ w (g, xRes lam α β ζ w hlam hlow hhigh hα hβ hw g) = 0 ∧
      Gx lam α β ζ w (g, xRes lam α β ζ w hlam hlow hhigh hα hβ hw g) < 0 ∧
      0 < thetaRes hlam hlow hhigh hα hβ hw g := by
  have hT := tendsto_branch hlam hlow hhigh hα hβ hw
  have h1 := hT.eventually (eventually_Gres_eq_zero_iff hlam hlow hhigh hα hβ hw)
  have h2 : ∀ᶠ g in 𝓝 (gCrit lam β ζ w),
      Gx lam α β ζ w (g, xRes lam α β ζ w hlam hlow hhigh hα hβ hw g) < 0 := by
    have hc := ((continuous_Gx (α := α) (β := β) (ζ := ζ) (w := w) hlam).tendsto _).comp hT
    rw [Function.comp_def, Gx_crit hlam hβ hw] at hc
    exact hc (Iio_mem_nhds (GxCrit_neg hlam hlow hhigh hα hβ))
  have h3 : ∀ᶠ g in 𝓝 (gCrit lam β ζ w), 0 < thetaRes hlam hlow hhigh hα hβ hw g := by
    have hc := (continuousAt_thetaRes hlam hlow hhigh hα hβ hw).tendsto
    rw [thetaRes_crit hlam hlow hhigh hα hβ hw] at hc
    exact hc (Ioi_mem_nhds (by have := gCrit_pos hlam hlow hhigh hβ hw; positivity))
  filter_upwards [h1, h2, h3] with g hg1 hg2 hg3
  exact ⟨hg1.mpr rfl, hg2, hg3⟩

private lemma thetaRes_eq (γ₀ γ₁ g : ℝ) :
    thetaRes hlam hlow hhigh hα hβ hw g =
      ϑEq (forcedParams lam γ₀ γ₁ α β ζ g w) (xRes lam α β ζ w hlam hlow hhigh hα hβ hw g) := by
  simp [thetaRes, ϑEq, forcedParams]

/-- **À gauche du seuil, la branche est instable.** -/
theorem unstable_branch_of_lt (γ₀ γ₁ : ℝ) {Y : Type*} (sys : ℝ → ContinuousSystem ℝ³ Unit Y)
    (hF : ∀ g t z, (sys g).F t z () = field (forcedParams lam γ₀ γ₁ α β ζ g w) z) :
    ∀ᶠ g in 𝓝[<] gCrit lam β ζ w, (sys g).Unstable (branchPt hlam hlow hhigh hα hβ hw g) := by
  filter_upwards [xRes_pos_of_lt hlam hlow hhigh hα hβ hw,
    nhdsWithin_le_nhds (eventually_branch hlam hlow hhigh hα hβ hw)] with g hx ⟨hG, hGx, hθ⟩
  set p := forcedParams lam γ₀ γ₁ α β ζ g w
  set x := xRes lam α β ζ w hlam hlow hhigh hα hβ hw g
  have hθ' : 0 < ϑEq p x := by rw [← thetaRes_eq]; exact hθ
  have hGf : Gfun p x = 0 := by rw [Gfun_forced_eq, hG, mul_zero]
  have hd : deriv (Gfun p) x < 0 := by
    rw [deriv_Gfun_forced hlam, hG, zero_add]; exact mul_neg_of_pos_of_neg hx hGx
  have h := unstable_of_deriv_Gfun_neg p (hF g) hlam hβ hθ' hGf hd
  simpa [branchPt, thetaRes_eq hlam hlow hhigh hα hβ hw γ₀ γ₁ g] using h

/-- L'écart de Routh–Hurwitz le long de la branche. -/
private noncomputable def gapRes (γ₀ γ₁ : ℝ) (g : ℝ) : ℝ :=
  let x := xRes lam α β ζ w hlam hlow hhigh hα hβ hw g
  let θ := thetaRes hlam hlow hhigh hα hβ hw g
  let Γs := γ₀ + γ₁ * (√2 * θ)
  Γs ^ 2 * β + Γs * β ^ 2 + Γs * (mpar lam (√2 * θ) - ζ * (1 - tanh x ^ 2))
    + α * (-(√2 * mparDeriv lam (√2 * θ) * x)) * (1 - tanh x ^ 2)

private lemma eventually_gapRes_pos {γ₀ γ₁ : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 ≤ γ₁) :
    ∀ᶠ g in 𝓝 (gCrit lam β ζ w), 0 < gapRes hlam hlow hhigh hα hβ hw γ₀ γ₁ g := by
  have hx := continuousAt_xRes hlam hlow hhigh hα hβ hw
  have hθ := continuousAt_thetaRes hlam hlow hhigh hα hβ hw
  have hr : ContinuousAt (fun g => √2 * thetaRes hlam hlow hhigh hα hβ hw g) (gCrit lam β ζ w) :=
    continuousAt_const.mul hθ
  have hΓ : ContinuousAt (fun g => γ₀ + γ₁ * (√2 * thetaRes hlam hlow hhigh hα hβ hw g))
      (gCrit lam β ζ w) := continuousAt_const.add (continuousAt_const.mul hr)
  have hth : ContinuousAt (fun g => tanh (xRes lam α β ζ w hlam hlow hhigh hα hβ hw g))
      (gCrit lam β ζ w) := Real.continuous_tanh.continuousAt.comp hx
  have hc : ContinuousAt (gapRes hlam hlow hhigh hα hβ hw γ₀ γ₁) (gCrit lam β ζ w) := by
    unfold gapRes
    exact ((((hΓ.pow 2).mul continuousAt_const).add (hΓ.mul continuousAt_const)).add
      (hΓ.mul (((continuous_mpar hlam).continuousAt.comp hr).sub
        (continuousAt_const.mul (continuousAt_const.sub (hth.pow 2)))))).add
      ((continuousAt_const.mul (((continuousAt_const.mul
        ((continuous_mparDeriv hlam).continuousAt.comp hr)).mul hx).neg)).mul
        (continuousAt_const.sub (hth.pow 2)))
  have hτ : √2 * thetaRes hlam hlow hhigh hα hβ hw (gCrit lam β ζ w) = tauIgn lam ζ := by
    rw [thetaRes_crit hlam hlow hhigh hα hβ hw]
    have := r_crit (α := α) (lam := lam) (ζ := ζ) hβ hw
    simp only [Real.tanh_zero, mul_zero, zero_add] at this
    rw [← this]; ring
  have hval : gapRes hlam hlow hhigh hα hβ hw γ₀ γ₁ (gCrit lam β ζ w) =
      (γ₀ + γ₁ * tauIgn lam ζ) ^ 2 * β + (γ₀ + γ₁ * tauIgn lam ζ) * β ^ 2 := by
    simp only [gapRes, xRes_crit hlam hlow hhigh hα hβ hw, hτ, (mpar_tauIgn hlam hlow hhigh).2,
      Real.tanh_zero]
    ring
  have hpos : 0 < (γ₀ + γ₁ * tauIgn lam ζ) ^ 2 * β + (γ₀ + γ₁ * tauIgn lam ζ) * β ^ 2 := by
    have := (mpar_tauIgn hlam hlow hhigh).1
    have : 0 < γ₀ + γ₁ * tauIgn lam ζ := by positivity
    positivity
  have := hc.tendsto
  rw [hval] at this
  exact this (Ioi_mem_nhds hpos)

/-- **À droite du seuil, la branche est localement exponentiellement stable.** -/
theorem locallyExponentiallyStable_branch_of_gt {γ₀ γ₁ : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 ≤ γ₁)
    {Y : Type*} (sys : ℝ → ContinuousSystem ℝ³ Unit Y)
    (hF : ∀ g t z, (sys g).F t z () = field (forcedParams lam γ₀ γ₁ α β ζ g w) z) :
    ∀ᶠ g in 𝓝[>] gCrit lam β ζ w,
      (sys g).LocallyExponentiallyStable (branchPt hlam hlow hhigh hα hβ hw g) := by
  filter_upwards [xRes_neg_of_gt hlam hlow hhigh hα hβ hw,
    nhdsWithin_le_nhds (eventually_branch hlam hlow hhigh hα hβ hw),
    nhdsWithin_le_nhds (eventually_gapRes_pos hlam hlow hhigh hα hβ hw hγ₀ hγ₁)]
    with g hx ⟨hG, hGx, hθ⟩ hgap
  set p := forcedParams lam γ₀ γ₁ α β ζ g w
  set x := xRes lam α β ζ w hlam hlow hhigh hα hβ hw g
  have hθ' : 0 < ϑEq p x := by rw [← thetaRes_eq]; exact hθ
  have hGf : Gfun p x = 0 := by rw [Gfun_forced_eq, hG, mul_zero]
  obtain ⟨heq₁, heq₂⟩ := (isEquilibrium_iff_Gfun_eq_zero p hβ.ne' x (ϑEq p x)).mpr ⟨rfl, hGf⟩
  have h0 : 0 < charCoeff₀ (jac p !₂[x, 0, ϑEq p x]) := by
    rw [charCoeff₀_jac_eq_beta_mul_deriv p hlam hβ.ne', deriv_Gfun_forced hlam, hG, zero_add]
    exact mul_pos hβ (mul_pos_of_neg_of_neg hx hGx)
  have hΓ : 0 < γ₀ + γ₁ * (√2 * ϑEq p x) := by
    have := mul_pos sqrt2_pos hθ'
    positivity
  have h2 : 0 < charCoeff₂ (jac p !₂[x, 0, ϑEq p x]) := by
    rw [(charCoeffs_jac_equilibrium p x (ϑEq p x)).1]
    simp only [p, forcedParams] at hΓ ⊢
    linarith
  have h21 : charCoeff₀ (jac p !₂[x, 0, ϑEq p x]) <
      charCoeff₂ (jac p !₂[x, 0, ϑEq p x]) * charCoeff₁ (jac p !₂[x, 0, ϑEq p x]) := by
    have hg := routhHurwitz_gap_eq p x (ϑEq p x)
    have he : gapRes hlam hlow hhigh hα hβ hw γ₀ γ₁ g =
        (γ₀ + γ₁ * (√2 * ϑEq p x)) ^ 2 * β + (γ₀ + γ₁ * (√2 * ϑEq p x)) * β ^ 2
          + (γ₀ + γ₁ * (√2 * ϑEq p x)) * (mpar lam (√2 * ϑEq p x) - ζ * (1 - tanh x ^ 2))
          + α * (-(√2 * mparDeriv lam (√2 * ϑEq p x) * x)) * (1 - tanh x ^ 2) := by
      simp only [gapRes, thetaRes_eq hlam hlow hhigh hα hβ hw γ₀ γ₁ g]; rfl
    simp only [p, forcedParams] at hg
    simp only [p, forcedParams] at he ⊢
    linarith
  have h := locallyExponentiallyStable_equilibrium_of_routhHurwitz p (hF g) hlam hθ' heq₁ heq₂
    h2 h0 h21
  simpa [branchPt, thetaRes_eq hlam hlow hhigh hα hβ hw γ₀ γ₁ g] using h

/-- **Naissance transcritique de la résistance** (`prop:D-bifurcation-transcritique`), énoncé
assemblé. Près de `(g_c, 0)` :
1. les équilibres forcés sont exactement `x = 0` et `x = xRes(g)` (classification locale) ;
2. les deux branches se croisent en `g_c` (`xRes g_c = 0`), avec la pente `xRes'(g_c) = -w/α` ;
3. pour `g < g_c` : repos stable, branche (`xRes > 0`) instable ;
4. pour `g > g_c` : repos instable, branche (`xRes < 0`, antiparallèle) stable. -/
theorem transcritical_bifurcation {γ₀ γ₁ : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 ≤ γ₁)
    {Y : Type*} (sys : ℝ → ContinuousSystem ℝ³ Unit Y)
    (hF : ∀ g t z, (sys g).F t z () = field (forcedParams lam γ₀ γ₁ α β ζ g w) z) :
    (∀ᶠ q in 𝓝 (critPt lam β ζ w),
      Gfun (forcedParams lam γ₀ γ₁ α β ζ q.1 w) q.2 = 0 ↔
        q.2 = 0 ∨ q.2 = xRes lam α β ζ w hlam hlow hhigh hα hβ hw q.1) ∧
    xRes lam α β ζ w hlam hlow hhigh hα hβ hw (gCrit lam β ζ w) = 0 ∧
    HasDerivAt (xRes lam α β ζ w hlam hlow hhigh hα hβ hw) (-w / α) (gCrit lam β ζ w) ∧
    (∀ᶠ g in 𝓝[<] gCrit lam β ζ w,
      (sys g).LocallyExponentiallyStable (restPoint β g w) ∧
      0 < xRes lam α β ζ w hlam hlow hhigh hα hβ hw g ∧
      (sys g).Unstable (branchPt hlam hlow hhigh hα hβ hw g)) ∧
    (∀ᶠ g in 𝓝[>] gCrit lam β ζ w,
      (sys g).Unstable (restPoint β g w) ∧
      xRes lam α β ζ w hlam hlow hhigh hα hβ hw g < 0 ∧
      (sys g).LocallyExponentiallyStable (branchPt hlam hlow hhigh hα hβ hw g)) := by
  have hgc := gCrit_pos hlam hlow hhigh hβ hw
  refine ⟨eventually_equilibrium_iff hlam hlow hhigh hα hβ hw γ₀ γ₁,
    xRes_crit hlam hlow hhigh hα hβ hw, hasDerivAt_xRes hlam hlow hhigh hα hβ hw, ?_, ?_⟩
  · have hpos : ∀ᶠ g in 𝓝[<] gCrit lam β ζ w, 0 < g :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hgc)
    filter_upwards [hpos, self_mem_nhdsWithin, xRes_pos_of_lt hlam hlow hhigh hα hβ hw,
      unstable_branch_of_lt hlam hlow hhigh hα hβ hw γ₀ γ₁ sys hF] with g hg hlt hx hu
    exact ⟨locallyExponentiallyStable_rest_of_lt_gc (hF g) hlam hlow hhigh hγ₀ hγ₁ hβ hw hg.le hlt,
      hx, hu⟩
  · filter_upwards [self_mem_nhdsWithin, xRes_neg_of_gt hlam hlow hhigh hα hβ hw,
      locallyExponentiallyStable_branch_of_gt hlam hlow hhigh hα hβ hw hγ₀ hγ₁ sys hF]
      with g hgt hx hs
    exact ⟨unstable_rest_of_gc_lt (hF g) hlam hlow hhigh hβ hw hgt, hx, hs⟩

end IWS.AnnexD
