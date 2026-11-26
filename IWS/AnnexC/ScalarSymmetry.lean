import IWS.AnnexC.BranchSlope
import IWS.AnnexC.Symmetry

/-!
# Annexe C, C-F4 : la symétrie `z ↦ -z` du système scalaire sans forçage

Les critères locaux de C2 et le corollaire de C3 supposent `ϑ* > 0`. C'est une restriction
technique : le champ contient `|ϑ|`, et la jacobienne lissée `jac` n'est la bonne que du côté
`ϑ ≥ 0`. Sans forçage (`u = 0`), le champ est **impair** (`field_neg`) :
`|−ϑ| = |ϑ|`, `m` est paire et `tanh` est impaire. La stabilité est donc la même en `z*` et en
`-z*` (`stability_iff_of_equivariant`), ce qui couvre les équilibres tels que `ϑ* < 0`.

* `locallyExponentiallyStable_equilibrium_of_routhHurwitz_of_neg`,
  `unstable_equilibrium_of_charCoeff₀_neg_of_neg` : critères de C2 pour `ϑ* < 0`. Les
  hypothèses portent sur la jacobienne du point **miroir** `(-x*, 0, -ϑ*)`, qui est la vraie
  jacobienne de ce côté, à conjugaison par `-I` près.
* `Gfun_neg`, `deriv_Gfun_neg` : sans forçage, `G` est impaire et `G'` est paire.
* `unstable_of_deriv_Gfun_neg_of_ne` : le corollaire de C3 sous la seule hypothèse `ϑ* ≠ 0`.
* `ϑEq_eq_zero_iff`, `unstable_of_deriv_Gfun_neg_of_x_ne` : si `α ≠ 0`, `ϑ* = 0` équivaut à
  `x* = 0`. Le corollaire vaut donc pour tout équilibre actif `x* ≠ 0`.

**Périmètre.** Avec forçage (`u ≠ 0`, Annexe D), la symétrie disparaît et la restriction
`ϑ* > 0` de C2 et C3 demeure.
-/

open Real

namespace IWS.AnnexC

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma mpar_neg (lam r : ℝ) : mpar lam (-r) = mpar lam r := by simp [mpar]

/-- **Le champ scalaire sans forçage est impair.** -/
theorem field_neg (p : ScalarParams) (hu : p.u = 0) (z : ℝ³) : field p (-z) = -field p z := by
  ext i
  fin_cases i <;> simp [field, hu, Real.tanh_neg, abs_neg, mul_neg, mpar_neg] <;> ring

private lemma neg_vec3 (x ϑ : ℝ) : -(!₂[x, 0, ϑ] : ℝ³) = !₂[-x, 0, -ϑ] := by
  ext i; fin_cases i <;> simp

private lemma stability_neg (p : ScalarParams) (hu : p.u = 0) {Y : Type*}
    {sys : ContinuousSystem ℝ³ Unit Y} (hF : ∀ t z, sys.F t z () = field p z) (x ϑ : ℝ) :
    (sys.LocallyExponentiallyStable !₂[-x, 0, -ϑ] ↔ sys.LocallyExponentiallyStable !₂[x, 0, ϑ]) ∧
      (sys.Unstable !₂[-x, 0, -ϑ] ↔ sys.Unstable !₂[x, 0, ϑ]) := by
  obtain ⟨-, h₁, h₂⟩ := ContinuousSystem.stability_iff_of_equivariant hF
    (ContinuousLinearEquiv.neg ℝ) (fun z => field_neg p hu z) !₂[x, 0, ϑ]
  simp only [ContinuousLinearEquiv.coe_neg, Pi.neg_apply, id_eq, neg_vec3] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- **Routh–Hurwitz pour `ϑ* < 0`** (sans forçage). Les coefficients sont ceux de la jacobienne
au point miroir `(-x*, 0, -ϑ*)`. -/
theorem locallyExponentiallyStable_equilibrium_of_routhHurwitz_of_neg {Y : Type*}
    (p : ScalarParams) {sys : ContinuousSystem ℝ³ Unit Y} (hF : ∀ t z, sys.F t z () = field p z)
    (hlam : 0 ≤ p.lam) (hu : p.u = 0) {x ϑ : ℝ} (hϑ : ϑ < 0)
    (heq₁ : mpar p.lam (p.c * ϑ) * x = p.ζ * tanh x)
    (heq₂ : p.α * tanh x + p.u = p.β * ϑ)
    (h₂ : 0 < charCoeff₂ (jac p !₂[-x, 0, -ϑ])) (h₀ : 0 < charCoeff₀ (jac p !₂[-x, 0, -ϑ]))
    (h₂₁ : charCoeff₀ (jac p !₂[-x, 0, -ϑ]) <
      charCoeff₂ (jac p !₂[-x, 0, -ϑ]) * charCoeff₁ (jac p !₂[-x, 0, -ϑ])) :
    sys.LocallyExponentiallyStable !₂[x, 0, ϑ] := by
  refine (stability_neg p hu hF x ϑ).1.mp ?_
  refine locallyExponentiallyStable_equilibrium_of_routhHurwitz p hF hlam (by linarith) ?_ ?_
    h₂ h₀ h₂₁
  · simp only [mul_neg, mpar_neg, Real.tanh_neg]; linarith
  · rw [Real.tanh_neg, hu] at *; linarith

/-- **Instabilité pour `ϑ* < 0`** (sans forçage), si `a₀ < 0` au point miroir. -/
theorem unstable_equilibrium_of_charCoeff₀_neg_of_neg {Y : Type*} (p : ScalarParams)
    {sys : ContinuousSystem ℝ³ Unit Y} (hF : ∀ t z, sys.F t z () = field p z)
    (hlam : 0 ≤ p.lam) (hu : p.u = 0) {x ϑ : ℝ} (hϑ : ϑ < 0)
    (heq₁ : mpar p.lam (p.c * ϑ) * x = p.ζ * tanh x)
    (heq₂ : p.α * tanh x + p.u = p.β * ϑ)
    (h₀ : charCoeff₀ (jac p !₂[-x, 0, -ϑ]) < 0) :
    sys.Unstable !₂[x, 0, ϑ] := by
  refine (stability_neg p hu hF x ϑ).2.mp ?_
  refine unstable_equilibrium_of_charCoeff₀_neg p hF hlam (by linarith) ?_ ?_ h₀
  · simp only [mul_neg, mpar_neg, Real.tanh_neg]; linarith
  · rw [Real.tanh_neg, hu] at *; linarith

/-! ## Parité de la fonction de branche -/

lemma ϑEq_neg (p : ScalarParams) (hu : p.u = 0) (x : ℝ) : ϑEq p (-x) = -ϑEq p x := by
  simp [ϑEq, hu, Real.tanh_neg, neg_div]

/-- Sans forçage, `G` est impaire. -/
theorem Gfun_neg (p : ScalarParams) (hu : p.u = 0) (x : ℝ) : Gfun p (-x) = -Gfun p x := by
  simp only [Gfun, ϑEq_neg p hu, mul_neg, mpar_neg, Real.tanh_neg]
  ring

/-- Sans forçage, `G'` est paire. -/
theorem deriv_Gfun_neg (p : ScalarParams) (hlam : 0 ≤ p.lam) (hu : p.u = 0) (x : ℝ) :
    deriv (Gfun p) (-x) = deriv (Gfun p) x := by
  rw [(hasDerivAt_Gfun p hlam (-x)).deriv, (hasDerivAt_Gfun p hlam x).deriv]
  simp only [GfunDeriv, ϑEq_neg p hu, mul_neg, mpar_neg, Real.tanh_neg, neg_sq]
  have : mparDeriv p.lam (-(p.c * ϑEq p x)) = -mparDeriv p.lam (p.c * ϑEq p x) := by
    simp [mparDeriv, neg_div]
  rw [this]
  ring

/-- **Corollaire de C3 pour `ϑ* ≠ 0`** (sans forçage). Si `G(x*) = 0`, `G'(x*) < 0`, `β > 0`
et `ϑ(x*) ≠ 0`, l'équilibre `(x*, 0, ϑ(x*))` est instable. -/
theorem unstable_of_deriv_Gfun_neg_of_ne {Y : Type*} (p : ScalarParams)
    {sys : ContinuousSystem ℝ³ Unit Y} (hF : ∀ t z, sys.F t z () = field p z)
    (hlam : 0 ≤ p.lam) (hβ : 0 < p.β) (hu : p.u = 0) {x : ℝ} (hϑ : ϑEq p x ≠ 0)
    (hG : Gfun p x = 0) (hG' : deriv (Gfun p) x < 0) :
    sys.Unstable !₂[x, 0, ϑEq p x] := by
  rcases lt_or_gt_of_ne hϑ with hneg | hpos
  · have h := unstable_of_deriv_Gfun_neg p hF hlam hβ (x := -x)
      (by rw [ϑEq_neg p hu]; linarith) (by rw [Gfun_neg p hu, hG, neg_zero])
      (by rw [deriv_Gfun_neg p hlam hu]; exact hG')
    rw [ϑEq_neg p hu] at h
    exact (stability_neg p hu hF x (ϑEq p x)).2.mp h
  · exact unstable_of_deriv_Gfun_neg p hF hlam hβ hpos hG hG'

/-- Sans forçage et pour `α ≠ 0`, `ϑ(x) = 0` équivaut à `x = 0`. -/
theorem ϑEq_eq_zero_iff (p : ScalarParams) (hu : p.u = 0) (hα : p.α ≠ 0) (hβ : p.β ≠ 0)
    (x : ℝ) : ϑEq p x = 0 ↔ x = 0 := by
  have ht : tanh x = 0 ↔ x = 0 := by
    constructor
    · intro h
      by_contra hx
      rcases lt_or_gt_of_ne hx with hn | hp
      · have := Real.tanh_pos_of_pos (neg_pos.mpr hn)
        rw [Real.tanh_neg, h] at this; linarith
      · have := Real.tanh_pos_of_pos hp
        rw [h] at this; linarith
    · rintro rfl; simp
  simp [ϑEq, hu, hα, hβ, ht]

/-- **Corollaire de C3 pour tout équilibre actif** (sans forçage, `α ≠ 0`). -/
theorem unstable_of_deriv_Gfun_neg_of_x_ne {Y : Type*} (p : ScalarParams)
    {sys : ContinuousSystem ℝ³ Unit Y} (hF : ∀ t z, sys.F t z () = field p z)
    (hlam : 0 ≤ p.lam) (hβ : 0 < p.β) (hu : p.u = 0) (hα : p.α ≠ 0) {x : ℝ} (hx : x ≠ 0)
    (hG : Gfun p x = 0) (hG' : deriv (Gfun p) x < 0) :
    sys.Unstable !₂[x, 0, ϑEq p x] :=
  unstable_of_deriv_Gfun_neg_of_ne p hF hlam hβ hu
    (fun h => hx ((ϑEq_eq_zero_iff p hu hα hβ.ne' x).mp h)) hG hG'

end IWS.AnnexC
