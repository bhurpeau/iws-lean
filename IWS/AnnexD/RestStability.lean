import IWS.AnnexD.RestInvariance
import IWS.AnnexC.Equilibria

/-!
# Annexe D, D2 : perte de stabilité du repos et seuil `g_c`

Annexe D, § « Perte de stabilité du repos ». Le repos forcé est `(0, 0, θ₀(g))` avec
`θ₀(g) = gw/β`, et sa trace a pour norme `r₀(g) = √2 gw/β`. Le seuil est

  `g_c = β τ_ign / (√2 w)`,   de sorte que `r₀(g_c) = τ_ign`.

## Hypothèses

`λ ≥ 0`, `1/(1+λ) < ζ < 1` (ce qui force `λ > 0` et rend `τ_ign` réel, positif et fini), `β > 0`,
`w > 0`, `g ≥ 0`, et une friction strictement positive (`γ₀ > 0`, `γ₁ ≥ 0`). Avec `g ≥ 0`,
`r₀(g) = √2 g w/β` : sans cette hypothèse, la comparaison porterait sur `|g|`.

## Résultats

* `r0_lt_tauIgn_iff`, `tauIgn_lt_r0_iff` : `r₀(g) < τ_ign ⇔ g < g_c`, et symétriquement ;
* `locallyExponentiallyStable_rest_of_lt_gc` : pour `0 ≤ g < g_c`, le repos est **localement
  exponentiellement stable** pour la dynamique non linéaire complète ;
* `unstable_rest_of_gc_lt` : pour `g > g_c`, il est **instable**.

En `x = 0`, le couplage `b = -c m'(cθ) x` s'annule : le polynôme caractéristique est
`(s + β)(s² + Γ s + m - ζ)`, et Routh–Hurwitz se ramène à `m(r₀) > ζ`. Le mode porté par la
trace a la valeur propre `-β`.
-/

open Real Matrix

namespace IWS.AnnexD

open IWS.AnnexC

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Le seuil critique `g_c = β τ_ign / (√2 w)`. -/
noncomputable def gCrit (lam β ζ w : ℝ) : ℝ := β * tauIgn lam ζ / (√2 * w)

/-- Le repos forcé `(0, 0, gw/β)`. -/
noncomputable def restPoint (β g w : ℝ) : ℝ³ := !₂[0, 0, g * w / β]

lemma sqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)

/-- `r₀(g) < τ_ign ⇔ g < g_c`. -/
theorem r0_lt_tauIgn_iff {lam β ζ g w : ℝ} (hβ : 0 < β) (hw : 0 < w) :
    √2 * (g * w / β) < tauIgn lam ζ ↔ g < gCrit lam β ζ w := by
  unfold gCrit
  have h2 := sqrt2_pos
  rw [lt_div_iff₀ (by positivity), show √2 * (g * w / β) = g * (√2 * w) / β by ring,
    div_lt_iff₀ hβ, mul_comm (tauIgn lam ζ) β]

/-- `τ_ign < r₀(g) ⇔ g_c < g`. -/
theorem tauIgn_lt_r0_iff {lam β ζ g w : ℝ} (hβ : 0 < β) (hw : 0 < w) :
    tauIgn lam ζ < √2 * (g * w / β) ↔ gCrit lam β ζ w < g := by
  unfold gCrit
  have h2 := sqrt2_pos
  rw [div_lt_iff₀ (by positivity), show √2 * (g * w / β) = g * (√2 * w) / β by ring,
    lt_div_iff₀ hβ, mul_comm (tauIgn lam ζ) β]

private lemma rest_eqs (lam γ₀ γ₁ α β ζ g w : ℝ) (hβ : 0 < β) :
    let p := forcedParams lam γ₀ γ₁ α β ζ g w
    mpar p.lam (p.c * (g * w / β)) * 0 = p.ζ * tanh 0 ∧
      p.α * tanh 0 + p.u = p.β * (g * w / β) := by
  intro p
  refine ⟨by simp, ?_⟩
  simp only [p, forcedParams, Real.tanh_zero, mul_zero, zero_add]
  field_simp

/-- **Sous le seuil, le repos est localement exponentiellement stable** (dynamique non linéaire
complète), pour `0 ≤ g < g_c`. -/
theorem locallyExponentiallyStable_rest_of_lt_gc {lam γ₀ γ₁ α β ζ g w : ℝ} {Y : Type*}
    {sys : ContinuousSystem ℝ³ Unit Y}
    (hF : ∀ t z, sys.F t z () = field (forcedParams lam γ₀ γ₁ α β ζ g w) z)
    (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hγ₀ : 0 < γ₀) (hγ₁ : 0 ≤ γ₁)
    (hβ : 0 < β) (hw : 0 < w) (hg : 0 ≤ g) (hgc : g < gCrit lam β ζ w) :
    sys.LocallyExponentiallyStable (restPoint β g w) := by
  set p := forcedParams lam γ₀ γ₁ α β ζ g w
  rcases hg.eq_or_lt with rfl | hgpos
  · -- `g = 0` : l'origine, sans forçage
    have h0 : restPoint β 0 w = 0 := by ext k; fin_cases k <;> simp [restPoint]
    rw [h0]
    exact locallyExponentiallyStable_origin p hF hlam (by simp [p, forcedParams]) hγ₀ hβ hhigh
  · have hθ : 0 < g * w / β := by positivity
    have hr : 0 ≤ √2 * (g * w / β) := by positivity
    have hm : ζ < mpar lam (√2 * (g * w / β)) :=
      zeta_lt_mpar_of_lt_tauIgn hlam hlow hhigh hr ((r0_lt_tauIgn_iff hβ hw).mpr hgc)
    obtain ⟨heq₁, heq₂⟩ := rest_eqs lam γ₀ γ₁ α β ζ g w hβ
    have hΓ : 0 < γ₀ + γ₁ * (√2 * (g * w / β)) := by positivity
    have e2 : charCoeff₂ (jac p !₂[0, 0, g * w / β]) = γ₀ + γ₁ * (√2 * (g * w / β)) + β := by
      rw [(charCoeffs_jac_equilibrium p 0 (g * w / β)).1]; simp [p, forcedParams]
    have e1 : charCoeff₁ (jac p !₂[0, 0, g * w / β]) =
        (γ₀ + γ₁ * (√2 * (g * w / β))) * β + (mpar lam (√2 * (g * w / β)) - ζ) := by
      rw [(charCoeffs_jac_equilibrium p 0 (g * w / β)).2.1]; simp [p, forcedParams]
    have e0 : charCoeff₀ (jac p !₂[0, 0, g * w / β]) = β * (mpar lam (√2 * (g * w / β)) - ζ) := by
      rw [(charCoeffs_jac_equilibrium p 0 (g * w / β)).2.2]; simp [p, forcedParams]
    have hstab := locallyExponentiallyStable_equilibrium_of_routhHurwitz p hF hlam hθ heq₁ heq₂
      (by rw [e2]; linarith) (by rw [e0]; nlinarith)
      (by rw [e0, e2, e1]; nlinarith [mul_pos hΓ hβ, mul_pos (mul_pos hΓ hΓ) hβ,
        mul_pos hΓ (sub_pos.mpr hm), mul_pos (mul_pos hΓ hβ) hβ])
    simpa [restPoint] using hstab

/-- **Au-delà du seuil, le repos est instable**, pour `g > g_c`. -/
theorem unstable_rest_of_gc_lt {lam γ₀ γ₁ α β ζ g w : ℝ} {Y : Type*}
    {sys : ContinuousSystem ℝ³ Unit Y}
    (hF : ∀ t z, sys.F t z () = field (forcedParams lam γ₀ γ₁ α β ζ g w) z)
    (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1)
    (hβ : 0 < β) (hw : 0 < w) (hgc : gCrit lam β ζ w < g) :
    sys.Unstable (restPoint β g w) := by
  set p := forcedParams lam γ₀ γ₁ α β ζ g w
  have hgc0 : 0 ≤ gCrit lam β ζ w := by
    unfold gCrit; have := Real.sqrt_nonneg ((1 - ζ) / (ζ * (1 + lam) - 1))
    have h2 := sqrt2_pos
    unfold tauIgn; positivity
  have hθ : 0 < g * w / β := by have : 0 < g := by linarith
                                positivity
  have hm : mpar lam (√2 * (g * w / β)) < ζ :=
    mpar_lt_zeta_of_tauIgn_lt hlam hlow hhigh ((tauIgn_lt_r0_iff hβ hw).mpr hgc)
  obtain ⟨heq₁, heq₂⟩ := rest_eqs lam γ₀ γ₁ α β ζ g w hβ
  have e0 : charCoeff₀ (jac p !₂[0, 0, g * w / β]) = β * (mpar lam (√2 * (g * w / β)) - ζ) := by
    rw [(charCoeffs_jac_equilibrium p 0 (g * w / β)).2.2]; simp [p, forcedParams]
  have h := unstable_equilibrium_of_charCoeff₀_neg p hF hlam hθ heq₁ heq₂
    (by rw [e0]; nlinarith)
  simpa [restPoint] using h

end IWS.AnnexD
