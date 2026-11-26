import IWS.AnnexC.ScalarSystem

/-!
# Annexe C, C3 : terme constant du polynôme caractéristique et pente de la branche

Pour le système scalaire, d'échelle `c` et d'écriture constante `u` dans la trace, les
équilibres `(x*, 0, ϑ*)` vérifient `ϑ* = (α tanh x* + u)/β`. Ils sont donc les zéros de

  `G(x) = m(c (α tanh x + u)/β) · x - ζ tanh x`

(§ « Relation entre `a₀` et la branche d'équilibre »). Le résultat central relie deux
descriptions du même objet :

  **statique** : `G(x*) = 0` et la pente `G'(x*)` de la branche d'équilibre ;
  **dynamique** : le terme constant `a₀ = -det J*` du polynôme caractéristique cubique.

  `a₀ = β G'(x*)`   (`charCoeff₀_jac_eq_beta_mul_deriv`).

L'identité vaut pour **tout** `c` et **tout** `u`. Elle couvre donc l'Annexe C (`u = 0`, avec
`c = 1` ou `c = √2`) et le système forcé de l'Annexe D (`u = gw`), avec la même convention de
signe pour `G`.

Conséquences :
* `isEquilibrium_iff_Gfun_eq_zero` : les zéros de `G` sont exactement les équilibres ;
* `unstable_of_deriv_Gfun_neg` : si la branche croise l'axe avec `G'(x*) < 0`, l'équilibre est
  instable. Dans le manuscrit, c'est le cas de la racine basse.
-/

open Real Matrix

namespace IWS.AnnexC

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- La trace d'équilibre associée à `x` : `ϑ(x) = (α tanh x + u)/β`. -/
noncomputable def ϑEq (p : ScalarParams) (x : ℝ) : ℝ := (p.α * tanh x + p.u) / p.β

/-- La fonction de branche `G(x) = m(c ϑ(x)) x - ζ tanh x`. -/
noncomputable def Gfun (p : ScalarParams) (x : ℝ) : ℝ :=
  mpar p.lam (p.c * ϑEq p x) * x - p.ζ * tanh x

/-- `G'(x) = m(cϑ) + x m'(cϑ) c α sech² x / β - ζ sech² x`. -/
noncomputable def GfunDeriv (p : ScalarParams) (x : ℝ) : ℝ :=
  mpar p.lam (p.c * ϑEq p x)
    + x * (mparDeriv p.lam (p.c * ϑEq p x) * (p.c * (p.α * (1 - tanh x ^ 2) / p.β)))
    - p.ζ * (1 - tanh x ^ 2)

theorem hasDerivAt_Gfun (p : ScalarParams) (hlam : 0 ≤ p.lam) (x : ℝ) :
    HasDerivAt (Gfun p) (GfunDeriv p x) x := by
  have hϑ : HasDerivAt (fun y => p.c * ϑEq p y) (p.c * (p.α * (1 - tanh x ^ 2) / p.β)) x := by
    unfold ϑEq
    exact ((((Real.hasDerivAt_tanh x).const_mul p.α).add_const p.u).div_const p.β).const_mul p.c
  have hm := HasDerivAt.comp (h := fun y => p.c * ϑEq p y) x (hasDerivAt_mpar hlam (p.c * ϑEq p x)) hϑ
  have h := (hm.mul (hasDerivAt_id' x)).sub ((Real.hasDerivAt_tanh x).const_mul p.ζ)
  convert h using 1
  · funext y
    simp only [Gfun, Function.comp_apply, Pi.mul_apply, Pi.sub_apply]
  · unfold GfunDeriv
    simp only [Function.comp_apply]
    ring

/-- **`a₀ = β G'(x*)`** (Annexe C, § « Relation entre `a₀` et la branche d'équilibre »). En
tout point `x`, le terme constant du polynôme caractéristique de la jacobienne au point
`(x, 0, ϑ(x))` vaut `β G'(x)`. Il faut seulement `β ≠ 0`. -/
theorem charCoeff₀_jac_eq_beta_mul_deriv (p : ScalarParams) (hlam : 0 ≤ p.lam) (hβ : p.β ≠ 0)
    (x : ℝ) :
    charCoeff₀ (jac p !₂[x, 0, ϑEq p x]) = p.β * deriv (Gfun p) x := by
  rw [(hasDerivAt_Gfun p hlam x).deriv, (charCoeffs_jac_equilibrium p x (ϑEq p x)).2.2]
  simp only [GfunDeriv]
  field_simp
  ring

/-- **Les zéros de `G` sont exactement les équilibres.** Pour `β ≠ 0`, le point
`(x, 0, ϑ)` vérifie les deux équations d'équilibre si et seulement si `ϑ = ϑ(x)` et
`G(x) = 0`. -/
theorem isEquilibrium_iff_Gfun_eq_zero (p : ScalarParams) (hβ : p.β ≠ 0) (x ϑ : ℝ) :
    (mpar p.lam (p.c * ϑ) * x = p.ζ * tanh x ∧ p.α * tanh x + p.u = p.β * ϑ) ↔
      (ϑ = ϑEq p x ∧ Gfun p x = 0) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hϑ : ϑ = ϑEq p x := by unfold ϑEq; field_simp; linarith
    refine ⟨hϑ, ?_⟩
    unfold Gfun
    rw [← hϑ]
    linarith
  · rintro ⟨hϑ, hG⟩
    refine ⟨?_, ?_⟩
    · unfold Gfun at hG; rw [← hϑ] at hG; linarith
    · rw [hϑ]; unfold ϑEq; field_simp

/-- **Une branche qui croise l'axe en décroissant est instable.** Si `G(x*) = 0`,
`G'(x*) < 0`, `β > 0` et `ϑ(x*) > 0`, l'équilibre `(x*, 0, ϑ(x*))` est instable. -/
theorem unstable_of_deriv_Gfun_neg {Y : Type*} (p : ScalarParams)
    {sys : ContinuousSystem ℝ³ Unit Y} (hF : ∀ t z, sys.F t z () = field p z)
    (hlam : 0 ≤ p.lam) (hβ : 0 < p.β) {x : ℝ} (hϑ : 0 < ϑEq p x) (hG : Gfun p x = 0)
    (hG' : deriv (Gfun p) x < 0) :
    sys.Unstable !₂[x, 0, ϑEq p x] := by
  obtain ⟨h₁, h₂⟩ := (isEquilibrium_iff_Gfun_eq_zero p hβ.ne' x (ϑEq p x)).mpr ⟨rfl, hG⟩
  refine unstable_equilibrium_of_charCoeff₀_neg p hF hlam hϑ h₁ h₂ ?_
  rw [charCoeff₀_jac_eq_beta_mul_deriv p hlam hβ.ne']
  exact mul_neg_of_pos_of_neg hβ hG'

end IWS.AnnexC
