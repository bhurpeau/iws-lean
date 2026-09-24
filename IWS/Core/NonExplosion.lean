import IWS.Core.VectorFieldBundle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.Lattice
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
set_option linter.style.header false

namespace IWS

open MeasureTheory Set Filter Topology
open scoped Matrix NNReal RealInnerProductSpace

variable {N d : ℕ}

/-! ## Absence d'explosion en temps fini (Annexe A, §annexe-existence-non-explosion)

Formalise `prop:A-non-explosion-flot` (`IWS_ANNEXE_A.tex`) : pour un graphe fixé, l'unique
solution de Carathéodory se prolonge à tout temps positif tant qu'aucun saut n'est imposé par
la règle hybride.

Le .tex procède composante par composante (`H_i`, `V_i`, `τ_i`, `P_i`), via des inégalités de
Dini (`D⁺`) sur les normes, combinées en `Y(t)=max_i(‖H_i(t)‖+‖V_i(t)‖)`, puis Grönwall.

Ce premier incrément traite `τ_i` (borne globale par variation de la constante). À la
différence de `V_i`, dont la dépendance temporelle passe par l'entrée seulement *mesurable*
`u`, l'équation de `τ_i` (`F_A_tau`) ne dépend de `t` qu'à travers `z.H`, qui est continue le
long d'une trajectoire de Carathéodory : `τ_i` est donc dérivable EN TOUT POINT (pas seulement
presque partout), ce qui permet d'appliquer directement le théorème fondamental du calcul
classique (`intervalIntegral.integral_eq_sub_of_hasDerivAt`), sans passer par la théorie p.p.
nécessaire pour `V_i` (réservée à un incrément ultérieur). -/

/-! ### Continuité et dérivabilité partout de `τ_i` le long d'une trajectoire continue -/

/-- `t ↦ F_A_tau G alpha beta (z t) i` est continue dès que chaque composante `(z ·).H j` et
`(z ·).tau i` le sont : c'est une combinaison de `blockTanh` (globalement continue,
`continuous_blockTanh`), d'une combinaison linéaire finie (`matMul`) et d'un terme linéaire en
`z.tau i`. -/
theorem continuous_F_A_tau_apply (G : Graph N) (alpha beta : ℝ)
    (z : ℝ → ContinuousState N d) (i : Fin N)
    (hzH : ∀ j, Continuous (fun s => (z s).H j)) (hztau : Continuous (fun s => (z s).tau i)) :
    Continuous (fun s => F_A_tau G alpha beta (z s) i) := by
  show Continuous
    (fun s => alpha • blockTanh ((matMul (normalizedAdjacencyMatrix G) (z s).H) i)
      - beta • (z s).tau i)
  have hmat : Continuous (fun s => (matMul (normalizedAdjacencyMatrix G) (z s).H) i) := by
    show Continuous (fun s => ∑ j : Fin N, (normalizedAdjacencyMatrix G) i j • (z s).H j)
    exact continuous_finsetSum Finset.univ
      (fun j _ => (hzH j).const_smul (normalizedAdjacencyMatrix G i j))
  exact ((continuous_blockTanh.comp hmat).const_smul alpha).sub (hztau.const_smul beta)

/-- Si `τ_i` satisfait l'équation intégrale de Carathéodory (équation de Volterra) associée à
`F_A_tau`, alors `τ_i` est dérivable EN TOUT `s` (théorème fondamental du calcul pour intégrande
continu), de dérivée `F_A_tau G alpha beta (z s) i`. -/
theorem hasDerivAt_tau_of_volterra (G : Graph N) (alpha beta : ℝ)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzH : ∀ j, Continuous (fun s => (z s).H j)) (hztau : Continuous (fun s => (z s).tau i))
    (hvolterra : ∀ s, (z s).tau i
      = (z t0).tau i + ∫ u in t0..s, F_A_tau G alpha beta (z u) i)
    (s : ℝ) :
    HasDerivAt (fun s => (z s).tau i) (F_A_tau G alpha beta (z s) i) s := by
  have hcont : Continuous (fun u => F_A_tau G alpha beta (z u) i) :=
    continuous_F_A_tau_apply G alpha beta z i hzH hztau
  have hfun_eq : (fun s => (z s).tau i)
      = fun s => (z t0).tau i + ∫ u in t0..s, F_A_tau G alpha beta (z u) i := funext hvolterra
  rw [hfun_eq]
  have hint := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable t0 s)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt
  exact hint.const_add ((z t0).tau i)

/-! ### Variation de la constante pour `τ_i` -/

/-- **Variation de la constante pour `τ̇_i=α\tanh((ÃH)_i)-βτ_i`** : le long d'une trajectoire de
Carathéodory dont `τ_i` satisfait l'équation intégrale associée à `F_A_tau`, `τ_i` satisfait la
représentation explicite
`τ_i(t) = e^{-β(t-t₀)}τ_i(t₀) + α∫_{t₀}^t e^{-β(t-s)}\tanh((ÃH)_i(s))\,ds`,
obtenue via le facteur intégrant `w(s)=e^{βs}τ_i(s)` : `w'(s)=e^{βs}·α\tanh((ÃH)_i(s))` (les
deux termes en `βτ_i(s)` s'annulent), puis le théorème fondamental du calcul. -/
theorem tau_eq_variationOfConstants (G : Graph N) (alpha beta : ℝ)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 t : ℝ)
    (hzH : ∀ j, Continuous (fun s => (z s).H j)) (hztau : Continuous (fun s => (z s).tau i))
    (hvolterra : ∀ s, (z s).tau i
      = (z t0).tau i + ∫ u in t0..s, F_A_tau G alpha beta (z u) i) :
    (z t).tau i
      = Real.exp (-beta * (t - t0)) • (z t0).tau i
        + alpha • ∫ s in t0..t,
            Real.exp (-beta * (t - s))
              • blockTanh ((matMul (normalizedAdjacencyMatrix G) (z s).H) i) := by
  set τ : ℝ → InternalVec d := fun r => (z r).tau i with hτdef
  set g : ℝ → InternalVec d :=
    fun r => alpha • blockTanh ((matMul (normalizedAdjacencyMatrix G) (z r).H) i) with hgdef
  have hτderiv : ∀ r, HasDerivAt τ (g r - beta • τ r) r := by
    intro r
    have hd := hasDerivAt_tau_of_volterra G alpha beta z i t0 hzH hztau hvolterra r
    have heq : F_A_tau G alpha beta (z r) i = g r - beta • τ r := rfl
    rwa [heq] at hd
  have hτcont : Continuous τ := hztau
  have hgcont : Continuous g := by
    show Continuous (fun r => alpha • blockTanh ((matMul (normalizedAdjacencyMatrix G) (z r).H) i))
    have hmat : Continuous (fun r => (matMul (normalizedAdjacencyMatrix G) (z r).H) i) := by
      show Continuous (fun r => ∑ j : Fin N, (normalizedAdjacencyMatrix G) i j • (z r).H j)
      exact continuous_finsetSum Finset.univ
        (fun j _ => (hzH j).const_smul (normalizedAdjacencyMatrix G i j))
    exact (continuous_blockTanh.comp hmat).const_smul alpha
  set w : ℝ → InternalVec d := fun r => Real.exp (beta * r) • τ r with hwdef
  have hwderiv : ∀ r, HasDerivAt w (Real.exp (beta * r) • g r) r := by
    intro r
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (beta * r)) (beta * Real.exp (beta * r)) r := by
      have h1 : HasDerivAt (fun r : ℝ => beta * r) beta r := by
        simpa using (hasDerivAt_id r).const_mul beta
      have h2 := h1.exp
      have heq2 : Real.exp (beta * r) * beta = beta * Real.exp (beta * r) := by ring
      rwa [heq2] at h2
    have hprod := hexp.smul (hτderiv r)
    have hval : Real.exp (beta * r) • (g r - beta • τ r) + (beta * Real.exp (beta * r)) • τ r
        = Real.exp (beta * r) • g r := by
      have hstep : Real.exp (beta * r) • (beta • τ r) = (beta * Real.exp (beta * r)) • τ r := by
        rw [smul_smul]; congr 1; ring
      rw [smul_sub, hstep]
      abel
    rwa [hval] at hprod
  have hgint : IntervalIntegrable (fun r => Real.exp (beta * r) • g r) volume t0 t := by
    have hcont : Continuous (fun r => Real.exp (beta * r) • g r) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul hgcont
    exact hcont.intervalIntegrable t0 t
  have hFTC : (∫ r in t0..t, Real.exp (beta * r) • g r) = w t - w t0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hwderiv r) hgint
  have hwt : w t = Real.exp (beta * t) • τ t := rfl
  have hwt0 : w t0 = Real.exp (beta * t0) • τ t0 := rfl
  rw [hwt, hwt0] at hFTC
  have hkey : Real.exp (beta * t) • τ t
      = Real.exp (beta * t0) • τ t0 + ∫ r in t0..t, Real.exp (beta * r) • g r := by
    rw [hFTC]; abel
  have hsmul_eq : τ t
      = Real.exp (-(beta * t)) • (Real.exp (beta * t0) • τ t0
          + ∫ r in t0..t, Real.exp (beta * r) • g r) := by
    have hcancel : Real.exp (-(beta * t)) • (Real.exp (beta * t) • τ t) = τ t := by
      rw [smul_smul, ← Real.exp_add]
      simp
    rw [← hcancel, hkey]
  show τ t = Real.exp (-beta * (t - t0)) • τ t0
      + alpha • ∫ s in t0..t,
          Real.exp (-beta * (t - s))
            • blockTanh ((matMul (normalizedAdjacencyMatrix G) (z s).H) i)
  rw [hsmul_eq, smul_add, smul_smul, ← Real.exp_add]
  have he1 : -(beta * t) + beta * t0 = -beta * (t - t0) := by ring
  rw [he1]
  congr 1
  conv_lhs => rw [← intervalIntegral.integral_smul]
  conv_rhs => rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro r _
  show Real.exp (-(beta * t)) • (Real.exp (beta * r) • g r)
      = alpha • (Real.exp (-beta * (t - r))
          • blockTanh ((matMul (normalizedAdjacencyMatrix G) (z r).H) i))
  have hgr : g r = alpha • blockTanh ((matMul (normalizedAdjacencyMatrix G) (z r).H) i) := rfl
  have he2 : Real.exp (-(beta * t)) * Real.exp (beta * r) = Real.exp (-beta * (t - r)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hgr, ← he2]
  module

/-- **Borne globale sur `τ_i`** (composante `τ` de `prop:A-non-explosion-flot`) : le long d'une
trajectoire de Carathéodory, `‖τ_i(t)‖ ≤ max(‖τ_i(t₀)‖, α√d/β)` pour tout `t≥t₀` — application
directe de `norm_tau_le_max_of_variationOfConstants` (`Relational.lean`) via
`tau_eq_variationOfConstants` ci-dessus. -/
theorem norm_tau_le_max (G : Graph N) (alpha beta : ℝ) (hbeta : 0 < beta) (halpha : 0 ≤ alpha)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 t : ℝ) (ht : t0 ≤ t)
    (hzH : ∀ j, Continuous (fun s => (z s).H j)) (hztau : Continuous (fun s => (z s).tau i))
    (hvolterra : ∀ s, (z s).tau i
      = (z t0).tau i + ∫ u in t0..s, F_A_tau G alpha beta (z u) i) :
    ‖(z t).tau i‖ ≤ max ‖(z t0).tau i‖ (alpha * Real.sqrt d / beta) :=
  norm_tau_le_max_of_variationOfConstants hbeta halpha ht (fun s => (z s).tau i)
    (fun s => (matMul (normalizedAdjacencyMatrix G) (z s).H) i)
    (tau_eq_variationOfConstants G alpha beta z i t0 t hzH hztau hvolterra)

/-! ### `H_i` : dérivabilité partout et inégalité de Dini `D⁺‖H_i‖₂≤‖V_i‖₂`

`F_A_H z i = z.V i` ne dépend pas explicitement de `t` : le long d'une trajectoire dont `V_i`
est continue (ce qui est le cas même si `V_i` n'est que lipschitzienne, cf. le prochain
incrément), `H_i` est donc — comme `τ_i` — dérivable EN TOUT POINT, et l'inégalité de Dini
`D⁺‖H_i‖₂≤‖V_i‖₂` se déduit directement de la dérivée classique via
`HasDerivWithinAt.liminf_right_slope_norm_le` (mathlib, sous-additivité de la norme), valable
même là où `H_i=0`, exactement comme l'énonce le .tex. -/

/-- `H_i` est dérivable EN TOUT `s`, de dérivée `F_A_H (z s) i = (z s).V i`, dès que `H_i`
satisfait son équation intégrale de Carathéodory et que `V_i` est continue. -/
theorem hasDerivAt_H_of_volterra (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzV : Continuous (fun s => (z s).V i))
    (hvolterra : ∀ s, (z s).H i = (z t0).H i + ∫ u in t0..s, F_A_H (z u) i) (s : ℝ) :
    HasDerivAt (fun s => (z s).H i) (F_A_H (z s) i) s := by
  have hfun_eq : (fun s => (z s).H i) = fun s => (z t0).H i + ∫ u in t0..s, F_A_H (z u) i :=
    funext hvolterra
  rw [hfun_eq]
  have hcont : Continuous (fun u => F_A_H (z u) i) := by
    show Continuous (fun u => (z u).V i); exact hzV
  have hint := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable t0 s)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt
  exact hint.const_add ((z t0).H i)

/-- **Inégalité de Dini pour `H_i`** : pour tout `t` et tout `r>‖V_i(t)‖`, le quotient
différentiel de `‖H_i‖` est fréquemment `<r` au voisinage à droite de `t` — la forme précise
qu'exige `le_gronwallBound_of_liminf_deriv_right_le` (mathlib, `Analysis/ODE/Gronwall.lean`).
Valable EN TOUT `t`, y compris là où `H_i(t)=0` (sous-additivité de la norme, pas besoin de
distinction de cas — à la différence de `V_i`). -/
theorem frequently_slope_H_lt (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzV : Continuous (fun s => (z s).V i))
    (hvolterra : ∀ s, (z s).H i = (z t0).H i + ∫ u in t0..s, F_A_H (z u) i)
    (t r : ℝ) (hr : ‖(z t).V i‖ < r) :
    ∃ᶠ zz in 𝓝[>] t, (zz - t)⁻¹ * (‖(z zz).H i‖ - ‖(z t).H i‖) < r := by
  have hd := hasDerivAt_H_of_volterra z i t0 hzV hvolterra t
  have hd' : HasDerivWithinAt (fun s => (z s).H i) (F_A_H (z t) i) (Ici t) t :=
    hd.hasDerivWithinAt
  have heq : F_A_H (z t) i = (z t).V i := rfl
  rw [heq] at hd'
  exact hd'.liminf_right_slope_norm_le hr

/-! ### `V_i` : borne fine `⟨V_i,V̇_i⟩ ≤ ‖V_i‖(‖H_i‖+B)` via l'amortissement `Γ(τ)≥0`

Avec `B := |ζ|√d+u_max`. Contrairement à `H_i`/`τ_i`, `V_i` n'est en général dérivable que
PRESQUE PARTOUT le long d'une trajectoire de Carathéodory (sa dépendance en `t` passe par
l'entrée seulement mesurable `u`) : la borne fine sur `D⁺‖V_i‖₂` (nécessitant une distinction de
cas `V_i=0`/`V_i≠0` et, à `V_i≠0`, la dérivée classique de la norme) est laissée à un incrément
ultérieur. Ce morceau-ci établit l'inégalité ALGÉBRIQUE pure (sans dérivée) qui alimentera les
deux cas : décomposition de `F_A_V` en quatre termes, amortissement `⟨V,-Γ(τ)V⟩=-Γ(τ)‖V‖²≤0`
(`Γ≥0`), puis Cauchy-Schwarz sur les trois termes restants (`‖M(τ)‖_op≤1`, `‖tanh‖≤√d`,
`‖u‖≤u_max`). -/
theorem inner_V_F_A_V_le (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (z : ContinuousState N d) (i : Fin N) (umax : ℝ)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (hu : ‖u t i‖ ≤ umax) :
    ⟪z.V i, F_A_V G lam gamma0 gamma1 zeta u t z i⟫
      ≤ ‖z.V i‖ * (‖z.H i‖ + |zeta| * Real.sqrt d + umax) := by
  have hexpand : ⟪z.V i, F_A_V G lam gamma0 gamma1 zeta u t z i⟫
      = -(Gamma gamma0 gamma1 (z.tau i)) * ‖z.V i‖ ^ 2
        - ⟪z.V i, Mmat_apply lam (z.tau i) (z.H i)⟫
        + zeta * ⟪z.V i, blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)⟫
        + ⟪z.V i, u t i⟫ := by
    show ⟪z.V i,
        -(Gamma gamma0 gamma1 (z.tau i)) • z.V i - Mmat_apply lam (z.tau i) (z.H i)
          + zeta • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i) + u t i⟫ = _
    simp only [inner_add_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hexpand]
  have hΓnonneg : 0 ≤ Gamma gamma0 gamma1 (z.tau i) := by
    show 0 ≤ gamma0 + gamma1 * ‖z.tau i‖; positivity
  have hdamp : -(Gamma gamma0 gamma1 (z.tau i)) * ‖z.V i‖ ^ 2 ≤ 0 := by
    have h := mul_nonneg hΓnonneg (sq_nonneg ‖z.V i‖)
    linarith
  have hM : -⟪z.V i, Mmat_apply lam (z.tau i) (z.H i)⟫ ≤ ‖z.V i‖ * ‖z.H i‖ := by
    have h1 : -⟪z.V i, Mmat_apply lam (z.tau i) (z.H i)⟫
        ≤ |⟪z.V i, Mmat_apply lam (z.tau i) (z.H i)⟫| := neg_le_abs _
    have h2 : |⟪z.V i, Mmat_apply lam (z.tau i) (z.H i)⟫|
        ≤ ‖z.V i‖ * ‖Mmat_apply lam (z.tau i) (z.H i)‖ := abs_real_inner_le_norm _ _
    have h3 : ‖z.V i‖ * ‖Mmat_apply lam (z.tau i) (z.H i)‖ ≤ ‖z.V i‖ * ‖z.H i‖ :=
      mul_le_mul_of_nonneg_left (Mmat_mulVec_norm_le lam (z.tau i) (z.H i) hlam) (norm_nonneg _)
    linarith
  have htanh : zeta * ⟪z.V i, blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)⟫
      ≤ ‖z.V i‖ * (|zeta| * Real.sqrt d) := by
    have h1 : zeta * ⟪z.V i, blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)⟫
        ≤ |zeta * ⟪z.V i, blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)⟫| :=
      le_abs_self _
    have h2 : |zeta * ⟪z.V i, blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)⟫|
        = |zeta| * |⟪z.V i, blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)⟫| :=
      abs_mul _ _
    have h3 : |⟪z.V i, blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)⟫|
        ≤ ‖z.V i‖ * Real.sqrt d := by
      calc |⟪z.V i, blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)⟫|
          ≤ ‖z.V i‖ * ‖blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖z.V i‖ * Real.sqrt d :=
            mul_le_mul_of_nonneg_left (norm_blockTanh_le_sqrt _) (norm_nonneg _)
    have h4 : |zeta| * |⟪z.V i, blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)⟫|
        ≤ |zeta| * (‖z.V i‖ * Real.sqrt d) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    have h5 : |zeta| * (‖z.V i‖ * Real.sqrt d) = ‖z.V i‖ * (|zeta| * Real.sqrt d) := by ring
    linarith
  have hu' : ⟪z.V i, u t i⟫ ≤ ‖z.V i‖ * umax := by
    calc ⟪z.V i, u t i⟫ ≤ ‖z.V i‖ * ‖u t i‖ := real_inner_le_norm _ _
      _ ≤ ‖z.V i‖ * umax := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  have hfinal : -(Gamma gamma0 gamma1 (z.tau i)) * ‖z.V i‖ ^ 2
      - ⟪z.V i, Mmat_apply lam (z.tau i) (z.H i)⟫
      + zeta * ⟪z.V i, blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)⟫
      + ⟪z.V i, u t i⟫
      ≤ 0 + ‖z.V i‖ * ‖z.H i‖ + ‖z.V i‖ * (|zeta| * Real.sqrt d) + ‖z.V i‖ * umax := by
    linarith [hdamp, hM, htanh, hu']
  calc -(Gamma gamma0 gamma1 (z.tau i)) * ‖z.V i‖ ^ 2
        - ⟪z.V i, Mmat_apply lam (z.tau i) (z.H i)⟫
        + zeta * ⟪z.V i, blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)⟫
        + ⟪z.V i, u t i⟫
      ≤ 0 + ‖z.V i‖ * ‖z.H i‖ + ‖z.V i‖ * (|zeta| * Real.sqrt d) + ‖z.V i‖ * umax := hfinal
    _ = ‖z.V i‖ * (‖z.H i‖ + |zeta| * Real.sqrt d + umax) := by ring

/-! ### `V_i` : inégalité de Dini `D⁺‖V_i‖₂≤‖H_i‖₂+B`, par cas sur `V_i(t)=0`

Ces trois lemmes prennent `HasDerivWithinAt (fun s => (z s).V i) (F_A_V(...)) (Ici t) t` en
hypothèse — à charge pour l'appelant de la fournir presque partout (typiquement par projection
de `exists_ae_hasDerivWithinAt` sur la composante `V_i`, cf. la discussion avec Benoît sur le
théorème de différentiation de Lebesgue). -/

/-- **Cas `V_i(t)=0`** : le terme d'amortissement `Γ(τ)•V` s'annule identiquement, donc la borne
crue `D⁺‖V_i‖≤‖V̇_i‖` (sous-additivité de la norme) suffit — `‖F_A_V(...)‖=‖H_i‖+B` exactement
dans ce cas (`norm_F_A_V_le` avec `R_V=0`). -/
theorem frequently_slope_V_lt_of_eq_zero (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (z : ℝ → ContinuousState N d) (i : Fin N)
    (umax : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (hu : ‖u t i‖ ≤ umax)
    (hd : HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t)
    (hV0 : (z t).V i = 0) (r : ℝ)
    (hr : ‖(z t).H i‖ + |zeta| * Real.sqrt d + umax < r) :
    ∃ᶠ zz in 𝓝[>] t, (zz - t)⁻¹ * (‖(z zz).V i‖ - ‖(z t).V i‖) < r := by
  have hbound : ‖F_A_V G lam gamma0 gamma1 zeta u t (z t) i‖
      ≤ ‖(z t).H i‖ + |zeta| * Real.sqrt d + umax := by
    have hraw := norm_F_A_V_le G lam gamma0 gamma1 zeta u t (z t) i
      ‖(z t).tau i‖ 0 ‖(z t).H i‖ umax hlam hgamma0 hgamma1 le_rfl (by rw [hV0]; simp) le_rfl hu
    calc ‖F_A_V G lam gamma0 gamma1 zeta u t (z t) i‖
        ≤ (gamma0 + gamma1 * ‖(z t).tau i‖) * 0 + ‖(z t).H i‖ + |zeta| * Real.sqrt d + umax :=
          hraw
      _ = ‖(z t).H i‖ + |zeta| * Real.sqrt d + umax := by ring
  exact hd.liminf_right_slope_norm_le (lt_of_le_of_lt hbound hr)

/-- **Cas `V_i(t)≠0`** : dérivée classique de `‖V_i‖` en `t` via la composition `sqrt∘‖·‖²`
(`HasDerivWithinAt.norm_sq` puis `HasDerivWithinAt.sqrt`), de valeur `⟨V_i,V̇_i⟩/‖V_i‖`, majorée
par `‖H_i‖+B` via `inner_V_F_A_V_le`. -/
theorem frequently_slope_V_lt_of_ne_zero (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (z : ℝ → ContinuousState N d) (i : Fin N)
    (umax : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (hu : ‖u t i‖ ≤ umax)
    (hd : HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t)
    (hV0 : (z t).V i ≠ 0) (r : ℝ)
    (hr : ‖(z t).H i‖ + |zeta| * Real.sqrt d + umax < r) :
    ∃ᶠ zz in 𝓝[>] t, (zz - t)⁻¹ * (‖(z zz).V i‖ - ‖(z t).V i‖) < r := by
  set F' := F_A_V G lam gamma0 gamma1 zeta u t (z t) i with hF'def
  have hnsq : HasDerivWithinAt (fun s => ‖(z s).V i‖ ^ 2) (2 * ⟪(z t).V i, F'⟫) (Ici t) t :=
    HasDerivWithinAt.norm_sq hd
  have hne2 : ‖(z t).V i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hV0)
  have hsq : HasDerivWithinAt (fun s => Real.sqrt (‖(z s).V i‖ ^ 2))
      (2 * ⟪(z t).V i, F'⟫ / (2 * Real.sqrt (‖(z t).V i‖ ^ 2))) (Ici t) t :=
    hnsq.sqrt hne2
  have heqfun : (fun s => Real.sqrt (‖(z s).V i‖ ^ 2)) = fun s => ‖(z s).V i‖ := by
    funext s; exact Real.sqrt_sq (norm_nonneg _)
  rw [heqfun] at hsq
  have heqderiv : 2 * ⟪(z t).V i, F'⟫ / (2 * Real.sqrt (‖(z t).V i‖ ^ 2))
      = ⟪(z t).V i, F'⟫ / ‖(z t).V i‖ := by
    rw [Real.sqrt_sq (norm_nonneg _)]; ring
  rw [heqderiv] at hsq
  have hbound : ⟪(z t).V i, F'⟫ / ‖(z t).V i‖
      ≤ ‖(z t).H i‖ + |zeta| * Real.sqrt d + umax := by
    rw [div_le_iff₀ (norm_pos_iff.mpr hV0)]
    have hinner := inner_V_F_A_V_le G lam gamma0 gamma1 zeta u t (z t) i umax hlam hgamma0
      hgamma1 hu
    calc ⟪(z t).V i, F'⟫
        ≤ ‖(z t).V i‖ * (‖(z t).H i‖ + |zeta| * Real.sqrt d + umax) := hinner
      _ = (‖(z t).H i‖ + |zeta| * Real.sqrt d + umax) * ‖(z t).V i‖ := by ring
  exact hsq.liminf_right_slope_le (lt_of_le_of_lt hbound hr)

/-- **Inégalité de Dini pour `V_i`** (partie `D⁺‖V_i‖₂≤‖H_i‖₂+B` de
`annexe-existence-non-explosion`), combinant les deux cas ci-dessus. Valable EN TOUT `t` où la
dérivée `HasDerivWithinAt` est disponible — c'est-à-dire, pour une trajectoire de Carathéodory,
presque tout `t`. -/
theorem frequently_slope_V_lt (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (z : ℝ → ContinuousState N d) (i : Fin N)
    (umax : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (hu : ‖u t i‖ ≤ umax)
    (hd : HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t)
    (r : ℝ) (hr : ‖(z t).H i‖ + |zeta| * Real.sqrt d + umax < r) :
    ∃ᶠ zz in 𝓝[>] t, (zz - t)⁻¹ * (‖(z zz).V i‖ - ‖(z t).V i‖) < r := by
  by_cases hV0 : (z t).V i = 0
  · exact frequently_slope_V_lt_of_eq_zero G lam gamma0 gamma1 zeta u t z i umax hlam hgamma0
      hgamma1 hu hd hV0 r hr
  · exact frequently_slope_V_lt_of_ne_zero G lam gamma0 gamma1 zeta u t z i umax hlam hgamma0
      hgamma1 hu hd hV0 r hr

/-! ### Borne sur `deriv (‖V_i·‖)` (forme adaptée au TFC des fonctions absolument continues)

Les lemmes précédents fournissent une borne de Dini "Fréquemment" (`∃ᶠ`), suffisante pour
`liminf`. L'étape finale d'assemblage de `Y(t)` (via
`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, cf. la remarque de Benoît sur la
continuité absolue des solutions de Carathéodory) réclame en revanche une borne sur `deriv`
(fonction TOTALE de mathlib, valeur "poubelle" `0` aux points de non-dérivabilité). On transporte
l'une vers l'autre par un fait général de topologie de l'ordre. -/

/-- Fait général : si `f` tend vers `D` le long d'un filtre `l`, et que `f≤r` fréquemment le long
de `l`, alors `D≤r`. (Sinon, `D>r` donnerait `f>r` éventuellement, contredisant `f≤r`
fréquemment.) -/
private theorem le_of_tendsto_frequently_le {f : ℝ → ℝ} {l : Filter ℝ} {D r : ℝ}
    (htendsto : Tendsto f l (𝓝 D)) (hfreq : ∃ᶠ x in l, f x ≤ r) : D ≤ r := by
  by_contra hcon
  push Not at hcon
  have hev : ∀ᶠ x in l, r < f x := htendsto.eventually (eventually_gt_nhds hcon)
  exact hfreq (hev.mono fun x hx => not_le.mpr hx)

/-- Si `f` admet `D` pour dérivée à droite en `t` (`HasDerivWithinAt f D (Ici t) t`), la pente
brute `(zz-t)⁻¹*(f zz-f t)` tend vers `D` le long de `𝓝[>] t` — reformulation de
`hasDerivWithinAt_iff_tendsto_slope` (dépliage de `slope`) sous la forme arithmétique utilisée
par `liminf_right_slope_norm_le`/`liminf_right_slope_le`. -/
private theorem tendsto_slope_of_hasDerivWithinAt {f : ℝ → ℝ} {t D : ℝ}
    (hd : HasDerivWithinAt f D (Ici t) t) :
    Tendsto (fun zz => (zz - t)⁻¹ * (f zz - f t)) (𝓝[>] t) (𝓝 D) := by
  have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have h2 : (Ici t \ {t} : Set ℝ) = Ioi t := by
    ext x
    simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    constructor
    · rintro ⟨hx1, hx2⟩; exact lt_of_le_of_ne hx1 (Ne.symm hx2)
    · intro hx; exact ⟨hx.le, hx.ne'⟩
  rw [h2] at h1
  have heq : slope f t = fun zz => (zz - t)⁻¹ * (f zz - f t) := by
    funext zz; simp [slope, vsub_eq_sub, smul_eq_mul]
  rwa [heq] at h1

/-- **Borne sur `deriv (‖V_i·‖)`** : `deriv (‖V_i·‖) t ≤ ‖H_i(t)‖+B`, en tout `t` où l'hypothèse
de Carathéodory `hd` est disponible (donc presque partout le long d'une trajectoire). Que
`‖V_i·‖` soit ou non `deriv`-dérivable (au sens deux côtés) en `t` : si elle ne l'est pas, `deriv`
vaut `0` (valeur poubelle de mathlib), trivialement `≤` la borne (`‖H_i‖,B≥0`) ; si elle l'est,
on combine `frequently_slope_V_lt` (borne "Fréquemment", valable pour tout `r` strictement
au-dessus de `‖H_i‖+B`) avec `le_of_tendsto_frequently_le` pour passer à la limite `r→(‖H_i‖+B)⁺`
via `le_of_forall_sub_le`. -/
theorem deriv_norm_V_le (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (z : ℝ → ContinuousState N d) (i : Fin N)
    (umax : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (hu : ‖u t i‖ ≤ umax)
    (hd : HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t) :
    deriv (fun s => ‖(z s).V i‖) t ≤ ‖(z t).H i‖ + |zeta| * Real.sqrt d + umax := by
  by_cases hdiff : DifferentiableAt ℝ (fun s => ‖(z s).V i‖) t
  · set D := deriv (fun s => ‖(z s).V i‖) t with hDdef
    have hDwithin : HasDerivWithinAt (fun s => ‖(z s).V i‖) D (Ici t) t :=
      hdiff.hasDerivAt.hasDerivWithinAt
    have htendsto := tendsto_slope_of_hasDerivWithinAt hDwithin
    apply le_of_forall_sub_le
    intro eps heps
    have hfreq := frequently_slope_V_lt G lam gamma0 gamma1 zeta u t z i umax hlam hgamma0
      hgamma1 hu hd (‖(z t).H i‖ + |zeta| * Real.sqrt d + umax + eps) (by linarith)
    have hDle := le_of_tendsto_frequently_le htendsto (hfreq.mono fun x hx => hx.le)
    linarith
  · rw [deriv_zero_of_not_differentiableAt hdiff]
    have h1 : (0 : ℝ) ≤ ‖(z t).H i‖ := norm_nonneg _
    have h2 : (0 : ℝ) ≤ |zeta| * Real.sqrt d := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have h3 : (0 : ℝ) ≤ umax := le_trans (norm_nonneg _) hu
    linarith

/-- **Borne sur `deriv (‖H_i·‖)`** : `deriv (‖H_i·‖) t ≤ ‖V_i(t)‖`, en TOUT `t` — parallèle à
`deriv_norm_V_le`, mais pour `H_i`, qui est dérivable EN TOUT point (`hasDerivAt_H_of_volterra`,
dérivée classique deux côtés), contrairement à `V_i` qui n'est dérivable que presque partout le
long d'une trajectoire de Carathéodory (d'où l'absence, ici, d'une hypothèse `hd` : elle est
reconstruite en interne par `frequently_slope_H_lt`/`hasDerivAt_H_of_volterra`). Même schéma de
preuve que `deriv_norm_V_le` : distinction de cas sur la dérivabilité EN TANT QUE `deriv` (fonction
TOTALE, valeur poubelle `0` sinon), puis passage de la borne "Fréquemment" à la limite via
`le_of_tendsto_frequently_le`/`le_of_forall_sub_le`. -/
theorem deriv_norm_H_le (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzV : Continuous (fun s => (z s).V i))
    (hvolterra : ∀ s, (z s).H i = (z t0).H i + ∫ u in t0..s, F_A_H (z u) i)
    (t : ℝ) :
    deriv (fun s => ‖(z s).H i‖) t ≤ ‖(z t).V i‖ := by
  by_cases hdiff : DifferentiableAt ℝ (fun s => ‖(z s).H i‖) t
  · set D := deriv (fun s => ‖(z s).H i‖) t with hDdef
    have hDwithin : HasDerivWithinAt (fun s => ‖(z s).H i‖) D (Ici t) t :=
      hdiff.hasDerivAt.hasDerivWithinAt
    have htendsto := tendsto_slope_of_hasDerivWithinAt hDwithin
    apply le_of_forall_sub_le
    intro eps heps
    have hfreq := frequently_slope_H_lt z i t0 hzV hvolterra t (‖(z t).V i‖ + eps) (by linarith)
    have hDle := le_of_tendsto_frequently_le htendsto (hfreq.mono fun x hx => hx.le)
    linarith
  · rw [deriv_zero_of_not_differentiableAt hdiff]
    exact norm_nonneg _

/-! ### Bornes "Eventually" (plus fortes que "Fréquemment"), nécessaires pour COMBINER `H_i` et
`V_i` en une seule borne sur la pente de la somme `‖H_i‖+‖V_i‖`

`∃ᶠ P` et `∃ᶠ Q` n'impliquent PAS `∃ᶠ (P∧Q)` pour un filtre général (contrairement à `∀ᶠ P` et
`∀ᶠ Q ⟹ ∀ᶠ (P∧Q)`, `Filter.Eventually.and`, toujours valable). Les bornes "Fréquemment" déjà
construites (`frequently_slope_H_lt`, `frequently_slope_V_lt`) sont donc insuffisantes pour
l'étape "somme" de l'assemblage de `Y(t)=max_i(‖H_i‖+‖V_i‖)`. On les renforce ici en versions
"Eventually" — au prix du même calcul, un cran avant l'affaiblissement `.frequently` que fait
mathlib (`Analysis/Calculus/Deriv/Slope.lean`, `HasDerivWithinAt.liminf_right_slope_le`/
`.liminf_right_slope_norm_le`, tous deux bâtis sur une version `∀ᶠ` interne déjà suffisante). -/

/-- Version "Eventually" de `HasDerivWithinAt.liminf_right_slope_le` (mathlib, cas réel). -/
private theorem eventually_slope_le {f : ℝ → ℝ} {t D : ℝ} (hf : HasDerivWithinAt f D (Ici t) t)
    {r : ℝ} (hr : D < r) : ∀ᶠ zz in 𝓝[>] t, (zz - t)⁻¹ * (f zz - f t) < r := by
  have h1 := hf.Ioi_of_Ici.limsup_slope_le' (lt_irrefl t) hr
  have heq : slope f t = fun zz => (zz - t)⁻¹ * (f zz - f t) := by
    funext zz; simp [slope, vsub_eq_sub, smul_eq_mul]
  rwa [heq] at h1

/-- Version "Eventually" de `HasDerivWithinAt.liminf_right_slope_norm_le` (mathlib, cas
vectoriel). -/
private theorem eventually_slope_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {t r : ℝ} (hf : HasDerivWithinAt f f' (Ici t) t) (hr : ‖f'‖ < r) :
    ∀ᶠ zz in 𝓝[>] t, (zz - t)⁻¹ * (‖f zz‖ - ‖f t‖) < r := by
  have h1 := hf.Ioi_of_Ici.limsup_slope_norm_le hr
  refine h1.mp (Eventually.mono self_mem_nhdsWithin fun zz hzzt hzz => ?_)
  rwa [Real.norm_eq_abs, abs_of_pos (sub_pos_of_lt hzzt)] at hzz

/-- Version "Eventually" de `frequently_slope_H_lt`. -/
theorem eventually_slope_H_lt (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzV : Continuous (fun s => (z s).V i))
    (hvolterra : ∀ s, (z s).H i = (z t0).H i + ∫ u in t0..s, F_A_H (z u) i)
    (t r : ℝ) (hr : ‖(z t).V i‖ < r) :
    ∀ᶠ zz in 𝓝[>] t, (zz - t)⁻¹ * (‖(z zz).H i‖ - ‖(z t).H i‖) < r := by
  have hd := hasDerivAt_H_of_volterra z i t0 hzV hvolterra t
  have hd' : HasDerivWithinAt (fun s => (z s).H i) (F_A_H (z t) i) (Ici t) t :=
    hd.hasDerivWithinAt
  have heq : F_A_H (z t) i = (z t).V i := rfl
  rw [heq] at hd'
  exact eventually_slope_norm_le hd' hr

/-- Version "Eventually" de `frequently_slope_V_lt_of_eq_zero`. -/
theorem eventually_slope_V_lt_of_eq_zero (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (z : ℝ → ContinuousState N d) (i : Fin N)
    (umax : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (hu : ‖u t i‖ ≤ umax)
    (hd : HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t)
    (hV0 : (z t).V i = 0) (r : ℝ)
    (hr : ‖(z t).H i‖ + |zeta| * Real.sqrt d + umax < r) :
    ∀ᶠ zz in 𝓝[>] t, (zz - t)⁻¹ * (‖(z zz).V i‖ - ‖(z t).V i‖) < r := by
  have hbound : ‖F_A_V G lam gamma0 gamma1 zeta u t (z t) i‖
      ≤ ‖(z t).H i‖ + |zeta| * Real.sqrt d + umax := by
    have hraw := norm_F_A_V_le G lam gamma0 gamma1 zeta u t (z t) i
      ‖(z t).tau i‖ 0 ‖(z t).H i‖ umax hlam hgamma0 hgamma1 le_rfl (by rw [hV0]; simp) le_rfl hu
    calc ‖F_A_V G lam gamma0 gamma1 zeta u t (z t) i‖
        ≤ (gamma0 + gamma1 * ‖(z t).tau i‖) * 0 + ‖(z t).H i‖ + |zeta| * Real.sqrt d + umax :=
          hraw
      _ = ‖(z t).H i‖ + |zeta| * Real.sqrt d + umax := by ring
  exact eventually_slope_norm_le hd (lt_of_le_of_lt hbound hr)

/-- Version "Eventually" de `frequently_slope_V_lt_of_ne_zero`. -/
theorem eventually_slope_V_lt_of_ne_zero (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (z : ℝ → ContinuousState N d) (i : Fin N)
    (umax : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (hu : ‖u t i‖ ≤ umax)
    (hd : HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t)
    (hV0 : (z t).V i ≠ 0) (r : ℝ)
    (hr : ‖(z t).H i‖ + |zeta| * Real.sqrt d + umax < r) :
    ∀ᶠ zz in 𝓝[>] t, (zz - t)⁻¹ * (‖(z zz).V i‖ - ‖(z t).V i‖) < r := by
  set F' := F_A_V G lam gamma0 gamma1 zeta u t (z t) i with hF'def
  have hnsq : HasDerivWithinAt (fun s => ‖(z s).V i‖ ^ 2) (2 * ⟪(z t).V i, F'⟫) (Ici t) t :=
    HasDerivWithinAt.norm_sq hd
  have hne2 : ‖(z t).V i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hV0)
  have hsq : HasDerivWithinAt (fun s => Real.sqrt (‖(z s).V i‖ ^ 2))
      (2 * ⟪(z t).V i, F'⟫ / (2 * Real.sqrt (‖(z t).V i‖ ^ 2))) (Ici t) t :=
    hnsq.sqrt hne2
  have heqfun : (fun s => Real.sqrt (‖(z s).V i‖ ^ 2)) = fun s => ‖(z s).V i‖ := by
    funext s; exact Real.sqrt_sq (norm_nonneg _)
  rw [heqfun] at hsq
  have heqderiv : 2 * ⟪(z t).V i, F'⟫ / (2 * Real.sqrt (‖(z t).V i‖ ^ 2))
      = ⟪(z t).V i, F'⟫ / ‖(z t).V i‖ := by
    rw [Real.sqrt_sq (norm_nonneg _)]; ring
  rw [heqderiv] at hsq
  have hbound : ⟪(z t).V i, F'⟫ / ‖(z t).V i‖
      ≤ ‖(z t).H i‖ + |zeta| * Real.sqrt d + umax := by
    rw [div_le_iff₀ (norm_pos_iff.mpr hV0)]
    have hinner := inner_V_F_A_V_le G lam gamma0 gamma1 zeta u t (z t) i umax hlam hgamma0
      hgamma1 hu
    calc ⟪(z t).V i, F'⟫
        ≤ ‖(z t).V i‖ * (‖(z t).H i‖ + |zeta| * Real.sqrt d + umax) := hinner
      _ = (‖(z t).H i‖ + |zeta| * Real.sqrt d + umax) * ‖(z t).V i‖ := by ring
  exact eventually_slope_le hsq (lt_of_le_of_lt hbound hr)

/-- Version "Eventually" de `frequently_slope_V_lt`, combinant les deux cas ci-dessus. -/
theorem eventually_slope_V_lt (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (z : ℝ → ContinuousState N d) (i : Fin N)
    (umax : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (hu : ‖u t i‖ ≤ umax)
    (hd : HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t)
    (r : ℝ) (hr : ‖(z t).H i‖ + |zeta| * Real.sqrt d + umax < r) :
    ∀ᶠ zz in 𝓝[>] t, (zz - t)⁻¹ * (‖(z zz).V i‖ - ‖(z t).V i‖) < r := by
  by_cases hV0 : (z t).V i = 0
  · exact eventually_slope_V_lt_of_eq_zero G lam gamma0 gamma1 zeta u t z i umax hlam hgamma0
      hgamma1 hu hd hV0 r hr
  · exact eventually_slope_V_lt_of_ne_zero G lam gamma0 gamma1 zeta u t z i umax hlam hgamma0
      hgamma1 hu hd hV0 r hr

/-! ### Combinaison : borne de Dini pour la somme `‖H_i‖+‖V_i‖`

Avec les deux bornes "Eventually" ci-dessus, `Filter.Eventually.and` permet enfin de combiner
`H_i` et `V_i` — ce que les bornes "Fréquemment" seules ne permettaient pas. La pente de la somme
est EXACTEMENT la somme des pentes (identité algébrique triviale, `slope(f+g)=slope f+slope g`),
d'où la borne combinée `D⁺(‖H_i‖+‖V_i‖)≤‖H_i‖+‖V_i‖+B` (Annexe A, juste avant la définition de
`Y(t)`). -/

/-- **Borne de Dini pour `‖H_i‖+‖V_i‖`** (forme "Eventually"). Combine `eventually_slope_H_lt`
(toujours valable) et `eventually_slope_V_lt` (valable là où `hd` est fourni — p.p. le long d'une
trajectoire de Carathéodory) via un argument de partage `r=r1+r2` puis `Filter.Eventually.and`. -/
theorem eventually_slope_sum_lt (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t0 t : ℝ) (z : ℝ → ContinuousState N d) (i : Fin N)
    (umax : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (hu : ‖u t i‖ ≤ umax)
    (hzV : Continuous (fun s => (z s).V i))
    (hvolterra : ∀ s, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hd : HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t)
    (r : ℝ)
    (hr : ‖(z t).H i‖ + ‖(z t).V i‖ + (|zeta| * Real.sqrt d + umax) < r) :
    ∀ᶠ zz in 𝓝[>] t,
      (zz - t)⁻¹ * ((‖(z zz).H i‖ + ‖(z zz).V i‖) - (‖(z t).H i‖ + ‖(z t).V i‖)) < r := by
  have h1 := eventually_slope_H_lt z i t0 hzV hvolterra t
    (‖(z t).V i‖ + (r - (‖(z t).H i‖ + ‖(z t).V i‖ + (|zeta| * Real.sqrt d + umax))) / 2)
    (by linarith)
  have h2 := eventually_slope_V_lt G lam gamma0 gamma1 zeta u t z i umax hlam hgamma0 hgamma1 hu hd
    (‖(z t).H i‖ + |zeta| * Real.sqrt d + umax
      + (r - (‖(z t).H i‖ + ‖(z t).V i‖ + (|zeta| * Real.sqrt d + umax))) / 2)
    (by linarith)
  filter_upwards [h1, h2] with zz hzz1 hzz2
  have hslope : (zz - t)⁻¹ * ((‖(z zz).H i‖ + ‖(z zz).V i‖) - (‖(z t).H i‖ + ‖(z t).V i‖))
      = (zz - t)⁻¹ * (‖(z zz).H i‖ - ‖(z t).H i‖)
        + (zz - t)⁻¹ * (‖(z zz).V i‖ - ‖(z t).V i‖) := by ring
  rw [hslope]
  linarith

/-- **Borne sur `deriv (‖H_i·‖+‖V_i·‖)`**, combinant `eventually_slope_sum_lt` — même schéma que
`deriv_norm_H_le`/`deriv_norm_V_le` (cas `DifferentiableAt`/pas, puis passage à la limite via
`le_of_tendsto_frequently_le`). C'est la borne `D⁺(‖H_i‖+‖V_i‖)≤‖H_i‖+‖V_i‖+B` de l'Annexe A,
juste avant `Y(t)=max_i(‖H_i‖+‖V_i‖)`. -/
theorem deriv_norm_sum_le (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t0 t : ℝ) (z : ℝ → ContinuousState N d) (i : Fin N)
    (umax : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (hu : ‖u t i‖ ≤ umax)
    (hzV : Continuous (fun s => (z s).V i))
    (hvolterra : ∀ s, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hd : HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t) :
    deriv (fun s => ‖(z s).H i‖ + ‖(z s).V i‖) t
      ≤ ‖(z t).H i‖ + ‖(z t).V i‖ + (|zeta| * Real.sqrt d + umax) := by
  by_cases hdiff : DifferentiableAt ℝ (fun s => ‖(z s).H i‖ + ‖(z s).V i‖) t
  · set D := deriv (fun s => ‖(z s).H i‖ + ‖(z s).V i‖) t with hDdef
    have hDwithin : HasDerivWithinAt (fun s => ‖(z s).H i‖ + ‖(z s).V i‖) D (Ici t) t :=
      hdiff.hasDerivAt.hasDerivWithinAt
    have htendsto := tendsto_slope_of_hasDerivWithinAt hDwithin
    apply le_of_forall_sub_le
    intro eps heps
    have hev := eventually_slope_sum_lt G lam gamma0 gamma1 zeta u t0 t z i umax hlam hgamma0
      hgamma1 hu hzV hvolterra hd
      (‖(z t).H i‖ + ‖(z t).V i‖ + (|zeta| * Real.sqrt d + umax) + eps) (by linarith)
    have hDle := le_of_tendsto_frequently_le htendsto (hev.frequently.mono fun x hx => hx.le)
    linarith
  · rw [deriv_zero_of_not_differentiableAt hdiff]
    have h1 : (0 : ℝ) ≤ ‖(z t).H i‖ := norm_nonneg _
    have h2 : (0 : ℝ) ≤ ‖(z t).V i‖ := norm_nonneg _
    have h3 : (0 : ℝ) ≤ |zeta| * Real.sqrt d := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have h4 : (0 : ℝ) ≤ umax := le_trans (norm_nonneg _) hu
    linarith

/-! ## `Y(t)=max_i(‖H_i(t)‖+‖V_i(t)‖)` et sa borne de Dini (Annexe A)

On suppose ici `N≠0` (`[NeZero N]`, un graphe a au moins un nœud) pour que `Fin N` soit non vide
et que le max `Finset.sup'` (qui n'a pas besoin d'un élément neutre, contrairement à `Finset.sup`)
soit défini. -/

section MaxOverNodes

variable [NeZero N]

/-- `Fin N` est non vide dès que `N≠0` — évite de dépendre d'une instance `Nonempty (Fin N)`
implicite. -/
private theorem finUniv_nonempty : (Finset.univ : Finset (Fin N)).Nonempty :=
  ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, Finset.mem_univ _⟩

/-- `Y(t)=max_i(‖H_i(t)‖+‖V_i(t)‖)` (Annexe A, juste après la borne de Dini sur la somme
`‖H_i‖+‖V_i‖`). -/
noncomputable def Y (z : ℝ → ContinuousState N d) (t : ℝ) : ℝ :=
  Finset.univ.sup' finUniv_nonempty (fun i => ‖(z t).H i‖ + ‖(z t).V i‖)

/-- Chaque `‖H_i‖+‖V_i‖` est majoré par `Y`. -/
theorem le_Y (z : ℝ → ContinuousState N d) (t : ℝ) (i : Fin N) :
    ‖(z t).H i‖ + ‖(z t).V i‖ ≤ Y z t := by
  show ‖(z t).H i‖ + ‖(z t).V i‖
    ≤ Finset.univ.sup' finUniv_nonempty (fun i => ‖(z t).H i‖ + ‖(z t).V i‖)
  exact Finset.le_sup' (fun i => ‖(z t).H i‖ + ‖(z t).V i‖) (Finset.mem_univ i)

/-- `Y(t)≥0` (max de quantités positives, via le nœud témoin `0`). -/
theorem Y_nonneg (z : ℝ → ContinuousState N d) (t : ℝ) : (0 : ℝ) ≤ Y z t := by
  have hle := le_Y z t (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N)
  have hnn : (0 : ℝ) ≤ ‖(z t).H (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N)‖
      + ‖(z t).V (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N)‖ := by positivity
  linarith

/-- **Borne de Dini pour `Y`** (forme "Eventually"), combinant `eventually_slope_sum_lt` sur TOUS
les `i` (`Filter.eventually_all`, `Fin N` fini) puis l'inégalité `y_i(zz)<y_i(t)+r(zz-t)` sommée
au max (`Finset.sup'_lt_iff`). Annexe A : `D⁺Y(t)≤Y(t)+B`, juste avant l'inégalité de Grönwall. -/
theorem eventually_slope_Y_lt (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t0 t : ℝ) (z : ℝ → ContinuousState N d)
    (umax : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (hu : ∀ i, ‖u t i‖ ≤ umax)
    (hzV : ∀ i, Continuous (fun s => (z s).V i))
    (hvolterra : ∀ i, ∀ s, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hd : ∀ i, HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t)
    (r : ℝ) (hr : Y z t + (|zeta| * Real.sqrt d + umax) < r) :
    ∀ᶠ zz in 𝓝[>] t, (zz - t)⁻¹ * (Y z zz - Y z t) < r := by
  have hall : ∀ i, ∀ᶠ zz in 𝓝[>] t,
      (zz - t)⁻¹ * ((‖(z zz).H i‖ + ‖(z zz).V i‖) - (‖(z t).H i‖ + ‖(z t).V i‖)) < r := by
    intro i
    exact eventually_slope_sum_lt G lam gamma0 gamma1 zeta u t0 t z i umax hlam hgamma0 hgamma1
      (hu i) (hzV i) (hvolterra i) (hd i) r (lt_of_le_of_lt (by linarith [le_Y z t i]) hr)
  have hcomb : ∀ᶠ zz in 𝓝[>] t, ∀ i, (zz - t)⁻¹ *
      ((‖(z zz).H i‖ + ‖(z zz).V i‖) - (‖(z t).H i‖ + ‖(z t).V i‖)) < r :=
    Filter.eventually_all.mpr hall
  have hpos : ∀ᶠ zz in 𝓝[>] t, t < zz := eventually_mem_nhdsWithin
  filter_upwards [hcomb, hpos] with zz hzzall hzzt
  have hzzt' : (0 : ℝ) < zz - t := sub_pos.mpr hzzt
  have hbound : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      ‖(z zz).H i‖ + ‖(z zz).V i‖ < Y z t + r * (zz - t) := by
    intro i _
    have h1 := hzzall i
    rw [inv_mul_eq_div, div_lt_iff₀ hzzt'] at h1
    linarith [le_Y z t i]
  have hYzz : Y z zz < Y z t + r * (zz - t) := by
    show Finset.univ.sup' finUniv_nonempty (fun i => ‖(z zz).H i‖ + ‖(z zz).V i‖)
      < Y z t + r * (zz - t)
    exact (Finset.sup'_lt_iff finUniv_nonempty).2 hbound
  rw [inv_mul_eq_div, div_lt_iff₀ hzzt']
  linarith [hYzz]

/-- **Borne sur `deriv Y`**, combinant `eventually_slope_Y_lt` — même schéma que
`deriv_norm_H_le`/`deriv_norm_V_le`/`deriv_norm_sum_le` (cas `DifferentiableAt`/pas, puis passage
à la limite via `le_of_tendsto_frequently_le`). C'est `D⁺Y(t)≤Y(t)+B` de l'Annexe A. -/
theorem deriv_Y_le (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t0 t : ℝ) (z : ℝ → ContinuousState N d)
    (umax : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (hu : ∀ i, ‖u t i‖ ≤ umax)
    (hzV : ∀ i, Continuous (fun s => (z s).V i))
    (hvolterra : ∀ i, ∀ s, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hd : ∀ i, HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t) :
    deriv (fun s => Y z s) t ≤ Y z t + (|zeta| * Real.sqrt d + umax) := by
  by_cases hdiff : DifferentiableAt ℝ (fun s => Y z s) t
  · set D := deriv (fun s => Y z s) t with hDdef
    have hDwithin : HasDerivWithinAt (fun s => Y z s) D (Ici t) t :=
      hdiff.hasDerivAt.hasDerivWithinAt
    have htendsto := tendsto_slope_of_hasDerivWithinAt hDwithin
    apply le_of_forall_sub_le
    intro eps heps
    have hev := eventually_slope_Y_lt G lam gamma0 gamma1 zeta u t0 t z umax hlam hgamma0 hgamma1
      hu hzV hvolterra hd (Y z t + (|zeta| * Real.sqrt d + umax) + eps) (by linarith)
    have hDle := le_of_tendsto_frequently_le htendsto (hev.frequently.mono fun x hx => hx.le)
    linarith
  · rw [deriv_zero_of_not_differentiableAt hdiff]
    have h1 := Y_nonneg z t
    have h2 : (0 : ℝ) ≤ |zeta| * Real.sqrt d := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have h3 : (0 : ℝ) ≤ umax :=
      le_trans (norm_nonneg _) (hu (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N))
    linarith

omit [NeZero N] in
/-- `H_i` est continue : elle est dérivable EN TOUT point (`hasDerivAt_H_of_volterra`), donc a
fortiori continue. -/
theorem continuous_H_of_volterra (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzV : Continuous (fun s => (z s).V i))
    (hvolterra : ∀ s, (z s).H i = (z t0).H i + ∫ u in t0..s, F_A_H (z u) i) :
    Continuous (fun s => (z s).H i) :=
  continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_H_of_volterra z i t0 hzV hvolterra s).continuousAt

/-- **`Y` est continue** : max fini (`Fin N`) de fonctions continues
(`Continuous.finset_sup'_apply`, mathlib, `Topology/Order/Lattice.lean`), chacune somme des
normes de `H_i` (continue par `continuous_H_of_volterra`) et `V_i` (continue par hypothèse). -/
theorem continuous_Y (z : ℝ → ContinuousState N d) (t0 : ℝ)
    (hzV : ∀ i, Continuous (fun s => (z s).V i))
    (hvolterra : ∀ i, ∀ s, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i) :
    Continuous (fun t => Y z t) := by
  show Continuous (fun t => Finset.univ.sup' finUniv_nonempty
    (fun i => ‖(z t).H i‖ + ‖(z t).V i‖))
  exact Continuous.finset_sup'_apply finUniv_nonempty fun i _ =>
    (continuous_H_of_volterra z i t0 (hzV i) (hvolterra i)).norm.add (hzV i).norm


/-! ### Caractère lipschitzien de `H_i` sur un compact, via sa seule équation de Volterra

Première brique de l'absolue continuité de `Y` (nécessaire pour appliquer le théorème
fondamental du calcul aux fonctions AC, `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`,
à la toute dernière étape de Grönwall). Contrairement à `continuous_H_of_volterra`, la preuve
n'utilise PAS la dérivabilité en tout point : c'est l'estimation intégrale élémentaire
`‖∫_y^x F‖ ≤ M|x-y|` (mathlib, `intervalIntegral.norm_integral_le_of_norm_le_const`), appliquée à
l'intégrande `F_A_H(z(·))=V_i(·)` de l'équation de Volterra, borné par hypothèse sur `[a,b]`. -/
omit [NeZero N] in
theorem lipschitzOnWith_H_of_volterra (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzV : Continuous (fun s => (z s).V i))
    (hvolterra : ∀ s, (z s).H i = (z t0).H i + ∫ u in t0..s, F_A_H (z u) i)
    (a b : ℝ) (M : ℝ≥0) (hM : ∀ s ∈ Set.Icc a b, ‖(z s).V i‖ ≤ (M : ℝ)) :
    LipschitzOnWith M (fun s => (z s).H i) (Set.Icc a b) := by
  have hcont : Continuous (fun u => F_A_H (z u) i) := by
    show Continuous (fun u => (z u).V i); exact hzV
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hdiff : (z x).H i - (z y).H i = ∫ u in y..x, F_A_H (z u) i := by
    have hsub : (∫ u in t0..x, F_A_H (z u) i) - ∫ u in t0..y, F_A_H (z u) i
        = ∫ u in y..x, F_A_H (z u) i :=
      intervalIntegral.integral_interval_sub_left
        (hcont.intervalIntegrable t0 x) (hcont.intervalIntegrable t0 y)
    rw [hvolterra x, hvolterra y, ← hsub]
    abel
  rw [dist_eq_norm, hdiff]
  have hincl : Set.uIoc y x ⊆ Set.Icc a b :=
    Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hy hx)
  have hbound : ∀ u ∈ Set.uIoc y x, ‖F_A_H (z u) i‖ ≤ (M : ℝ) := by
    intro u hu
    show ‖(z u).V i‖ ≤ (M : ℝ)
    exact hM u (hincl hu)
  calc ‖∫ u in y..x, F_A_H (z u) i‖ ≤ (M : ℝ) * |x - y| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (M : ℝ) * dist x y := by rw [Real.dist_eq]

omit [NeZero N] in
/-- Même énoncé pour `‖H_i·‖` : composition de `lipschitzOnWith_H_of_volterra` avec la norme,
elle-même globalement `1`-lipschitzienne (`lipschitzWith_one_norm'`, mathlib,
`Analysis/Normed/Group/Uniform.lean`). -/
theorem lipschitzOnWith_norm_H_of_volterra (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzV : Continuous (fun s => (z s).V i))
    (hvolterra : ∀ s, (z s).H i = (z t0).H i + ∫ u in t0..s, F_A_H (z u) i)
    (a b : ℝ) (M : ℝ≥0) (hM : ∀ s ∈ Set.Icc a b, ‖(z s).V i‖ ≤ (M : ℝ)) :
    LipschitzOnWith M (fun s => ‖(z s).H i‖) (Set.Icc a b) := by
  have hH := lipschitzOnWith_H_of_volterra z i t0 hzV hvolterra a b M hM
  have hnorm : LipschitzOnWith 1 (norm : InternalVec d → ℝ) Set.univ :=
    lipschitzWith_one_norm.lipschitzOnWith
  have hcomp := hnorm.comp hH (Set.mapsTo_univ _ _)
  rw [one_mul] at hcomp
  exact hcomp


/-! ### Caractère lipschitzien de `V_i` sur un compact, via sa propre équation de Volterra

Analogue de `lipschitzOnWith_H_of_volterra` pour `V_i`. Contrairement à `H_i`, l'intégrande
`F_A_V` n'est PAS nécessairement continue en `t` (sa dépendance temporelle passe par l'entrée
seulement mesurable `u`) : on ne peut donc pas déduire l'intégrabilité de la continuité comme
pour `hcont.intervalIntegrable` ci-dessus, et `hintV` est fournie séparément (exactement comme
`hint` dans `volterra_H_of_bundle`/`volterra_V_of_bundle`). L'argument lui-même — estimation
intégrale élémentaire sur l'intégrande borné — est identique à celui de `H_i` et n'utilise
toujours aucune dérivabilité. -/
omit [NeZero N] in
theorem lipschitzOnWith_V_of_volterra (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hvolterra : ∀ s, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (a b : ℝ) (M : ℝ≥0)
    (hM : ∀ s ∈ Set.Icc a b, ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ)) :
    LipschitzOnWith M (fun s => (z s).V i) (Set.Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hdiff : (z x).V i - (z y).V i
      = ∫ w in y..x, F_A_V G lam gamma0 gamma1 zeta u w (z w) i := by
    have hsub : (∫ w in t0..x, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
        - ∫ w in t0..y, F_A_V G lam gamma0 gamma1 zeta u w (z w) i
        = ∫ w in y..x, F_A_V G lam gamma0 gamma1 zeta u w (z w) i :=
      intervalIntegral.integral_interval_sub_left (hintV t0 x) (hintV t0 y)
    rw [hvolterra x, hvolterra y, ← hsub]
    abel
  rw [dist_eq_norm, hdiff]
  have hincl : Set.uIoc y x ⊆ Set.Icc a b :=
    Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hy hx)
  have hbound : ∀ w ∈ Set.uIoc y x, ‖F_A_V G lam gamma0 gamma1 zeta u w (z w) i‖ ≤ (M : ℝ) :=
    fun w hw => hM w (hincl hw)
  calc ‖∫ w in y..x, F_A_V G lam gamma0 gamma1 zeta u w (z w) i‖ ≤ (M : ℝ) * |x - y| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (M : ℝ) * dist x y := by rw [Real.dist_eq]

omit [NeZero N] in
/-- Même énoncé pour `‖V_i·‖`, par composition avec la norme (`lipschitzWith_one_norm`), comme
pour `lipschitzOnWith_norm_H_of_volterra`. -/
theorem lipschitzOnWith_norm_V_of_volterra (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hvolterra : ∀ s, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (a b : ℝ) (M : ℝ≥0)
    (hM : ∀ s ∈ Set.Icc a b, ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ)) :
    LipschitzOnWith M (fun s => ‖(z s).V i‖) (Set.Icc a b) := by
  have hV := lipschitzOnWith_V_of_volterra G lam gamma0 gamma1 zeta u z i t0 hvolterra hintV a b M
    hM
  have hnorm : LipschitzOnWith 1 (norm : InternalVec d → ℝ) Set.univ :=
    lipschitzWith_one_norm.lipschitzOnWith
  have hcomp := hnorm.comp hV (Set.mapsTo_univ _ _)
  rw [one_mul] at hcomp
  exact hcomp

omit [NeZero N] in
/-- **`y_i:=‖H_i‖+‖V_i‖` est lipschitzienne** sur `[a,b]`, somme des deux morceaux lipschitziens
`lipschitzOnWith_norm_H_of_volterra`/`lipschitzOnWith_norm_V_of_volterra` (même borne uniforme `M`
pour les deux, comme dans la majoration sur les compacts de l'Annexe A). Mathlib n'a pas de
combinateur `LipschitzOnWith.add` tout fait : l'argument (inégalité triangulaire sur `dist`) est
refait à la main. -/
theorem lipschitzOnWith_sum_of_volterra (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzV : Continuous (fun s => (z s).V i))
    (hvolterraH : ∀ s, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hvolterraV : ∀ s, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (a b : ℝ) (M : ℝ≥0)
    (hMH : ∀ s ∈ Set.Icc a b, ‖(z s).V i‖ ≤ (M : ℝ))
    (hMV : ∀ s ∈ Set.Icc a b, ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ)) :
    LipschitzOnWith (M + M) (fun s => ‖(z s).H i‖ + ‖(z s).V i‖) (Set.Icc a b) := by
  have hH := lipschitzOnWith_norm_H_of_volterra z i t0 hzV hvolterraH a b M hMH
  have hV := lipschitzOnWith_norm_V_of_volterra G lam gamma0 gamma1 zeta u z i t0 hvolterraV hintV
    a b M hMV
  rw [lipschitzOnWith_iff_dist_le_mul] at hH hV ⊢
  intro x hx y hy
  have h1 := hH x hx y hy
  have h2 := hV x hx y hy
  have htri : dist (‖(z x).H i‖ + ‖(z x).V i‖) (‖(z y).H i‖ + ‖(z y).V i‖)
      ≤ dist (‖(z x).H i‖) (‖(z y).H i‖) + dist (‖(z x).V i‖) (‖(z y).V i‖) := by
    simp only [Real.dist_eq]
    have heq : ‖(z x).H i‖ + ‖(z x).V i‖ - (‖(z y).H i‖ + ‖(z y).V i‖)
        = (‖(z x).H i‖ - ‖(z y).H i‖) + (‖(z x).V i‖ - ‖(z y).V i‖) := by ring
    rw [heq]
    exact abs_add_le _ _
  calc dist (‖(z x).H i‖ + ‖(z x).V i‖) (‖(z y).H i‖ + ‖(z y).V i‖)
      ≤ dist (‖(z x).H i‖) (‖(z y).H i‖) + dist (‖(z x).V i‖) (‖(z y).V i‖) := htri
    _ ≤ (M : ℝ) * dist x y + (M : ℝ) * dist x y := add_le_add h1 h2
    _ = ((M + M : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

/-- **`Y` est lipschitzienne** sur `[a,b]` : combine `lipschitzOnWith_sum_of_volterra` sur TOUS les
nœuds via le même argument de double majoration du max que `eventually_slope_Y_lt`
(`Finset.sup'_le` de chaque côté, au lieu de `Finset.sup'_lt_iff`). Avant-dernière brique de
l'absolue continuité de `Y` : `LipschitzOnWith.absolutelyContinuousOnInterval` (mathlib,
`MeasureTheory/Function/AbsolutelyContinuous.lean`) donnera directement le résultat voulu. -/
theorem lipschitzOnWith_Y_of_volterra (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (z : ℝ → ContinuousState N d) (t0 : ℝ)
    (hzV : ∀ i, Continuous (fun s => (z s).V i))
    (hvolterraH : ∀ i, ∀ s, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hvolterraV : ∀ i, ∀ s, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ i, ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (a b : ℝ) (M : ℝ≥0)
    (hMH : ∀ i, ∀ s ∈ Set.Icc a b, ‖(z s).V i‖ ≤ (M : ℝ))
    (hMV : ∀ i, ∀ s ∈ Set.Icc a b, ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ)) :
    LipschitzOnWith (M + M) (fun s => Y z s) (Set.Icc a b) := by
  have hall : ∀ i, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      dist (‖(z x).H i‖ + ‖(z x).V i‖) (‖(z y).H i‖ + ‖(z y).V i‖) ≤ ↑(M + M) * dist x y :=
    fun i => lipschitzOnWith_iff_dist_le_mul.mp
      (lipschitzOnWith_sum_of_volterra G lam gamma0 gamma1 zeta u z i t0 (hzV i)
        (hvolterraH i) (hvolterraV i) (hintV i) a b M (hMH i) (hMV i))
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hxy : ∀ i, ‖(z x).H i‖ + ‖(z x).V i‖ ≤ Y z y + ↑(M + M) * dist x y := by
    intro i
    have h1 := hall i x hx y hy
    rw [Real.dist_eq, abs_le] at h1
    have h2 := le_Y z y i
    linarith [h1.2]
  have hyx : ∀ i, ‖(z y).H i‖ + ‖(z y).V i‖ ≤ Y z x + ↑(M + M) * dist x y := by
    intro i
    have h1 := hall i x hx y hy
    rw [Real.dist_eq, abs_le] at h1
    have h2 := le_Y z x i
    linarith [h1.1]
  have hXY : Y z x ≤ Y z y + ↑(M + M) * dist x y := by
    show Finset.univ.sup' finUniv_nonempty (fun i => ‖(z x).H i‖ + ‖(z x).V i‖)
      ≤ Y z y + ↑(M + M) * dist x y
    exact Finset.sup'_le finUniv_nonempty _ fun i _ => hxy i
  have hYX : Y z y ≤ Y z x + ↑(M + M) * dist x y := by
    show Finset.univ.sup' finUniv_nonempty (fun i => ‖(z y).H i‖ + ‖(z y).V i‖)
      ≤ Y z x + ↑(M + M) * dist x y
    exact Finset.sup'_le finUniv_nonempty _ fun i _ => hyx i
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, ?_⟩
  · linarith [hYX]
  · linarith [hXY]

/-- **`Y` est absolument continue** sur `[a,b]` (au sens non ordonné `Set.uIcc`, comme le veut
`AbsolutelyContinuousOnInterval`) : conséquence directe de `lipschitzOnWith_Y_of_volterra`, via
`LipschitzOnWith.absolutelyContinuousOnInterval` (mathlib,
`MeasureTheory/Function/AbsolutelyContinuous.lean`). Puisque `Set.uIcc a b` est, par définition,
`Set.Icc (a⊓b) (a⊔b)`, il suffit d'instancier `lipschitzOnWith_Y_of_volterra` en `(a⊓b,a⊔b)` : pas
de réécriture nécessaire. Avant-dernière étape de l'Annexe A : reste le théorème fondamental du
calcul pour les fonctions AC, puis l'astuce `ψ` pour conclure Grönwall. -/
theorem absolutelyContinuousOnInterval_Y_of_volterra (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (z : ℝ → ContinuousState N d) (t0 : ℝ)
    (hzV : ∀ i, Continuous (fun s => (z s).V i))
    (hvolterraH : ∀ i, ∀ s, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hvolterraV : ∀ i, ∀ s, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ i, ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (a b : ℝ) (M : ℝ≥0)
    (hMH : ∀ i, ∀ s ∈ Set.uIcc a b, ‖(z s).V i‖ ≤ (M : ℝ))
    (hMV : ∀ i, ∀ s ∈ Set.uIcc a b, ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ)) :
    AbsolutelyContinuousOnInterval (fun s => Y z s) a b :=
  (lipschitzOnWith_Y_of_volterra G lam gamma0 gamma1 zeta u z t0 hzV hvolterraH hvolterraV hintV
    (a ⊓ b) (a ⊔ b) M hMH hMV).absolutelyContinuousOnInterval

/-- **Inégalité intégrale pour `Y`**, via le théorème fondamental du calcul pour les fonctions
absolument continues (`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`) combiné à la borne
de Dini presque partout sur `[t0,T]` (obtenue de `deriv_Y_le`, valable là où l'hypothèse `hd` —
dérivabilité p.p. de `V_i` le long d'une trajectoire de Carathéodory — est satisfaite : c'est
exactement presque partout). Contrairement à `deriv_Y_le` elle-même (ponctuelle, seulement là où
`hd` est disponible), cette inégalité vaut pour TOUT `T` : c'est tout l'intérêt du détour par
l'absolue continuité plutôt que par le lemme de Grönwall "brut" de mathlib
(`le_gronwallBound_of_liminf_deriv_right_le`, `Analysis/ODE/Gronwall.lean`), qui exigerait la borne
de Dini PARTOUT et non presque partout. -/
theorem integral_deriv_Y_le (z : ℝ → ContinuousState N d) (t0 T B : ℝ) (hT : t0 ≤ T)
    (hAC : AbsolutelyContinuousOnInterval (fun s => Y z s) t0 T)
    (hcont : Continuous (fun s => Y z s))
    (hDini : ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), deriv (fun s => Y z s) t ≤ Y z t + B) :
    Y z T ≤ Y z t0 + ∫ s in t0..T, (Y z s + B) := by
  have hFTC : (∫ x in t0..T, deriv (fun s => Y z s) x) = Y z T - Y z t0 :=
    hAC.integral_deriv_eq_sub
  have hIntDeriv : IntervalIntegrable (deriv (fun s => Y z s)) volume t0 T :=
    hAC.intervalIntegrable_deriv
  have hIntBound : IntervalIntegrable (fun s => Y z s + B) volume t0 T :=
    (hcont.add continuous_const).intervalIntegrable t0 T
  have hmono : (∫ u in t0..T, deriv (fun s => Y z s) u) ≤ ∫ u in t0..T, (Y z u + B) :=
    intervalIntegral.integral_mono_ae_restrict hT hIntDeriv hIntBound hDini
  linarith [hFTC, hmono]

/-- **Version "pour tout `t≤T`"** de `integral_deriv_Y_le` : restreint `hAC`/`hDini` de `[t0,T]` à
`[t0,t]` (`AbsolutelyContinuousOnInterval.mono`, `ae_restrict_of_ae_restrict_of_subset`) pour
appliquer `integral_deriv_Y_le` à chaque `t∈[t0,T]` individuellement. C'est la forme nécessaire
pour la comparaison de Grönwall finale : il faut `Y(t)≤φ(t)` en TOUT point, pas seulement en `T`. -/
theorem integral_deriv_Y_le_forall (z : ℝ → ContinuousState N d) (t0 T B : ℝ) (hT : t0 ≤ T)
    (hAC : AbsolutelyContinuousOnInterval (fun s => Y z s) t0 T)
    (hcont : Continuous (fun s => Y z s))
    (hDini : ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), deriv (fun s => Y z s) t ≤ Y z t + B) :
    ∀ t ∈ Set.Icc t0 T, Y z t ≤ Y z t0 + ∫ s in t0..t, (Y z s + B) := by
  intro t ht
  have ht0t : t0 ≤ t := ht.1
  have hsub : Set.Icc t0 t ⊆ Set.Icc t0 T := Set.Icc_subset_Icc_right ht.2
  have hACt : AbsolutelyContinuousOnInterval (fun s => Y z s) t0 t := by
    apply hAC.mono
    rw [Set.uIcc_of_le ht0t, Set.uIcc_of_le hT]
    exact hsub
  have hDinit : ∀ᵐ s ∂volume.restrict (Set.Icc t0 t), deriv (fun s => Y z s) s ≤ Y z s + B :=
    ae_restrict_of_ae_restrict_of_subset hsub hDini
  exact integral_deriv_Y_le z t0 t B ht0t hACt hcont hDinit

/-- Fonction auxiliaire `φ(t):=Y(t0)+∫_{t0}^t(Y(s)+B)ds` de la dernière étape de Grönwall :
contrairement à `Y`, elle est dérivable EN TOUT point (théorème fondamental du calcul pour
intégrande continue, `intervalIntegral.integral_hasDerivAt_right` — même schéma que
`hasDerivAt_H_of_volterra`), ce qui permettra d'appliquer directement le lemme de Grönwall "brut"
de mathlib (`le_gronwallBound_of_liminf_deriv_right_le`) à `φ`, sans les subtilités p.p. propres à
`Y`. -/
private noncomputable def phiOfY (z : ℝ → ContinuousState N d) (t0 B : ℝ) (t : ℝ) : ℝ :=
  Y z t0 + ∫ s in t0..t, (Y z s + B)

private theorem hasDerivAt_phiOfY (z : ℝ → ContinuousState N d) (t0 B : ℝ)
    (hcont : Continuous (fun s => Y z s)) (x : ℝ) :
    HasDerivAt (phiOfY z t0 B) (Y z x + B) x := by
  show HasDerivAt (fun t => Y z t0 + ∫ s in t0..t, (Y z s + B)) (Y z x + B) x
  have hcontB : Continuous (fun s => Y z s + B) := hcont.add continuous_const
  have hint := intervalIntegral.integral_hasDerivAt_right (hcontB.intervalIntegrable t0 x)
    (hcontB.stronglyMeasurableAtFilter volume (𝓝 x)) hcontB.continuousAt
  exact hint.const_add (Y z t0)

/-- **Grönwall pour `Y`** : le résultat encadré de l'Annexe A,
`Y(t)≤(Y(t0)+B)e^{t-t0}-B`. Combine `integral_deriv_Y_le_forall` (`Y≤φ` en tout point de `[t0,T]`)
et le lemme de Grönwall "brut" de mathlib appliqué à `φ` (dérivable PARTOUT, donc sans les
subtilités p.p. de `Y`) : `le_gronwallBound_of_liminf_deriv_right_le`
(`Analysis/ODE/Gronwall.lean`). Le calcul de `gronwallBound(Y(t0),1,B,T-t0)` se simplifie
exactement en `(Y(t0)+B)e^{T-t0}-B`. -/
theorem gronwall_Y (z : ℝ → ContinuousState N d) (t0 T B : ℝ) (hT : t0 ≤ T)
    (hAC : AbsolutelyContinuousOnInterval (fun s => Y z s) t0 T)
    (hcont : Continuous (fun s => Y z s))
    (hDini : ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), deriv (fun s => Y z s) t ≤ Y z t + B) :
    Y z T ≤ (Y z t0 + B) * Real.exp (T - t0) - B := by
  have hle : ∀ t ∈ Set.Icc t0 T, Y z t ≤ phiOfY z t0 B t :=
    integral_deriv_Y_le_forall z t0 T B hT hAC hcont hDini
  have hφderiv : ∀ x, HasDerivAt (phiOfY z t0 B) (Y z x + B) x :=
    hasDerivAt_phiOfY z t0 B hcont
  have hφcont : ContinuousOn (phiOfY z t0 B) (Set.Icc t0 T) :=
    fun x _ => (hφderiv x).continuousAt.continuousWithinAt
  have hφa : phiOfY z t0 B t0 ≤ Y z t0 := by
    show Y z t0 + ∫ s in t0..t0, (Y z s + B) ≤ Y z t0
    rw [intervalIntegral.integral_same, add_zero]
  have hbound : ∀ x ∈ Set.Ico t0 T, Y z x + B ≤ 1 * phiOfY z t0 B x + B := by
    intro x hx
    have h1 := hle x ⟨hx.1, hx.2.le⟩
    linarith
  have hslope : ∀ x ∈ Set.Ico t0 T, ∀ r, Y z x + B < r →
      ∃ᶠ zz in 𝓝[>] x, (zz - x)⁻¹ * (phiOfY z t0 B zz - phiOfY z t0 B x) < r := by
    intro x _ r hr
    exact (eventually_slope_le (hφderiv x).hasDerivWithinAt hr).frequently
  have hgron := le_gronwallBound_of_liminf_deriv_right_le hφcont hslope hφa hbound
  have hfin := hgron T ⟨hT, le_refl T⟩
  have heq : gronwallBound (Y z t0) 1 B (T - t0) = (Y z t0 + B) * Real.exp (T - t0) - B := by
    have h := congrFun
      (gronwallBound_of_K_ne_0 (δ := Y z t0) (K := (1 : ℝ)) (ε := B) one_ne_zero) (T - t0)
    simp only [one_mul, div_one] at h
    rw [h]; ring
  rw [heq] at hfin
  have hYT := hle T ⟨hT, le_refl T⟩
  linarith [hYT, hfin]

end MaxOverNodes

/-! ## Variation de la constante pour `P_i`

Dernière pièce de la section « Absence d'explosion en temps fini » (Annexe A) : `P_i` vérifie
`Ṗ_i+κ₃P_i=κ₁‖H_i‖₂+κ₂‖V_i‖₂` (`F_A_P`, `IWS/Core/VectorField.lean`), une équation linéaire
scalaire de MÊME STRUCTURE que celle de `τ_i` (`τ̇_i=α\tanh((ÃH)_i)-βτ_i`) — même argument du
facteur intégrant, simplifié ici en arithmétique réelle ordinaire (`*` au lieu de `•`) puisque
`P_i:ℝ` plutôt que `P_i:InternalVec d`. -/

/-- Continuité de `F_A_P` composée le long d'une trajectoire (analogue de
`continuous_F_A_tau_apply`), nécessaire pour appliquer le théorème fondamental du calcul. -/
private theorem continuous_F_A_P_apply (kappa1 kappa2 kappa3 : ℝ)
    (z : ℝ → ContinuousState N d) (i : Fin N)
    (hzH : Continuous (fun s => (z s).H i)) (hzV : Continuous (fun s => (z s).V i))
    (hzP : Continuous (fun s => (z s).P i)) :
    Continuous (fun s => F_A_P kappa1 kappa2 kappa3 (z s) i) := by
  show Continuous (fun s => kappa1 * ‖(z s).H i‖ + kappa2 * ‖(z s).V i‖ - kappa3 * (z s).P i)
  exact ((hzH.norm.const_mul kappa1).add (hzV.norm.const_mul kappa2)).sub (hzP.const_mul kappa3)

/-- `P_i` est dérivable en tout point le long d'une trajectoire dont `P_i` satisfait l'équation
intégrale associée à `F_A_P` (même schéma que `hasDerivAt_tau_of_volterra`/
`hasDerivAt_H_of_volterra` : différence finie constante + FTC pour intégrande continue). -/
theorem hasDerivAt_P_of_volterra (kappa1 kappa2 kappa3 : ℝ)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzH : Continuous (fun s => (z s).H i)) (hzV : Continuous (fun s => (z s).V i))
    (hzP : Continuous (fun s => (z s).P i))
    (hvolterra : ∀ s, (z s).P i
      = (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i)
    (s : ℝ) :
    HasDerivAt (fun s => (z s).P i) (F_A_P kappa1 kappa2 kappa3 (z s) i) s := by
  have hcont : Continuous (fun u => F_A_P kappa1 kappa2 kappa3 (z u) i) :=
    continuous_F_A_P_apply kappa1 kappa2 kappa3 z i hzH hzV hzP
  have hfun_eq : (fun s => (z s).P i)
      = fun s => (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i := funext hvolterra
  rw [hfun_eq]
  have hint := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable t0 s)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt
  exact hint.const_add ((z t0).P i)

/-- **Variation de la constante pour `Ṗ_i+κ₃P_i=κ₁‖H_i‖₂+κ₂‖V_i‖₂`** : le long d'une trajectoire de
Carathéodory dont `P_i` satisfait l'équation intégrale associée à `F_A_P`, `P_i` satisfait la
représentation explicite
`P_i(t) = e^{-κ₃(t-t₀)}P_i(t₀) + ∫_{t₀}^t e^{-κ₃(t-s)}(κ₁‖H_i(s)‖₂+κ₂‖V_i(s)‖₂)\,ds`
(Annexe A, juste après la borne de Grönwall sur `Y`). Obtenue via le facteur intégrant
`w(s)=e^{κ₃s}P_i(s)` : `w'(s)=e^{κ₃s}·(κ₁‖H_i(s)‖+κ₂‖V_i(s)‖)` (les deux termes en `κ₃P_i(s)`
s'annulent), puis le théorème fondamental du calcul — même preuve que
`tau_eq_variationOfConstants`, en arithmétique réelle scalaire. -/
theorem P_eq_variationOfConstants (kappa1 kappa2 kappa3 : ℝ)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 t : ℝ)
    (hzH : Continuous (fun s => (z s).H i)) (hzV : Continuous (fun s => (z s).V i))
    (hzP : Continuous (fun s => (z s).P i))
    (hvolterra : ∀ s, (z s).P i
      = (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i) :
    (z t).P i
      = Real.exp (-kappa3 * (t - t0)) * (z t0).P i
        + ∫ s in t0..t,
            Real.exp (-kappa3 * (t - s)) * (kappa1 * ‖(z s).H i‖ + kappa2 * ‖(z s).V i‖) := by
  set p : ℝ → ℝ := fun r => (z r).P i with hpdef
  set g : ℝ → ℝ := fun r => kappa1 * ‖(z r).H i‖ + kappa2 * ‖(z r).V i‖ with hgdef
  have hpderiv : ∀ r, HasDerivAt p (g r - kappa3 * p r) r := by
    intro r
    have hd := hasDerivAt_P_of_volterra kappa1 kappa2 kappa3 z i t0 hzH hzV hzP hvolterra r
    have heq : F_A_P kappa1 kappa2 kappa3 (z r) i = g r - kappa3 * p r := rfl
    rwa [heq] at hd
  have hpcont : Continuous p := hzP
  have hgcont : Continuous g := by
    show Continuous (fun r => kappa1 * ‖(z r).H i‖ + kappa2 * ‖(z r).V i‖)
    exact (hzH.norm.const_mul kappa1).add (hzV.norm.const_mul kappa2)
  set w : ℝ → ℝ := fun r => Real.exp (kappa3 * r) * p r with hwdef
  have hwderiv : ∀ r, HasDerivAt w (Real.exp (kappa3 * r) * kappa3 * p r
      + Real.exp (kappa3 * r) * (g r - kappa3 * p r)) r := by
    intro r
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (kappa3 * r))
        (Real.exp (kappa3 * r) * kappa3) r := by
      have h1 : HasDerivAt (fun r : ℝ => kappa3 * r) kappa3 r := by
        simpa using (hasDerivAt_id r).const_mul kappa3
      exact h1.exp
    exact hexp.mul (hpderiv r)
  have hwderiv' : ∀ r, HasDerivAt w (Real.exp (kappa3 * r) * g r) r := by
    intro r
    have hval : Real.exp (kappa3 * r) * kappa3 * p r + Real.exp (kappa3 * r) * (g r - kappa3 * p r)
        = Real.exp (kappa3 * r) * g r := by ring
    have hd := hwderiv r
    rwa [hval] at hd
  have hgint : IntervalIntegrable (fun r => Real.exp (kappa3 * r) * g r) volume t0 t := by
    have hcont : Continuous (fun r => Real.exp (kappa3 * r) * g r) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hgcont
    exact hcont.intervalIntegrable t0 t
  have hFTC : (∫ r in t0..t, Real.exp (kappa3 * r) * g r) = w t - w t0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hwderiv' r) hgint
  have hwt : w t = Real.exp (kappa3 * t) * p t := rfl
  have hwt0 : w t0 = Real.exp (kappa3 * t0) * p t0 := rfl
  rw [hwt, hwt0] at hFTC
  have hkey : Real.exp (kappa3 * t) * p t
      = Real.exp (kappa3 * t0) * p t0 + ∫ r in t0..t, Real.exp (kappa3 * r) * g r := by
    rw [hFTC]; ring
  have heq_pt : p t
      = Real.exp (-(kappa3 * t)) * (Real.exp (kappa3 * t0) * p t0
          + ∫ r in t0..t, Real.exp (kappa3 * r) * g r) := by
    have hcancel : Real.exp (-(kappa3 * t)) * (Real.exp (kappa3 * t) * p t) = p t := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    rw [← hcancel, hkey]
  show p t = Real.exp (-kappa3 * (t - t0)) * p t0
      + ∫ s in t0..t, Real.exp (-kappa3 * (t - s)) * g s
  rw [heq_pt, mul_add, ← mul_assoc, ← Real.exp_add]
  have he1 : -(kappa3 * t) + kappa3 * t0 = -kappa3 * (t - t0) := by ring
  rw [he1]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  show Real.exp (-(kappa3 * t)) * (Real.exp (kappa3 * r) * g r)
      = Real.exp (-kappa3 * (t - r)) * g r
  have he2 : Real.exp (-(kappa3 * t)) * Real.exp (kappa3 * r) = Real.exp (-kappa3 * (t - r)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← mul_assoc, he2]

/-! ## Premier instant de saut

Formalise `annexe-existence-premier-saut` : sous l'hypothèse d'admissibilité initiale
`0 ≤ P_i(t0) ≤ Θ` pour tout `i`, deux cas sont possibles. Si aucune pression n'atteint jamais `Θ`
après `t0`, la solution continue se poursuit indéfiniment (rien à prouver — c'est le cas où
`jumpTimeSet` ci-dessous est vide). Sinon, l'instant
`t1 = inf{t≥t0 : max_i P_i(t)=Θ}` est bien défini : il est atteint (par continuité de chaque `P_i`,
donc fermeture de `jumpTimeSet`, combinée au fait que cet ensemble est minoré par `t0`) et au moins
un indice y réalise `P_i(t1)=Θ` (le maximum, sur un ensemble fini, est toujours atteint). -/

section FirstJumpTime

variable [NeZero N]

/-- Le maximum des pressions `P_i` à l'instant `t` (analogue scalaire de `Y` pour `H`/`V`). -/
noncomputable def PMax (z : ℝ → ContinuousState N d) (t : ℝ) : ℝ :=
  Finset.univ.sup' finUniv_nonempty (fun i => (z t).P i)

theorem le_PMax (z : ℝ → ContinuousState N d) (t : ℝ) (i : Fin N) :
    (z t).P i ≤ PMax z t :=
  Finset.le_sup' _ (Finset.mem_univ i)

/-- Le maximum d'un ensemble fini de pressions est atteint par au moins un indice. -/
theorem exists_eq_PMax (z : ℝ → ContinuousState N d) (t : ℝ) :
    ∃ i, (z t).P i = PMax z t := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' finUniv_nonempty (fun i => (z t).P i)
  exact ⟨i, hi.symm⟩

theorem continuous_PMax (z : ℝ → ContinuousState N d)
    (hzP : ∀ i, Continuous (fun s => (z s).P i)) :
    Continuous (fun t => PMax z t) :=
  Continuous.finset_sup'_apply finUniv_nonempty (fun i _ => hzP i)

/-- L'ensemble des instants postérieurs à `t0` où le maximum des pressions atteint le seuil `Θ`. -/
def jumpTimeSet (z : ℝ → ContinuousState N d) (t0 Θ : ℝ) : Set ℝ :=
  {t | t0 ≤ t ∧ PMax z t = Θ}

theorem isClosed_jumpTimeSet (z : ℝ → ContinuousState N d) (t0 Θ : ℝ)
    (hzP : ∀ i, Continuous (fun s => (z s).P i)) :
    IsClosed (jumpTimeSet z t0 Θ) := by
  have heq : jumpTimeSet z t0 Θ = Set.Ici t0 ∩ {t | PMax z t = Θ} := by
    ext t
    simp only [jumpTimeSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici]
  rw [heq]
  exact isClosed_Ici.inter (isClosed_eq (continuous_PMax z hzP) continuous_const)

theorem bddBelow_jumpTimeSet (z : ℝ → ContinuousState N d) (t0 Θ : ℝ) :
    BddBelow (jumpTimeSet z t0 Θ) :=
  ⟨t0, fun _ ht => ht.1⟩

/-- **Le premier instant de saut est bien défini** (Annexe A, `annexe-existence-premier-saut`) :
si au moins une pression atteint le seuil `Θ` après `t0` (`jumpTimeSet` non vide), l'instant
`t1 := inf(jumpTimeSet)` en est le plus petit élément — en particulier il est atteint. -/
theorem isLeast_firstJumpTime (z : ℝ → ContinuousState N d) (t0 Θ : ℝ)
    (hzP : ∀ i, Continuous (fun s => (z s).P i))
    (hne : (jumpTimeSet z t0 Θ).Nonempty) :
    IsLeast (jumpTimeSet z t0 Θ) (sInf (jumpTimeSet z t0 Θ)) :=
  (isClosed_jumpTimeSet z t0 Θ hzP).isLeast_csInf hne (bddBelow_jumpTimeSet z t0 Θ)

/-- Au premier instant de saut, au moins un indice réalise `P_i(t1) = Θ` — exactement l'énoncé du
.tex : « par continuité, ce temps est atteint et au moins un indice vérifie `P_i(t1)=Θ` ». -/
theorem exists_index_eq_Theta_at_firstJumpTime (z : ℝ → ContinuousState N d) (t0 Θ : ℝ)
    (hzP : ∀ i, Continuous (fun s => (z s).P i))
    (hne : (jumpTimeSet z t0 Θ).Nonempty) :
    ∃ i, (z (sInf (jumpTimeSet z t0 Θ))).P i = Θ := by
  have hmem := (isLeast_firstJumpTime z t0 Θ hzP hne).1
  obtain ⟨i, hi⟩ := exists_eq_PMax z (sInf (jumpTimeSet z t0 Θ))
  exact ⟨i, hi.trans hmem.2⟩

end FirstJumpTime

/-! ## Le saut est bien défini

Formalise `annexe-existence-saut-bien-defini` (Annexe A) et la règle précise de recâblage donnée
en `t1-recablage-conservatif` (Partie I) : à l'instant d'un saut, le nœud sélectionné est
`i* = min{i : P_i=Θ}` ; la similarité entre deux traces est `s(i,j)=⟨τ_i,τ_j⟩/(‖τ_i‖‖τ_j‖)` (et `0`
si l'une des deux traces est nulle) ; le saut retire les `m` arêtes reliant `i*` à ses voisins de
plus faible similarité et ajoute `m` arêtes vers ses non-voisins de plus forte similarité, les
égalités étant départagées par l'indice. Puisque `Graph N` est une pure abréviation pour
`SimpleGraph (Fin N)`, « le graphe reste simple et non orienté » est automatique dès que le graphe
recâblé est construit comme un terme `SimpleGraph` : il ne reste à établir que le déterminisme du
choix et la conservation du nombre d'arêtes. Construction en plusieurs étapes ; cette première
tranche couvre le nœud sélectionné `i*` et la similarité `s(i,j)`. -/

section JumpWellDefined

open scoped Classical

/-- La similarité cosinus entre deux traces (Annexe A / Partie I, `s(i,j)`), nulle si l'une des
deux traces est nulle. -/
noncomputable def traceSimilarity (z : ContinuousState N d) (i j : Fin N) : ℝ :=
  if z.tau i = 0 ∨ z.tau j = 0 then 0 else ⟪z.tau i, z.tau j⟫ / (‖z.tau i‖ * ‖z.tau j‖)

/-- Le nœud sélectionné au moment du saut : le plus petit indice atteignant le seuil `Θ`
(Annexe A : `i^* = min{i : P_i=Θ}`). -/
noncomputable def jumpNode (z : ContinuousState N d) (Θ : ℝ) (hne : ∃ i, z.P i = Θ) : Fin N :=
  (Finset.univ.filter (fun i => z.P i = Θ)).min'
    (by obtain ⟨i, hi⟩ := hne; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

/-- Le nœud sélectionné réalise bien `P_{i^*} = Θ`. -/
theorem jumpNode_eq_Theta (z : ContinuousState N d) (Θ : ℝ) (hne : ∃ i, z.P i = Θ) :
    z.P (jumpNode z Θ hne) = Θ := by
  have hne' : (Finset.univ.filter (fun i => z.P i = Θ)).Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have heq : jumpNode z Θ hne = (Finset.univ.filter (fun i => z.P i = Θ)).min' hne' := rfl
  rw [heq]
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun i => z.P i = Θ)) hne')).2

/-- `i^*` est bien le PLUS PETIT indice atteignant `Θ` (départage déterministe). -/
theorem jumpNode_le (z : ContinuousState N d) (Θ : ℝ) (hne : ∃ i, z.P i = Θ)
    (i : Fin N) (hi : z.P i = Θ) : jumpNode z Θ hne ≤ i := by
  have hne' : (Finset.univ.filter (fun i => z.P i = Θ)).Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have heq : jumpNode z Θ hne = (Finset.univ.filter (fun i => z.P i = Θ)).min' hne' := rfl
  rw [heq]
  exact Finset.min'_le (Finset.univ.filter (fun i => z.P i = Θ)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Le voisinage (fini) du nœud sélectionné dans le graphe courant (Annexe A : `N(i^*)`). -/
noncomputable def jumpNeighbors (G : Graph N) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => G.Adj i j)

theorem mem_jumpNeighbors (G : Graph N) (i j : Fin N) :
    j ∈ jumpNeighbors G i ↔ G.Adj i j := by
  unfold jumpNeighbors
  simp

/-- Les non-voisins de `i`, `i` exclu (Annexe A : `N^c(i^*)`). -/
noncomputable def jumpNonNeighbors (G : Graph N) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => j ≠ i ∧ ¬ G.Adj i j)

theorem mem_jumpNonNeighbors (G : Graph N) (i j : Fin N) :
    j ∈ jumpNonNeighbors G i ↔ j ≠ i ∧ ¬ G.Adj i j := by
  unfold jumpNonNeighbors
  simp

/-- `i` n'appartient pas à son propre voisinage (graphe simple, sans boucle). -/
theorem jumpNode_not_mem_jumpNeighbors (G : Graph N) (i : Fin N) : i ∉ jumpNeighbors G i := by
  rw [mem_jumpNeighbors]
  exact G.loopless.irrefl i

/-- `i` n'appartient pas à l'ensemble de ses propres non-voisins (exclu par construction). -/
theorem jumpNode_not_mem_jumpNonNeighbors (G : Graph N) (i : Fin N) :
    i ∉ jumpNonNeighbors G i := by
  rw [mem_jumpNonNeighbors]
  exact fun h => h.1 rfl

/-- Voisins et non-voisins de `i` sont disjoints. -/
theorem disjoint_jumpNeighbors_jumpNonNeighbors (G : Graph N) (i : Fin N) :
    Disjoint (jumpNeighbors G i) (jumpNonNeighbors G i) := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  rw [mem_jumpNeighbors] at hj
  rw [mem_jumpNonNeighbors] at hj'
  exact hj'.2 hj

/-- Le nombre d'arêtes modifiées lors d'un saut au nœud `i` (Annexe A / Partie I) :
`m = min(2, |N(i^*)|, |N^c(i^*)|)`. -/
noncomputable def jumpEdgeCount (G : Graph N) (i : Fin N) : ℕ :=
  min 2 (min (jumpNeighbors G i).card (jumpNonNeighbors G i).card)

theorem jumpEdgeCount_le_card_jumpNeighbors (G : Graph N) (i : Fin N) :
    jumpEdgeCount G i ≤ (jumpNeighbors G i).card :=
  le_trans (min_le_right _ _) (min_le_left _ _)

theorem jumpEdgeCount_le_card_jumpNonNeighbors (G : Graph N) (i : Fin N) :
    jumpEdgeCount G i ≤ (jumpNonNeighbors G i).card :=
  le_trans (min_le_right _ _) (min_le_right _ _)

theorem jumpEdgeCount_le_two (G : Graph N) (i : Fin N) : jumpEdgeCount G i ≤ 2 :=
  min_le_left _ _

/-- Clé de tri : similarité à `i` (ordre croissant), puis indice `j` (ordre croissant) comme
départage — exactement la règle du .tex : « les égalités de similarité sont départagées par
l'indice ». -/
private noncomputable def simRank (z : ContinuousState N d) (i j : Fin N) : Lex (ℝ × Fin N) :=
  toLex (traceSimilarity z i j, j)

private theorem simRank_injective (z : ContinuousState N d) (i : Fin N) :
    Function.Injective (simRank z i) := by
  intro j k h
  have h' : (traceSimilarity z i j, j) = (traceSimilarity z i k, k) := h
  exact congrArg Prod.snd h'

/-- Ordre total AUXILIAIRE sur `Fin N`, tiré en arrière de l'ordre lexicographique
`(similarité à i, indice)` le long de `simRank z i` (injective, donc l'ordre obtenu est bien
total). Volontairement un simple `def`, PAS une `instance` globale : il ne doit remplacer nulle
part l'ordre standard de `Fin N` utilisé ailleurs dans ce fichier — il n'est activé que localement,
via `letI`, au moment du tri. -/
private noncomputable def simOrder (z : ContinuousState N d) (i : Fin N) : LinearOrder (Fin N) :=
  LinearOrder.lift' (simRank z i) (simRank_injective z i)

/-- Les `m` voisins de `i` de plus faible similarité (Annexe A / Partie I : « les arêtes reliant
`i^*` aux voisins de plus faible similarité ») — retirés lors du saut. -/
noncomputable def jumpRemovedNodes (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    Finset (Fin N) := by
  let _ := simOrder z i
  exact (((jumpNeighbors G i).sort (· ≤ ·)).take (jumpEdgeCount G i)).toFinset

/-- Les `m` non-voisins de `i` de plus forte similarité (Annexe A / Partie I : « les non-voisins de
plus forte similarité ») — ajoutés lors du saut. -/
noncomputable def jumpAddedNodes (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    Finset (Fin N) := by
  letI := simOrder z i
  exact ((((jumpNonNeighbors G i).sort (· ≤ ·)).reverse).take (jumpEdgeCount G i)).toFinset

theorem card_jumpRemovedNodes (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    (jumpRemovedNodes G z i).card = jumpEdgeCount G i := by
  unfold jumpRemovedNodes
  let := simOrder z i
  have hnodup : (((jumpNeighbors G i).sort (· ≤ ·)).take (jumpEdgeCount G i)).Nodup :=
    List.Nodup.sublist (List.take_sublist _ _) (Finset.sort_nodup _ _)
  rw [List.toFinset_card_of_nodup hnodup, List.length_take, Finset.length_sort]
  exact min_eq_left (jumpEdgeCount_le_card_jumpNeighbors G i)

theorem card_jumpAddedNodes (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    (jumpAddedNodes G z i).card = jumpEdgeCount G i := by
  unfold jumpAddedNodes
  let := simOrder z i
  have hnodup :
      ((((jumpNonNeighbors G i).sort (· ≤ ·)).reverse).take (jumpEdgeCount G i)).Nodup :=
    List.Nodup.sublist (List.take_sublist _ _) (List.nodup_reverse.mpr (Finset.sort_nodup _ _))
  rw [List.toFinset_card_of_nodup hnodup, List.length_take, List.length_reverse,
    Finset.length_sort]
  exact min_eq_left (jumpEdgeCount_le_card_jumpNonNeighbors G i)

theorem jumpRemovedNodes_subset (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    jumpRemovedNodes G z i ⊆ jumpNeighbors G i := by
  unfold jumpRemovedNodes
  let := simOrder z i
  intro j hj
  rw [List.mem_toFinset] at hj
  have hj' : j ∈ (jumpNeighbors G i).sort (· ≤ ·) := List.take_subset _ _ hj
  rwa [Finset.mem_sort] at hj'

theorem jumpAddedNodes_subset (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    jumpAddedNodes G z i ⊆ jumpNonNeighbors G i := by
  unfold jumpAddedNodes
  let := simOrder z i
  intro j hj
  rw [List.mem_toFinset] at hj
  have hj' : j ∈ ((jumpNonNeighbors G i).sort (· ≤ ·)).reverse := List.take_subset _ _ hj
  rw [List.mem_reverse] at hj'
  rwa [Finset.mem_sort] at hj'

/-- `i` n'est jamais retiré de son propre voisinage par erreur (il n'y était pas). -/
theorem jumpNode_not_mem_jumpRemovedNodes (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    i ∉ jumpRemovedNodes G z i :=
  fun h => jumpNode_not_mem_jumpNeighbors G i (jumpRemovedNodes_subset G z i h)

/-- `i` ne s'ajoute jamais lui-même. -/
theorem jumpNode_not_mem_jumpAddedNodes (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    i ∉ jumpAddedNodes G z i :=
  fun h => jumpNode_not_mem_jumpNonNeighbors G i (jumpAddedNodes_subset G z i h)

/-- Les nœuds retirés et les nœuds ajoutés sont disjoints (l'un provient des voisins, l'autre des
non-voisins). -/
theorem disjoint_jumpRemovedNodes_jumpAddedNodes (G : Graph N) (z : ContinuousState N d)
    (i : Fin N) : Disjoint (jumpRemovedNodes G z i) (jumpAddedNodes G z i) := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  have h1 := jumpRemovedNodes_subset G z i hj
  have h2 := jumpAddedNodes_subset G z i hj'
  exact (Finset.disjoint_left.mp (disjoint_jumpNeighbors_jumpNonNeighbors G i)) h1 h2

/-- Les arêtes retirées lors du saut (paires non ordonnées `{i^*, j}` pour `j` voisin de plus
faible similarité). -/
noncomputable def jumpRemovedEdges (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    Finset (Sym2 (Fin N)) :=
  (jumpRemovedNodes G z i).image (fun j => s(i, j))

/-- Les arêtes ajoutées lors du saut (paires non ordonnées `{i^*, j}` pour `j` non-voisin de plus
forte similarité). -/
noncomputable def jumpAddedEdges (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    Finset (Sym2 (Fin N)) :=
  (jumpAddedNodes G z i).image (fun j => s(i, j))

/-- `j ↦ s(i,j)` est injective sur tout ensemble de nœuds `≠ i` (nécessaire pour que retirer/ajouter
`m` nœuds retire/ajoute bien `m` arêtes, sans collision). -/
private theorem injOn_mkSym2_of_ne {i : Fin N} {s : Finset (Fin N)} (hs : ∀ j ∈ s, j ≠ i) :
    Set.InjOn (fun j => (s(i, j) : Sym2 (Fin N))) (↑s) := by
  intro j hj k hk hjk
  rw [Finset.mem_coe] at hj hk
  rw [Sym2.eq_iff] at hjk
  rcases hjk with ⟨-, h⟩ | ⟨hik, -⟩
  · exact h
  · exact absurd hik.symm (hs k hk)

theorem card_jumpRemovedEdges (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    (jumpRemovedEdges G z i).card = jumpEdgeCount G i := by
  unfold jumpRemovedEdges
  have hinj : Set.InjOn (fun j => (s(i, j) : Sym2 (Fin N))) (↑(jumpRemovedNodes G z i)) := by
    apply injOn_mkSym2_of_ne
    intro j hj hij
    subst j
    exact jumpNode_not_mem_jumpNeighbors G i (jumpRemovedNodes_subset G z i hj)
  rw [Finset.card_image_of_injOn hinj]
  exact card_jumpRemovedNodes G z i

theorem card_jumpAddedEdges (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    (jumpAddedEdges G z i).card = jumpEdgeCount G i := by
  unfold jumpAddedEdges
  have hinj : Set.InjOn (fun j => (s(i, j) : Sym2 (Fin N))) (↑(jumpAddedNodes G z i)) := by
    apply injOn_mkSym2_of_ne
    intro j hj hij
    subst j
    exact jumpNode_not_mem_jumpNonNeighbors G i (jumpAddedNodes_subset G z i hj)
  rw [Finset.card_image_of_injOn hinj]
  exact card_jumpAddedNodes G z i

theorem jumpRemovedEdges_subset_edgeFinset (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    jumpRemovedEdges G z i ⊆ G.edgeFinset := by
  unfold jumpRemovedEdges
  intro e he
  rw [Finset.mem_image] at he
  obtain ⟨j, hj, rfl⟩ := he
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact (mem_jumpNeighbors G i j).mp (jumpRemovedNodes_subset G z i hj)

theorem jumpAddedEdges_disjoint_edgeFinset (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    Disjoint (jumpAddedEdges G z i) G.edgeFinset := by
  rw [Finset.disjoint_left]
  intro e he he'
  unfold jumpAddedEdges at he
  rw [Finset.mem_image] at he
  obtain ⟨j, hj, rfl⟩ := he
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
  exact ((mem_jumpNonNeighbors G i j).mp (jumpAddedNodes_subset G z i hj)).2 he'

theorem not_isDiag_of_mem_jumpAddedEdges (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    ∀ e ∈ jumpAddedEdges G z i, ¬ e.IsDiag := by
  unfold jumpAddedEdges
  intro e he
  rw [Finset.mem_image] at he
  obtain ⟨j, hj, rfl⟩ := he
  rw [Sym2.mk_isDiag_iff]
  exact fun h => ((mem_jumpNonNeighbors G i j).mp (jumpAddedNodes_subset G z i hj)).1 h.symm

/-- **Le graphe recâblé après le saut** (Annexe A / Partie I) : `i^*` et ses voisins de plus
faible similarité perdent leur arête, `i^*` et ses non-voisins de plus forte similarité en
gagnent une. Puisque c'est un terme `SimpleGraph`, la simplicité et la non-orientation sont
AUTOMATIQUES (garanties par le type) — seule la conservation du nombre d'arêtes reste à établir
(`card_edgeFinset_rewiredGraph` ci-dessous). -/
noncomputable def rewiredGraph (G : Graph N) (z : ContinuousState N d) (i : Fin N) : Graph N :=
  (G.deleteEdges ↑(jumpRemovedEdges G z i)) ⊔ SimpleGraph.fromEdgeSet ↑(jumpAddedEdges G z i)

private theorem deleteEdges_adj (G : Graph N) (s : Set (Sym2 (Fin N))) (v w : Fin N) :
    (G.deleteEdges s).Adj v w ↔ G.Adj v w ∧ s(v, w) ∉ s := by
  unfold SimpleGraph.deleteEdges
  rw [SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨hadj, hn⟩
    exact ⟨hadj, fun hs => hn ⟨hs, G.ne_of_adj hadj⟩⟩
  · rintro ⟨hadj, hn⟩
    exact ⟨hadj, fun ⟨hs, _⟩ => hn hs⟩

theorem rewiredGraph_adj (G : Graph N) (z : ContinuousState N d) (i : Fin N) (v w : Fin N) :
    (rewiredGraph G z i).Adj v w ↔
      (G.Adj v w ∧ s(v, w) ∉ (jumpRemovedEdges G z i : Set (Sym2 (Fin N)))) ∨
        (s(v, w) ∈ (jumpAddedEdges G z i : Set (Sym2 (Fin N))) ∧ v ≠ w) := by
  unfold rewiredGraph
  rw [SimpleGraph.sup_adj, deleteEdges_adj, SimpleGraph.fromEdgeSet_adj]

/-- Les arêtes de `rewiredGraph` sont exactement celles de `G` privées des arêtes retirées, plus
les arêtes ajoutées. -/
theorem edgeFinset_rewiredGraph (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    (rewiredGraph G z i).edgeFinset =
      (G.edgeFinset \ jumpRemovedEdges G z i) ∪ jumpAddedEdges G z i := by
  ext e
  refine Sym2.ind (fun v w => ?_) e
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, rewiredGraph_adj,
    Finset.mem_union, Finset.mem_sdiff, Finset.mem_coe]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h1
  · rintro (⟨h1, h2⟩ | h1)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, fun h => not_isDiag_of_mem_jumpAddedEdges G z i _ h1
        (Sym2.mk_isDiag_iff.mpr h)⟩

/-- **Conservation du nombre d'arêtes** (Annexe A / Partie I) : le saut retire `m` arêtes et en
ajoute `m`, donc `rewiredGraph` a exactement le même nombre d'arêtes que `G`. Avec le fait — automa-
tique, car `rewiredGraph` est un terme `SimpleGraph` — que le graphe reste simple et non orienté,
ceci établit exactement l'énoncé encadré du .tex : « le graphe reste simple, non orienté et
conserve son nombre d'arêtes ». -/
theorem card_edgeFinset_rewiredGraph (G : Graph N) (z : ContinuousState N d) (i : Fin N) :
    (rewiredGraph G z i).edgeFinset.card = G.edgeFinset.card := by
  rw [edgeFinset_rewiredGraph]
  have hsub : jumpRemovedEdges G z i ⊆ G.edgeFinset := jumpRemovedEdges_subset_edgeFinset G z i
  have hdisj : Disjoint (G.edgeFinset \ jumpRemovedEdges G z i) (jumpAddedEdges G z i) := by
    rw [Finset.disjoint_left]
    intro e he he'
    exact (Finset.disjoint_left.mp (jumpAddedEdges_disjoint_edgeFinset G z i) he'
      (Finset.mem_sdiff.mp he).1)
  have hinter : jumpRemovedEdges G z i ∩ G.edgeFinset = jumpRemovedEdges G z i :=
    Finset.inter_eq_left.mpr hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff, hinter, card_jumpRemovedEdges,
    card_jumpAddedEdges]
  have hm_le : jumpEdgeCount G i ≤ G.edgeFinset.card := by
    rw [← card_jumpRemovedEdges G z i]
    exact Finset.card_le_card hsub
  omega

end JumpWellDefined

/-! ## Projection du bundle vers les composantes de `ContinuousState`

`exists_ae_hasDerivWithinAt` (`CaratheodoryPicardLindelof.lean`) et
`IsCaratheodorySolutionOn.ae_hasDerivWithinAt`/`.isAEIntegralCurve` (`Vendor/Caratheodory.lean`)
fournissent la dérivée p.p. de la trajectoire `γ : ℝ → StateVec N d` VUE COMME UN TOUT (le bundle
`F_A_bundle`, `IWS/Core/VectorFieldBundle.lean`). Les lemmes de Dini ci-dessus
(`frequently_slope_H_lt`, `frequently_slope_V_lt`, `deriv_norm_V_le`) réclament la dérivée de
CHAQUE COMPOSANTE (`H_i`, `V_i`) séparément, le long de `z r := stateVecToContinuousState (γ r)`.
Ce morceau construit le pont : composer avec les projections linéaires continues `fst`/`snd`
(structure produit de `StateVec`) puis avec l'évaluation ponctuelle `Pi` (`hasDerivWithinAt_pi`,
mathlib). -/

/-- Composer une dérivée (dans un sous-ensemble) avec une application linéaire continue. Nommé
`hasDerivWithinAt_comp_clm` (et non `HasDerivWithinAt.clm_comp`, déjà pris dans mathlib pour un
tout autre énoncé — composition de DEUX applications linéaires continues VARIABLES en `t`,
`Analysis/Calculus/Deriv/Mul.lean` — collision qui faisait résoudre la mauvaise notation
pointée). -/
private theorem hasDerivWithinAt_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {f' : E} {s : Set ℝ} {x : ℝ}
    (L : E →L[ℝ] F) (hf : HasDerivWithinAt f f' s x) :
    HasDerivWithinAt (fun r => L (f r)) (L f') s x := by
  have hl : HasFDerivAt (⇑L) L (f x) := L.hasFDerivAt
  exact hl.comp_hasDerivWithinAt x hf

/-- Projection du bundle vers la composante `H` (avant évaluation ponctuelle en `i`). -/
theorem hasDerivWithinAt_H_block (γ : ℝ → StateVec N d) (s : Set ℝ) (t : ℝ) (w' : StateVec N d)
    (hγ : HasDerivWithinAt γ w' s t) :
    HasDerivWithinAt (fun r => (γ r).1) w'.1 s t :=
  hasDerivWithinAt_comp_clm (ContinuousLinearMap.fst ℝ _ _) hγ

/-- Projection du bundle vers le bloc `(V,τ,P)` (`snd`). -/
theorem hasDerivWithinAt_VTP_block (γ : ℝ → StateVec N d) (s : Set ℝ) (t : ℝ) (w' : StateVec N d)
    (hγ : HasDerivWithinAt γ w' s t) :
    HasDerivWithinAt (fun r => (γ r).2) w'.2 s t :=
  hasDerivWithinAt_comp_clm (ContinuousLinearMap.snd ℝ _ _) hγ

/-- Projection du bundle vers la composante `V` (avant évaluation ponctuelle en `i`). -/
theorem hasDerivWithinAt_V_block (γ : ℝ → StateVec N d) (s : Set ℝ) (t : ℝ) (w' : StateVec N d)
    (hγ : HasDerivWithinAt γ w' s t) :
    HasDerivWithinAt (fun r => (γ r).2.1) w'.2.1 s t :=
  hasDerivWithinAt_comp_clm (ContinuousLinearMap.fst ℝ _ _)
    (hasDerivWithinAt_VTP_block γ s t w' hγ)

/-- **Dérivée de `H_i` par projection du bundle**, le long de `z r := stateVecToContinuousState
(γ r)` : si `γ` satisfait l'équation différentielle du bundle complet en `t` (au sens
`HasDerivWithinAt`), alors `H_i` la satisfait aussi, de valeur `F_A_H (z t) i` — coïncidant
DÉFINITIONNELLEMENT (`F_A_H_fn`/`stateVecToContinuousState` étant définis directement l'un en
fonction de l'autre, `IWS/Core/VectorFieldBundle.lean`), d'où `exact` (sans `simp`) ci-dessous. -/
theorem hasDerivWithinAt_H_of_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (γ : ℝ → StateVec N d) (s : Set ℝ) (i : Fin N)
    (hγ : HasDerivWithinAt γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ t)) s t) :
    HasDerivWithinAt (fun r => (stateVecToContinuousState (γ r)).H i)
      (F_A_H (stateVecToContinuousState (γ t)) i) s t := by
  have h1 := hasDerivWithinAt_H_block γ s t _ hγ
  exact (hasDerivWithinAt_pi.mp h1) i

/-- **Dérivée de `V_i` par projection du bundle**, analogue à `hasDerivWithinAt_H_of_bundle`. -/
theorem hasDerivWithinAt_V_of_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (γ : ℝ → StateVec N d) (s : Set ℝ) (i : Fin N)
    (hγ : HasDerivWithinAt γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ t)) s t) :
    HasDerivWithinAt (fun r => (stateVecToContinuousState (γ r)).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (stateVecToContinuousState (γ t)) i) s t := by
  have h1 := hasDerivWithinAt_V_block γ s t _ hγ
  exact (hasDerivWithinAt_pi.mp h1) i

/-! ## Projection de l'équation de Volterra du bundle vers les composantes

Même esprit que la projection des dérivées ci-dessus, mais appliquée à l'ÉQUATION INTÉGRALE de
Carathéodory plutôt qu'à la dérivée : on utilise la linéarité de l'intégrale de Bochner sous une
application linéaire continue (`ContinuousLinearMap.intervalIntegral_comp_comm`, mathlib,
`MeasureTheory/Integral/IntervalIntegral/Basic.lean`), composée avec l'évaluation ponctuelle en
`i` (`ContinuousLinearMap.proj i`, `Topology/Algebra/Module/ContinuousLinearMap/PiProd.lean`).
Ceci permet de réutiliser tel quel `hasDerivAt_H_of_volterra`/`hasDerivAt_tau_of_volterra` (et en
amont `frequently_slope_H_lt`, etc.) en partant d'une hypothèse de Volterra sur le bundle COMPLET
plutôt que sur chaque composante séparément — cohérent avec le fait que
`IsCaratheodorySolutionOn`/`CaratheodoryPicardLindelof` (Vendor/Core) produisent une solution du
bundle, pas composante par composante. -/

/-- L'application linéaire continue `w ↦ w.1 i` (bloc `H`, puis évaluation ponctuelle en `i`),
utilisée pour transporter l'équation de Volterra du bundle vers celle de `H_i`. Coïncide
DÉFINITIONNELLEMENT avec `w.1 i` (`ContinuousLinearMap.proj_apply`/`.coe_fst'` sont tous deux
`rfl` dans mathlib), donc aucun lemme d'application séparé n'est nécessaire : `exact` suffit
plus bas, comme pour `hasDerivWithinAt_H_of_bundle`/`_V_of_bundle` ci-dessus. -/
private def evalH (i : Fin N) : StateVec N d →L[ℝ] InternalVec d :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

/-- L'application linéaire continue `w ↦ w.2.1 i` (bloc `V`, puis évaluation ponctuelle en
`i`). -/
private def evalV (i : Fin N) : StateVec N d →L[ℝ] InternalVec d :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

/-- **Équation de Volterra pour `H_i`, par projection de celle du bundle.** Si `γ` (à valeurs
`StateVec`) satisfait l'équation intégrale de Carathéodory associée à `F_A_bundle` (`hbundle`,
intégrabilité composante par composante `hint`), alors `H_i` le long de `z r :=
stateVecToContinuousState (γ r)` satisfait sa propre équation de Volterra — exactement
l'hypothèse qu'exigent `hasDerivAt_H_of_volterra`, `frequently_slope_H_lt`, etc. -/
theorem volterra_H_of_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (γ : ℝ → StateVec N d) (t0 : ℝ) (i : Fin N)
    (hbundle : ∀ s, γ s = γ t0 + ∫ r in t0..s,
      F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r))
    (hint : ∀ s, IntervalIntegrable
      (fun r => F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r))
      volume t0 s)
    (s : ℝ) :
    (stateVecToContinuousState (γ s)).H i
      = (stateVecToContinuousState (γ t0)).H i
        + ∫ r in t0..s, F_A_H (stateVecToContinuousState (γ r)) i := by
  have key := congrArg (evalH i) (hbundle s)
  rw [map_add, ← (evalH i).intervalIntegral_comp_comm (hint s)] at key
  exact key

/-- **Équation de Volterra pour `V_i`, par projection de celle du bundle.** Analogue à
`volterra_H_of_bundle`. -/
theorem volterra_V_of_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (γ : ℝ → StateVec N d) (t0 : ℝ) (i : Fin N)
    (hbundle : ∀ s, γ s = γ t0 + ∫ r in t0..s,
      F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r))
    (hint : ∀ s, IntervalIntegrable
      (fun r => F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r))
      volume t0 s)
    (s : ℝ) :
    (stateVecToContinuousState (γ s)).V i
      = (stateVecToContinuousState (γ t0)).V i
        + ∫ r in t0..s,
            F_A_V G lam gamma0 gamma1 zeta u r (stateVecToContinuousState (γ r)) i := by
  have key := congrArg (evalV i) (hbundle s)
  rw [map_add, ← (evalV i).intervalIntegral_comp_comm (hint s)] at key
  exact key

end IWS
