import IWS.Core.VectorFieldBundle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.Lattice
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Topology.MetricSpace.Pseudo.Defs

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

-- PERF (migration Lean 4.36.0, 26/11/2026) : dépassement de `whnf` à 200000 heartbeats
-- sous mathlib v4.36.0 ; cause commune non encore identifiée (cf. README, dette de performance).
set_option maxHeartbeats 800000 in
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
theorem le_of_tendsto_frequently_le {f : ℝ → ℝ} {l : Filter ℝ} {D r : ℝ}
    (htendsto : Tendsto f l (𝓝 D)) (hfreq : ∃ᶠ x in l, f x ≤ r) : D ≤ r := by
  by_contra hcon
  push Not at hcon
  have hev : ∀ᶠ x in l, r < f x := htendsto.eventually (eventually_gt_nhds hcon)
  exact hfreq (hev.mono fun x hx => not_le.mpr hx)

/-- Si `f` admet `D` pour dérivée à droite en `t` (`HasDerivWithinAt f D (Ici t) t`), la pente
brute `(zz-t)⁻¹*(f zz-f t)` tend vers `D` le long de `𝓝[>] t` — reformulation de
`hasDerivWithinAt_iff_tendsto_slope` (dépliage de `slope`) sous la forme arithmétique utilisée
par `liminf_right_slope_norm_le`/`liminf_right_slope_le`. -/
theorem tendsto_slope_of_hasDerivWithinAt {f : ℝ → ℝ} {t D : ℝ}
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
theorem eventually_slope_le {f : ℝ → ℝ} {t D : ℝ} (hf : HasDerivWithinAt f D (Ici t) t)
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

end IWS
