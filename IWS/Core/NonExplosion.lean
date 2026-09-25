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

/-- **Version "pour tout `t≤T`"** de `gronwall_Y` : extrait la borne pour CHAQUE `t∈[t0,T]`, pas
seulement au point terminal `T` — nécessaire pour borner `Y` (et donc `H`,`V`) uniformément sur
tout un intervalle `[t0,t]`, ingrédient requis par la borne sur `P` (`abs_P_le_max`, section
suivante), qui a besoin d'une constante `R` valable sur tout l'intervalle d'intégration, pas
seulement à l'instant final. Même démonstration que `gronwall_Y`, en conservant la quantification
universelle de `le_gronwallBound_of_liminf_deriv_right_le` au lieu de la spécialiser en `T`. -/
theorem gronwall_Y_forall (z : ℝ → ContinuousState N d) (t0 T B : ℝ) (hT : t0 ≤ T)
    (hAC : AbsolutelyContinuousOnInterval (fun s => Y z s) t0 T)
    (hcont : Continuous (fun s => Y z s))
    (hDini : ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), deriv (fun s => Y z s) t ≤ Y z t + B) :
    ∀ t ∈ Set.Icc t0 T, Y z t ≤ (Y z t0 + B) * Real.exp (t - t0) - B := by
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
  intro t ht
  have h1 := hgron t ht
  have heq : gronwallBound (Y z t0) 1 B (t - t0) = (Y z t0 + B) * Real.exp (t - t0) - B := by
    have h := congrFun
      (gronwallBound_of_K_ne_0 (δ := Y z t0) (K := (1 : ℝ)) (ε := B) one_ne_zero) (t - t0)
    simp only [one_mul, div_one] at h
    rw [h]; ring
  rw [heq] at h1
  have h2 := hle t ht
  linarith [h1, h2]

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

/-- Analogue `ContinuousOn` de `continuous_F_A_P_apply`, sur un ensemble `s` quelconque : même
combinaison de continuité (norme, `const_mul`, `add`, `sub`), restreinte à `s`. -/
private theorem continuousOn_F_A_P_apply (kappa1 kappa2 kappa3 : ℝ)
    (z : ℝ → ContinuousState N d) (i : Fin N) (s : Set ℝ)
    (hzH : ContinuousOn (fun t => (z t).H i) s) (hzV : ContinuousOn (fun t => (z t).V i) s)
    (hzP : ContinuousOn (fun t => (z t).P i) s) :
    ContinuousOn (fun t => F_A_P kappa1 kappa2 kappa3 (z t) i) s := by
  show ContinuousOn (fun t => kappa1 * ‖(z t).H i‖ + kappa2 * ‖(z t).V i‖ - kappa3 * (z t).P i) s
  exact ((hzH.norm.const_mul kappa1).add (hzV.norm.const_mul kappa2)).sub (hzP.const_mul kappa3)

/-- **Variante LOCALE de `hasDerivAt_P_of_volterra`** : mêmes hypothèses, mais `hzH`/`hzV`/`hzP`
en `ContinuousOn (Icc t0 t1)` et `hvolterra` restreint à `Icc t0 t1`, conclusion en
`HasDerivWithinAt` plutôt que `HasDerivAt` plein. Exactement ce que porte `IsFlowSegment` (Volterra
restreint au segment) — nécessaire pour recoller `P_i` sur une fenêtre anti-Zénon qui peut
chevaucher plusieurs segments, sans jamais supposer une équation de Volterra globale qui n'a
aucune raison d'exister au niveau d'une `HybridExecution`. Preuve : FTC via
`intervalIntegral.integral_hasDerivWithinAt_right` (variante « within » de
`integral_hasDerivAt_right`, instanciée via l'instance `FTCFilter.nhdsIcc` de mathlib — valide
précisément pour un point `s ∈ Icc t0 t1` avec `s`,`t` (filtres) tous deux `𝓝[Icc t0 t1] s`),
`StronglyMeasurableAtFilter` étant obtenue directement depuis `ContinuousOn.aestronglyMeasurable`
(témoin `Icc t0 t1` lui-même). -/
theorem hasDerivWithinAt_P_of_volterra_on (kappa1 kappa2 kappa3 : ℝ)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 t1 : ℝ)
    (hzH : ContinuousOn (fun s => (z s).H i) (Icc t0 t1))
    (hzV : ContinuousOn (fun s => (z s).V i) (Icc t0 t1))
    (hzP : ContinuousOn (fun s => (z s).P i) (Icc t0 t1))
    (hvolterra : ∀ s ∈ Icc t0 t1, (z s).P i
      = (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i)
    (s : ℝ) (hs : s ∈ Icc t0 t1) :
    HasDerivWithinAt (fun s => (z s).P i) (F_A_P kappa1 kappa2 kappa3 (z s) i) (Icc t0 t1) s := by
  have hcont : ContinuousOn (fun u => F_A_P kappa1 kappa2 kappa3 (z u) i) (Icc t0 t1) :=
    continuousOn_F_A_P_apply kappa1 kappa2 kappa3 z i (Icc t0 t1) hzH hzV hzP
  have hsub : Set.uIcc t0 s ⊆ Icc t0 t1 := by
    rw [Set.uIcc_of_le hs.1]
    exact Set.Icc_subset_Icc (le_refl t0) hs.2
  have hint : IntervalIntegrable (fun u => F_A_P kappa1 kappa2 kappa3 (z u) i) volume t0 s :=
    (hcont.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun u => F_A_P kappa1 kappa2 kappa3 (z u) i)
      (𝓝[Icc t0 t1] s) volume :=
    ⟨Icc t0 t1, self_mem_nhdsWithin, hcont.aestronglyMeasurable measurableSet_Icc⟩
  have hcontWithin : ContinuousWithinAt (fun u => F_A_P kappa1 kappa2 kappa3 (z u) i)
      (Icc t0 t1) s := hcont s hs
  have : Fact (s ∈ Icc t0 t1) := ⟨hs⟩
  have hfd := intervalIntegral.integral_hasDerivWithinAt_right hint (t := Icc t0 t1)
    (s := Icc t0 t1) hmeas hcontWithin
  have hfd2 := hfd.const_add ((z t0).P i)
  exact hfd2.congr hvolterra (hvolterra s hs)

/-- **Bascule dérivée-à-droite locale → globale.** Si `f` a une dérivée dans `Icc a b` en un point
`x∈Icc a b` (typiquement obtenue localement, via `hasDerivWithinAt_P_of_volterra_on` sur UN
segment `Icc a b`, en un point `x` quelconque du segment, pas nécessairement son extrémité gauche
`a`) et que `x<b`, alors elle est valide dans `Ici x` tout entier — seul le comportement de `f`
PRÈS de `x` compte, car `Icc a b` est un voisinage de `x` DANS `Ici x` dès que `a≤x` (`Iio b` est
un voisinage de `x` dans `ℝ` puisque `x<b`, donc `Ici x∩Iio b⊆Icc a b` — tout `y≥x≥a` avec `y<b`
est bien dans `Icc a b` — est un voisinage de `x` dans `Ici x`). Nécessaire pour appliquer
`image_le_of_deriv_right_le_deriv_boundary` (qui exige `Ici x`) à partir d'informations qui ne
sont, par construction d'`IsFlowSegment`, valables que sur UN segment `Icc t0 t1`, sans jamais
supposer que `f` soit définie/dérivable au-delà de `b`. -/
theorem hasDerivWithinAt_Ici_of_Icc {f : ℝ → ℝ} {f' a x b : ℝ} (ha : a ≤ x) (hb : x < b)
    (h : HasDerivWithinAt f f' (Icc a b) x) : HasDerivWithinAt f f' (Ici x) x := by
  have hIio : Iio b ∈ 𝓝 x := Iio_mem_nhds hb
  have hIioWithin : Iio b ∈ 𝓝[Ici x] x := mem_nhdsWithin_of_mem_nhds hIio
  have hInter : Ici x ∩ Iio b ∈ 𝓝[Ici x] x := Filter.inter_mem self_mem_nhdsWithin hIioWithin
  have hsubset : Ici x ∩ Iio b ⊆ Icc a b := fun y hy => ⟨le_trans ha hy.1, hy.2.le⟩
  have hmem : Icc a b ∈ 𝓝[Ici x] x := Filter.mem_of_superset hInter hsubset
  exact HasDerivWithinAt.mono_of_mem_nhdsWithin h hmem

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

/-- **`P_i` reste positive ou nulle** (Annexe A : « le saut... préserve également `P_i≥0` » —
préservation le long du FLOT CONTINU, préalable implicite à la majoration `Ṗ_i≤(κ₁+κ₂)R_T` de
`annexe-existence-non-zenon`, qui laisse tomber le terme `-κ₃P_i`). Conséquence immédiate de
`P_eq_variationOfConstants` : le préfacteur exponentiel est positif et l'intégrande
`κ₁‖H_i‖+κ₂‖V_i‖` est positif (`κ₁,κ₂≥0`), donc toute la somme reste positive dès que
`P_i(t0)≥0`. -/
theorem P_nonneg (kappa1 kappa2 kappa3 : ℝ) (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 t : ℝ) (ht : t0 ≤ t)
    (h0 : 0 ≤ (z t0).P i)
    (hzH : Continuous (fun s => (z s).H i)) (hzV : Continuous (fun s => (z s).V i))
    (hzP : Continuous (fun s => (z s).P i))
    (hvolterra : ∀ s, (z s).P i
      = (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i) :
    0 ≤ (z t).P i := by
  rw [P_eq_variationOfConstants kappa1 kappa2 kappa3 z i t0 t hzH hzV hzP hvolterra]
  have hterm1 : 0 ≤ Real.exp (-kappa3 * (t - t0)) * (z t0).P i :=
    mul_nonneg (Real.exp_pos _).le h0
  have hterm2 : 0 ≤ ∫ s in t0..t,
      Real.exp (-kappa3 * (t - s)) * (kappa1 * ‖(z s).H i‖ + kappa2 * ‖(z s).V i‖) := by
    apply intervalIntegral.integral_nonneg ht
    intro s _
    have h1 : 0 ≤ kappa1 * ‖(z s).H i‖ := mul_nonneg hkappa1 (norm_nonneg _)
    have h2 : 0 ≤ kappa2 * ‖(z s).V i‖ := mul_nonneg hkappa2 (norm_nonneg _)
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  linarith [hterm1, hterm2]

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

attribute [local instance] Classical.propDecidable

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
@[instance_reducible]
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

/-! ## Événements simultanés

Formalise `annexe-existence-evenements-simultanes` (Annexe A) : plusieurs pressions peuvent
atteindre `Θ` au même instant, auquel cas les sauts élémentaires sont appliqués successivement
sans faire avancer le temps continu (`t1-evenements-simultanes`, Partie I). Après le saut du nœud
sélectionné `i* = jumpNode z Θ h`, `P_{i^\ast}^+=r_P\Theta<\Theta` tandis que les pressions des
autres nœuds sont inchangées : le nœud sélectionné sort donc de l'ensemble des indices au seuil et
aucun nouvel indice n'y entre. En itérant ce saut élémentaire par récursion structurelle sur `ℕ`
(`cascadeState`, qui s'arrête dès que l'ensemble au seuil est vide), ce cardinal décroît
strictement à chaque étape tant que l'ensemble est non vide, d'où la borne encadrée du .tex : au
plus `N` sauts dans une cascade instantanée (`thresholdSet_cascadeState_eq_empty_of_le_N`). -/

section SimultaneousEvents

attribute [local instance] Classical.propDecidable

/-- **L'ensemble des indices au seuil** : les nœuds dont la pression vaut exactement `Θ`. -/
noncomputable def thresholdSet (z : ContinuousState N d) (Θ : ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => z.P i = Θ)

theorem mem_thresholdSet (z : ContinuousState N d) (Θ : ℝ) (i : Fin N) :
    i ∈ thresholdSet z Θ ↔ z.P i = Θ := by
  unfold thresholdSet
  simp

theorem thresholdSet_nonempty_iff (z : ContinuousState N d) (Θ : ℝ) :
    (thresholdSet z Θ).Nonempty ↔ ∃ i, z.P i = Θ := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (mem_thresholdSet z Θ i).mp hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (mem_thresholdSet z Θ i).mpr hi⟩

theorem card_thresholdSet_le (z : ContinuousState N d) (Θ : ℝ) :
    (thresholdSet z Θ).card ≤ N := by
  have h := Finset.card_le_univ (thresholdSet z Θ)
  simpa only [Fintype.card_fin] using h

theorem jumpNode_mem_thresholdSet (z : ContinuousState N d) (Θ : ℝ) (h : ∃ i, z.P i = Θ) :
    jumpNode z Θ h ∈ thresholdSet z Θ :=
  (mem_thresholdSet z Θ (jumpNode z Θ h)).mpr (jumpNode_eq_Theta z Θ h)

/-- **Saut élémentaire de pression** (`P_{i^\ast}^+=r_P\Theta`,
`annexe-existence-saut-bien-defini`) : si un indice est au seuil, le nœud sélectionné
`jumpNode z Θ h` voit sa pression remplacée par `r_P Θ` tandis que les pressions des autres nœuds
sont inchangées. Si aucun indice n'est au seuil, l'état est laissé inchangé (convention de
stabilisation utilisée par `cascadeState`). -/
noncomputable def jumpStep (z : ContinuousState N d) (Θ rP : ℝ) : ContinuousState N d :=
  if h : ∃ i, z.P i = Θ then
    { z with P := fun i => if i = jumpNode z Θ h then rP * Θ else z.P i }
  else z

theorem jumpStep_eq_of_exists (z : ContinuousState N d) (Θ rP : ℝ) (h : ∃ i, z.P i = Θ) :
    jumpStep z Θ rP
      = { z with P := fun i => if i = jumpNode z Θ h then rP * Θ else z.P i } := by
  unfold jumpStep
  rw [dif_pos h]

theorem jumpStep_eq_self_of_not_exists (z : ContinuousState N d) (Θ rP : ℝ)
    (h : ¬ ∃ i, z.P i = Θ) :
    jumpStep z Θ rP = z := by
  unfold jumpStep
  rw [dif_neg h]

theorem jumpStep_P_jumpNode (z : ContinuousState N d) (Θ rP : ℝ) (h : ∃ i, z.P i = Θ) :
    (jumpStep z Θ rP).P (jumpNode z Θ h) = rP * Θ := by
  rw [jumpStep_eq_of_exists z Θ rP h]
  show (if jumpNode z Θ h = jumpNode z Θ h then rP * Θ else z.P (jumpNode z Θ h)) = rP * Θ
  rw [if_pos rfl]

theorem jumpStep_P_eq_self (z : ContinuousState N d) (Θ rP : ℝ) (h : ∃ i, z.P i = Θ)
    (j : Fin N) (hj : j ≠ jumpNode z Θ h) :
    (jumpStep z Θ rP).P j = z.P j := by
  rw [jumpStep_eq_of_exists z Θ rP h]
  show (if j = jumpNode z Θ h then rP * Θ else z.P j) = z.P j
  rw [if_neg hj]

/-- **`P_{i^\ast}^+=r_P\Theta<\Theta`.** Nécessite `Θ>0` (le seuil est strictement positif) et
`r_P<1`, conformément à l'hypothèse `0≤r_P,r_V<1` du .tex. -/
theorem jumpStep_P_jumpNode_lt {Θ rP : ℝ} (hΘ : 0 < Θ) (hrP : rP < 1)
    (z : ContinuousState N d) (h : ∃ i, z.P i = Θ) :
    (jumpStep z Θ rP).P (jumpNode z Θ h) < Θ := by
  rw [jumpStep_P_jumpNode z Θ rP h]
  have hlt : rP * Θ < 1 * Θ := mul_lt_mul_of_pos_right hrP hΘ
  rwa [one_mul] at hlt

/-- **Le nœud sélectionné sort de l'ensemble au seuil, et aucun nouvel indice n'y entre.**
Traduction exacte du .tex : « le nœud sélectionné sort donc de l'ensemble des indices au seuil,
tandis qu'aucun nouvel indice n'y entre sans écoulement du temps ». -/
theorem thresholdSet_jumpStep {Θ rP : ℝ} (hΘ : 0 < Θ) (hrP : rP < 1)
    (z : ContinuousState N d) (h : ∃ i, z.P i = Θ) :
    thresholdSet (jumpStep z Θ rP) Θ = (thresholdSet z Θ).erase (jumpNode z Θ h) := by
  ext i
  rw [mem_thresholdSet, Finset.mem_erase, mem_thresholdSet]
  by_cases hij : i = jumpNode z Θ h
  · subst hij
    have hlt := jumpStep_P_jumpNode_lt hΘ hrP z h
    constructor
    · intro hi
      exact absurd hi (ne_of_lt hlt)
    · intro hi
      exact absurd rfl hi.1
  · have heq := jumpStep_P_eq_self z Θ rP h i hij
    rw [heq]
    constructor
    · intro hi
      exact ⟨hij, hi⟩
    · intro hi
      exact hi.2

/-- Le cardinal de l'ensemble au seuil baisse d'exactement `1` à chaque saut élémentaire. -/
theorem card_thresholdSet_jumpStep {Θ rP : ℝ} (hΘ : 0 < Θ) (hrP : rP < 1)
    (z : ContinuousState N d) (h : ∃ i, z.P i = Θ) :
    (thresholdSet (jumpStep z Θ rP) Θ).card = (thresholdSet z Θ).card - 1 := by
  rw [thresholdSet_jumpStep hΘ hrP z h,
    Finset.card_erase_of_mem (jumpNode_mem_thresholdSet z Θ h)]

/-- **Cascade instantanée** : itération du saut élémentaire par récursion structurelle sur `ℕ`, à
temps continu fixé. La récursion s'arrête d'elle-même dès que l'ensemble au seuil est vide
(`jumpStep_eq_self_of_not_exists`), ce qui traduit « les sauts sont appliqués successivement sans
faire avancer le temps continu » : `cascadeState z Θ rP k` est l'état obtenu après `k` sauts
élémentaires (ou moins, si la cascade s'est arrêtée avant). -/
noncomputable def cascadeState (z : ContinuousState N d) (Θ rP : ℝ) : ℕ → ContinuousState N d
  | 0 => z
  | (k + 1) => jumpStep (cascadeState z Θ rP k) Θ rP

theorem cascadeState_succ (z : ContinuousState N d) (Θ rP : ℝ) (k : ℕ) :
    cascadeState z Θ rP (k + 1) = jumpStep (cascadeState z Θ rP k) Θ rP := rfl

/-- **Décroissance du cardinal le long de la cascade** : après `k` sauts élémentaires, il reste au
plus `card(ensemble au seuil initial) - k` indices au seuil. -/
theorem card_thresholdSet_cascadeState_le {Θ rP : ℝ} (hΘ : 0 < Θ) (hrP : rP < 1)
    (z : ContinuousState N d) (k : ℕ) :
    (thresholdSet (cascadeState z Θ rP k) Θ).card ≤ (thresholdSet z Θ).card - k := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    by_cases hnm : (thresholdSet (cascadeState z Θ rP k) Θ).Nonempty
    · have hex : ∃ i, (cascadeState z Θ rP k).P i = Θ :=
        (thresholdSet_nonempty_iff (cascadeState z Θ rP k) Θ).mp hnm
      rw [cascadeState_succ, card_thresholdSet_jumpStep hΘ hrP (cascadeState z Θ rP k) hex]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hnm
      have hnex : ¬ ∃ i, (cascadeState z Θ rP k).P i = Θ := by
        rintro ⟨i, hi⟩
        have hmem : i ∈ thresholdSet (cascadeState z Θ rP k) Θ :=
          (mem_thresholdSet _ Θ i).mpr hi
        rw [hnm] at hmem
        exact absurd hmem (Finset.notMem_empty i)
      have heq : cascadeState z Θ rP (k + 1) = cascadeState z Θ rP k := by
        rw [cascadeState_succ,
          jumpStep_eq_self_of_not_exists (cascadeState z Θ rP k) Θ rP hnex]
      rw [heq, hnm, Finset.card_empty]
      exact Nat.zero_le _

/-- **Une cascade instantanée compte au plus `card(ensemble au seuil initial)` sauts** : dès que
`k` atteint ce cardinal, l'ensemble au seuil est vide et la cascade est stabilisée. -/
theorem thresholdSet_cascadeState_eq_empty_of_le {Θ rP : ℝ} (hΘ : 0 < Θ) (hrP : rP < 1)
    (z : ContinuousState N d) {k : ℕ} (hk : (thresholdSet z Θ).card ≤ k) :
    thresholdSet (cascadeState z Θ rP k) Θ = ∅ := by
  have hle := card_thresholdSet_cascadeState_le hΘ hrP z k
  have hzero : (thresholdSet (cascadeState z Θ rP k) Θ).card = 0 := by omega
  exact Finset.card_eq_zero.mp hzero

/-- **Il y a au plus `N` sauts dans une cascade instantanée** (`annexe-existence-evenements-
simultanes`, énoncé encadré du .tex) : dès que `k ≥ N`, la cascade issue de `z` à seuil `Θ` avec
taux de relaxation `r_P` est stabilisée. -/
theorem thresholdSet_cascadeState_eq_empty_of_le_N {Θ rP : ℝ} (hΘ : 0 < Θ) (hrP : rP < 1)
    (z : ContinuousState N d) {k : ℕ} (hk : N ≤ k) :
    thresholdSet (cascadeState z Θ rP k) Θ = ∅ :=
  thresholdSet_cascadeState_eq_empty_of_le hΘ hrP z (le_trans (card_thresholdSet_le z Θ) hk)

end SimultaneousEvents

/-! ## Borne sur un horizon fini malgré les sauts (ingrédient local)

Formalise l'ingrédient local de `annexe-existence-borne-horizon-fini` (Annexe A) : « lors d'un
saut, `H^+=H^-`, et `‖V_{i^\ast}^+‖_2=r_V‖V_{i^\ast}^-‖_2\leq\|V_{i^\ast}^-\|_2`. La quantité
`Y=\max_i(\|H_i\|_2+\|V_i\|_2)` ne peut donc pas augmenter lors d'un saut. » Conformément à ce qui
a été décidé pour « Événements simultanés », cette section ne couvre que ce lemme local
(`stateY_jumpStepV_le`) : la borne complète `Y(t,j)\leq(Y(0,0)+B)e^T-B=:R_T` sur toute une
exécution hybride sera assemblée à la section finale « Existence et unicité de l'exécution
hybride », une fois la structure d'exécution hybride elle-même formalisée. -/

section JumpEnergyMonotone

attribute [local instance] Classical.propDecidable
variable [NeZero N]

/-- **Analogue ponctuel de `Y`** pour un état isolé (et non une trajectoire) :
`stateY z = max_i(‖H_i‖+‖V_i‖)`. Permet d'énoncer la monotonie du saut sans construire de
trajectoire ad hoc ; `Y_eq_stateY` relie les deux. -/
noncomputable def stateY (z : ContinuousState N d) : ℝ :=
  Finset.univ.sup' finUniv_nonempty (fun i => ‖z.H i‖ + ‖z.V i‖)

theorem le_stateY (z : ContinuousState N d) (i : Fin N) :
    ‖z.H i‖ + ‖z.V i‖ ≤ stateY z := by
  show ‖z.H i‖ + ‖z.V i‖ ≤ Finset.univ.sup' finUniv_nonempty (fun i => ‖z.H i‖ + ‖z.V i‖)
  exact Finset.le_sup' (fun i => ‖z.H i‖ + ‖z.V i‖) (Finset.mem_univ i)

theorem exists_eq_stateY (z : ContinuousState N d) :
    ∃ i, ‖z.H i‖ + ‖z.V i‖ = stateY z := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' finUniv_nonempty (fun i => ‖z.H i‖ + ‖z.V i‖)
  exact ⟨i, hi.symm⟩

theorem Y_eq_stateY (z : ℝ → ContinuousState N d) (t : ℝ) : Y z t = stateY (z t) := rfl

/-- **Saut élémentaire de vitesse** (`V_{i^\ast}^+=r_V V_{i^\ast}^-`,
`annexe-existence-borne-horizon-fini`) : mise à jour de `V` au saut, sur le même modèle que
`jumpStep` pour `P` (§ « Événements simultanés »). Le saut physique réel combine les deux
simultanément ; ils sont formalisés séparément ici car ils portent sur des composantes
indépendantes de `ContinuousState`, ce qui suffit pour l'énoncé de monotonie de `Y` visé par cette
section (qui ne dépend que de `H` et `V`). -/
noncomputable def jumpStepV (z : ContinuousState N d) (Θ rV : ℝ) : ContinuousState N d :=
  if h : ∃ i, z.P i = Θ then
    { z with V := fun i => if i = jumpNode z Θ h then rV • z.V i else z.V i }
  else z

omit [NeZero N] in
theorem jumpStepV_eq_of_exists (z : ContinuousState N d) (Θ rV : ℝ) (h : ∃ i, z.P i = Θ) :
    jumpStepV z Θ rV
      = { z with V := fun i => if i = jumpNode z Θ h then rV • z.V i else z.V i } := by
  unfold jumpStepV
  rw [dif_pos h]

omit [NeZero N] in
theorem jumpStepV_eq_self_of_not_exists (z : ContinuousState N d) (Θ rV : ℝ)
    (h : ¬ ∃ i, z.P i = Θ) :
    jumpStepV z Θ rV = z := by
  unfold jumpStepV
  rw [dif_neg h]

omit [NeZero N] in
/-- **`H^+=H^-`** : le saut de vitesse ne modifie pas `H`. -/
theorem jumpStepV_H (z : ContinuousState N d) (Θ rV : ℝ) (h : ∃ i, z.P i = Θ) (i : Fin N) :
    (jumpStepV z Θ rV).H i = z.H i := by
  rw [jumpStepV_eq_of_exists z Θ rV h]

omit [NeZero N] in
theorem jumpStepV_V_jumpNode (z : ContinuousState N d) (Θ rV : ℝ) (h : ∃ i, z.P i = Θ) :
    (jumpStepV z Θ rV).V (jumpNode z Θ h) = rV • z.V (jumpNode z Θ h) := by
  rw [jumpStepV_eq_of_exists z Θ rV h]
  show (if jumpNode z Θ h = jumpNode z Θ h then rV • z.V (jumpNode z Θ h)
      else z.V (jumpNode z Θ h)) = rV • z.V (jumpNode z Θ h)
  rw [if_pos rfl]

omit [NeZero N] in
theorem jumpStepV_V_eq_self (z : ContinuousState N d) (Θ rV : ℝ) (h : ∃ i, z.P i = Θ)
    (j : Fin N) (hj : j ≠ jumpNode z Θ h) :
    (jumpStepV z Θ rV).V j = z.V j := by
  rw [jumpStepV_eq_of_exists z Θ rV h]
  show (if j = jumpNode z Θ h then rV • z.V j else z.V j) = z.V j
  rw [if_neg hj]

omit [NeZero N] in
/-- **`‖V_{i^\ast}^+‖\leq\|V_{i^\ast}^-\|`.** Nécessite `0\leq r_V\leq1`, conformément à
l'hypothèse `0\leq r_V<1` du .tex (`\leq` suffit ici, `<` n'est pas nécessaire). -/
theorem norm_jumpStepV_V_jumpNode_le (z : ContinuousState N d) (Θ rV : ℝ) (h : ∃ i, z.P i = Θ)
    (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1) :
    ‖(jumpStepV z Θ rV).V (jumpNode z Θ h)‖ ≤ ‖z.V (jumpNode z Θ h)‖ := by
  rw [jumpStepV_V_jumpNode z Θ rV h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hrV0]
  calc rV * ‖z.V (jumpNode z Θ h)‖
      ≤ 1 * ‖z.V (jumpNode z Θ h)‖ := mul_le_mul_of_nonneg_right hrV1 (norm_nonneg _)
    _ = ‖z.V (jumpNode z Θ h)‖ := one_mul _

/-- **Le saut ne peut pas augmenter `Y`** (Annexe A, `annexe-existence-borne-horizon-fini`) :
traduction exacte de « lors d'un saut, `H^+=H^-` et `‖V_{i^\ast}^+‖\leq\|V_{i^\ast}^-\|` [...] la
quantité `Y` ne peut donc pas augmenter lors d'un saut ». -/
theorem stateY_jumpStepV_le (z : ContinuousState N d) (Θ rV : ℝ) (h : ∃ i, z.P i = Θ)
    (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1) :
    stateY (jumpStepV z Θ rV) ≤ stateY z := by
  obtain ⟨i, hi⟩ := exists_eq_stateY (jumpStepV z Θ rV)
  rw [← hi, jumpStepV_H z Θ rV h i]
  by_cases hij : i = jumpNode z Θ h
  · subst hij
    have hle := norm_jumpStepV_V_jumpNode_le z Θ rV h hrV0 hrV1
    have hle2 := le_stateY z (jumpNode z Θ h)
    linarith
  · rw [jumpStepV_V_eq_self z Θ rV h i hij]
    exact le_stateY z i

end JumpEnergyMonotone

/-! ## Absence d'accumulation de sauts en temps fini (ingrédient local)

Formalise l'ingrédient calculatoire de `annexe-existence-non-zenon` (Annexe A) : après un saut,
`P_i^+=r_P\Theta`; si sa dérivée à droite reste bornée par une constante `K>0` pendant au moins
`\delta_T=(1-r_P)\Theta/K` de temps continu à partir de `t_0`, il faut au moins `\delta_T` de
temps continu avant de pouvoir revenir à `\Theta`. Comme convenu, cette section ne formalise que
ce fait de calcul pur — un énoncé sur une fonction `f:\R\to\R` quelconque munie d'une borne sur
sa dérivée, indépendant de toute structure d'exécution hybride, qui n'existe pas encore dans le
développement.
Le comptage global sur `[0,T]` (`N(1+T/\delta_T)` sauts au maximum) attend la section d'assemblage
finale, où `f` sera instanciée sur la vraie trajectoire `P_i` munie de sa borne
`K_T=\kappa_1R_T+\kappa_2R_T`. -/

section AntiZenoDelay

/-- **`\delta_T=(1-r_P)\Theta/K>0`.** -/
theorem deltaT_pos {Θ rP K : ℝ} (hΘ : 0 < Θ) (hrP1 : rP < 1) (hK : 0 < K) :
    0 < (1 - rP) * Θ / K :=
  div_pos (mul_pos (by linarith) hΘ) hK

/-- **Délai minimal avant un nouveau franchissement du seuil** (Annexe A,
`annexe-existence-non-zenon`) : si `f` (destinée à représenter `P_i`) part de `r_P\Theta` en `t_0`
et que sa dérivée à droite reste bornée par `K` pendant `\delta_T` de temps continu à partir de
`t_0`, alors `f` reste strictement en dessous de `\Theta` sur tout cet intervalle. Traduction
directe de « pour atteindre
à nouveau `\Theta`, il doit gagner au moins `(1-r_P)\Theta` [...] le temps continu séparant deux
sauts successifs du même nœud est donc au moins `\delta_T` ». S'appuie sur le théorème de
comparaison de mathlib `image_le_of_deriv_right_le_deriv_boundary`
(`Analysis/Calculus/MeanValue.lean`), appliqué à la fonction affine majorante
`B(x)=r_P\Theta+K(x-t_0)`. -/
theorem lt_Theta_of_hasDerivWithinAt_le {Θ rP K : ℝ} (hΘ : 0 < Θ) (hrP1 : rP < 1) (hK : 0 < K)
    (t0 : ℝ) (f f' : ℝ → ℝ)
    (hcont : ContinuousOn f (Icc t0 (t0 + (1 - rP) * Θ / K)))
    (hderiv : ∀ x ∈ Ico t0 (t0 + (1 - rP) * Θ / K), HasDerivWithinAt f (f' x) (Ici x) x)
    (hbound : ∀ x ∈ Ico t0 (t0 + (1 - rP) * Θ / K), f' x ≤ K)
    (hf0 : f t0 = rP * Θ) :
    ∀ t ∈ Ico t0 (t0 + (1 - rP) * Θ / K), f t < Θ := by
  set B : ℝ → ℝ := fun x => (rP * Θ - K * t0) + K * x with hBdef
  have hBderiv : ∀ x, HasDerivAt B K x := by
    intro x
    show HasDerivAt (fun y => (rP * Θ - K * t0) + K * y) K x
    have h1 : HasDerivAt (fun y : ℝ => K * y) K x := by
      simpa using (hasDerivAt_id x).const_mul K
    simpa using h1.const_add (rP * Θ - K * t0)
  have hBcont : ContinuousOn B (Icc t0 (t0 + (1 - rP) * Θ / K)) :=
    fun x _ => (hBderiv x).continuousAt.continuousWithinAt
  have hBderivWithin : ∀ x ∈ Ico t0 (t0 + (1 - rP) * Θ / K), HasDerivWithinAt B K (Ici x) x :=
    fun x _ => (hBderiv x).hasDerivWithinAt
  have hBt0 : B t0 = rP * Θ := by
    show (rP * Θ - K * t0) + K * t0 = rP * Θ
    ring
  have ha : f t0 ≤ B t0 := by rw [hBt0, hf0]
  have hfB := image_le_of_deriv_right_le_deriv_boundary hcont hderiv ha hBcont hBderivWithin hbound
  intro t ht
  have htIcc : t ∈ Icc t0 (t0 + (1 - rP) * Θ / K) := ⟨ht.1, ht.2.le⟩
  have hle : f t ≤ B t := hfB htIcc
  have ht2 : t - t0 < (1 - rP) * Θ / K := by linarith [ht.2]
  have hmul : (t - t0) * K < (1 - rP) * Θ := (lt_div_iff₀ hK).mp ht2
  have hBtΘ : B t < Θ := by
    show (rP * Θ - K * t0) + K * t < Θ
    have hexpand : (t - t0) * K = K * t - K * t0 := by ring
    have hexpand2 : (1 - rP) * Θ = Θ - rP * Θ := by ring
    linarith [hmul, hexpand, hexpand2]
  linarith

end AntiZenoDelay

/-! ## Cardinal d'une suite séparée dans un intervalle (ingrédient combinatoire pur)

Premier maillon de l'étape 0.e (`prop:A-absence-zenon`) : le fait purement combinatoire — aucun
contenu ODE — qui transforme un délai minimal `δ` entre événements consécutifs en une borne sur
LEUR NOMBRE total dans un intervalle `[a,b]` : au plus `1+(b-a)/δ`. C'est exactement le calcul
« chaque nœud saute au plus `1+T/δ_T` fois » du .tex, isolé de son instanciation physique (qui
viendra ensuite via `lt_Theta_of_hasDerivWithinAt_le`). Preuve par injection dans les
`⌊(b-a)/δ⌋+1` "cases" de largeur `δ` : deux points de la même case sont à distance `<δ`, donc le
séparateur minimal `δ` force des cases distinctes, d'où `Finset.card_le_card_of_injOn`. -/

section SeparatedSequenceCard

theorem card_le_one_add_div_of_pairwise_sep {s : Finset ℝ} {a b δ : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hs : ∀ x ∈ s, a ≤ x ∧ x ≤ b)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |x - y|) :
    (s.card : ℝ) ≤ 1 + (b - a) / δ := by
  have hbnn : (0 : ℝ) ≤ (b - a) / δ := div_nonneg (by linarith) hδ.le
  set f : ℝ → ℕ := fun x => ⌊(x - a) / δ⌋₊ with hfdef
  have hmaps : ∀ x ∈ s, f x ∈ Finset.range (⌊(b - a) / δ⌋₊ + 1) := by
    intro x hx
    obtain ⟨hxa, hxb⟩ := hs x hx
    rw [Finset.mem_range]
    show ⌊(x - a) / δ⌋₊ < ⌊(b - a) / δ⌋₊ + 1
    have hle : (x - a) / δ ≤ (b - a) / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
    have hle2 : ⌊(x - a) / δ⌋₊ ≤ ⌊(b - a) / δ⌋₊ := Nat.floor_mono hle
    omega
  have hinj : Set.InjOn f s := by
    intro x hx y hy hfxy
    by_contra hne
    have hsepxy := hsep x hx y hy hne
    have hxa0 : (0 : ℝ) ≤ (x - a) / δ := div_nonneg (by linarith [(hs x hx).1]) hδ.le
    have hya0 : (0 : ℝ) ≤ (y - a) / δ := div_nonneg (by linarith [(hs y hy).1]) hδ.le
    have hn1 : ((f x : ℕ) : ℝ) ≤ (x - a) / δ := Nat.floor_le hxa0
    have hn2 : (x - a) / δ < ((f x : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm1 : ((f y : ℕ) : ℝ) ≤ (y - a) / δ := Nat.floor_le hya0
    have hm2 : (y - a) / δ < ((f y : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hfxy] at hn1 hn2
    have heq1 : (x - a) / δ - (y - a) / δ = (x - y) / δ := by ring
    have heq2 : (y - a) / δ - (x - a) / δ = (y - x) / δ := by ring
    have hxy1 : (x - y) / δ < 1 := by rw [← heq1]; linarith
    have hxy2 : (y - x) / δ < 1 := by rw [← heq2]; linarith
    have hxy1' : x - y < δ := (div_lt_one hδ).mp hxy1
    have hxy2' : y - x < δ := (div_lt_one hδ).mp hxy2
    have hlt' : |x - y| < δ := by
      rw [abs_lt]
      exact ⟨by linarith, hxy1'⟩
    linarith [hsepxy]
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_range] at hcard
  have hcardR : (s.card : ℝ) ≤ ((⌊(b - a) / δ⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  have hfloorR : ((⌊(b - a) / δ⌋₊ : ℕ) : ℝ) ≤ (b - a) / δ := Nat.floor_le hbnn
  push_cast at hcardR
  linarith [hcardR, hfloorR]

end SeparatedSequenceCard

/-! ## Instanciation physique du délai anti-Zénon

Deuxième maillon de l'étape 0.e (`prop:A-absence-zenon`) : applique le lemme de comparaison pur
`lt_Theta_of_hasDerivWithinAt_le` (`AntiZenoDelay` ci-dessus) à la VRAIE trajectoire `P_i`, en
utilisant `P_nonneg` pour justifier `Ṗ_i≤(κ₁+κ₂)R_T` (en laissant tomber `-κ₃P_i≤0`) et une borne
`R_T` sur `‖H_i‖,‖V_i‖` (fournie ici comme hypothèse — son instanciation concrète via
`exists_norm_stateVec_le_uniform` viendra à l'assemblage final). -/

section AntiZenoInstantiation

theorem P_lt_Theta_on_delay_window (kappa1 kappa2 kappa3 Theta rP RT : ℝ)
    (hTheta : 0 < Theta) (hrP0 : 0 ≤ rP) (hrP1 : rP < 1)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (hK : 0 < (kappa1 + kappa2) * RT)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hf0 : (z t0).P i = rP * Theta)
    (hzH : Continuous (fun s => (z s).H i)) (hzV : Continuous (fun s => (z s).V i))
    (hzP : Continuous (fun s => (z s).P i))
    (hvolterra : ∀ s, (z s).P i
      = (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i)
    (hRT : ∀ s ∈ Set.Ico t0 (t0 + (1 - rP) * Theta / ((kappa1 + kappa2) * RT)),
      ‖(z s).H i‖ ≤ RT ∧ ‖(z s).V i‖ ≤ RT) :
    ∀ t ∈ Set.Ico t0 (t0 + (1 - rP) * Theta / ((kappa1 + kappa2) * RT)), (z t).P i < Theta := by
  set K : ℝ := (kappa1 + kappa2) * RT with hKdef
  have hP0nn : 0 ≤ (z t0).P i := by rw [hf0]; exact mul_nonneg hrP0 hTheta.le
  have hcont : ContinuousOn (fun s => (z s).P i)
      (Set.Icc t0 (t0 + (1 - rP) * Theta / K)) :=
    hzP.continuousOn
  have hderiv : ∀ x ∈ Set.Ico t0 (t0 + (1 - rP) * Theta / K),
      HasDerivWithinAt (fun s => (z s).P i) (F_A_P kappa1 kappa2 kappa3 (z x) i)
        (Set.Ici x) x :=
    fun x _ =>
      (hasDerivAt_P_of_volterra kappa1 kappa2 kappa3 z i t0 hzH hzV hzP hvolterra x)
        |>.hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico t0 (t0 + (1 - rP) * Theta / K),
      F_A_P kappa1 kappa2 kappa3 (z x) i ≤ K := by
    intro x hx
    have hRTx := hRT x hx
    have hPnn : 0 ≤ (z x).P i :=
      P_nonneg kappa1 kappa2 kappa3 hkappa1 hkappa2 z i t0 x hx.1 hP0nn hzH hzV hzP hvolterra
    show kappa1 * ‖(z x).H i‖ + kappa2 * ‖(z x).V i‖ - kappa3 * (z x).P i ≤ K
    have h1 : kappa1 * ‖(z x).H i‖ ≤ kappa1 * RT := mul_le_mul_of_nonneg_left hRTx.1 hkappa1
    have h2 : kappa2 * ‖(z x).V i‖ ≤ kappa2 * RT := mul_le_mul_of_nonneg_left hRTx.2 hkappa2
    have h3 : 0 ≤ kappa3 * (z x).P i := mul_nonneg hkappa3 hPnn
    rw [hKdef]
    have hdist : (kappa1 + kappa2) * RT = kappa1 * RT + kappa2 * RT := by ring
    rw [hdist]
    linarith [h1, h2, h3]
  exact lt_Theta_of_hasDerivWithinAt_le hTheta hrP1 hK t0 (fun s => (z s).P i)
    (fun s => F_A_P kappa1 kappa2 kappa3 (z s) i) hcont hderiv hbound hf0

end AntiZenoInstantiation

/-! ## Continuation globale malgré les sauts — étape 0.a : pas minimal d'existence locale

Premier sous-morceau de la preuve de continuation `prop:A-non-explosion-flot` : une formule
EXPLICITE pour un quadruplet `(a,r,L,K)` valide dans `IsCaratheodoryPicardLindelof`
(`CaratheodoryPicardLindelof.lean`), donc pour la durée d'existence locale garantie par
`isCaratheodoryPicardLindelof_F_A_bundle` (`VectorFieldBundle.lean`), en fonction seulement d'un
majorant `R` sur la norme de l'état de départ. On fixe le rayon de boule à `a:=1` (n'importe
quelle constante strictement positive conviendrait) et la marge à `r:=1/2`, et on choisit `L`
comme la SOMME des quatre membres de droite de `hLH`,`hLV`,`hLtau`,`hLP` (`norm_F_A_bundle_le`)
évalués en `A:=R+1` : chaque terme étant positif, la somme majore individuellement chacun
d'eux, ce qui vérifie les quatre inégalités sans comparaison de maximum. Le pas d'existence
garanti est alors `stepSize R := 1/(2*boundL R)`, strictement positif dès que `R≥0`. -/

section ContinuationStepSize

/-- Un majorant explicite, fonction de `R:=‖x₀‖`, valide pour la constante `L` de
`IsCaratheodoryPicardLindelof` : la somme des quatre bornes requises par `norm_F_A_bundle_le`
(`hLH`,`hLV`,`hLtau`,`hLP`) évaluées en `A:=R+1`, le rayon de boule `a:=1` étant fixé une fois
pour toutes. -/
noncomputable def boundL (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    (R : ℝ) : ℝ :=
  (R + 1) + ((gamma0 + gamma1 * (R + 1)) * (R + 1) + (R + 1) + |zeta| * Real.sqrt d + umax)
    + (alpha * Real.sqrt d + beta * (R + 1))
    + (kappa1 * (R + 1) + kappa2 * (R + 1) + kappa3 * (R + 1))

theorem boundL_pos (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (humax : 0 ≤ umax) :
    0 < boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
  unfold boundL
  positivity

/-- Le pas de temps d'existence locale garanti à partir d'un état de norme au plus `R` : la moitié
de la marge `r:=1/2` divisée par le majorant `boundL R`, de sorte que `L*Δt ≤ a-r` (la condition
`mul_max_le` de `IsCaratheodoryPicardLindelof`) est satisfaite pour tout `Δt ≤ stepSize R`. -/
noncomputable def stepSize (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    (R : ℝ) : ℝ :=
  1 / (2 * boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R)

theorem stepSize_pos (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (humax : 0 ≤ umax) :
    0 < stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
  unfold stepSize
  have hL := boundL_pos gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R hR
    hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
  have h2L : 0 < 2 * boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
    linarith
  exact div_pos one_pos h2L

/-! ### Étape 0.b : uniformité du pas sur tout un segment

`boundL`/`stepSize` sont évalués en le majorant `R` de `‖x₀‖` À L'INSTANT DE DÉPART du pas de
Picard-Lindelöf local. Pour pouvoir répéter ce pas un nombre FIXE de fois sur tout un segment
`[t0,T]` (sous-étapes 0.d/0.e), il faut un pas UNIFORME sur tout le segment, obtenu ainsi : la
borne de Grönwall `gronwall_Y` (section `MaxOverNodes` ci-dessus) donne un majorant `R_T` de
`Y` valable en tout point de `[t0,T]` dès que l'existence y est acquise jusque-là — c'est le
« pire cas » (le plus grand majorant rencontré sur le segment). Comme `boundL` est croissante en
`R` (chaque terme de la somme l'est, tous les coefficients étant positifs), `stepSize` est
DÉCROISSANTE en `R` : le pas `stepSize R_T` calculé sur ce pire cas reste donc valide (plus
petit, mais toujours strictement positif) en tout point intermédiaire où le majorant réel est
plus petit que `R_T`. -/

theorem boundL_le_boundL (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    {R1 R2 : ℝ} (hR1 : 0 ≤ R1) (hR12 : R1 ≤ R2)
    (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) :
    boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R1
      ≤ boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R2 := by
  have hR2 : 0 ≤ R2 := le_trans hR1 hR12
  unfold boundL
  gcongr

theorem stepSize_le_stepSize (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ)
    (d : ℕ) {R1 R2 : ℝ} (hR1 : 0 ≤ R1) (hR12 : R1 ≤ R2)
    (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) (humax : 0 ≤ umax) :
    stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R2
      ≤ stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R1 := by
  unfold stepSize
  have hL1 := boundL_pos gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R1 hR1
    hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
  have hLle := boundL_le_boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d hR1 hR12
    hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
  have h2L1 : 0 < 2 * boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R1 := by
    linarith
  have h2Lle : 2 * boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R1
      ≤ 2 * boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R2 := by
    linarith
  exact one_div_le_one_div_of_le h2L1 h2Lle

/-! ### Étape 0.c (1/2) : bornes explicites pour la constante de Lipschitz `K`

Pour câbler `boundL`/`stepSize` avec `isCaratheodoryPicardLindelof_F_A_bundle`
(`VectorFieldBundle.lean`), il faut aussi une borne explicite pour la constante de Lipschitz `K`
(les hypothèses `hKH`,`hKV`,`hKtau`,`hKP` de `lipschitz_F_A_bundle_le`) — `boundK` joue pour `K`
le même rôle que `boundL` pour `L` : somme des quatre bornes requises, évaluées en `A:=R+1`. Les
quatre lemmes `boundL_ge_term*`/`boundK_ge_term*` isolent, pour chaque hypothèse `hLH`/`hLV`/…
et `hKH`/`hKV`/…, le fait que le terme correspondant est majoré par la somme complète (les trois
autres termes étant positifs) — c'est exactement ce qu'il faudra invoquer à l'étape suivante pour
vérifier ces huit hypothèses. -/

theorem L_M_nonneg {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ L_M lam := by
  unfold L_M
  positivity

theorem boundL_ge_termH (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (humax : 0 ≤ umax) :
    (R + 1) ≤ boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
  unfold boundL
  have h2 : 0 ≤ (gamma0 + gamma1 * (R + 1)) * (R + 1) + (R + 1) + |zeta| * Real.sqrt d + umax := by
    positivity
  have h3 : 0 ≤ alpha * Real.sqrt d + beta * (R + 1) := by positivity
  have h4 : 0 ≤ kappa1 * (R + 1) + kappa2 * (R + 1) + kappa3 * (R + 1) := by positivity
  linarith

theorem boundL_ge_termV (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (humax : 0 ≤ umax) :
    (gamma0 + gamma1 * (R + 1)) * (R + 1) + (R + 1) + |zeta| * Real.sqrt d + umax
      ≤ boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
  unfold boundL
  have h3 : 0 ≤ alpha * Real.sqrt d + beta * (R + 1) := by positivity
  have h4 : 0 ≤ kappa1 * (R + 1) + kappa2 * (R + 1) + kappa3 * (R + 1) := by positivity
  linarith

theorem boundL_ge_termTau (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (humax : 0 ≤ umax) :
    alpha * Real.sqrt d + beta * (R + 1)
      ≤ boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
  unfold boundL
  have h2 : 0 ≤ (gamma0 + gamma1 * (R + 1)) * (R + 1) + (R + 1) + |zeta| * Real.sqrt d + umax := by
    positivity
  have h4 : 0 ≤ kappa1 * (R + 1) + kappa2 * (R + 1) + kappa3 * (R + 1) := by positivity
  linarith

theorem boundL_ge_termP (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (humax : 0 ≤ umax) :
    kappa1 * (R + 1) + kappa2 * (R + 1) + kappa3 * (R + 1)
      ≤ boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
  unfold boundL
  have h2 : 0 ≤ (gamma0 + gamma1 * (R + 1)) * (R + 1) + (R + 1) + |zeta| * Real.sqrt d + umax := by
    positivity
  have h3 : 0 ≤ alpha * Real.sqrt d + beta * (R + 1) := by positivity
  linarith

/-- Analogue de `boundL` pour la constante de Lipschitz `K` : somme des quatre bornes requises
par `lipschitz_F_A_bundle_le` (`hKH`,`hKV`,`hKtau`,`hKP`), évaluées en `A:=R+1`. -/
noncomputable def boundK (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ) (d : ℕ)
    (R : ℝ) : ℝ :=
  1 + (gamma0 + 2 * gamma1 * (R + 1) + 1 + L_M lam * (R + 1) + |zeta|)
    + (alpha + beta) + (kappa1 + kappa2 + kappa3)

theorem boundK_pos (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) :
    0 < boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R := by
  have hLM : 0 ≤ L_M lam := L_M_nonneg hlam
  unfold boundK
  positivity

theorem boundK_le_boundK (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ) (d : ℕ)
    {R1 R2 : ℝ} (hR1 : 0 ≤ R1) (hR12 : R1 ≤ R2) (hlam : 0 ≤ lam)
    (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) :
    boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R1
      ≤ boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R2 := by
  have hR2 : 0 ≤ R2 := le_trans hR1 hR12
  have hLM : 0 ≤ L_M lam := L_M_nonneg hlam
  unfold boundK
  gcongr

theorem boundK_ge_termH (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) :
    (1 : ℝ) ≤ boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R := by
  have hLM : 0 ≤ L_M lam := L_M_nonneg hlam
  unfold boundK
  have h2 : 0 ≤ gamma0 + 2 * gamma1 * (R + 1) + 1 + L_M lam * (R + 1) + |zeta| := by positivity
  have h3 : 0 ≤ alpha + beta := by linarith
  have h4 : 0 ≤ kappa1 + kappa2 + kappa3 := by linarith
  linarith

theorem boundK_ge_termV (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) :
    gamma0 + 2 * gamma1 * (R + 1) + 1 + L_M lam * (R + 1) + |zeta|
      ≤ boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R := by
  unfold boundK
  have h3 : 0 ≤ alpha + beta := by linarith
  have h4 : 0 ≤ kappa1 + kappa2 + kappa3 := by linarith
  linarith

theorem boundK_ge_termTau (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) :
    alpha + beta ≤ boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R := by
  have hLM : 0 ≤ L_M lam := L_M_nonneg hlam
  unfold boundK
  have h2 : 0 ≤ gamma0 + 2 * gamma1 * (R + 1) + 1 + L_M lam * (R + 1) + |zeta| := by positivity
  have h4 : 0 ≤ kappa1 + kappa2 + kappa3 := by linarith
  linarith

theorem boundK_ge_termP (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) :
    kappa1 + kappa2 + kappa3
      ≤ boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R := by
  have hLM : 0 ≤ L_M lam := L_M_nonneg hlam
  unfold boundK
  have h2 : 0 ≤ gamma0 + 2 * gamma1 * (R + 1) + 1 + L_M lam * (R + 1) + |zeta| := by positivity
  have h3 : 0 ≤ alpha + beta := by linarith
  linarith

/-! ### Étape 0.c (2/2) : existence locale effective pour `F_A_bundle`

Assemble `boundL`/`boundK`/`stepSize` (partie 1/2) avec `isCaratheodoryPicardLindelof_F_A_bundle`
(`VectorFieldBundle.lean`) et `exists_ae_hasDerivWithinAt` (`CaratheodoryPicardLindelof.lean`) :
à partir d'un état `x` de norme au plus `R`, sur `[t0,t0+Δt]` avec `Δt≤stepSize(R)`, il existe une
trajectoire de Carathéodory `γ` avec `γ(t0)=x` satisfaisant p.p. l'équation différentielle de
`F_A_bundle`. On centre la boule sur l'état de départ lui-même (`x₀:=x`), avec une marge `r:=1/2`
(ce qui rend `hx:x∈closedBall x₀ r` trivial via `mem_closedBall_self`) et un rayon `a:=1` (cohérent
avec le choix déjà fait pour `boundL`/`boundK`). -/

theorem exists_local_solution_F_A_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ)
    (u : ℝ → Fin N → InternalVec d) (hu : ∀ i, Measurable (fun t => u t i))
    (hu_umax : ∀ t i, ‖u t i‖ ≤ umax)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) (humax : 0 ≤ umax)
    (t0 : ℝ) (x : StateVec N d) (R : ℝ) (hR : 0 ≤ R) (hxR : ‖x‖ ≤ R)
    (Δt : ℝ) (hΔt0 : 0 ≤ Δt)
    (hΔt : Δt ≤ stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R) :
    ∃ γ : ℝ → StateVec N d, γ t0 = x ∧
      ∀ᵐ t ∂volume.restrict (Icc t0 (t0 + Δt)),
        HasDerivWithinAt γ
          (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ t))
          (Icc t0 (t0 + Δt)) t := by
  have hxnn : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
  have hLpos := boundL_pos gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R hR
    hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
  have hKpos := boundK_pos lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R hR hlam
    hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
  have hLxle := boundL_le_boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d hxnn
    hxR hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
  have hKxle := boundK_le_boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d hxnn hxR
    hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
  set L : ℝ≥0 :=
    Real.toNNReal (boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R)
    with hLdef
  set K : ℝ≥0 :=
    Real.toNNReal (boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R)
    with hKdef
  have hLcoe : (L : ℝ) = boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
    rw [hLdef]; exact Real.coe_toNNReal _ hLpos.le
  have hKcoe : (K : ℝ) = boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R := by
    rw [hKdef]; exact Real.coe_toNNReal _ hKpos.le
  have ha1 : ((1 : ℝ≥0) : ℝ) = 1 := NNReal.coe_one
  have har : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  set t0sub : Set.Icc t0 (t0 + Δt) := ⟨t0, le_refl t0, by linarith⟩ with ht0subdef
  have ht0val : (t0sub : ℝ) = t0 := rfl
  have hcpl : IsCaratheodoryPicardLindelof
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u)
      t0sub x (1 : ℝ≥0) (1 / 2 : ℝ≥0) L K := by
    refine isCaratheodoryPicardLindelof_F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1
      kappa2 kappa3 u hu umax hu_umax t0sub x (1 : ℝ≥0) (1 / 2 : ℝ≥0) L K hlam hgamma0 hgamma1
      halpha hbeta hkappa1 hkappa2 hkappa3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [ha1, hLcoe]
      have h := boundL_ge_termH gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d ‖x‖
        hxnn hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
      linarith
    · rw [ha1, hLcoe]
      have h := boundL_ge_termV gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d ‖x‖
        hxnn hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
      linarith
    · rw [ha1, hLcoe]
      have h := boundL_ge_termTau gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d ‖x‖
        hxnn hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
      linarith
    · rw [ha1, hLcoe]
      have h := boundL_ge_termP gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d ‖x‖
        hxnn hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
      linarith
    · rw [hKcoe]
      have h := boundK_ge_termH lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d ‖x‖
        hxnn hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
      linarith
    · rw [ha1, hKcoe]
      have h := boundK_ge_termV lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d ‖x‖
        hxnn hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
      linarith
    · rw [hKcoe]
      have h := boundK_ge_termTau lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d ‖x‖
        hxnn hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
      linarith
    · rw [hKcoe]
      have h := boundK_ge_termP lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d ‖x‖
        hxnn hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
      linarith
    · rw [ht0val, ha1, har]
      have hrw : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hrw, hLcoe]
      have hmax : max (t0 + Δt - t0) (t0 - t0) = Δt := by
        have h1 : t0 + Δt - t0 = Δt := by ring
        rw [h1, sub_self]
        exact max_eq_left hΔt0
      rw [hmax]
      have hval : boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R
          * stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R = 1 / 2 := by
        unfold stepSize
        have hne : boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R ≠ 0 :=
          ne_of_gt hLpos
        field_simp
      calc boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R * Δt
          ≤ boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R
              * stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R :=
            mul_le_mul_of_nonneg_left hΔt hLpos.le
        _ = 1 / 2 := hval
  obtain ⟨γ, hγt0, hγderiv⟩ :=
    exists_ae_hasDerivWithinAt hcpl (Metric.mem_closedBall_self (NNReal.coe_nonneg _))
  refine ⟨γ, ?_, ?_⟩
  · rw [← ht0val]; exact hγt0
  · exact hγderiv

end ContinuationStepSize

/-! ## Recollement à travers un saut — étape 0.d (1/3) : conversion `ContinuousState → StateVec`

Premier morceau de 0.d : `stateVecToContinuousState` (`VectorFieldBundle.lean`) reconstruit un
`ContinuousState N d` à partir d'un `StateVec N d`, mais aucune conversion n'existe dans l'autre
sens — nécessaire pour repartir, après un saut (qui opère sur `ContinuousState`), vers le monde
`StateVec` où vit `F_A_bundle` et où s'applique `exists_local_solution_F_A_bundle` (étape 0.c).
`continuousStateToStateVec` est l'inverse exact, par construction (mêmes composantes, dans le même
ordre `(H,V,τ,P)`) : les deux lemmes d'aller-retour ci-dessous en sont la confirmation. -/

section HybridConcatenation

/-- Inverse exacte de `stateVecToContinuousState` : reconstitue le 4-uplet `(H,V,τ,P)` à partir
d'un `ContinuousState N d`. -/
noncomputable def continuousStateToStateVec (z : ContinuousState N d) : StateVec N d :=
  (z.H, z.V, z.tau, z.P)

theorem stateVecToContinuousState_continuousStateToStateVec (z : ContinuousState N d) :
    stateVecToContinuousState (continuousStateToStateVec z) = z := by
  unfold stateVecToContinuousState continuousStateToStateVec
  rfl

theorem continuousStateToStateVec_stateVecToContinuousState (w : StateVec N d) :
    continuousStateToStateVec (stateVecToContinuousState w) = w := by
  unfold stateVecToContinuousState continuousStateToStateVec
  rfl

/-! ### Étape 0.d (2/3) : opérateur de saut complet

`jumpStep` (met à jour `P`) et `jumpStepV` (met à jour `V`) redérivent chacun indépendamment le
nœud seuil `jumpNode z Θ h` à partir de l'état `z` *avant* saut — les composer directement
(`jumpStepV ∘ jumpStep` ou l'inverse) serait donc incorrect : après `jumpStep`, la pression du
nœud sauté vaut `r_PΘ≠Θ` (si `r_P<1`), donc `jumpStepV` appliqué au résultat ne retrouverait plus
le même nœud seuil (ou aucun). `fullJumpStep` applique les deux mises à jour SIMULTANÉMENT à
partir du même `z`, exactement comme le .tex (`H^+=H^-`, `V_{i^\ast}^+=r_VV_{i^\ast}^-`,
`P_{i^\ast}^+=r_P\Theta`). Les lemmes `fullJumpStep_H`/`_tau`/`_V_eq_jumpStepV_V`/
`_P_eq_jumpStep_P` relient l'opérateur combiné à `jumpStep`/`jumpStepV` déjà établis, ce qui
permet de réutiliser tels quels tous les lemmes déjà prouvés sur chacun (dont, plus bas,
`stateY_jumpStepV_le` pour la non-augmentation de `Y`). -/

/-- **Saut complet** : `H`,`τ` inchangés, `V` et `P` mis à jour simultanément au nœud seuil,
déterminé une seule fois à partir de l'état `z` avant saut. -/
noncomputable def fullJumpStep (z : ContinuousState N d) (Θ rP rV : ℝ) : ContinuousState N d :=
  if h : ∃ i, z.P i = Θ then
    { z with
      V := fun i => if i = jumpNode z Θ h then rV • z.V i else z.V i
      P := fun i => if i = jumpNode z Θ h then rP * Θ else z.P i }
  else z

theorem fullJumpStep_H (z : ContinuousState N d) (Θ rP rV : ℝ) :
    (fullJumpStep z Θ rP rV).H = z.H := by
  unfold fullJumpStep
  by_cases h : ∃ i, z.P i = Θ
  · rw [dif_pos h]
  · rw [dif_neg h]

theorem fullJumpStep_tau (z : ContinuousState N d) (Θ rP rV : ℝ) :
    (fullJumpStep z Θ rP rV).tau = z.tau := by
  unfold fullJumpStep
  by_cases h : ∃ i, z.P i = Θ
  · rw [dif_pos h]
  · rw [dif_neg h]

theorem fullJumpStep_V_eq_jumpStepV_V (z : ContinuousState N d) (Θ rP rV : ℝ) :
    (fullJumpStep z Θ rP rV).V = (jumpStepV z Θ rV).V := by
  unfold fullJumpStep jumpStepV
  by_cases h : ∃ i, z.P i = Θ
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h]

theorem fullJumpStep_P_eq_jumpStep_P (z : ContinuousState N d) (Θ rP rV : ℝ) :
    (fullJumpStep z Θ rP rV).P = (jumpStep z Θ rP).P := by
  unfold fullJumpStep jumpStep
  by_cases h : ∃ i, z.P i = Θ
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h]

/-- `H` de `jumpStepV` est inchangé, sans hypothèse (contrairement à `jumpStepV_H`, qui en exige
une pour un usage ponctuel ailleurs) : les deux branches du `dite` laissent `H` intact. -/
theorem jumpStepV_H' (z : ContinuousState N d) (Θ rV : ℝ) :
    (jumpStepV z Θ rV).H = z.H := by
  unfold jumpStepV
  by_cases h : ∃ i, z.P i = Θ
  · rw [dif_pos h]
  · rw [dif_neg h]

variable [NeZero N]

/-- `stateY` ne dépend que de `H` et `V`, identiques (à `jumpStepV` près) entre `fullJumpStep` et
`jumpStepV` : les deux opérateurs ont donc la même valeur de `Y`. -/
theorem stateY_fullJumpStep_eq_stateY_jumpStepV (z : ContinuousState N d) (Θ rP rV : ℝ) :
    stateY (fullJumpStep z Θ rP rV) = stateY (jumpStepV z Θ rV) := by
  unfold stateY
  rw [fullJumpStep_H, fullJumpStep_V_eq_jumpStepV_V, jumpStepV_H']

/-- **Le saut complet ne peut pas augmenter `Y`.** Traduction directe de `stateY_jumpStepV_le`
via `stateY_fullJumpStep_eq_stateY_jumpStepV` — aucune nouvelle estimation à refaire. -/
theorem stateY_fullJumpStep_le (z : ContinuousState N d) (Θ rP rV : ℝ) (h : ∃ i, z.P i = Θ)
    (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1) :
    stateY (fullJumpStep z Θ rP rV) ≤ stateY z := by
  rw [stateY_fullJumpStep_eq_stateY_jumpStepV]
  exact stateY_jumpStepV_le z Θ rV h hrV0 hrV1

/-! ### Étape 0.d (3/3) : recollement à travers un saut

Dernier morceau de 0.d : après un saut (`fullJumpStep`, pièce 2/3) et le recâblage du graphe
(`rewiredGraph`, déjà établi), on peut réinvoquer l'existence locale effective
(`exists_local_solution_F_A_bundle`, étape 0.c) à partir du nouvel état et du nouveau graphe —
c'est tout le contenu de « recoller » : aucune nouvelle analyse, seulement le bon câblage
`ContinuousState`/`StateVec`/graphe. Le majorant `R'` de l'état après saut est pris en HYPOTHÈSE
(`hx1'`) plutôt que dérivé ici : le dériver (en combinant `Y`, et les bornes sur `τ`,`P`
mentionnées dans « Variation de la constante ») est une pièce séparée, plus proche de l'étape
0.e. -/

omit [NeZero N] in
/-- **Continuation après un saut.** À partir d'un état `x1` juste avant un saut au seuil `Θ`, si
l'état obtenu après le saut complet (`fullJumpStep`, ramené en `StateVec` via
`continuousStateToStateVec`) est de norme au plus `R'`, alors il existe une trajectoire de
Carathéodory sur `[t1,t1+Δt]` (avec `Δt≤stepSize(R')`) pour le graphe recâblé, partant de cet état
post-saut. Corollaire direct de `exists_local_solution_F_A_bundle`, appliqué au nouvel état et au
nouveau graphe. -/
theorem exists_post_jump_solution_F_A_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ)
    (u : ℝ → Fin N → InternalVec d) (hu : ∀ i, Measurable (fun t => u t i))
    (hu_umax : ∀ t i, ‖u t i‖ ≤ umax)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) (humax : 0 ≤ umax)
    (t1 : ℝ) (x1 : StateVec N d) (Θ rP rV : ℝ)
    (h : ∃ i, (stateVecToContinuousState x1).P i = Θ)
    (R' : ℝ) (hR' : 0 ≤ R')
    (hx1' : ‖continuousStateToStateVec
      (fullJumpStep (stateVecToContinuousState x1) Θ rP rV)‖ ≤ R')
    (Δt : ℝ) (hΔt0 : 0 ≤ Δt)
    (hΔt : Δt ≤ stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R') :
    ∃ γ : ℝ → StateVec N d,
      γ t1 = continuousStateToStateVec
        (fullJumpStep (stateVecToContinuousState x1) Θ rP rV) ∧
      ∀ᵐ t ∂volume.restrict (Icc t1 (t1 + Δt)),
        HasDerivWithinAt γ
          (F_A_bundle
            (rewiredGraph G (stateVecToContinuousState x1)
              (jumpNode (stateVecToContinuousState x1) Θ h))
            lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ t))
          (Icc t1 (t1 + Δt)) t :=
  exists_local_solution_F_A_bundle
    (rewiredGraph G (stateVecToContinuousState x1)
      (jumpNode (stateVecToContinuousState x1) Θ h))
    lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u hu hu_umax
    hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
    t1 (continuousStateToStateVec (fullJumpStep (stateVecToContinuousState x1) Θ rP rV))
    R' hR' hx1' Δt hΔt0 hΔt

end HybridConcatenation

/-! ## Exécution hybride : structure et prédicats de validité

Formalise `annexe-existence-hybride` (`IWS_ANNEXE_A.tex`) et le formalisme en temps hybride
`(t,j)` explicite de `IWS_PART_I.tex` (notation `Y(t,j)`, citant Goebel–Sanfelice–Teel,
`\cite{goebel2012hybrid}`). Même principe que `ContinuousState`/`ContinuousState.Admissible`
(`IWS/Core/State.lean`) : `HybridExecution` est une structure MINIMALE de pure comptabilité
(temps de segment, graphes, morceaux continus, équations de raccord aux points de base), séparée
des prédicats (`IsFlowSegment`, `IsEnabledJump`, `IsFinalFlow`, `IsMaximalExecution`,
`IsNonZeno`) qui énoncent ce qui fait d'un tel objet une exécution VALIDE de la sémantique IWS —
plutôt qu'un seul type géant portant toute la sémantique, difficile à manipuler ensuite.

`segStart : ℕ → ℝ` indexe les points hybrides `(segStart j, j)` : `j` compte les INDICES
hybrides, pas seulement les segments de flot à progression stricte — `segStart_mono` n'est donc
QUE `Monotone`, pas `StrictMono`, pour permettre à plusieurs indices consécutifs de partager le
même `segStart` lors d'une cascade de sauts simultanés au même temps physique
(`(t,j)→(t,j+1)→(t,j+2)`, cf. la borne `≤N` déjà établie,
`thresholdSet_cascadeState_eq_empty_of_le_N`). `IsInstantStep`/`IsGenuineFlowStep` nomment
explicitement cette distinction, pour ne pas s'appuyer silencieusement sur la vacuité de
`IsFlowSegment` sur un intervalle vide.

`IsMaximalExecution` ne dit RIEN sur l'absence de Zénon : `HasInfiniteJumps` autorise aussi bien
`segStart j → +∞` qu'une accumulation `segStart j ↑ T` bornée. `IsNonZeno` porte tout le contenu
mathématique de `prop:A-absence-zenon`, à établir séparément (via
`card_le_one_add_div_of_pairwise_sep` et `P_lt_Theta_on_delay_window` ci-dessus, sous les
hypothèses `r_P<1` et trajectoire bornée) plutôt que d'être imposé par construction — sans quoi
le futur théorème « pas de Zénon » deviendrait partiellement tautologique. -/

section HybridExecution

/-- **Exécution hybride** (comptabilité pure, sans contrainte de validité — cf. les prédicats
`IsFlowSegment`/`IsEnabledJump`/`IsFinalFlow`/`IsMaximalExecution`/`IsNonZeno` ci-dessous).
`segStart j` est le temps physique du `j`-ième point hybride `(segStart j, j)` ; `graph j` le
graphe en vigueur sur le segment `j` ; `state j` la trajectoire continue du segment `j` (définie
sur tout `ℝ` par commodité technique — seule sa restriction à `[segStart j, segStart (j+1)]` a un
sens ; compromis technique délibéré, cf. la discussion en tête de section — l'alternative
dépendante `∀ j, Icc (segStart j) (segStart (j+1)) → StateVec N d` serait conceptuellement plus
propre mais nettement plus pénible pour les dérivées et les intégrales). -/
structure HybridExecution (G0 : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (Theta rP rV : ℝ) (t0 : ℝ) (x0 : StateVec N d) where
  segStart : ℕ → ℝ
  segStart_zero : segStart 0 = t0
  segStart_mono : Monotone segStart
  graph : ℕ → Graph N
  graph_zero : graph 0 = G0
  state : ℕ → ℝ → StateVec N d
  state_zero_t0 : state 0 t0 = x0

/-- Le garde de saut est actif en un état : au moins un nœud est au seuil `Θ`. On passe par
`stateVecToContinuousState` plutôt que par un accès direct `w.2.2.2 i = Theta` — cohérent avec le
reste du fichier, qui manipule `ContinuousState` dès qu'il s'agit de sémantique, et `StateVec`
seulement pour porter les instances requises par Carathéodory. -/
def GuardActive (w : StateVec N d) (Theta : ℝ) : Prop :=
  ∃ i, (stateVecToContinuousState w).P i = Theta

variable {G0 : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV : ℝ} {t0 : ℝ} {x0 : StateVec N d}

/-- `j` est un maillon de cascade : le temps physique ne progresse pas entre `j` et `j+1` (saut
instantané, cf. la discussion sur `segStart_mono` en tête de section). -/
def IsInstantStep
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) (j : ℕ) : Prop :=
  e.segStart j = e.segStart (j + 1)

/-- `j` est un véritable segment de flot : le temps physique progresse strictement entre `j` et
`j+1`. -/
def IsGenuineFlowStep
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) (j : ℕ) : Prop :=
  e.segStart j < e.segStart (j + 1)

/-- **`j` est un segment de flot valide** : `state j` satisfait l'équation différentielle
`F_A_bundle` (relative au graphe `graph j`) presque partout sur `[segStart j, segStart (j+1)]`,
et le garde n'est actif nulle part sur l'INTÉRIEUR `[segStart j, segStart (j+1))` — ce qui force
`segStart (j+1)` à être le PREMIER instant de franchissement du seuil après `segStart j`, pas un
temps de saut arbitraire déclaré a posteriori. Sur un maillon de cascade (`IsInstantStep`), les
trois conjonctions sont vacuously true (intervalle vide/singleton de mesure nulle) : aucune
contrainte réelle n'y est donc imposée — c'est `IsEnabledJump` ci-dessous qui porte tout le
contenu d'un maillon de cascade.

Renforcé, au-delà de la seule dérivée p.p., par la continuité de `H_i`,`V_i`,`P_i` et l'équation
intégrale de Volterra pour `P_i` sur `[segStart j, segStart (j+1)]` — fidèle à ce que fournit
RÉELLEMENT une solution locale de Carathéodory : le point fixe construit par
`exists_eq_forall_mem_Icc_eq_caratheodoryPicard` (`CaratheodoryPicardLindelof.lean`) est
LIPSCHITZIEN (donc continu) et satisfait l'équation intégrale EN TOUT POINT, pas seulement p.p.
— la forme p.p. ci-dessus n'en est qu'une conséquence affaiblie, insuffisante pour
`P_lt_Theta_on_delay_window` (délai anti-Zénon), qui a besoin de la dérivée de `P_i` en tout
point du segment. Restreint à `H_i,V_i,P_i` (pas `tau_i`, absent de l'argument anti-Zénon). -/
def IsFlowSegment
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) (j : ℕ) : Prop :=
  (∀ᵐ t ∂volume.restrict (Icc (e.segStart j) (e.segStart (j + 1))),
    HasDerivWithinAt (e.state j)
      (F_A_bundle (e.graph j) lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t
        (e.state j t))
      (Icc (e.segStart j) (e.segStart (j + 1))) t)
  ∧ (∀ t ∈ Ico (e.segStart j) (e.segStart (j + 1)), ¬ GuardActive (e.state j t) Theta)
  ∧ ∀ i : Fin N,
      ContinuousOn (fun s => (stateVecToContinuousState (e.state j s)).H i)
        (Icc (e.segStart j) (e.segStart (j + 1)))
    ∧ ContinuousOn (fun s => (stateVecToContinuousState (e.state j s)).V i)
        (Icc (e.segStart j) (e.segStart (j + 1)))
    ∧ ContinuousOn (fun s => (stateVecToContinuousState (e.state j s)).P i)
        (Icc (e.segStart j) (e.segStart (j + 1)))
    ∧ ∀ t ∈ Icc (e.segStart j) (e.segStart (j + 1)),
        (stateVecToContinuousState (e.state j t)).P i
          = (stateVecToContinuousState (e.state j (e.segStart j))).P i
            + ∫ s in (e.segStart j)..t,
                F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (e.state j s)) i

/-- **`j` déclenche un saut valide** : à `t = segStart (j+1)`, le garde est actif (`h`), et le
graphe/l'état du segment suivant sont exactement `rewiredGraph`/`fullJumpStep` appliqués à l'état
`state j` en cet instant — fidèle à `exists_post_jump_solution_F_A_bundle`
(`section HybridConcatenation` ci-dessus), qui fournit la continuation locale à partir de ces
mêmes deux quantités. -/
def IsEnabledJump
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) (j : ℕ) : Prop :=
  ∃ h : GuardActive (e.state j (e.segStart (j + 1))) Theta,
    e.graph (j + 1) = rewiredGraph (e.graph j)
      (stateVecToContinuousState (e.state j (e.segStart (j + 1))))
      (jumpNode (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta h)
    ∧ e.state (j + 1) (e.segStart (j + 1)) = continuousStateToStateVec
        (fullJumpStep (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta rP rV)

/-- **`j` est le dernier segment, un flot final non borné** : `state j` satisfait `F_A_bundle`
presque partout sur `[segStart j, +∞)`, et le garde n'est plus jamais actif au-delà de
`segStart j`. -/
def IsFinalFlow
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) (j : ℕ) : Prop :=
  (∀ᵐ t ∂volume.restrict (Ici (e.segStart j)),
    HasDerivWithinAt (e.state j)
      (F_A_bundle (e.graph j) lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t
        (e.state j t))
      (Ici (e.segStart j)) t)
  ∧ ∀ t ≥ e.segStart j, ¬ GuardActive (e.state j t) Theta

/-- Une infinité de segments : à chaque indice, un vrai segment de flot suivi d'un saut activé.
Ne dit RIEN sur l'accumulation ou non des temps de saut, cf. `IsNonZeno`. -/
def HasInfiniteJumps
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) : Prop :=
  ∀ j, IsFlowSegment e j ∧ IsEnabledJump e j

/-- Un nombre fini de segments : après un dernier indice `j0`, l'exécution se prolonge en un flot
final qui ne réactive jamais le garde. -/
def HasFiniteJumps
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) : Prop :=
  ∃ j0, (∀ j < j0, IsFlowSegment e j ∧ IsEnabledJump e j) ∧ IsFinalFlow e j0

/-- **Exécution maximale** : elle ne s'arrête pas artificiellement avant l'horizon de définition
— soit elle continue indéfiniment à alterner flot et saut, soit elle se termine par un flot final
non borné. Ne présuppose PAS l'absence de Zénon, cf. `IsNonZeno`. -/
def IsMaximalExecution
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) : Prop :=
  HasInfiniteJumps e ∨ HasFiniteJumps e

/-- **Absence de Zénon** : les temps de segment ne s'accumulent jamais — `segStart` n'est majorée
par aucun `T`, l'exécution couvre donc tout le temps futur. Contenu mathématique de
`prop:A-absence-zenon`, à établir séparément sous les hypothèses `r_P<1` et trajectoire bornée,
plutôt qu'imposé par construction dans `IsMaximalExecution` (cf. la discussion en tête de
section). -/
def IsNonZeno
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) : Prop :=
  ∀ T : ℝ, ∃ j : ℕ, T < e.segStart j

end HybridExecution

/-! ## Longueur d'une cascade d'exécution hybride

Chaînon manquant entre `HybridExecution` et l'ingrédient combinatoire pur déjà établi
(`thresholdSet_cascadeState_eq_empty_of_le_N`, section `SimultaneousEvents`) : ce dernier porte
sur l'itération pure de `jumpStep` (qui ne modifie que `P`), tandis qu'un maillon de cascade
d'`HybridExecution` (`IsInstantStep`, `segStart` constant) avance via `fullJumpStep` (qui modifie
aussi `V`). Les deux coïncident sur la composante `P` — donc sur `thresholdSet`, qui n'en dépend
que — via `fullJumpStep_P_eq_jumpStep_P`, déjà prouvé. On en déduit qu'une cascade
d'`HybridExecution` ne peut pas non plus dépasser `N` sauts, exactement comme `cascadeState`
(`annexe-existence-evenements-simultanes`). -/

section HybridCascadeBound

variable {G0 : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV : ℝ} {t0 : ℝ} {x0 : StateVec N d}
  (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
    t0 x0)
  (j : ℕ)

/-- **Le long d'un maillon de cascade, le cardinal de `thresholdSet` décroît comme pour
`cascadeState`.** Chaque pas activé (`IsEnabledJump`) fait strictement diminuer le nombre de
nœuds au seuil, exactement comme `card_thresholdSet_cascadeState_le` pour l'itération pure de
`jumpStep` — via `fullJumpStep_P_eq_jumpStep_P`, qui identifie les deux sur la composante `P`. -/
theorem card_thresholdSet_hybridCascade_le
    (hTheta : 0 < Theta) (hrP1 : rP < 1) (K : ℕ)
    (hinstant : ∀ m ≤ K, e.segStart (j + m) = e.segStart j)
    (hjump : ∀ m < K, IsEnabledJump e (j + m)) :
    ∀ k ≤ K,
      (thresholdSet (stateVecToContinuousState (e.state (j + k) (e.segStart j))) Theta).card
        ≤ (thresholdSet (stateVecToContinuousState (e.state j (e.segStart j))) Theta).card - k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ n ih =>
    intro hk
    show (thresholdSet (stateVecToContinuousState (e.state (j + n + 1) (e.segStart j))) Theta).card
        ≤ (thresholdSet (stateVecToContinuousState (e.state j (e.segStart j))) Theta).card
          - (n + 1)
    have hnK : n < K := hk
    have hnleK : n ≤ K := by omega
    obtain ⟨h, -, hstate⟩ := hjump n hnK
    have hts1 : e.segStart (j + n + 1) = e.segStart j := hinstant (n + 1) hk
    rw [hts1] at h hstate
    have hstateP : (stateVecToContinuousState (e.state (j + n + 1) (e.segStart j))).P
        = (jumpStep (stateVecToContinuousState (e.state (j + n) (e.segStart j))) Theta rP).P := by
      rw [hstate, stateVecToContinuousState_continuousStateToStateVec]
      apply fullJumpStep_P_eq_jumpStep_P
    have hts_eq : thresholdSet (stateVecToContinuousState (e.state (j + n + 1) (e.segStart j)))
        Theta = thresholdSet
          (jumpStep (stateVecToContinuousState (e.state (j + n) (e.segStart j))) Theta rP)
          Theta := by
      apply Finset.ext
      intro i
      rw [mem_thresholdSet, mem_thresholdSet, hstateP]
    rw [hts_eq, card_thresholdSet_jumpStep hTheta hrP1
      (stateVecToContinuousState (e.state (j + n) (e.segStart j))) h]
    have hih := ih hnleK
    omega

/-- **Une cascade d'exécution hybride (`segStart` constant) comporte au plus `N` sauts activés**
(`annexe-existence-evenements-simultanes`, transposé à `HybridExecution`). Si `N+1` sauts activés
consécutifs partageaient tous le même temps physique, `thresholdSet` serait vide après `N` pas
(`card_thresholdSet_hybridCascade_le` + `card_thresholdSet_le`), contredisant l'activation du
`(N+1)`-ième. -/
theorem false_of_hybridCascade_length_gt_N
    (hTheta : 0 < Theta) (hrP1 : rP < 1)
    (hinstant : ∀ m ≤ N + 1, e.segStart (j + m) = e.segStart j)
    (hjump : ∀ m ≤ N, IsEnabledJump e (j + m)) :
    False := by
  have hcard := card_thresholdSet_hybridCascade_le e j hTheta hrP1 (N + 1) hinstant
    (fun m hm => hjump m (by omega)) N (by omega)
  have hcardj : (thresholdSet (stateVecToContinuousState (e.state j (e.segStart j))) Theta).card
      ≤ N := card_thresholdSet_le _ Theta
  have hcardeq0 : (thresholdSet (stateVecToContinuousState (e.state (j + N) (e.segStart j)))
      Theta).card = 0 := by omega
  have hempty := Finset.card_eq_zero.mp hcardeq0
  obtain ⟨h, -, -⟩ := hjump N (by omega)
  have hts1 : e.segStart (j + N + 1) = e.segStart j := hinstant (N + 1) (by omega)
  rw [hts1] at h
  have hnonempty := (thresholdSet_nonempty_iff
    (stateVecToContinuousState (e.state (j + N) (e.segStart j))) Theta).mpr h
  rw [hempty] at hnonempty
  simp at hnonempty

/-- **Le seuil ne peut que rétrécir le long d'un maillon de cascade** (aucun nouvel indice n'y
entre sans écoulement du temps physique, `annexe-existence-evenements-simultanes`) : si
`k≤K`, tout nœud encore au seuil à l'étape `k` y était déjà à l'étape `0`. Même induction que
`card_thresholdSet_hybridCascade_le`, en suivant `⊆` plutôt que le cardinal — sert de pont
indices/temps pour l'assemblage final de `prop:A-absence-zenon`. -/
theorem thresholdSet_hybridCascade_subset
    (hTheta : 0 < Theta) (hrP1 : rP < 1) (K : ℕ)
    (hinstant : ∀ m ≤ K, e.segStart (j + m) = e.segStart j)
    (hjump : ∀ m < K, IsEnabledJump e (j + m)) :
    ∀ k, k ≤ K →
      thresholdSet (stateVecToContinuousState (e.state (j + k) (e.segStart j))) Theta
        ⊆ thresholdSet (stateVecToContinuousState (e.state j (e.segStart j))) Theta := by
  intro k
  induction k with
  | zero => intro _; exact Finset.Subset.refl _
  | succ n ih =>
    intro hk
    show thresholdSet (stateVecToContinuousState (e.state (j + n + 1) (e.segStart j))) Theta
        ⊆ thresholdSet (stateVecToContinuousState (e.state j (e.segStart j))) Theta
    have hnK : n < K := hk
    have hnleK : n ≤ K := by omega
    obtain ⟨h, -, hstate⟩ := hjump n hnK
    have hts1 : e.segStart (j + n + 1) = e.segStart j := hinstant (n + 1) hk
    rw [hts1] at h hstate
    have hstateP : (stateVecToContinuousState (e.state (j + n + 1) (e.segStart j))).P
        = (jumpStep (stateVecToContinuousState (e.state (j + n) (e.segStart j))) Theta rP).P := by
      rw [hstate, stateVecToContinuousState_continuousStateToStateVec]
      apply fullJumpStep_P_eq_jumpStep_P
    have hts_eq : thresholdSet (stateVecToContinuousState (e.state (j + n + 1) (e.segStart j)))
        Theta = thresholdSet
          (jumpStep (stateVecToContinuousState (e.state (j + n) (e.segStart j))) Theta rP)
          Theta := by
      apply Finset.ext
      intro i
      rw [mem_thresholdSet, mem_thresholdSet, hstateP]
    rw [hts_eq, thresholdSet_jumpStep hTheta hrP1
      (stateVecToContinuousState (e.state (j + n) (e.segStart j))) h]
    exact (Finset.erase_subset _ _).trans (ih hnleK)

/-- **Le nœud sélectionné à l'étape `j`** d'une exécution à sauts infinis (`HasInfiniteJumps`
donne le témoin de garde actif à CHAQUE étape, sans condition). -/
noncomputable def nodeAt (hinf : HasInfiniteJumps e) (j : ℕ) : Fin N :=
  jumpNode (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta (hinf j).2.choose

theorem mem_thresholdSet_nodeAt (hinf : HasInfiniteJumps e) (j : ℕ) :
    nodeAt e hinf j
      ∈ thresholdSet (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta :=
  jumpNode_mem_thresholdSet _ Theta (hinf j).2.choose

/-- **Le nœud sélectionné sort du seuil dès son propre saut** : traduction de `thresholdSet_
jumpStep` (déjà prouvé) via le pont `fullJumpStep`/`jumpStep` sur `P`, exactement comme dans
`thresholdSet_hybridCascade_subset`. -/
theorem notMem_thresholdSet_succ_nodeAt
    (hTheta : 0 < Theta) (hrP1 : rP < 1) (hinf : HasInfiniteJumps e) (j : ℕ) :
    nodeAt e hinf j
      ∉ thresholdSet (stateVecToContinuousState (e.state (j + 1) (e.segStart (j + 1)))) Theta := by
  have hstate := ((hinf j).2.choose_spec).2
  have hstateP : (stateVecToContinuousState (e.state (j + 1) (e.segStart (j + 1)))).P
      = (jumpStep (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta rP).P := by
    rw [hstate, stateVecToContinuousState_continuousStateToStateVec]
    apply fullJumpStep_P_eq_jumpStep_P
  have hts_eq : thresholdSet (stateVecToContinuousState (e.state (j + 1) (e.segStart (j + 1))))
      Theta = thresholdSet
        (jumpStep (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta rP)
        Theta := by
    apply Finset.ext
    intro x
    rw [mem_thresholdSet, mem_thresholdSet, hstateP]
  rw [hts_eq, thresholdSet_jumpStep hTheta hrP1
    (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) (hinf j).2.choose]
  exact Finset.notMem_erase _ _

/-- **Au sein d'une exécution à sauts infinis, un nœud ne peut sauter deux fois au même temps
physique.** Combine `thresholdSet_hybridCascade_subset` (le seuil ne fait que rétrécir entre deux
indices partageant le même temps, via la monotonie de `segStart`) avec
`notMem_thresholdSet_succ_nodeAt` (un nœud sort du seuil dès son propre saut) : le pont
indices/temps nécessaire pour transformer « au plus `1+T/δ_T` TEMPS de saut par nœud » en
« au plus `1+T/δ_T` INDICES de saut par nœud », dans l'assemblage final de
`prop:A-absence-zenon`. -/
theorem nodeAt_injOn_of_segStart_succ_eq
    (hTheta : 0 < Theta) (hrP1 : rP < 1) (hinf : HasInfiniteJumps e) (j' : ℕ)
    (heq : e.segStart (j + 1) = e.segStart (j' + 1))
    (hnode : nodeAt e hinf j = nodeAt e hinf j') :
    j = j' := by
  rcases lt_trichotomy j j' with hlt | heqjj' | hgt
  · exfalso
    have hconst : ∀ m, j + 1 ≤ m → m ≤ j' + 1 → e.segStart m = e.segStart (j + 1) := by
      intro m hm1 hm2
      have h1 : e.segStart (j + 1) ≤ e.segStart m := e.segStart_mono hm1
      have h2 : e.segStart m ≤ e.segStart (j' + 1) := e.segStart_mono hm2
      linarith [heq]
    have hinstant : ∀ m ≤ j' - (j + 1), e.segStart (j + 1 + m) = e.segStart (j + 1) := by
      intro m hm
      apply hconst
      · omega
      · omega
    have hjump : ∀ m < j' - (j + 1), IsEnabledJump e (j + 1 + m) := fun m _ => (hinf (j+1+m)).2
    have hsub := thresholdSet_hybridCascade_subset e (j + 1) hTheta hrP1 (j' - (j + 1))
      hinstant hjump (j' - (j + 1)) (le_refl _)
    have hidx : j + 1 + (j' - (j + 1)) = j' := by omega
    rw [hidx] at hsub
    have hmemj' : nodeAt e hinf j'
        ∈ thresholdSet (stateVecToContinuousState (e.state j' (e.segStart (j + 1)))) Theta := by
      have := mem_thresholdSet_nodeAt e hinf j'
      rwa [← heq] at this
    have hmemj1 : nodeAt e hinf j'
        ∈ thresholdSet (stateVecToContinuousState (e.state (j + 1) (e.segStart (j + 1)))) Theta :=
      hsub hmemj'
    rw [← hnode] at hmemj1
    exact notMem_thresholdSet_succ_nodeAt e hTheta hrP1 hinf j hmemj1
  · exact heqjj'
  · exfalso
    have hconst : ∀ m, j' + 1 ≤ m → m ≤ j + 1 → e.segStart m = e.segStart (j' + 1) := by
      intro m hm1 hm2
      have h1 : e.segStart (j' + 1) ≤ e.segStart m := e.segStart_mono hm1
      have h2 : e.segStart m ≤ e.segStart (j + 1) := e.segStart_mono hm2
      linarith [heq]
    have hinstant : ∀ m ≤ j - (j' + 1), e.segStart (j' + 1 + m) = e.segStart (j' + 1) := by
      intro m hm
      apply hconst
      · omega
      · omega
    have hjump : ∀ m < j - (j' + 1), IsEnabledJump e (j' + 1 + m) := fun m _ => (hinf (j'+1+m)).2
    have hsub := thresholdSet_hybridCascade_subset e (j' + 1) hTheta hrP1 (j - (j' + 1))
      hinstant hjump (j - (j' + 1)) (le_refl _)
    have hidx : j' + 1 + (j - (j' + 1)) = j := by omega
    rw [hidx] at hsub
    have hmemj : nodeAt e hinf j
        ∈ thresholdSet (stateVecToContinuousState (e.state j (e.segStart (j' + 1)))) Theta := by
      have := mem_thresholdSet_nodeAt e hinf j
      rwa [heq] at this
    have hmemj'1 : nodeAt e hinf j
        ∈ thresholdSet (stateVecToContinuousState (e.state (j' + 1) (e.segStart (j' + 1))))
          Theta := hsub hmemj
    rw [hnode] at hmemj'1
    exact notMem_thresholdSet_succ_nodeAt e hTheta hrP1 hinf j' hmemj'1

end HybridCascadeBound

/-! ## Continuité de `P_i` à travers le Kairos d'un autre nœud

Dernier ingrédient avant l'assemblage du délai anti-Zénon (`P_lt_Theta_on_delay_window`) sur une
`HybridExecution` : la fenêtre de délai `[t_*,t_*+δ)` peut chevaucher plusieurs maillons `j→j+1`
si un AUTRE nœud franchit le seuil entre-temps. Comme `fullJumpStep` laisse `P` inchangée pour tout
nœud différent du nœud sélectionné (`jumpStep_P_eq_self`, `fullJumpStep_P_eq_jumpStep_P`), `P_i`
ne « voit » pas ces sauts d'autres nœuds : elle reste continue à travers eux. Ce recollement porte
uniquement sur `P_i` (pas `H_i`,`V_i` : `fullJumpStep_H` montre que `H` n'est JAMAIS modifiée par
un saut, quel que soit le nœud). -/

section AntiZenoGluing

variable {G0 : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV : ℝ} {t0 : ℝ} {x0 : StateVec N d}
  (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
    t0 x0)
  (j : ℕ)

/-- **`P_i` continue à travers un maillon `j→j+1` si `i` n'est pas le nœud sauteur.** Quand
`IsEnabledJump e j` est réalisé et que `i` diffère du nœud sélectionné à cette étape, la pression
de `i` à la fin du segment `j` et au début du segment `j+1` coïncide. -/
theorem state_succ_P_eq_of_isEnabledJump_of_ne_jumpNode
    (hjump : IsEnabledJump e j) (i : Fin N)
    (hi : i ≠ jumpNode (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta
      hjump.choose) :
    (stateVecToContinuousState (e.state (j + 1) (e.segStart (j + 1)))).P i
      = (stateVecToContinuousState (e.state j (e.segStart (j + 1)))).P i := by
  obtain ⟨h, _, hstate⟩ := hjump
  rw [hstate, stateVecToContinuousState_continuousStateToStateVec]
  have hP := congrFun (fullJumpStep_P_eq_jumpStep_P
    (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta rP rV) i
  rw [hP]
  exact jumpStep_P_eq_self (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta rP
    h i hi

/-- **Recollement du saut.** Si `P_i` est STRICTEMENT sous `Θ` juste avant le maillon `m→m+1`,
alors `i` n'est pas le nœud sélectionné à cette étape (sinon `GuardActive`/`mem_thresholdSet`
donneraient `P_i=Θ`, contredisant la stricte inégalité) — donc `P_i` continue inchangée
(`state_succ_P_eq_of_isEnabledJump_of_ne_jumpNode`) et hérite de toute majoration déjà acquise
juste avant le saut. Ingrédient central du recollement multi-segments : ne suppose JAMAIS que `i`
n'est pas le nœud sauteur, le déduit à chaque étape de la majoration déjà en main. -/
theorem carry_P_bound_across_step
    (hinf : HasInfiniteJumps e) (m : ℕ) (i : Fin N) (V : ℝ)
    (hstrict : (stateVecToContinuousState (e.state m (e.segStart (m + 1)))).P i < Theta)
    (hle : (stateVecToContinuousState (e.state m (e.segStart (m + 1)))).P i ≤ V) :
    (stateVecToContinuousState (e.state (m + 1) (e.segStart (m + 1)))).P i ≤ V := by
  have hjump : IsEnabledJump e m := (hinf m).2
  have hne : i ≠ jumpNode (stateVecToContinuousState (e.state m (e.segStart (m + 1)))) Theta
      hjump.choose := by
    intro heq
    have hmem := jumpNode_mem_thresholdSet
      (stateVecToContinuousState (e.state m (e.segStart (m + 1)))) Theta hjump.choose
    rw [← heq, mem_thresholdSet] at hmem
    exact absurd hmem (ne_of_lt hstrict)
  rw [state_succ_P_eq_of_isEnabledJump_of_ne_jumpNode e m hjump i hne]
  exact hle

/-- **Délai anti-Zénon pour un nœud fixé, le long d'une `HybridExecution`.** Si `i` est le nœud
sélectionné à l'étape `j0` (`nodeAt e hinf j0 = i`), alors tant que le temps physique reste dans
la fenêtre `[t_\star,t_\star+\delta)` (`t_\star:=segStart(j0+1)`, l'instant du saut — `state j0`
porte la valeur PRÉ-saut, `state (j0+1)` la valeur POST-saut, à ne jamais confondre : la
contradiction ci-dessous compare toujours deux valeurs PRÉ-saut de la MÊME fonction `state`),
`P_i` reste majorée par la droite affine `B(t)=r_PΘ+(κ₁+κ₂)R_T(t-t_\star)`.

Récurrence sur l'indice hybride `m` à partir de `j0+1` — PAS sur un nombre de segments connu à
l'avance. À chaque étape, maillon de cascade ou véritable segment de flot, LE FAIT QUE `i` NE SOIT
PAS LE NŒUD SAUTEUR à cette étape n'est jamais supposé : il est déduit (`carry_P_bound_across_step`)
de la majoration STRICTE déjà acquise, qui exclurait `GuardActive`/`P_i=Θ` si `i` avait été
sélectionné. Pour un véritable segment, la majoration est prolongée jusqu'à la fin du segment via
`image_le_of_deriv_right_le_deriv_boundary`, alimenté par `hasDerivWithinAt_P_of_volterra_on` +
`hasDerivWithinAt_Ici_of_Icc`.

**Admissibilité (`hPnonneg`) et borne uniforme (`hRT`) sont prises en hypothèses**, comme `R_T`
l'était déjà dans `P_lt_Theta_on_delay_window` : leur instanciation depuis l'existence globale du
flot (pièce A) n'est pas le sujet de cet incrément.

**Extension d'une majoration affine du début à la fin d'un segment.** Si `P_i` est majorée par
`B(t):=r_PΘ+K(t-t_\star)` au DÉBUT du segment `j` (`state j` en `segStart j`), et que
`segStart(j+1)` reste dans la fenêtre (`segStart(j+1)<t_\star+\delta`), alors `P_i` reste majorée
par `B` — en particulier strictement sous `Θ` une fois combiné avec la fenêtre — à la FIN du
segment `j` (`state j` en `segStart(j+1)`, la valeur PRÉ-saut). Couvre uniformément les deux cas
`IsInstantStep`/`IsGenuineFlowStep` : cascade (`segStart j=segStart(j+1)`, trivial par
réécriture) et vrai segment de flot (`image_le_of_deriv_right_le_deriv_boundary`, alimenté par
`hasDerivWithinAt_P_of_volterra_on`+`hasDerivWithinAt_Ici_of_Icc`). Extrait de l'ancien cas
`succ` de `P_le_affine_on_delay_window_of_hybridExecution`, dont c'était le véritable contenu
local à UN segment — ici sans aucune mention de `HasInfiniteJumps`/`nodeAt` : la dynamique des
sauts n'intervient qu'en amont (valeur `hle_start`) et en aval (`carry_P_bound_across_step`). -/
theorem P_le_affine_at_segment_end_of_le_at_start
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) (RT : ℝ)
    (j : ℕ) (i : Fin N) (tstar : ℝ)
    (hflow : IsFlowSegment e j)
    (hPnonneg : ∀ t : ℝ, 0 ≤ (stateVecToContinuousState (e.state j t)).P i)
    (hRT : ∀ t : ℝ, ‖(stateVecToContinuousState (e.state j t)).H i‖ ≤ RT
      ∧ ‖(stateVecToContinuousState (e.state j t)).V i‖ ≤ RT)
    (hle_start : (stateVecToContinuousState (e.state j (e.segStart j))).P i
      ≤ rP * Theta + (kappa1 + kappa2) * RT * (e.segStart j - tstar))
    (hwin : e.segStart (j + 1) < tstar + (1 - rP) * Theta / ((kappa1 + kappa2) * RT)) :
    (stateVecToContinuousState (e.state j (e.segStart (j + 1)))).P i
      ≤ rP * Theta + (kappa1 + kappa2) * RT * (e.segStart (j + 1) - tstar) := by
  have hBderiv : ∀ x : ℝ, HasDerivAt
      (fun t => rP * Theta + (kappa1 + kappa2) * RT * (t - tstar))
      ((kappa1 + kappa2) * RT) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y - tstar) (1 : ℝ) x :=
      (hasDerivAt_id x).sub_const tstar
    have h2 : HasDerivAt (fun y : ℝ => (kappa1 + kappa2) * RT * (y - tstar))
        ((kappa1 + kappa2) * RT) x := by
      simpa using h1.const_mul ((kappa1 + kappa2) * RT)
    simpa using h2.const_add (rP * Theta)
  have hBcont : Continuous (fun t => rP * Theta + (kappa1 + kappa2) * RT * (t - tstar)) :=
    continuous_iff_continuousAt.mpr (fun x => (hBderiv x).continuousAt)
  by_cases hcasc : e.segStart j = e.segStart (j + 1)
  · have hval : (stateVecToContinuousState (e.state j (e.segStart (j + 1)))).P i
        = (stateVecToContinuousState (e.state j (e.segStart j))).P i := by
      rw [hcasc]
    rw [hval, ← hcasc]
    exact hle_start
  · have hgenuine : e.segStart j < e.segStart (j + 1) :=
      lt_of_le_of_ne (e.segStart_mono (Nat.le_succ j)) hcasc
    have hcontH := (hflow.2.2 i).1
    have hcontV := (hflow.2.2 i).2.1
    have hcontP := (hflow.2.2 i).2.2.1
    have hvolt := (hflow.2.2 i).2.2.2
    have hf' : ∀ x ∈ Ico (e.segStart j) (e.segStart (j + 1)),
        HasDerivWithinAt (fun s => (stateVecToContinuousState (e.state j s)).P i)
          (F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (e.state j x)) i)
          (Ici x) x := by
      intro x hx
      have hIcc := hasDerivWithinAt_P_of_volterra_on kappa1 kappa2 kappa3
        (fun s => stateVecToContinuousState (e.state j s)) i
        (e.segStart j) (e.segStart (j + 1))
        hcontH hcontV hcontP hvolt x ⟨hx.1, hx.2.le⟩
      exact hasDerivWithinAt_Ici_of_Icc hx.1 hx.2 hIcc
    have hB' : ∀ x ∈ Ico (e.segStart j) (e.segStart (j + 1)),
        HasDerivWithinAt (fun t => rP * Theta + (kappa1 + kappa2) * RT * (t - tstar))
          ((kappa1 + kappa2) * RT) (Ici x) x :=
      fun x _ => (hBderiv x).hasDerivWithinAt
    have hbound : ∀ x ∈ Ico (e.segStart j) (e.segStart (j + 1)),
        F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (e.state j x)) i
          ≤ (kappa1 + kappa2) * RT := by
      intro x _
      have hRTx := hRT x
      have hPnn := hPnonneg x
      show kappa1 * ‖(stateVecToContinuousState (e.state j x)).H i‖
        + kappa2 * ‖(stateVecToContinuousState (e.state j x)).V i‖
        - kappa3 * (stateVecToContinuousState (e.state j x)).P i
        ≤ (kappa1 + kappa2) * RT
      have h1 : kappa1 * ‖(stateVecToContinuousState (e.state j x)).H i‖
          ≤ kappa1 * RT := mul_le_mul_of_nonneg_left hRTx.1 hkappa1
      have h2 : kappa2 * ‖(stateVecToContinuousState (e.state j x)).V i‖
          ≤ kappa2 * RT := mul_le_mul_of_nonneg_left hRTx.2 hkappa2
      have h3 : 0 ≤ kappa3 * (stateVecToContinuousState (e.state j x)).P i :=
        mul_nonneg hkappa3 hPnn
      nlinarith [h1, h2, h3]
    exact image_le_of_deriv_right_le_deriv_boundary hcontP hf' hle_start hBcont.continuousOn hB'
      hbound (right_mem_Icc.mpr hgenuine.le)

theorem P_le_affine_on_delay_window_of_hybridExecution
    (hTheta : 0 < Theta) (hrP1 : rP < 1)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (RT : ℝ) (hK : 0 < (kappa1 + kappa2) * RT)
    (hinf : HasInfiniteJumps e) (j0 : ℕ) (i : Fin N) (hj0 : nodeAt e hinf j0 = i)
    (hPnonneg : ∀ (m : ℕ) (t : ℝ), 0 ≤ (stateVecToContinuousState (e.state m t)).P i)
    (hRT : ∀ (m : ℕ) (t : ℝ), ‖(stateVecToContinuousState (e.state m t)).H i‖ ≤ RT
      ∧ ‖(stateVecToContinuousState (e.state m t)).V i‖ ≤ RT) :
    ∀ m : ℕ, e.segStart (j0 + 1 + m)
        < e.segStart (j0 + 1) + (1 - rP) * Theta / ((kappa1 + kappa2) * RT) →
      (stateVecToContinuousState (e.state (j0 + 1 + m) (e.segStart (j0 + 1 + m)))).P i
        ≤ rP * Theta
          + (kappa1 + kappa2) * RT * (e.segStart (j0 + 1 + m) - e.segStart (j0 + 1)) := by
  intro m
  induction m with
  | zero =>
    intro _
    have hPeq : (stateVecToContinuousState (e.state (j0 + 1) (e.segStart (j0 + 1)))).P i
        = rP * Theta := by
      have hstate := (hinf j0).2.choose_spec.2
      rw [hstate, stateVecToContinuousState_continuousStateToStateVec]
      have hP := congrFun (fullJumpStep_P_eq_jumpStep_P
        (stateVecToContinuousState (e.state j0 (e.segStart (j0 + 1)))) Theta rP rV) i
      rw [hP, ← hj0]
      exact jumpStep_P_jumpNode
        (stateVecToContinuousState (e.state j0 (e.segStart (j0 + 1)))) Theta rP (hinf j0).2.choose
    have heq0 : j0 + 1 + 0 = j0 + 1 := rfl
    rw [heq0, hPeq]
    have hz : e.segStart (j0 + 1) - e.segStart (j0 + 1) = 0 := sub_self _
    rw [hz, mul_zero, add_zero]

  | succ m ih =>
    show e.segStart (j0 + 1 + m + 1)
        < e.segStart (j0 + 1) + (1 - rP) * Theta / ((kappa1 + kappa2) * RT) →
      (stateVecToContinuousState (e.state (j0 + 1 + m + 1) (e.segStart (j0 + 1 + m + 1)))).P i
        ≤ rP * Theta
          + (kappa1 + kappa2) * RT * (e.segStart (j0 + 1 + m + 1) - e.segStart (j0 + 1))
    intro hwin
    have hle_mono : e.segStart (j0 + 1 + m) ≤ e.segStart (j0 + 1 + m + 1) :=
      e.segStart_mono (by omega)
    have hwin_m : e.segStart (j0 + 1 + m)
        < e.segStart (j0 + 1) + (1 - rP) * Theta / ((kappa1 + kappa2) * RT) :=
      lt_of_le_of_lt hle_mono hwin
    have hIH := ih hwin_m
    have hflow : IsFlowSegment e (j0 + 1 + m) := (hinf (j0 + 1 + m)).1
    have hle_end := P_le_affine_at_segment_end_of_le_at_start e hkappa1 hkappa2 hkappa3 RT
      (j0 + 1 + m) i (e.segStart (j0 + 1)) hflow (hPnonneg (j0 + 1 + m)) (hRT (j0 + 1 + m))
      hIH hwin
    have hstrict_end : (stateVecToContinuousState
        (e.state (j0 + 1 + m) (e.segStart (j0 + 1 + m + 1)))).P i < Theta := by
      have hBlt : rP * Theta
          + (kappa1 + kappa2) * RT
            * (e.segStart (j0 + 1 + m + 1) - e.segStart (j0 + 1)) < Theta := by
        have hlt : e.segStart (j0 + 1 + m + 1) - e.segStart (j0 + 1)
            < (1 - rP) * Theta / ((kappa1 + kappa2) * RT) := by linarith [hwin]
        have hmul := (lt_div_iff₀ hK).mp hlt
        nlinarith [hmul]
      exact lt_of_le_of_lt hle_end hBlt
    exact carry_P_bound_across_step e hinf (j0 + 1 + m) i
      (rP * Theta
        + (kappa1 + kappa2) * RT * (e.segStart (j0 + 1 + m + 1) - e.segStart (j0 + 1)))
      hstrict_end hle_end

/-- **Majoration stricte juste avant un ressaut potentiel.** Combine la majoration déjà établie au
DÉBUT du segment `j0+1+m` (`P_le_affine_on_delay_window_of_hybridExecution`) avec l'extension
`P_le_affine_at_segment_end_of_le_at_start` pour la prolonger jusqu'à la fin de CE segment — la
valeur PRÉ-saut testée par `nodeAt`. Le pont manquant entre « majoration aux débuts de segment »
et « `i` ne peut pas être à nouveau le nœud sélectionné dans la fenêtre ». -/
theorem P_lt_Theta_pre_jump_of_hybridExecution
    (hTheta : 0 < Theta) (hrP1 : rP < 1)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (RT : ℝ) (hK : 0 < (kappa1 + kappa2) * RT)
    (hinf : HasInfiniteJumps e) (j0 : ℕ) (i : Fin N) (hj0 : nodeAt e hinf j0 = i)
    (hPnonneg : ∀ (m : ℕ) (t : ℝ), 0 ≤ (stateVecToContinuousState (e.state m t)).P i)
    (hRT : ∀ (m : ℕ) (t : ℝ), ‖(stateVecToContinuousState (e.state m t)).H i‖ ≤ RT
      ∧ ‖(stateVecToContinuousState (e.state m t)).V i‖ ≤ RT)
    (m : ℕ) (hwin : e.segStart (j0 + 1 + m + 1)
      < e.segStart (j0 + 1) + (1 - rP) * Theta / ((kappa1 + kappa2) * RT)) :
    (stateVecToContinuousState (e.state (j0 + 1 + m) (e.segStart (j0 + 1 + m + 1)))).P i
      < Theta := by
  have hle_mono : e.segStart (j0 + 1 + m) ≤ e.segStart (j0 + 1 + m + 1) :=
    e.segStart_mono (by omega)
  have hwin_m : e.segStart (j0 + 1 + m)
      < e.segStart (j0 + 1) + (1 - rP) * Theta / ((kappa1 + kappa2) * RT) :=
    lt_of_le_of_lt hle_mono hwin
  have hle_start := P_le_affine_on_delay_window_of_hybridExecution e hTheta hrP1 hkappa1 hkappa2
    hkappa3 RT hK hinf j0 i hj0 hPnonneg hRT m hwin_m
  have hflow : IsFlowSegment e (j0 + 1 + m) := (hinf (j0 + 1 + m)).1
  have hle_end := P_le_affine_at_segment_end_of_le_at_start e hkappa1 hkappa2 hkappa3 RT
    (j0 + 1 + m) i (e.segStart (j0 + 1)) hflow (hPnonneg (j0 + 1 + m)) (hRT (j0 + 1 + m))
    hle_start hwin
  have hBlt : rP * Theta
      + (kappa1 + kappa2) * RT * (e.segStart (j0 + 1 + m + 1) - e.segStart (j0 + 1)) < Theta := by
    have hlt : e.segStart (j0 + 1 + m + 1) - e.segStart (j0 + 1)
        < (1 - rP) * Theta / ((kappa1 + kappa2) * RT) := by linarith [hwin]
    have hmul := (lt_div_iff₀ hK).mp hlt
    nlinarith [hmul]
  exact lt_of_le_of_lt hle_end hBlt

/-- **Séparation temporelle minimale entre deux sauts d'un même nœud.** Pour toute paire
d'indices `j0<j` sélectionnant le MÊME nœud (`nodeAt e hinf j0 = nodeAt e hinf j`), les instants
de saut `segStart(j0+1)` et `segStart(j+1)` sont séparés d'au moins `δ=(1-r_P)Θ/K`. Contraposée
directe de `P_lt_Theta_pre_jump_of_hybridExecution` : si la séparation était `<δ`, `i` ne
pourrait pas être de nouveau le nœud sélectionné à l'étape `j` (sa pression y serait strictement
sous `Θ`, alors que `nodeAt e hinf j=i` force `P_i=Θ` exactement, via `mem_thresholdSet_nodeAt`).
Vaut pour TOUTE paire, pas seulement deux sauts consécutifs de `i` — pas besoin de formaliser
« le prochain saut de `i` ». Le résultat public central de la couche « séparation temporelle » :
toute la dynamique IWS a disparu de l'énoncé, ne reste qu'une contrainte sur `segStart`. -/
theorem segStart_succ_add_delay_le_of_same_node
    (hTheta : 0 < Theta) (hrP1 : rP < 1)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (RT : ℝ) (hK : 0 < (kappa1 + kappa2) * RT)
    (hinf : HasInfiniteJumps e) (i : Fin N)
    (hPnonneg : ∀ (m : ℕ) (t : ℝ), 0 ≤ (stateVecToContinuousState (e.state m t)).P i)
    (hRT : ∀ (m : ℕ) (t : ℝ), ‖(stateVecToContinuousState (e.state m t)).H i‖ ≤ RT
      ∧ ‖(stateVecToContinuousState (e.state m t)).V i‖ ≤ RT)
    (j0 j : ℕ) (hlt : j0 < j)
    (hj0 : nodeAt e hinf j0 = i) (hj : nodeAt e hinf j = i) :
    e.segStart (j0 + 1) + (1 - rP) * Theta / ((kappa1 + kappa2) * RT) ≤ e.segStart (j + 1) := by
  obtain ⟨m, hm⟩ : ∃ m, j = j0 + 1 + m := ⟨j - (j0 + 1), by omega⟩
  subst hm
  by_contra hcon
  push Not at hcon
  have hstrict := P_lt_Theta_pre_jump_of_hybridExecution e hTheta hrP1 hkappa1 hkappa2 hkappa3 RT
    hK hinf j0 i hj0 hPnonneg hRT m hcon
  have heqTheta : (stateVecToContinuousState
      (e.state (j0 + 1 + m) (e.segStart (j0 + 1 + m + 1)))).P i = Theta := by
    have hmem := mem_thresholdSet_nodeAt e hinf (j0 + 1 + m)
    rw [hj] at hmem
    exact (mem_thresholdSet _ Theta i).mp hmem
  exact absurd heqTheta (ne_of_lt hstrict)

end AntiZenoGluing

/-! ## Assemblage final : absence de Zénon

Dernière pièce de `prop:A-absence-zenon` : combine la séparation temporelle minimale entre deux
sauts d'un même nœud (`segStart_succ_add_delay_le_of_same_node`) avec le comptage combinatoire
pur (`card_le_one_add_div_of_pairwise_sep`) et l'injectivité indices/temps sur une fibre de
`nodeAt` (`nodeAt_injOn_of_segStart_succ_eq`) : si `segStart` était majorée par un `T`, chacun des
`N` nœuds ne pourrait sauter qu'un nombre BORNÉ de fois avant `T` — mais `HasInfiniteJumps` donne
un nœud sauteur à CHAQUE indice, sans borne, contradiction par un argument de tiroirs élémentaire
(les deux ingrédients difficiles — séparation métrique et injectivité — sont déjà en main, pas
besoin d'un lemme Mathlib générique de pigeonhole). -/

section NonZenoAssembly

variable {G0 : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV : ℝ} {t0 : ℝ} {x0 : StateVec N d}
  (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
    t0 x0)

/-- **Absence de Zénon** (`prop:A-absence-zenon`) : sous `r_P<1` et une borne uniforme `R_T` sur
`H_i,V_i`, valable pour TOUS les nœuds et TOUT temps, une exécution à sauts infinis ne peut pas
accumuler ses temps de saut — `segStart` n'est majorée par aucun `T`. -/
theorem isNonZeno_of_hasInfiniteJumps
    (hTheta : 0 < Theta) (hrP1 : rP < 1)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (RT : ℝ) (hK : 0 < (kappa1 + kappa2) * RT)
    (hinf : HasInfiniteJumps e)
    (hPnonneg : ∀ (i : Fin N) (m : ℕ) (t : ℝ), 0 ≤ (stateVecToContinuousState (e.state m t)).P i)
    (hRT : ∀ (i : Fin N) (m : ℕ) (t : ℝ), ‖(stateVecToContinuousState (e.state m t)).H i‖ ≤ RT
      ∧ ‖(stateVecToContinuousState (e.state m t)).V i‖ ≤ RT) :
    IsNonZeno e := by
  by_contra hzeno
  unfold IsNonZeno at hzeno
  push Not at hzeno
  obtain ⟨T, hT⟩ := hzeno
  have hdelta_pos : 0 < (1 - rP) * Theta / ((kappa1 + kappa2) * RT) := deltaT_pos hTheta hrP1 hK
  obtain ⟨M, hM⟩ : ∃ M : ℕ,
      1 + (T - e.segStart 0) / ((1 - rP) * Theta / ((kappa1 + kappa2) * RT)) < (M : ℝ) :=
    exists_nat_gt _
  have hfiber_le : ∀ i : Fin N,
      ((Finset.range (N * M + 1)).filter (fun j => nodeAt e hinf j = i)).card ≤ M := by
    intro i
    have hinj : Set.InjOn (fun j => e.segStart (j + 1))
        ↑((Finset.range (N * M + 1)).filter (fun j => nodeAt e hinf j = i)) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      have hnode : nodeAt e hinf x = nodeAt e hinf y := hx.2.trans hy.2.symm
      exact nodeAt_injOn_of_segStart_succ_eq e x hTheta hrP1 hinf y hxy hnode
    have hcardeq : ((Finset.range (N * M + 1)).filter (fun j => nodeAt e hinf j = i)).card
        = (((Finset.range (N * M + 1)).filter (fun j => nodeAt e hinf j = i)).image
            (fun j => e.segStart (j + 1))).card :=
      (Finset.card_image_of_injOn hinj).symm
    have hsub : ∀ x ∈ (((Finset.range (N * M + 1)).filter
        (fun j => nodeAt e hinf j = i)).image (fun j => e.segStart (j + 1))),
        e.segStart 0 ≤ x ∧ x ≤ T := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨e.segStart_mono (Nat.zero_le _), hT (j + 1)⟩
    have hsep : ∀ x ∈ (((Finset.range (N * M + 1)).filter
        (fun j => nodeAt e hinf j = i)).image (fun j => e.segStart (j + 1))),
        ∀ y ∈ (((Finset.range (N * M + 1)).filter
          (fun j => nodeAt e hinf j = i)).image (fun j => e.segStart (j + 1))), x ≠ y →
        (1 - rP) * Theta / ((kappa1 + kappa2) * RT) ≤ |x - y| := by
      intro x hx y hy hxy
      obtain ⟨j, hjmem, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k, hkmem, rfl⟩ := Finset.mem_image.mp hy
      have hjnode : nodeAt e hinf j = i := (Finset.mem_filter.mp hjmem).2
      have hknode : nodeAt e hinf k = i := (Finset.mem_filter.mp hkmem).2
      rcases lt_trichotomy j k with hjk | hjk | hjk
      · have hgap := segStart_succ_add_delay_le_of_same_node e hTheta hrP1 hkappa1 hkappa2
          hkappa3 RT hK hinf i (hPnonneg i) (hRT i) j k hjk hjnode hknode
        rw [abs_of_nonpos (by linarith)]
        linarith
      · exact absurd (congrArg (fun j => e.segStart (j + 1)) hjk) hxy
      · have hgap := segStart_succ_add_delay_le_of_same_node e hTheta hrP1 hkappa1 hkappa2
          hkappa3 RT hK hinf i (hPnonneg i) (hRT i) k j hjk hknode hjnode
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hcardR := card_le_one_add_div_of_pairwise_sep hdelta_pos (hT 0) hsub hsep
    rw [← hcardeq] at hcardR
    have hcardR' : ((((Finset.range (N * M + 1)).filter
        (fun j => nodeAt e hinf j = i)).card : ℝ)) < (M : ℝ) := lt_of_le_of_lt hcardR hM
    exact_mod_cast hcardR'.le
  have hmaps : Set.MapsTo (nodeAt e hinf) ↑(Finset.range (N * M + 1))
      ↑(Finset.univ : Finset (Fin N)) := fun j _ => Finset.mem_univ _
  have hcard_eq : (Finset.range (N * M + 1)).card = ∑ i : Fin N,
      ((Finset.range (N * M + 1)).filter (fun j => nodeAt e hinf j = i)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_range] at hcard_eq
  have hle_total : (N * M + 1 : ℕ) ≤ N * M := by
    calc N * M + 1 = ∑ i : Fin N,
          ((Finset.range (N * M + 1)).filter (fun j => nodeAt e hinf j = i)).card := hcard_eq
      _ ≤ ∑ _i : Fin N, M := Finset.sum_le_sum (fun i _ => hfiber_le i)
      _ = N * M := by simp
  omega

end NonZenoAssembly

/-! ## Borne sur `P_i` par variation de la constante

`τ_i` a déjà sa borne globale (`norm_tau_le_max`, via le lemme générique
`norm_tau_le_max_of_variationOfConstants` de `Relational.lean`), explicitement étiquetée comme
composante de `prop:A-non-explosion-flot`. `P_i` n'a pour l'instant que sa représentation
explicite (`P_eq_variationOfConstants`) : il lui manque le même style de borne. Le schéma de
preuve est identique (facteur intégrant + majoration de l'intégrale), mais en arithmétique réelle
SCALAIRE (`P_i:ℝ`, pas `InternalVec d`) — d'où `abs_le_max_of_variationOfConstants` ci-dessous,
un analogue direct de `norm_tau_le_max_of_variationOfConstants` où le forçage vectoriel borné
`α•blockTanh(H_i)` (borné par `√d`) est remplacé par un forçage scalaire `g` borné par une
constante `C` quelconque — ce qui, pour `P_i`, sera `g(s)=κ₁‖H_i(s)‖+κ₂‖V_i(s)‖`, borné par
`C=(κ₁+κ₂)R` dès que `‖H_i‖,‖V_i‖≤R`. -/

section PressureBound

/-- **Variation de la constante, cas scalaire борné** : si `p(t)=e^{-κ(t-t0)}p(t0)
+∫_{t0}^t e^{-κ(t-s)}g(s)\,ds` avec `κ>0` et `|g|≤C` sur `[t0,t]` (et SEULEMENT là : `g` n'a besoin
d'être borné que sur l'intervalle d'intégration effectivement utilisé, cf.
`intervalIntegral.norm_integral_le_of_norm_le`, dont l'hypothèse est déjà de cette forme
conditionnelle), alors `p` reste dans `[-max(|p(t0)|,C/κ),\ max(|p(t0)|,C/κ)]`. Même schéma de
preuve que `norm_tau_le_max_of_variationOfConstants` (`Relational.lean`), simplifié : arithmétique
réelle (`*`,`abs`) au lieu de vectorielle (`•`,`‖·‖`). -/
theorem abs_le_max_of_variationOfConstants
    {t0 t κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) (ht : t0 ≤ t)
    (p g : ℝ → ℝ) (hg : ∀ s ∈ Set.Icc t0 t, |g s| ≤ C)
    (hrep : p t = Real.exp (-κ * (t - t0)) * p t0
        + ∫ s in t0..t, Real.exp (-κ * (t - s)) * g s) :
    |p t| ≤ max |p t0| (C / κ) := by
  have hderiv_phi : ∀ s : ℝ,
      HasDerivAt (fun s => Real.exp (-κ * (t - s)) / κ) (Real.exp (-κ * (t - s))) s := by
    intro s
    have h1 : HasDerivAt (fun x => t - x) (-1 : ℝ) s := (hasDerivAt_id s).const_sub t
    have h2 : HasDerivAt (fun x => -κ * (t - x)) (-κ * (-1)) s := h1.const_mul (-κ)
    have h2' : HasDerivAt (fun x => -κ * (t - x)) κ s := by
      have heq : (-κ * (-1) : ℝ) = κ := by ring
      rwa [heq] at h2
    have h3 : HasDerivAt (fun x => Real.exp (-κ * (t - x))) (Real.exp (-κ * (t - s)) * κ) s :=
      h2'.exp
    have h4 := h3.div_const κ
    have heq2 : Real.exp (-κ * (t - s)) * κ / κ = Real.exp (-κ * (t - s)) :=
      mul_div_cancel_right₀ _ hκ.ne'
    rwa [heq2] at h4
  have hcont_exp : Continuous (fun s : ℝ => Real.exp (-κ * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hcont_g : Continuous (fun s : ℝ => Real.exp (-κ * (t - s)) * C) :=
    hcont_exp.mul continuous_const
  have hint_exp : (∫ s in t0..t, Real.exp (-κ * (t - s)))
      = 1 / κ - Real.exp (-κ * (t - t0)) / κ := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => Real.exp (-κ * (t - s)) / κ)
      (f' := fun s => Real.exp (-κ * (t - s)))
      (a := t0) (b := t)
      (fun s _ => hderiv_phi s) (hcont_exp.intervalIntegrable t0 t)
    rw [hFTC, sub_self, mul_zero, Real.exp_zero]
  have hbound_pt : ∀ s ∈ Set.Ioc t0 t,
      ‖Real.exp (-κ * (t - s)) * g s‖ ≤ Real.exp (-κ * (t - s)) * C := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hg s ⟨hs.1.le, hs.2⟩) (Real.exp_pos _).le
  have hnorm_int : ‖∫ s in t0..t, Real.exp (-κ * (t - s)) * g s‖
      ≤ ∫ s in t0..t, Real.exp (-κ * (t - s)) * C :=
    intervalIntegral.norm_integral_le_of_norm_le ht
      (Filter.Eventually.of_forall hbound_pt) (hcont_g.intervalIntegrable t0 t)
  have hint_g : (∫ s in t0..t, Real.exp (-κ * (t - s)) * C)
      = (1 / κ - Real.exp (-κ * (t - t0)) / κ) * C := by
    rw [intervalIntegral.integral_mul_const, hint_exp]
  have hstep : |p t| ≤ Real.exp (-κ * (t - t0)) * |p t0|
      + (1 / κ - Real.exp (-κ * (t - t0)) / κ) * C := by
    have htri : |p t| ≤ |Real.exp (-κ * (t - t0)) * p t0|
        + |∫ s in t0..t, Real.exp (-κ * (t - s)) * g s| := by
      rw [hrep]; exact abs_add_le _ _
    have hterm1 : |Real.exp (-κ * (t - t0)) * p t0| = Real.exp (-κ * (t - t0)) * |p t0| := by
      rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have hterm2 : |∫ s in t0..t, Real.exp (-κ * (t - s)) * g s|
        ≤ (1 / κ - Real.exp (-κ * (t - t0)) / κ) * C := by
      have := hnorm_int.trans_eq hint_g
      rwa [Real.norm_eq_abs] at this
    linarith [htri, hterm1, hterm2]
  have hc0 : 0 ≤ Real.exp (-κ * (t - t0)) := (Real.exp_pos _).le
  have hc1 : Real.exp (-κ * (t - t0)) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr ht)]
  set c := Real.exp (-κ * (t - t0))
  have hrhs_eq : c * |p t0| + (1 / κ - c / κ) * C
      = c * |p t0| + (1 - c) * (C / κ) := by ring
  rw [hrhs_eq] at hstep
  have hle1 : |p t0| ≤ max |p t0| (C / κ) := le_max_left _ _
  have hle2 : C / κ ≤ max |p t0| (C / κ) := le_max_right _ _
  have e1 : c * |p t0| ≤ c * max |p t0| (C / κ) :=
    mul_le_mul_of_nonneg_left hle1 hc0
  have e2 : (1 - c) * (C / κ) ≤ (1 - c) * max |p t0| (C / κ) :=
    mul_le_mul_of_nonneg_left hle2 (by linarith)
  have hsum_eq : c * max |p t0| (C / κ) + (1 - c) * max |p t0| (C / κ) = max |p t0| (C / κ) := by
    ring
  linarith [hstep, e1, e2, hsum_eq]

/-- **Borne globale sur `P_i`** (composante `P` de `prop:A-non-explosion-flot`, même statut que
`norm_tau_le_max` pour `τ`) : le long d'une trajectoire de Carathéodory, si `‖H_i(s)‖,‖V_i(s)‖≤R`
sur `[t0,t]` (et SEULEMENT là, cf. `abs_le_max_of_variationOfConstants` : contrairement au forçage
de `τ`, inconditionnellement borné par `blockTanh`, celui de `P` ne l'est en général que via
Grönwall sur l'intervalle considéré), alors `|P_i(t)| ≤ max(|P_i(t0)|,(κ₁+κ₂)R/κ₃)` pour tout
`t≥t0`. Application directe de `abs_le_max_of_variationOfConstants` via
`P_eq_variationOfConstants`. -/
theorem abs_P_le_max (kappa1 kappa2 kappa3 : ℝ) (hkappa3 : 0 < kappa3) (hkappa1 : 0 ≤ kappa1)
    (hkappa2 : 0 ≤ kappa2) (z : ℝ → ContinuousState N d) (i : Fin N) (t0 t : ℝ) (ht : t0 ≤ t)
    (R : ℝ) (hR : ∀ s ∈ Set.Icc t0 t, ‖(z s).H i‖ ≤ R ∧ ‖(z s).V i‖ ≤ R)
    (hzH : Continuous (fun s => (z s).H i)) (hzV : Continuous (fun s => (z s).V i))
    (hzP : Continuous (fun s => (z s).P i))
    (hvolterra : ∀ s, (z s).P i
      = (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i) :
    |(z t).P i| ≤ max |(z t0).P i| ((kappa1 + kappa2) * R / kappa3) := by
  have hrep := P_eq_variationOfConstants kappa1 kappa2 kappa3 z i t0 t hzH hzV hzP hvolterra
  have ht0mem : t0 ∈ Set.Icc t0 t := ⟨le_refl t0, ht⟩
  have hC : 0 ≤ (kappa1 + kappa2) * R := by
    have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hR t0 ht0mem).1
    have hsum : 0 ≤ kappa1 + kappa2 := by linarith
    exact mul_nonneg hsum hR0
  have hg : ∀ s ∈ Set.Icc t0 t,
      |kappa1 * ‖(z s).H i‖ + kappa2 * ‖(z s).V i‖| ≤ (kappa1 + kappa2) * R := by
    intro s hs
    rw [abs_of_nonneg (by positivity)]
    have h1 : kappa1 * ‖(z s).H i‖ ≤ kappa1 * R :=
      mul_le_mul_of_nonneg_left (hR s hs).1 hkappa1
    have h2 : kappa2 * ‖(z s).V i‖ ≤ kappa2 * R :=
      mul_le_mul_of_nonneg_left (hR s hs).2 hkappa2
    nlinarith [h1, h2]
  exact abs_le_max_of_variationOfConstants hkappa3 hC ht
    (fun r => (z r).P i) (fun s => kappa1 * ‖(z s).H i‖ + kappa2 * ‖(z s).V i‖) hg hrep

end PressureBound

/-! ## Borne globale sur `StateVec N d` (début de l'étape 0.e)

Recombine les trois bornes par composante — `Y`/Grönwall (`H`,`V`, via `gronwall_Y_forall`),
`norm_tau_le_max` (`τ`) et `abs_P_le_max` (`P`) — en une seule borne sur la norme de
`continuousStateToStateVec (z t)` (la norme sup `Prod`/`Pi` brute de `StateVec N d`, cf. le
commentaire de `norm_stateVec_le` dans `VectorFieldBundle.lean`). `norm_stateVec_le_of_components`
ci-dessous est la RÉCIPROQUE de `norm_stateVec_le` : elle reconstruit une borne sur `‖w‖` à partir
de bornes par composante, avec la même recette que la fin de `norm_F_A_bundle_le`
(`Prod.norm_def` + `pi_norm_le_iff_of_nonneg`). C'est le premier maillon de l'assemblage final visé
par cette section : une borne UNIFORME sur `[t0,T]`, qui servira à itérer un nombre fini de fois
(étape 0.e proprement dite) l'existence locale (`exists_local_solution_F_A_bundle`) et le
recollement au saut (`exists_post_jump_solution_F_A_bundle`) sur un horizon `[0,T]` fixé. -/

section StateVecNormBound

private theorem norm_stateVec_le_of_components (w : StateVec N d) (R : ℝ) (hR : 0 ≤ R)
    (hH : ∀ i, ‖w.1 i‖ ≤ R) (hV : ∀ i, ‖w.2.1 i‖ ≤ R) (hτ : ∀ i, ‖w.2.2.1 i‖ ≤ R)
    (hP : ∀ i, |w.2.2.2 i| ≤ R) :
    ‖w‖ ≤ R := by
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hR).2 hH)
    (max_le ((pi_norm_le_iff_of_nonneg hR).2 hV)
      (max_le ((pi_norm_le_iff_of_nonneg hR).2 hτ)
        ((pi_norm_le_iff_of_nonneg hR).2 (fun i => by rw [Real.norm_eq_abs]; exact hP i))))

/-- **Assemblage final** (étape 0.e, premier maillon) : combine `gronwall_Y_forall` (`H`,`V`, via
`Y`), `norm_tau_le_max` (`τ`) et `abs_P_le_max` (`P`) en une borne UNIQUE `R`, valable pour TOUT
`t∈[t0,T]`, sur `‖continuousStateToStateVec (z t)‖`. Forme existentielle (plutôt qu'une formule
fermée explicite) : suffisant pour nourrir `exists_local_solution_F_A_bundle`/
`exists_post_jump_solution_F_A_bundle` dans l'itération finie à venir, et cohérent avec le texte,
qui autorise déjà une borne `m_K(t)` libre (cf. le commentaire de `norm_F_A_bundle_le`,
`VectorFieldBundle.lean`). Les hypothèses reprennent exactement celles des trois lemmes combinés
(plus `hB:0≤B`, nécessaire pour que la borne de Grönwall reste croissante en `T`, ce qui est
toujours le cas dans l'usage réel : `B=|ζ|√d+u_max`). -/
theorem exists_norm_stateVec_le_uniform [NeZero N] (G : Graph N)
    (alpha beta kappa1 kappa2 kappa3 : ℝ)
    (hbeta : 0 < beta) (halpha : 0 ≤ alpha) (hkappa3 : 0 < kappa3) (hkappa1 : 0 ≤ kappa1)
    (hkappa2 : 0 ≤ kappa2)
    (z : ℝ → ContinuousState N d) (t0 T B : ℝ) (hT : t0 ≤ T) (hB : 0 ≤ B)
    (hAC : AbsolutelyContinuousOnInterval (fun s => Y z s) t0 T)
    (hcontY : Continuous (fun s => Y z s))
    (hDini : ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), deriv (fun s => Y z s) t ≤ Y z t + B)
    (hzH : ∀ j, Continuous (fun s => (z s).H j))
    (hzV : ∀ i, Continuous (fun s => (z s).V i))
    (hztau : ∀ i, Continuous (fun s => (z s).tau i))
    (hvolterra_tau : ∀ i, ∀ s, (z s).tau i
      = (z t0).tau i + ∫ u in t0..s, F_A_tau G alpha beta (z u) i)
    (hzP : ∀ i, Continuous (fun s => (z s).P i))
    (hvolterra_P : ∀ i, ∀ s, (z s).P i
      = (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Set.Icc t0 T, ‖continuousStateToStateVec (z t)‖ ≤ R := by
  set RY : ℝ := (Y z t0 + B) * Real.exp (T - t0) - B with hRYdef
  have hYt0nn : 0 ≤ Y z t0 := Y_nonneg z t0
  have hcoef : 0 ≤ Y z t0 + B := by linarith
  have hRYbound : ∀ s ∈ Set.Icc t0 T, Y z s ≤ RY := by
    intro s hs
    have h1 := gronwall_Y_forall z t0 T B hT hAC hcontY hDini s hs
    have h2 : Real.exp (s - t0) ≤ Real.exp (T - t0) := Real.exp_le_exp.mpr (by linarith [hs.2])
    have h3 : (Y z t0 + B) * Real.exp (s - t0) ≤ (Y z t0 + B) * Real.exp (T - t0) :=
      mul_le_mul_of_nonneg_left h2 hcoef
    rw [hRYdef]; linarith [h1, h3]
  have hHVbound : ∀ i, ∀ s ∈ Set.Icc t0 T, ‖(z s).H i‖ ≤ RY ∧ ‖(z s).V i‖ ≤ RY := by
    intro i s hs
    have hle := le_Y z s i
    have hYs := hRYbound s hs
    have hHnn : (0 : ℝ) ≤ ‖(z s).H i‖ := norm_nonneg _
    have hVnn : (0 : ℝ) ≤ ‖(z s).V i‖ := norm_nonneg _
    exact ⟨by linarith, by linarith⟩
  have hRYnn : 0 ≤ RY := by
    have h0 : t0 ∈ Set.Icc t0 T := ⟨le_refl t0, hT⟩
    have hwit := (hHVbound (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N) t0 h0).1
    linarith [norm_nonneg ((z t0).H (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N))]
  set Rtau : ℝ := Finset.univ.sup' finUniv_nonempty
    (fun i => max ‖(z t0).tau i‖ (alpha * Real.sqrt d / beta)) with hRtaudef
  set RP : ℝ := Finset.univ.sup' finUniv_nonempty
    (fun i => max |(z t0).P i| ((kappa1 + kappa2) * RY / kappa3)) with hRPdef
  set RT : ℝ := max RY (max Rtau RP) with hRTdef
  have hRY_le_RT : RY ≤ RT := le_max_left RY (max Rtau RP)
  have hRtau_le_RT : Rtau ≤ RT := le_trans (le_max_left Rtau RP) (le_max_right RY (max Rtau RP))
  have hRP_le_RT : RP ≤ RT := le_trans (le_max_right Rtau RP) (le_max_right RY (max Rtau RP))
  have hRTnn : 0 ≤ RT := le_trans hRYnn hRY_le_RT
  refine ⟨RT, hRTnn, ?_⟩
  intro t ht
  apply norm_stateVec_le_of_components (continuousStateToStateVec (z t)) RT hRTnn
  · intro i
    show ‖(z t).H i‖ ≤ RT
    exact le_trans (hHVbound i t ht).1 hRY_le_RT
  · intro i
    show ‖(z t).V i‖ ≤ RT
    exact le_trans (hHVbound i t ht).2 hRY_le_RT
  · intro i
    show ‖(z t).tau i‖ ≤ RT
    have h1 := norm_tau_le_max G alpha beta hbeta halpha z i t0 t ht.1 hzH (hztau i)
      (hvolterra_tau i)
    have h2 : ‖(z t0).tau i‖ ⊔ alpha * Real.sqrt d / beta ≤ Rtau :=
      Finset.le_sup' (fun i => max ‖(z t0).tau i‖ (alpha * Real.sqrt d / beta))
        (Finset.mem_univ i)
    exact le_trans h1 (le_trans h2 hRtau_le_RT)
  · intro i
    show |(z t).P i| ≤ RT
    have hRsub : ∀ s ∈ Set.Icc t0 t, ‖(z s).H i‖ ≤ RY ∧ ‖(z s).V i‖ ≤ RY := by
      intro s hs
      exact hHVbound i s ⟨hs.1, le_trans hs.2 ht.2⟩
    have h1 := abs_P_le_max kappa1 kappa2 kappa3 hkappa3 hkappa1 hkappa2 z i t0 t ht.1 RY
      hRsub (hzH i) (hzV i) (hzP i) (hvolterra_P i)
    have h2 : |(z t0).P i| ⊔ (kappa1 + kappa2) * RY / kappa3 ≤ RP :=
      Finset.le_sup' (fun i => max |(z t0).P i| ((kappa1 + kappa2) * RY / kappa3))
        (Finset.mem_univ i)
    exact le_trans h1 (le_trans h2 hRP_le_RT)

end StateVecNormBound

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
