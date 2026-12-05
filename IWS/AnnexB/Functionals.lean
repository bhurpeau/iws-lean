import IWS.AnnexB.Constants
import IWS.Core.NonExplosion.HybridContinuation

/-!
# Annexe B, B1 : les fonctionnelles `E` et `ℒ`

Référence : `Volume_I/Annexes/IWS_ANNEXE_B.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
sections `annexe-energie-hypotheses`, `annexe-energie-deux-fonctionnelles`,
`annexe-energie-equivalence`, `annexe-energie-derivee-flot`, `annexe-energie-partie-quadratique`,
`annexe-energie-entree-bornee`, `annexe-energie-effet-saut`.

## Traduction

* `‖H‖² = Σ_i ‖H_i‖²` (norme euclidienne de l'état empilé) est noté `sqH z`, de même `sqV z`.
  La norme Lean de `Fin N → InternalVec d` est la norme sup ; elle n'est pas utilisée.
* `E = Σ_i [½‖V_i‖² + ½ H_iᵀM(τ_i)H_i]` : `energyE`. `ℒ = E + ε Σ_i H_i·V_i` : `lyapL`.
  Les deux ne dépendent que de `H`, `V`, `τ`.
* Les sauts sont ceux de l'exécution hybride de A : `fullJumpStep` (vitesse et pression du nœud
  `jumpNode`), ainsi que ses composantes `jumpStepV` (vitesse) et `jumpStep` (pression).
* **Dérivée formelle** `formalDerivL` : évaluation, en un état `z` et un instant `t`, de la
  différentielle de `ℒ` sur le champ `F_A` de A (règle du produit écrite terme à terme, avec
  `DM(τ)[τ̇]` pour `Ṁ`). C'est une **fonction de l'état**. Aucun énoncé de ce fichier n'affirme que
  `ℒ` est dérivable le long d'une trajectoire, ni que sa dérivée vaut `formalDerivL` : le passage à
  une estimation le long d'un segment de Carathéodory, avec entrée seulement mesurable et bornée,
  relève de B2.
* `f_i = ζ tanh((ÃH)_i) + u_i(t)` : `forcing`.

## Hypothèse signalée

La borne `‖f_i‖ ≤ B = ζ√d + u_max` du manuscrit suppose `ζ ≥ 0`, ce que ni A (`FlowHyp`) ni le
manuscrit n'énoncent. Elle est prise ici comme hypothèse explicite (`hzeta`). Sans elle, la borne
vaut avec `|ζ|` (`norm_forcing_le_abs`), forme qui n'est pas celle du manuscrit.
-/

namespace IWS.AnnexB

open IWS _root_.Real
open scoped Matrix RealInnerProductSpace

variable {N d : ℕ}

/-! ## Définitions -/

/-- `‖V‖² = Σ_i ‖V_i‖²`. -/
noncomputable def sqV (z : ContinuousState N d) : ℝ := ∑ i, ‖z.V i‖ ^ 2

/-- `‖H‖² = Σ_i ‖H_i‖²`. -/
noncomputable def sqH (z : ContinuousState N d) : ℝ := ∑ i, ‖z.H i‖ ^ 2

/-- Terme croisé `Σ_i H_i·V_i`. -/
noncomputable def cross (z : ContinuousState N d) : ℝ := ∑ i, ⟪z.H i, z.V i⟫

/-- `Σ_i H_iᵀM(τ_i)H_i`. -/
noncomputable def quadM (lam : ℝ) (z : ContinuousState N d) : ℝ :=
  ∑ i, ⟪z.H i, Mmat_apply lam (z.tau i) (z.H i)⟫

/-- **Énergie sans terme croisé** `E = Σ_i [½‖V_i‖² + ½H_iᵀM(τ_i)H_i]`
(`annexe-energie-deux-fonctionnelles`). -/
noncomputable def energyE (lam : ℝ) (z : ContinuousState N d) : ℝ :=
  ∑ i, (1 / 2 * ‖z.V i‖ ^ 2 + 1 / 2 * ⟪z.H i, Mmat_apply lam (z.tau i) (z.H i)⟫)

/-- **Fonctionnelle** `ℒ = E + ε Σ_i H_i·V_i`. -/
noncomputable def lyapL (lam eps : ℝ) (z : ContinuousState N d) : ℝ :=
  energyE lam z + eps * cross z

theorem energyE_eq (lam : ℝ) (z : ContinuousState N d) :
    energyE lam z = sqV z / 2 + quadM lam z / 2 := by
  unfold energyE sqV quadM
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- `E` et `ℒ` ne dépendent que de `H`, `V`, `τ`. -/
theorem energyE_congr (lam : ℝ) {z z' : ContinuousState N d} (hH : z'.H = z.H)
    (hV : z'.V = z.V) (htau : z'.tau = z.tau) : energyE lam z' = energyE lam z := by
  unfold energyE; rw [hH, hV, htau]

theorem lyapL_congr (lam eps : ℝ) {z z' : ContinuousState N d} (hH : z'.H = z.H)
    (hV : z'.V = z.V) (htau : z'.tau = z.tau) : lyapL lam eps z' = lyapL lam eps z := by
  unfold lyapL cross; rw [energyE_congr lam hH hV htau, hH, hV]

/-! ## Bornes spectrales et coercivité -/

theorem inner_Mmat_apply_self (lam : ℝ) (tau y : InternalVec d) :
    ⟪y, Mmat_apply lam tau y⟫ = ∑ k, y k * (Mmat lam tau *ᵥ (⇑y : Fin d → ℝ)) k := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

/-- `M(τ)` est autoadjointe : `x·M(τ)y = M(τ)x·y`. -/
theorem inner_Mmat_apply_comm (lam : ℝ) (tau x y : InternalVec d) :
    ⟪x, Mmat_apply lam tau y⟫ = ⟪Mmat_apply lam tau x, y⟫ := by
  have hs : (Mmat lam tau)ᵀ = Mmat lam tau := Mmat_isSymm lam tau
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  show ∑ k, (Mmat lam tau *ᵥ (⇑y : Fin d → ℝ)) k * x k
    = ∑ k, y k * (Mmat lam tau *ᵥ (⇑x : Fin d → ℝ)) k
  have h1 := Matrix.dotProduct_mulVec (⇑y : Fin d → ℝ) (Mmat lam tau) (⇑x)
  rw [← Matrix.mulVec_transpose, hs] at h1
  simp only [dotProduct] at h1
  rw [h1]

/-- `m₀‖y‖² ≤ yᵀM(τ)y ≤ ‖y‖²`, pour tout `τ` (PR-B-trace), d'après `Mmat_quadratic_bounds`. -/
theorem quad_node_bounds {lam : ℝ} (hlam : 0 ≤ lam) (tau y : InternalVec d) :
    1 / (1 + lam) * ‖y‖ ^ 2 ≤ ⟪y, Mmat_apply lam tau y⟫ ∧ ⟪y, Mmat_apply lam tau y⟫ ≤ ‖y‖ ^ 2 := by
  rw [inner_Mmat_apply_self]; exact Mmat_quadratic_bounds lam tau y hlam

theorem sqV_nonneg (z : ContinuousState N d) : 0 ≤ sqV z :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem sqH_nonneg (z : ContinuousState N d) : 0 ≤ sqH z :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem norm_V_sq_le_sqV (z : ContinuousState N d) (i : Fin N) : ‖z.V i‖ ^ 2 ≤ sqV z :=
  Finset.single_le_sum (f := fun i => ‖z.V i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem norm_H_sq_le_sqH (z : ContinuousState N d) (i : Fin N) : ‖z.H i‖ ^ 2 ≤ sqH z :=
  Finset.single_le_sum (f := fun i => ‖z.H i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

namespace EnergyParams

variable (P : EnergyParams N d)

theorem quadM_bounds (hlam : 0 ≤ P.lam) (z : ContinuousState N d) :
    P.m0 * sqH z ≤ quadM P.lam z ∧ quadM P.lam z ≤ sqH z := by
  unfold sqH quadM EnergyParams.m0
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun i _ => (quad_node_bounds hlam (z.tau i) (z.H i)).1),
    Finset.sum_le_sum (fun i _ => (quad_node_bounds hlam (z.tau i) (z.H i)).2)⟩

/-- Coercivité : `E ≥ ½‖V‖² + (m₀/2)‖H‖²`. -/
theorem energyE_lower (hlam : 0 ≤ P.lam) (z : ContinuousState N d) :
    sqV z / 2 + P.m0 / 2 * sqH z ≤ energyE P.lam z := by
  rw [energyE_eq]; have := (P.quadM_bounds hlam z).1; linarith

/-- `E ≤ ½(‖V‖² + ‖H‖²)`, puisque `M ⪯ I`. -/
theorem energyE_upper (hlam : 0 ≤ P.lam) (z : ContinuousState N d) :
    energyE P.lam z ≤ (sqV z + sqH z) / 2 := by
  rw [energyE_eq]; have := (P.quadM_bounds hlam z).2; linarith

theorem energyE_nonneg (hlam : 0 ≤ P.lam) (z : ContinuousState N d) : 0 ≤ energyE P.lam z := by
  have := P.energyE_lower hlam z
  have := sqV_nonneg z; have := sqH_nonneg z; have := P.m0_pos hlam
  nlinarith

theorem sqV_le_energyE (hlam : 0 ≤ P.lam) (z : ContinuousState N d) :
    sqV z ≤ 2 * energyE P.lam z := by
  have := P.energyE_lower hlam z
  have := sqH_nonneg z; have := P.m0_pos hlam
  nlinarith

theorem sqH_le_energyE (hlam : 0 ≤ P.lam) (z : ContinuousState N d) :
    sqH z ≤ 2 * energyE P.lam z / P.m0 := by
  have := P.energyE_lower hlam z
  have := sqV_nonneg z; have hm := P.m0_pos hlam
  rw [le_div_iff₀ hm]; nlinarith

/-- `‖V_i‖ ≤ √(2E)`. -/
theorem norm_V_le_energyE (hlam : 0 ≤ P.lam) (z : ContinuousState N d) (i : Fin N) :
    ‖z.V i‖ ≤ √(2 * energyE P.lam z) :=
  Real.le_sqrt_of_sq_le ((norm_V_sq_le_sqV z i).trans (P.sqV_le_energyE hlam z))

/-- `‖H_i‖ ≤ √(2E/m₀)`. -/
theorem norm_H_le_energyE (hlam : 0 ≤ P.lam) (z : ContinuousState N d) (i : Fin N) :
    ‖z.H i‖ ≤ √(2 * energyE P.lam z / P.m0) :=
  Real.le_sqrt_of_sq_le ((norm_H_sq_le_sqH z i).trans (P.sqH_le_energyE hlam z))

end EnergyParams

/-- Cauchy–Schwarz : `|Σ_i H_i·V_i| ≤ ‖H‖ ‖V‖`. -/
theorem abs_cross_le (z : ContinuousState N d) : |cross z| ≤ √(sqH z) * √(sqV z) := by
  unfold cross sqH sqV
  calc |∑ i, ⟪z.H i, z.V i⟫| ≤ ∑ i, |⟪z.H i, z.V i⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖z.H i‖ * ‖z.V i‖ :=
        Finset.sum_le_sum (fun i _ => abs_real_inner_le_norm _ _)
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-! ## Équivalence entre `E` et `ℒ` -/

namespace EnergyParams

variable (P : EnergyParams N d)

/-- **Équivalence** (`annexe-energie-equivalence`, forme du manuscrit) : `c⁻E ≤ ℒ ≤ c⁺E`, pour
`λ ≥ 0` et `ε ≥ 0`. La positivité de `c⁻` est donnée séparément (`EnergyHyp.cminus_pos`). -/
theorem lyapL_equiv (hlam : 0 ≤ P.lam) (heps : 0 ≤ P.eps) (z : ContinuousState N d) :
    P.cminus * energyE P.lam z ≤ lyapL P.lam P.eps z
      ∧ lyapL P.lam P.eps z ≤ P.cplus * energyE P.lam z := by
  have hE : √(sqV z) ^ 2 / 2 + P.m0 / 2 * √(sqH z) ^ 2 ≤ energyE P.lam z := by
    rw [Real.sq_sqrt (sqV_nonneg z), Real.sq_sqrt (sqH_nonneg z)]
    exact P.energyE_lower hlam z
  exact equiv_bounds (P.m0_pos hlam) heps hE (abs_cross_le z)

end EnergyParams

/-- **E-B-c±** (enrichissement, séparé) : `(1-ε/√m₀)E ≤ ℒ ≤ (1+ε/√m₀)E`. -/
theorem EnergyParams.lyapL_equiv_sharp (P : EnergyParams N d) (hlam : 0 ≤ P.lam)
    (heps : 0 ≤ P.eps) (z : ContinuousState N d) :
    (1 - P.eps / √P.m0) * energyE P.lam z ≤ lyapL P.lam P.eps z
      ∧ lyapL P.lam P.eps z ≤ (1 + P.eps / √P.m0) * energyE P.lam z := by
  have hE : √(sqV z) ^ 2 / 2 + P.m0 / 2 * √(sqH z) ^ 2 ≤ energyE P.lam z := by
    rw [Real.sq_sqrt (sqV_nonneg z), Real.sq_sqrt (sqH_nonneg z)]
    exact P.energyE_lower hlam z
  exact equiv_bounds_sharp (P.m0_pos hlam) heps hE (abs_cross_le z)

namespace EnergyHyp

variable {P : EnergyParams N d} (h : EnergyHyp P)
include h

theorem lyapL_equiv (z : ContinuousState N d) :
    P.cminus * energyE P.lam z ≤ lyapL P.lam P.eps z
      ∧ lyapL P.lam P.eps z ≤ P.cplus * energyE P.lam z :=
  P.lyapL_equiv h.hlam h.eps_pos.le z

theorem lyapL_nonneg (z : ContinuousState N d) : 0 ≤ lyapL P.lam P.eps z :=
  le_trans (mul_nonneg h.cminus_pos.le (P.energyE_nonneg h.hlam z)) (h.lyapL_equiv z).1

theorem energyE_le_lyapL (z : ContinuousState N d) :
    energyE P.lam z ≤ lyapL P.lam P.eps z / P.cminus := by
  rw [le_div_iff₀ h.cminus_pos, mul_comm]; exact (h.lyapL_equiv z).1

/-- `‖H‖² ≤ 2ℒ/(c⁻m₀)`. -/
theorem sqH_le_lyapL (z : ContinuousState N d) :
    sqH z ≤ 2 * lyapL P.lam P.eps z / (P.cminus * P.m0) := by
  have h1 := P.sqH_le_energyE h.hlam z
  have h2 := h.energyE_le_lyapL z
  have hm := h.m0_pos; have hc := h.cminus_pos
  calc sqH z ≤ 2 * energyE P.lam z / P.m0 := h1
    _ ≤ 2 * (lyapL P.lam P.eps z / P.cminus) / P.m0 := by gcongr
    _ = 2 * lyapL P.lam P.eps z / (P.cminus * P.m0) := by field_simp

/-- `‖V‖² ≤ 2ℒ/c⁻`. -/
theorem sqV_le_lyapL (z : ContinuousState N d) :
    sqV z ≤ 2 * lyapL P.lam P.eps z / P.cminus := by
  have h1 := P.sqV_le_energyE h.hlam z
  have h2 := h.energyE_le_lyapL z
  calc sqV z ≤ 2 * energyE P.lam z := h1
    _ ≤ 2 * (lyapL P.lam P.eps z / P.cminus) := by gcongr
    _ = 2 * lyapL P.lam P.eps z / P.cminus := by ring

/-- `‖H_i‖ ≤ √(2ℒ/(c⁻m₀))` (borne utilisée par `ν`). -/
theorem norm_H_le_lyapL (z : ContinuousState N d) (i : Fin N) :
    ‖z.H i‖ ≤ √(2 * lyapL P.lam P.eps z / (P.cminus * P.m0)) :=
  Real.le_sqrt_of_sq_le ((norm_H_sq_le_sqH z i).trans (h.sqH_le_lyapL z))

/-- `‖V_i‖ ≤ √(2ℒ/c⁻)` (borne utilisée par `ν`). -/
theorem norm_V_le_lyapL (z : ContinuousState N d) (i : Fin N) :
    ‖z.V i‖ ≤ √(2 * lyapL P.lam P.eps z / P.cminus) :=
  Real.le_sqrt_of_sq_le ((norm_V_sq_le_sqV z i).trans (h.sqV_le_lyapL z))

/-- `ℒ ≤ (c⁺/2)(‖V‖² + ‖H‖²)`. -/
theorem lyapL_le_half_cplus (z : ContinuousState N d) :
    lyapL P.lam P.eps z ≤ P.cplus / 2 * (sqV z + sqH z) := by
  have h1 := (h.lyapL_equiv z).2
  have h2 := P.energyE_upper h.hlam z
  have := h.cplus_pos
  nlinarith

end EnergyHyp

/-! ## Effet exact des sauts -/

section Jumps

/-- Variation de `E` quand seule la vitesse d'un nœud `k` change. -/
theorem energyE_sub_of_single (lam : ℝ) {z z' : ContinuousState N d} (k : Fin N)
    (hH : z'.H = z.H) (htau : z'.tau = z.tau) (hV : ∀ i, i ≠ k → z'.V i = z.V i) :
    energyE lam z' - energyE lam z = 1 / 2 * ‖z'.V k‖ ^ 2 - 1 / 2 * ‖z.V k‖ ^ 2 := by
  unfold energyE
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · rw [hH, htau]; ring
  · intro i _ hik; rw [hH, htau, hV i hik]; ring
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Variation du terme croisé quand seule la vitesse d'un nœud `k` change. -/
theorem cross_sub_of_single {z z' : ContinuousState N d} (k : Fin N)
    (hH : z'.H = z.H) (hV : ∀ i, i ≠ k → z'.V i = z.V i) :
    cross z' - cross z = ⟪z.H k, z'.V k⟫ - ⟪z.H k, z.V k⟫ := by
  unfold cross
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · rw [hH]
  · intro i _ hik; rw [hH, hV i hik]; ring
  · intro hk; exact absurd (Finset.mem_univ k) hk

theorem fullJumpStep_eq_self_of_not (z : ContinuousState N d) (Θ rP rV : ℝ)
    (hn : ¬ ∃ i, z.P i = Θ) : fullJumpStep z Θ rP rV = z := by
  simp [fullJumpStep, hn]

theorem fullJumpStep_V_jumpNode (z : ContinuousState N d) (Θ rP rV : ℝ) (hg : ∃ i, z.P i = Θ) :
    (fullJumpStep z Θ rP rV).V (jumpNode z Θ hg) = rV • z.V (jumpNode z Θ hg) := by
  rw [fullJumpStep_V_eq_jumpStepV_V]; exact jumpStepV_V_jumpNode z Θ rV hg

theorem fullJumpStep_V_ne (z : ContinuousState N d) (Θ rP rV : ℝ) (hg : ∃ i, z.P i = Θ)
    (i : Fin N) (hi : i ≠ jumpNode z Θ hg) : (fullJumpStep z Θ rP rV).V i = z.V i := by
  rw [fullJumpStep_V_eq_jumpStepV_V]; exact jumpStepV_V_eq_self z Θ rV hg i hi

/-- **Effet exact d'un saut sur `E`** (`annexe-energie-effet-saut`) :
`E⁺ = E⁻ - ½(1-r_V²)‖V_{i*}⁻‖²`, `i* = jumpNode`. -/
theorem energyE_fullJumpStep (lam : ℝ) (z : ContinuousState N d) (Θ rP rV : ℝ)
    (hg : ∃ i, z.P i = Θ) :
    energyE lam (fullJumpStep z Θ rP rV)
      = energyE lam z - 1 / 2 * (1 - rV ^ 2) * ‖z.V (jumpNode z Θ hg)‖ ^ 2 := by
  have hd := energyE_sub_of_single lam (z := z) (z' := fullJumpStep z Θ rP rV) (jumpNode z Θ hg)
    (fullJumpStep_H z Θ rP rV) (fullJumpStep_tau z Θ rP rV)
    (fullJumpStep_V_ne z Θ rP rV hg)
  rw [fullJumpStep_V_jumpNode, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hd
  linarith

/-- `E⁺ ≤ E⁻` pour `r_V² ≤ 1`, que le garde soit actif ou non. -/
theorem energyE_fullJumpStep_le (lam : ℝ) (z : ContinuousState N d) (Θ rP rV : ℝ)
    (hrV : rV ^ 2 ≤ 1) : energyE lam (fullJumpStep z Θ rP rV) ≤ energyE lam z := by
  by_cases hg : ∃ i, z.P i = Θ
  · rw [energyE_fullJumpStep lam z Θ rP rV hg]
    have : 0 ≤ 1 / 2 * (1 - rV ^ 2) * ‖z.V (jumpNode z Θ hg)‖ ^ 2 := by
      have : 0 ≤ 1 - rV ^ 2 := by linarith
      positivity
    linarith
  · rw [fullJumpStep_eq_self_of_not z Θ rP rV hg]

/-- **Effet exact d'un saut sur `ℒ`** : `Δℒ = -½(1-r_V)(1+r_V)‖V‖² - ε(1-r_V)H·V`, avec
`H = H_{i*}⁻`, `V = V_{i*}⁻`. -/
theorem lyapL_fullJumpStep_sub (lam eps : ℝ) (z : ContinuousState N d) (Θ rP rV : ℝ)
    (hg : ∃ i, z.P i = Θ) :
    lyapL lam eps (fullJumpStep z Θ rP rV) - lyapL lam eps z
      = -(1 / 2) * (1 - rV) * (1 + rV) * ‖z.V (jumpNode z Θ hg)‖ ^ 2
        - eps * (1 - rV) * ⟪z.H (jumpNode z Θ hg), z.V (jumpNode z Θ hg)⟫ := by
  have hE := energyE_fullJumpStep lam z Θ rP rV hg
  have hc := cross_sub_of_single (z := z) (z' := fullJumpStep z Θ rP rV) (jumpNode z Θ hg)
    (fullJumpStep_H z Θ rP rV) (fullJumpStep_V_ne z Θ rP rV hg)
  rw [fullJumpStep_V_jumpNode, real_inner_smul_right] at hc
  unfold lyapL
  have : lyapL lam eps z = energyE lam z + eps * cross z := rfl
  linear_combination hE + eps * hc

/-- **Saut, forme additive** : `Δℒ ≤ (ε²/2)‖H_{i*}⁻‖²`, uniforme en `r_V ∈ [0,1]`. -/
theorem lyapL_fullJumpStep_sub_le (lam eps : ℝ) (heps : 0 ≤ eps) (z : ContinuousState N d)
    (Θ rP rV : ℝ) (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1) (hg : ∃ i, z.P i = Θ) :
    lyapL lam eps (fullJumpStep z Θ rP rV) - lyapL lam eps z
      ≤ eps ^ 2 / 2 * ‖z.H (jumpNode z Θ hg)‖ ^ 2 := by
  rw [lyapL_fullJumpStep_sub lam eps z Θ rP rV hg]
  refine jump_increment hrV0 hrV1 heps ?_
  have := abs_real_inner_le_norm (z.H (jumpNode z Θ hg)) (z.V (jumpNode z Θ hg))
  linarith [neg_abs_le ⟪z.H (jumpNode z Θ hg), z.V (jumpNode z Θ hg)⟫]

/-- **E-B-saut** (enrichissement, séparé) : `Δℒ ≤ (1-r_V)ε²‖H_{i*}⁻‖²/(2(1+r_V))`. -/
theorem lyapL_fullJumpStep_sub_le_sharp (lam eps : ℝ) (heps : 0 ≤ eps)
    (z : ContinuousState N d) (Θ rP rV : ℝ) (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1)
    (hg : ∃ i, z.P i = Θ) :
    lyapL lam eps (fullJumpStep z Θ rP rV) - lyapL lam eps z
      ≤ (1 - rV) / (2 * (1 + rV)) * eps ^ 2 * ‖z.H (jumpNode z Θ hg)‖ ^ 2 := by
  rw [lyapL_fullJumpStep_sub lam eps z Θ rP rV hg]
  refine jump_increment_sharp hrV0 hrV1 heps ?_
  have := abs_real_inner_le_norm (z.H (jumpNode z Θ hg)) (z.V (jumpNode z Θ hg))
  linarith [neg_abs_le ⟪z.H (jumpNode z Θ hg), z.V (jumpNode z Θ hg)⟫]

/-- Forme additive pour tout état (garde actif ou non) : `Δℒ ≤ (ε²/2)‖H‖²`. -/
theorem lyapL_fullJumpStep_sub_le_sqH (lam eps : ℝ) (heps : 0 ≤ eps) (z : ContinuousState N d)
    (Θ rP rV : ℝ) (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1) :
    lyapL lam eps (fullJumpStep z Θ rP rV) - lyapL lam eps z ≤ eps ^ 2 / 2 * sqH z := by
  by_cases hg : ∃ i, z.P i = Θ
  · refine (lyapL_fullJumpStep_sub_le lam eps heps z Θ rP rV hrV0 hrV1 hg).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_H_sq_le_sqH z _) (by positivity)
  · rw [fullJumpStep_eq_self_of_not z Θ rP rV hg, sub_self]
    have := sqH_nonneg z; positivity

/-- **Saut, forme multiplicative** (`annexe-energie-effet-saut`) : `ℒ⁺ ≤ (1+q)ℒ⁻`,
`q = ε²/(c⁻m₀)`, pour tout état et `r_V ∈ [0,1]`. -/
theorem EnergyHyp.lyapL_fullJumpStep_le {P : EnergyParams N d} (h : EnergyHyp P)
    (z : ContinuousState N d) (Θ rP rV : ℝ) (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1) :
    lyapL P.lam P.eps (fullJumpStep z Θ rP rV) ≤ (1 + P.q) * lyapL P.lam P.eps z := by
  have hinc := lyapL_fullJumpStep_sub_le_sqH P.lam P.eps h.eps_pos.le z Θ rP rV hrV0 hrV1
  have hH := h.sqH_le_lyapL z
  rw [← Real.sq_sqrt (sqH_nonneg z)] at hinc hH
  exact jump_mult h.cminus_pos h.m0_pos hinc hH

/-! ### Composantes du saut : `jumpStepV` et `jumpStep` -/

theorem jumpStepV_H_eq (z : ContinuousState N d) (Θ rV : ℝ) : (jumpStepV z Θ rV).H = z.H := by
  unfold jumpStepV; split_ifs <;> rfl

theorem jumpStepV_tau_eq (z : ContinuousState N d) (Θ rV : ℝ) :
    (jumpStepV z Θ rV).tau = z.tau := by
  unfold jumpStepV; split_ifs <;> rfl

theorem jumpStep_H_eq (z : ContinuousState N d) (Θ rP : ℝ) : (jumpStep z Θ rP).H = z.H := by
  unfold jumpStep; split_ifs <;> rfl

theorem jumpStep_V_eq (z : ContinuousState N d) (Θ rP : ℝ) : (jumpStep z Θ rP).V = z.V := by
  unfold jumpStep; split_ifs <;> rfl

theorem jumpStep_tau_eq (z : ContinuousState N d) (Θ rP : ℝ) :
    (jumpStep z Θ rP).tau = z.tau := by
  unfold jumpStep; split_ifs <;> rfl

/-- Le saut de pression seul ne change ni `E` ni `ℒ`. -/
theorem lyapL_jumpStep (lam eps : ℝ) (z : ContinuousState N d) (Θ rP : ℝ) :
    lyapL lam eps (jumpStep z Θ rP) = lyapL lam eps z :=
  lyapL_congr lam eps (jumpStep_H_eq z Θ rP) (jumpStep_V_eq z Θ rP) (jumpStep_tau_eq z Θ rP)

theorem energyE_jumpStep (lam : ℝ) (z : ContinuousState N d) (Θ rP : ℝ) :
    energyE lam (jumpStep z Θ rP) = energyE lam z :=
  energyE_congr lam (jumpStep_H_eq z Θ rP) (jumpStep_V_eq z Θ rP) (jumpStep_tau_eq z Θ rP)

/-- Le saut de vitesse seul a le même effet sur `ℒ` que le saut complet. -/
theorem lyapL_jumpStepV (lam eps : ℝ) (z : ContinuousState N d) (Θ rP rV : ℝ) :
    lyapL lam eps (jumpStepV z Θ rV) = lyapL lam eps (fullJumpStep z Θ rP rV) :=
  lyapL_congr lam eps
    ((jumpStepV_H_eq z Θ rV).trans (fullJumpStep_H z Θ rP rV).symm)
    (fullJumpStep_V_eq_jumpStepV_V z Θ rP rV).symm
    ((jumpStepV_tau_eq z Θ rV).trans (fullJumpStep_tau z Θ rP rV).symm)

theorem energyE_jumpStepV (lam : ℝ) (z : ContinuousState N d) (Θ rP rV : ℝ) :
    energyE lam (jumpStepV z Θ rV) = energyE lam (fullJumpStep z Θ rP rV) :=
  energyE_congr lam
    ((jumpStepV_H_eq z Θ rV).trans (fullJumpStep_H z Θ rP rV).symm)
    (fullJumpStep_V_eq_jumpStepV_V z Θ rP rV).symm
    ((jumpStepV_tau_eq z Θ rV).trans (fullJumpStep_tau z Θ rP rV).symm)

end Jumps

/-! ## Entrée bornée -/

section Input

/-- `f_i(t) = ζ tanh((ÃH)_i) + u_i(t)` (`annexe-energie-hypotheses`). -/
noncomputable def forcing (G : Graph N) (zeta : ℝ) (u : ℝ → Fin N → InternalVec d) (t : ℝ)
    (z : ContinuousState N d) (i : Fin N) : InternalVec d :=
  zeta • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i) + u t i

/-- `V̇_i = -Γ(τ_i)V_i - M(τ_i)H_i + f_i(t)`. -/
theorem F_A_V_eq_forcing (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (z : ContinuousState N d) (i : Fin N) :
    F_A_V G lam gamma0 gamma1 zeta u t z i
      = -(Gamma gamma0 gamma1 (z.tau i)) • z.V i - Mmat_apply lam (z.tau i) (z.H i)
        + forcing G zeta u t z i := by
  unfold F_A_V forcing; abel

/-- **Borne de l'entrée** : `‖f_i(t)‖ ≤ B = ζ√d + u_max`, pour `ζ ≥ 0` (hypothèse signalée). -/
theorem EnergyParams.norm_forcing_le (P : EnergyParams N d) (G : Graph N)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (z : ContinuousState N d) (i : Fin N)
    (hzeta : 0 ≤ P.zeta) (hu : ‖u t i‖ ≤ P.umax) : ‖forcing G P.zeta u t z i‖ ≤ P.B := by
  unfold forcing EnergyParams.B
  calc _ ≤ ‖P.zeta • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)‖ + ‖u t i‖ :=
        norm_add_le _ _
    _ ≤ P.zeta * √d + P.umax := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hzeta]
        gcongr
        exact norm_blockTanh_le_sqrt _

/-- Généralisation hors manuscrit : sans hypothèse de signe, `‖f_i(t)‖ ≤ |ζ|√d + u_max`. -/
theorem norm_forcing_le_abs (G : Graph N) (zeta umax : ℝ) (u : ℝ → Fin N → InternalVec d)
    (t : ℝ) (z : ContinuousState N d) (i : Fin N) (hu : ‖u t i‖ ≤ umax) :
    ‖forcing G zeta u t z i‖ ≤ |zeta| * √d + umax := by
  unfold forcing
  calc _ ≤ ‖zeta • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)‖ + ‖u t i‖ :=
        norm_add_le _ _
    _ ≤ |zeta| * √d + umax := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact norm_blockTanh_le_sqrt _

end Input

/-! ## Dérivée formelle de `ℒ` -/

section FormalDerivative

/-- `DM(τ)[h] y`, vecteur de `InternalVec d`. -/
noncomputable def DMvec (lam : ℝ) (tau h y : InternalVec d) : InternalVec d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (DMmat lam tau h *ᵥ (⇑y : Fin d → ℝ))

/-- **Dérivée formelle de `ℒ`** en l'état `z` et à l'instant `t` : différentielle de
`ℒ = Σ_i [½‖V_i‖² + ½H_iᵀM(τ_i)H_i + εH_i·V_i]` évaluée sur le champ `F_A` de A, par la règle du
produit, `Ṁ_i` étant remplacé par `DM(τ_i)[τ̇_i]`. Fonction de l'état ; aucune dérivabilité le long
d'une trajectoire n'est affirmée (B2). -/
noncomputable def formalDerivL (P : EnergyParams N d) (G : Graph N)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (z : ContinuousState N d) : ℝ :=
  ∑ i,
    (⟪z.V i, F_A_V G P.lam P.gamma0 P.gamma1 P.zeta u t z i⟫
      + 1 / 2 * (⟪F_A_H z i, Mmat_apply P.lam (z.tau i) (z.H i)⟫
        + ⟪z.H i, Mmat_apply P.lam (z.tau i) (F_A_H z i)⟫
        + ⟪z.H i, DMvec P.lam (z.tau i) (F_A_tau G P.alpha P.beta z i) (z.H i)⟫)
      + P.eps * (⟪F_A_H z i, z.V i⟫ + ⟪z.H i, F_A_V G P.lam P.gamma0 P.gamma1 P.zeta u t z i⟫))

variable (P : EnergyParams N d) (G : Graph N) (u : ℝ → Fin N → InternalVec d) (t : ℝ)
  (z : ContinuousState N d)

/-- **Identité de `annexe-energie-derivee-flot`** (« en additionnant ») : les termes mixtes
`V_iᵀM_iH_i` s'annulent, et
`ℒ̇ = Σ_i [-(Γ_i-ε)‖V_i‖² - εH_iᵀM_iH_i - εΓ_iH_i·V_i + ½H_iᵀṀ_iH_i + V_i·f_i + εH_i·f_i]`. -/
theorem formalDerivL_eq :
    formalDerivL P G u t z
      = ∑ i,
        (-(Gamma P.gamma0 P.gamma1 (z.tau i) - P.eps) * ‖z.V i‖ ^ 2
          - P.eps * ⟪z.H i, Mmat_apply P.lam (z.tau i) (z.H i)⟫
          - P.eps * (Gamma P.gamma0 P.gamma1 (z.tau i) * ⟪z.H i, z.V i⟫)
          + 1 / 2 * ⟪z.H i, DMvec P.lam (z.tau i) (F_A_tau G P.alpha P.beta z i) (z.H i)⟫
          + ⟪z.V i, forcing G P.zeta u t z i⟫
          + P.eps * ⟪z.H i, forcing G P.zeta u t z i⟫) := by
  unfold formalDerivL
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hsym : ⟪z.H i, Mmat_apply P.lam (z.tau i) (z.V i)⟫
      = ⟪z.V i, Mmat_apply P.lam (z.tau i) (z.H i)⟫ := by
    rw [inner_Mmat_apply_comm, real_inner_comm]
  simp only [F_A_H, F_A_V_eq_forcing, inner_add_right, inner_sub_right,
    real_inner_smul_right, hsym, real_inner_self_eq_norm_sq]
  ring

theorem Gamma_ge (hgamma1 : 0 ≤ P.gamma1) (i : Fin N) :
    P.gamma0 ≤ Gamma P.gamma0 P.gamma1 (z.tau i) := by
  unfold Gamma; nlinarith [norm_nonneg (z.tau i)]

theorem Gamma_le (hgamma1 : 0 ≤ P.gamma1) (i : Fin N) (hτ : ‖z.tau i‖ ≤ P.taubar) :
    Gamma P.gamma0 P.gamma1 (z.tau i) ≤ P.Gbar := by
  unfold Gamma EnergyParams.Gbar; nlinarith

/-- `‖τ̇_i‖ ≤ α√d + βτ̄` dès que `‖τ_i‖ ≤ τ̄`. -/
theorem norm_F_A_tau_le (halpha : 0 ≤ P.alpha) (hbeta : 0 ≤ P.beta) (i : Fin N)
    (hτ : ‖z.tau i‖ ≤ P.taubar) :
    ‖F_A_tau G P.alpha P.beta z i‖ ≤ P.alpha * √d + P.beta * P.taubar := by
  unfold F_A_tau
  calc _ ≤ ‖P.alpha • blockTanh ((matMul (normalizedAdjacencyMatrix G) z.H) i)‖
        + ‖P.beta • z.tau i‖ := norm_sub_le _ _
    _ ≤ _ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg halpha,
          abs_of_nonneg hbeta]
        gcongr
        exact norm_blockTanh_le_sqrt _

/-- `½H_iᵀṀ_iH_i ≤ (μ/2)‖H_i‖²`, via `DMmat_mulVec_norm_le_of_le` (A). -/
theorem inner_DMvec_le (hlam : 0 ≤ P.lam) (halpha : 0 ≤ P.alpha) (hbeta : 0 ≤ P.beta)
    (htaubar : 0 ≤ P.taubar) (i : Fin N) (hτ : ‖z.tau i‖ ≤ P.taubar) :
    ⟪z.H i, DMvec P.lam (z.tau i) (F_A_tau G P.alpha P.beta z i) (z.H i)⟫
      ≤ P.mu * ‖z.H i‖ ^ 2 := by
  have hb := DMmat_mulVec_norm_le_of_le P.lam P.alpha P.beta P.taubar (z.tau i)
    (F_A_tau G P.alpha P.beta z i) (z.H i) hlam halpha hbeta htaubar
    (norm_F_A_tau_le P G z halpha hbeta i hτ)
  calc _ ≤ ‖z.H i‖ * ‖DMvec P.lam (z.tau i) (F_A_tau G P.alpha P.beta z i) (z.H i)‖ :=
        real_inner_le_norm _ _
    _ ≤ ‖z.H i‖ * (P.mu * ‖z.H i‖) := by
        gcongr; exact hb
    _ = P.mu * ‖z.H i‖ ^ 2 := by ring

/-- **Partie quadratique** (`annexe-energie-partie-quadratique`), majoration ponctuelle :
`ℒ̇_formelle ≤ -A_V‖V‖² - A_H‖H‖² + Σ V_i·f_i + εΣ H_i·f_i`, sous `‖τ_i‖ ≤ τ̄` pour tout `i`. -/
theorem formalDerivL_le_quadratic (hlam : 0 ≤ P.lam) (hgamma0 : 0 ≤ P.gamma0)
    (hgamma1 : 0 ≤ P.gamma1) (halpha : 0 ≤ P.alpha) (hbeta : 0 ≤ P.beta)
    (htaubar : 0 ≤ P.taubar) (heps : 0 ≤ P.eps) (hτ : ∀ i, ‖z.tau i‖ ≤ P.taubar) :
    formalDerivL P G u t z
      ≤ -P.AV * sqV z - P.AH * sqH z
        + ∑ i, ⟪z.V i, forcing G P.zeta u t z i⟫
        + P.eps * ∑ i, ⟪z.H i, forcing G P.zeta u t z i⟫ := by
  have heq : formalDerivL P G u t z
      = -(∑ i, (Gamma P.gamma0 P.gamma1 (z.tau i) - P.eps) * ‖z.V i‖ ^ 2)
        - P.eps * quadM P.lam z
        - P.eps * (∑ i, Gamma P.gamma0 P.gamma1 (z.tau i) * ⟪z.H i, z.V i⟫)
        + (∑ i, ⟪z.H i, DMvec P.lam (z.tau i) (F_A_tau G P.alpha P.beta z i) (z.H i)⟫) / 2
        + ∑ i, ⟪z.V i, forcing G P.zeta u t z i⟫
        + P.eps * ∑ i, ⟪z.H i, forcing G P.zeta u t z i⟫ := by
    rw [formalDerivL_eq]
    simp only [quadM, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  set Γ := fun i => Gamma P.gamma0 P.gamma1 (z.tau i) with hΓ
  set S1 := ∑ i, (Γ i - P.eps) * ‖z.V i‖ ^ 2
  set Xg := ∑ i, Γ i * ⟪z.H i, z.V i⟫
  set Qd := ∑ i, ⟪z.H i, DMvec P.lam (z.tau i) (F_A_tau G P.alpha P.beta z i) (z.H i)⟫
  -- `S1 ≥ (γ₀ - ε)‖V‖²`
  have hS1 : (P.gamma0 - P.eps) * sqV z ≤ S1 := by
    unfold sqV; rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (by linarith [Gamma_ge P z hgamma1 i]) (sq_nonneg _))
  -- `|Xg| ≤ Γ̄ ‖H‖ ‖V‖`
  have hXg : |Xg| ≤ P.Gbar * √(sqH z) * √(sqV z) := by
    have hG0 : 0 ≤ P.Gbar := le_trans hgamma0 (P.gamma0_le_Gbar hgamma1 htaubar)
    calc |Xg| ≤ ∑ i, |Γ i * ⟪z.H i, z.V i⟫| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, P.Gbar * (‖z.H i‖ * ‖z.V i‖) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hΓ0 : 0 ≤ Γ i := le_trans hgamma0 (Gamma_ge P z hgamma1 i)
          rw [abs_mul, abs_of_nonneg hΓ0]
          exact mul_le_mul (Gamma_le P z hgamma1 i (hτ i)) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) hG0
      _ = P.Gbar * ∑ i, ‖z.H i‖ * ‖z.V i‖ := by rw [Finset.mul_sum]
      _ ≤ P.Gbar * (√(sqH z) * √(sqV z)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hG0
      _ = _ := by ring
  have hQM : P.m0 * √(sqH z) ^ 2 ≤ quadM P.lam z := by
    rw [Real.sq_sqrt (sqH_nonneg z)]; exact (P.quadM_bounds hlam z).1
  have hQd : Qd ≤ P.mu * √(sqH z) ^ 2 := by
    rw [Real.sq_sqrt (sqH_nonneg z)]; unfold sqH; rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => inner_DMvec_le P G z hlam halpha hbeta htaubar i (hτ i))
  have hq := quadratic_part (g0 := P.gamma0) (P.m0_pos hlam) heps hXg hQM hQd
  rw [Real.sq_sqrt (sqV_nonneg z), Real.sq_sqrt (sqH_nonneg z)] at hq
  have hS1' : -S1 ≤ -(P.gamma0 - P.eps) * sqV z := by linarith
  rw [heq]
  unfold EnergyParams.AV EnergyParams.AH
  linarith

/-- **Absorption de l'entrée bornée** (`annexe-energie-entree-bornee`), majoration ponctuelle :
`ℒ̇_formelle ≤ -(A_V/2)‖V‖² - (A_H/2)‖H‖² + b`, pour une entrée `‖u_i(t)‖ ≤ u_max` à l'instant `t`. -/
theorem EnergyHyp.formalDerivL_le_absorbed (h : EnergyHyp P) (hzeta : 0 ≤ P.zeta)
    (hu : ∀ i, ‖u t i‖ ≤ P.umax) (hτ : ∀ i, ‖z.tau i‖ ≤ P.taubar) :
    formalDerivL P G u t z ≤ -(P.AV / 2) * sqV z - P.AH / 2 * sqH z + P.b := by
  have hq := formalDerivL_le_quadratic P G u t z h.hlam h.gamma0_pos.le h.hgamma1 h.halpha
    h.hbeta h.htaubar h.eps_pos.le hτ
  have hAV := h.AV_pos
  have hAH := h.AH_pos
  have heps := h.eps_pos.le
  have hf : ∀ i, ‖forcing G P.zeta u t z i‖ ≤ P.B := fun i =>
    P.norm_forcing_le G u t z i hzeta (hu i)
  have hFv : ∑ i, ⟪z.V i, forcing G P.zeta u t z i⟫
      ≤ P.AV / 2 * sqV z + (N : ℝ) * (P.B ^ 2 / (2 * P.AV)) := by
    have e : ∑ i, (P.AV / 2 * ‖z.V i‖ ^ 2 + P.B ^ 2 / (2 * P.AV))
        = P.AV / 2 * sqV z + (N : ℝ) * (P.B ^ 2 / (2 * P.AV)) := by
      unfold sqV
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [← e]
    refine Finset.sum_le_sum (fun i _ => ?_)
    calc _ ≤ ‖z.V i‖ * ‖forcing G P.zeta u t z i‖ := real_inner_le_norm _ _
      _ ≤ ‖z.V i‖ * P.B := mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)
      _ = P.B * ‖z.V i‖ := mul_comm _ _
      _ ≤ _ := young_node hAV
  have hFh : P.eps * ∑ i, ⟪z.H i, forcing G P.zeta u t z i⟫
      ≤ P.AH / 2 * sqH z + (N : ℝ) * ((P.eps * P.B) ^ 2 / (2 * P.AH)) := by
    have e : ∑ i, (P.AH / 2 * ‖z.H i‖ ^ 2 + (P.eps * P.B) ^ 2 / (2 * P.AH))
        = P.AH / 2 * sqH z + (N : ℝ) * ((P.eps * P.B) ^ 2 / (2 * P.AH)) := by
      unfold sqH
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [← e, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    calc _ ≤ P.eps * (‖z.H i‖ * ‖forcing G P.zeta u t z i‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) heps
      _ ≤ P.eps * (‖z.H i‖ * P.B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)) heps
      _ = (P.eps * P.B) * ‖z.H i‖ := by ring
      _ ≤ _ := young_node hAH
  have hb : (N : ℝ) * (P.B ^ 2 / (2 * P.AV)) + (N : ℝ) * ((P.eps * P.B) ^ 2 / (2 * P.AH))
      = P.b := by
    unfold EnergyParams.b; field_simp
  linarith

/-- **Forme linéaire** `ℒ̇_formelle ≤ -2aℒ + b`, majoration ponctuelle en l'état `z`. -/
theorem EnergyHyp.formalDerivL_le (h : EnergyHyp P) (hzeta : 0 ≤ P.zeta)
    (hu : ∀ i, ‖u t i‖ ≤ P.umax) (hτ : ∀ i, ‖z.tau i‖ ≤ P.taubar) :
    formalDerivL P G u t z ≤ -2 * P.a * lyapL P.lam P.eps z + P.b := by
  have h1 := h.formalDerivL_le_absorbed P G u t z hzeta hu hτ
  have hL := h.lyapL_le_half_cplus z
  rw [← Real.sq_sqrt (sqV_nonneg z), ← Real.sq_sqrt (sqH_nonneg z)] at h1 hL
  have h2 := to_linear_form (b := P.b) h.AV_pos h.AH_pos h.cplus_pos hL
  have ha : P.a = min P.AV P.AH / (2 * P.cplus) := rfl
  rw [ha]; linarith

end FormalDerivative

end IWS.AnnexB
