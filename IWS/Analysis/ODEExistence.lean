import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Existence des courbes intégrales sur un intervalle déclaré : outils génériques

Lemmes génériques (G10a, palier P1a), indépendants de tout modèle IWS.

* `isIntegralCurveOn_Icc_self` : sur l'intervalle dégénéré `[a, a]` (durée nulle), **toute**
  courbe est une courbe intégrale. Le cas `T = 0` est ainsi traité explicitement.
* `exists_isIntegralCurveOn_Icc_of_lipschitzWith` : un champ autonome **globalement**
  lipschitzien et **borné** admet, depuis tout état, une courbe intégrale sur tout `[a, b]`
  (Picard–Lindelöf de Mathlib, en un seul pas).
* `exists_lipschitzWith_comp_of_locallyLipschitz` : un champ localement lipschitzien, composé avec
  une application 1-lipschitzienne d'image bornée (une **troncature**), est globalement
  lipschitzien et borné.
* `coordClamp R` : rabot coordonnée par coordonnée sur `EuclideanSpace ℝ ι`. Il est
  1-lipschitzien, d'image bornée, il **réduit chaque coordonnée en valeur absolue** et il vaut
  l'identité sur le cube `{∀ i, |z i| ≤ R}`.
* `norm_le_of_hasDerivWithinAt_Icc` : Grönwall sur `[a, b]` à partir de dérivées **intérieures
  à `[a, b]`** (la forme que donne `IsIntegralCurveOn`), avec une borne **uniforme** sur
  l'intervalle.

Ces lemmes ne disent rien d'un champ localement lipschitzien quelconque. L'existence sur un
intervalle déclaré pour un champ particulier demande en plus une **borne a priori**, propre à ce
champ, qui s'applique aux solutions des champs tronqués (voir `IWS.AnnexG.ScalarInstance`).
-/

open Set Metric
open scoped NNReal

namespace IWS.Analysis

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Durée nulle.** Sur `[a, a]`, toute courbe est une courbe intégrale de tout champ. -/
theorem isIntegralCurveOn_Icc_self (γ : ℝ → E) (v : ℝ → E → E) (a : ℝ) :
    IsIntegralCurveOn γ v (Icc a a) := by
  intro t ht
  rw [Icc_self] at ht ⊢
  rw [mem_singleton_iff.1 ht]
  rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]
  exact Filter.tendsto_bot

/-- **Existence sur `[a, b]` pour un champ globalement lipschitzien et borné.** Application
directe de Picard–Lindelöf avec la boule de rayon `L·(b − a)`. Le cas `a = b` est inclus. -/
theorem exists_isIntegralCurveOn_Icc_of_lipschitzWith [CompleteSpace E] {f : E → E} {K L : ℝ≥0}
    (hK : LipschitzWith K f) (hL : ∀ x, ‖f x‖ ≤ L) (x : E) {a b : ℝ} (hab : a ≤ b) :
    ∃ γ : ℝ → E, γ a = x ∧ IsIntegralCurveOn γ (fun _ => f) (Icc a b) := by
  have hPL : IsPicardLindelof (fun _ => f) (⟨a, left_mem_Icc.2 hab⟩ : Icc a b) x
      ⟨L * (b - a), mul_nonneg L.2 (sub_nonneg.2 hab)⟩ 0 L K :=
    { lipschitzOnWith := fun _ _ => hK.lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ y _ => hL y
      mul_max_le := by simp [max_eq_left (sub_nonneg.2 hab)]; rfl }
  obtain ⟨γ, h0, hγ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨γ, h0, fun t ht => hγ t ht⟩

omit [NormedSpace ℝ E] in
/-- **Troncature.** Un champ localement lipschitzien composé avec une application 1-lipschitzienne
d'image contenue dans une boule est globalement lipschitzien et borné. -/
theorem exists_lipschitzWith_comp_of_locallyLipschitz [ProperSpace E] {f : E → E}
    (hf : LocallyLipschitz f) {ρ : E → E} (hρ : LipschitzWith 1 ρ) {R : ℝ}
    (hR : ∀ x, ‖ρ x‖ ≤ R) :
    ∃ K L : ℝ≥0, LipschitzWith K (fun x => f (ρ x)) ∧ ∀ x, ‖f (ρ x)‖ ≤ L := by
  have hmem : ∀ x, ρ x ∈ closedBall (0 : E) R := fun x => mem_closedBall_zero_iff.2 (hR x)
  obtain ⟨K, hK⟩ := (hf.locallyLipschitzOn (s := closedBall (0 : E) R)).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 R)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  refine ⟨K, C.toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_,
    fun x => (hC _ (hmem x)).trans (Real.le_coe_toNNReal C)⟩
  calc dist (f (ρ x)) (f (ρ y)) ≤ K * dist (ρ x) (ρ y) := hK.dist_le_mul _ (hmem x) _ (hmem y)
    _ ≤ K * dist x y := by
      gcongr
      simpa using hρ.dist_le_mul x y

/-- La borne de Grönwall est croissante en temps, pour `K > 0` et des données positives. -/
theorem gronwallBound_mono {δ K ε : ℝ} (hK : 0 < K) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) {x y : ℝ}
    (hxy : x ≤ y) : gronwallBound δ K ε x ≤ gronwallBound δ K ε y := by
  rw [gronwallBound_of_K_ne_0 hK.ne']
  have : Real.exp (K * x) ≤ Real.exp (K * y) := Real.exp_le_exp.2 (by nlinarith)
  have hεK : 0 ≤ ε / K := div_nonneg hε hK.le
  dsimp only
  nlinarith [mul_le_mul_of_nonneg_left this hδ, mul_le_mul_of_nonneg_left this hεK]

/-- La borne de Grönwall est positive en temps positif, pour `K > 0` et des données positives. -/
theorem gronwallBound_nonneg {δ K ε : ℝ} (hK : 0 < K) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ gronwallBound δ K ε x :=
  (gronwallBound_x0 δ K ε ▸ hδ).trans (gronwallBound_mono hK hδ hε hx)

/-- **Grönwall sur `[a, b]`** à partir de dérivées intérieures à `[a, b]`, avec une borne
uniforme `gronwallBound δ K ε (b − a)`. -/
theorem norm_le_of_hasDerivWithinAt_Icc {f f' : ℝ → E} {δ K ε a b : ℝ} (hK : 0 < K)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (ha : ‖f a‖ ≤ δ) (bound : ∀ t ∈ Icc a b, ‖f' t‖ ≤ K * ‖f t‖ + ε) :
    ∀ t ∈ Icc a b, ‖f t‖ ≤ gronwallBound δ K ε (b - a) := by
  have hc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousWithinAt
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hc
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) ha (fun t ht => bound t (Ico_subset_Icc_self ht))
  intro t ht
  exact (hg t ht).trans (gronwallBound_mono hK hδ hε (by linarith [ht.2]))

end Generic

/-! ## Rabot coordonnée par coordonnée -/

section CoordClamp

variable {ι : Type*}

/-- Rabot scalaire `t ↦ max (−R) (min R t)`. -/
noncomputable def clampR (R t : ℝ) : ℝ := max (-R) (min R t)

lemma abs_clampR_le_abs {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : |clampR R t| ≤ |t| := by
  unfold clampR
  rw [abs_le]
  exact ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg t]) (neg_abs_le t)),
    max_le (by linarith [abs_nonneg t]) ((min_le_right _ _).trans (le_abs_self t))⟩

lemma abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : |clampR R t| ≤ R := by
  unfold clampR
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clampR_eq_self {R t : ℝ} (h : |t| ≤ R) : clampR R t = t := by
  unfold clampR
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

lemma abs_clampR_sub_le (R s t : ℝ) : |clampR R s - clampR R t| ≤ |s - t| := by
  unfold clampR
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

/-- **Rabot coordonnée par coordonnée** sur `EuclideanSpace ℝ ι`. -/
noncomputable def coordClamp (R : ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => clampR R (z i))

@[simp] lemma coordClamp_apply (R : ℝ) (z : EuclideanSpace ℝ ι) (i : ι) :
    coordClamp R z i = clampR R (z i) := rfl

/-- Le rabot réduit chaque coordonnée en valeur absolue. -/
lemma abs_coordClamp_apply_le {R : ℝ} (hR : 0 ≤ R) (z : EuclideanSpace ℝ ι) (i : ι) :
    |coordClamp R z i| ≤ |z i| := abs_clampR_le_abs hR _

/-- Le rabot est l'identité sur le cube `{∀ i, |z i| ≤ R}`. -/
lemma coordClamp_eq_self {R : ℝ} {z : EuclideanSpace ℝ ι} (h : ∀ i, |z i| ≤ R) :
    coordClamp R z = z := by
  ext i
  exact clampR_eq_self (h i)

/-- La norme euclidienne est majorée par la somme des valeurs absolues des coordonnées. -/
lemma norm_le_sum_abs [Fintype ι] (z : EuclideanSpace ℝ ι) : ‖z‖ ≤ ∑ i, |z i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  simpa [Real.norm_eq_abs, sq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |z i|)
      (fun i _ => abs_nonneg _)

/-- Le rabot est d'image bornée. -/
lemma norm_coordClamp_le [Fintype ι] {R : ℝ} (hR : 0 ≤ R) (z : EuclideanSpace ℝ ι) :
    ‖coordClamp R z‖ ≤ Fintype.card ι * R := by
  refine (norm_le_sum_abs _).trans ?_
  calc ∑ i, |coordClamp R z i| ≤ ∑ _i : ι, R :=
        Finset.sum_le_sum fun i _ => abs_clampR_le hR _
    _ = Fintype.card ι * R := by simp

/-- Le rabot est 1-lipschitzien. -/
lemma lipschitzWith_coordClamp [Fintype ι] (R : ℝ) : LipschitzWith 1 (coordClamp (ι := ι) R) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, NNReal.coe_one, one_mul]
  gcongr with i
  simpa [Real.dist_eq] using abs_clampR_sub_le R (z i) (w i)

end CoordClamp

end IWS.Analysis
