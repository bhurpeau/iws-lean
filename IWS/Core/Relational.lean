import IWS.Core.State
set_option linter.style.header false

namespace IWS

noncomputable section

def adjacencyMatrix (G : Graph N) : Matrix (Fin N) (Fin N) ℝ := by
  classical
  exact fun i j => if G.Adj i j then 1 else 0

def adjPlusIdentity (G : Graph N) : Matrix (Fin N) (Fin N) ℝ :=
  adjacencyMatrix G + 1

def rowSums (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, M i j

def inverseDegMatrix (G : Graph N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i => (rowSums (adjPlusIdentity G) i)⁻¹

def normalizedAdjacencyMatrix (G : Graph N) :
    Matrix (Fin N) (Fin N) ℝ :=
  inverseDegMatrix G * adjPlusIdentity G

def norm_inf_2 (H : Fin N → InternalVec d) : ℝ := ‖H‖

def blockTanh (y : InternalVec d) : InternalVec d :=
  EuclideanSpace.equiv (Fin d) ℝ |>.symm (fun k => Real.tanh (EuclideanSpace.equiv (Fin d) ℝ y k))

def vecTanh (H : Fin N → InternalVec d) (i : Fin N) : InternalVec d :=
  blockTanh (H i)

def matMul (A : Matrix (Fin N) (Fin N) ℝ) (H : Fin N → InternalVec d) (i : Fin N) : InternalVec d :=
  ∑ j : Fin N, A i j • H j
end


-- Normalized relational matrix
theorem adjPlusIdentity_diagonal_eq_one (G : Graph N) (i : Fin N) :
    adjPlusIdentity G i i = 1 := by
  simp [adjPlusIdentity, adjacencyMatrix, SimpleGraph.irrefl]

theorem rowSums_adjPlusIdentity_pos (G : Graph N) (i : Fin N) :
    0 < rowSums (adjPlusIdentity G) i := by
  unfold rowSums
  have h_le :
    adjPlusIdentity G i i ≤ ∑ j, adjPlusIdentity G i j := by
    apply Finset.single_le_sum
    · intro j hj
      by_cases h : i = j
      · subst j
        simp [adjPlusIdentity, adjacencyMatrix, SimpleGraph.irrefl]
      · by_cases hAdj : G.Adj i j
        · simp [adjPlusIdentity, adjacencyMatrix, h, hAdj]
        · simp [adjPlusIdentity, adjacencyMatrix, h, hAdj]
    · simp
  rw [adjPlusIdentity_diagonal_eq_one G i] at h_le
  linarith

theorem normalizedAdjacencyMatrix_rowStochastic (G : Graph N) :
    normalizedAdjacencyMatrix G ∈ Matrix.rowStochastic ℝ (Fin N) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    simp [normalizedAdjacencyMatrix, inverseDegMatrix]
    have hpos : 0 < rowSums (adjPlusIdentity G) i :=
      rowSums_adjPlusIdentity_pos G i
    have hinv : 0 ≤ (rowSums (adjPlusIdentity G) i)⁻¹ := by
      positivity
    have hentry : 0 ≤ adjPlusIdentity G i j := by
      by_cases h : i = j
      · subst j
        simp [adjPlusIdentity, adjacencyMatrix, SimpleGraph.irrefl]
      · by_cases hAdj : G.Adj i j
        · simp [adjPlusIdentity, adjacencyMatrix, h, hAdj]
        · simp [adjPlusIdentity, adjacencyMatrix, h, hAdj]
    exact mul_nonneg hinv hentry
  · intro i
    simp [normalizedAdjacencyMatrix, inverseDegMatrix]
    rw [← Finset.mul_sum]
    change (rowSums (adjPlusIdentity G) i)⁻¹
    * rowSums (adjPlusIdentity G) i = 1
    have hne : rowSums (adjPlusIdentity G) i ≠ 0 :=
      ne_of_gt (rowSums_adjPlusIdentity_pos G i)
    exact inv_mul_cancel₀ hne

theorem norm_le_of_row_stochastic
    (A : Matrix (Fin N) (Fin N) ℝ)
    (H : Fin N → InternalVec d)
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin N)) :
    ‖matMul A H‖ ≤ ‖H‖ := by
  rw [Matrix.mem_rowStochastic_iff_sum] at hA
  rcases hA with ⟨hA_nonneg, hA_sum⟩
  apply pi_norm_le_iff_of_nonneg (by positivity) |>.mpr
  intro i
  dsimp [matMul]
  have h1 : ‖∑ j, A i j • H j‖ ≤ ∑ j, ‖A i j • H j‖ := norm_sum_le _ _
  have h2 : (∑ j, ‖A i j • H j‖) = ∑ j, A i j * ‖H j‖ := by
    congr 1 with j
    rw [norm_smul, Real.norm_of_nonneg (hA_nonneg i j)]
  have h3 : (∑ j, A i j * ‖H j‖) ≤ ∑ j, A i j * ‖H‖ := by
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left (norm_le_pi_norm H j) (hA_nonneg i j)
  have h4 : (∑ j, A i j * ‖H‖) = ‖H‖ := by
    rw [← Finset.sum_mul, hA_sum i, one_mul]
  linarith

theorem norm_le_of_normalizedAdjacencyMatrix (G : Graph N) (H : Fin N → InternalVec d) :
    ‖matMul (normalizedAdjacencyMatrix G) H‖ ≤ ‖H‖ := by
  apply norm_le_of_row_stochastic
  exact normalizedAdjacencyMatrix_rowStochastic G

theorem matMul_sub (A : Matrix (Fin N) (Fin N) ℝ) (H K : Fin N → InternalVec d) :
    matMul A H - matMul A K = matMul A (H - K) := by
  funext i
  simp [matMul, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem normalizedAdjacencyMatrix_lipschitz (G : Graph N) (H K : Fin N → InternalVec d) :
    ‖matMul (normalizedAdjacencyMatrix G) H - matMul (normalizedAdjacencyMatrix G) K‖ ≤ ‖H - K‖ := by
  rw [matMul_sub]
  exact norm_le_of_normalizedAdjacencyMatrix G (H - K)

-- Bounds and regularity of the saturation
theorem Real.abs_tanh_sub_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  have hderiv : ∀ t : ℝ, HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
    intro t
    have hnum : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq t]
    have hd : HasDerivAt (fun s => Real.sinh s / Real.cosh s)
        ((Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2) t :=
      (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
    rw [hnum] at hd
    have heq : Real.tanh = fun s => Real.sinh s / Real.cosh s := funext Real.tanh_eq_sinh_div_cosh
    rw [heq]
    exact hd
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖(1 : ℝ) / Real.cosh t ^ 2‖ ≤ 1 := by
    intro t _
    have hcosh1 : (1 : ℝ) ≤ Real.cosh t := by
      nlinarith [Real.cosh_sq t, sq_nonneg (Real.sinh t), Real.cosh_pos t]
    have hcosh2 : (1 : ℝ) ≤ Real.cosh t ^ 2 := by
      nlinarith [hcosh1, Real.cosh_pos t]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.tanh) (f' := fun t => 1 / Real.cosh t ^ 2)
      (fun t _ => (hderiv t).hasDerivWithinAt) hbound (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using hmvt

lemma norm_blockTanh_sub_le (y z : InternalVec d) :
‖blockTanh y - blockTanh z‖ ≤ ‖y - z‖ := by
  have hpt : ∀ k : Fin d, (blockTanh y) k = Real.tanh (y k) := fun _ => rfl
  have hpt' : ∀ k : Fin d, (blockTanh z) k = Real.tanh (z k) := fun _ => rfl
  have hbound : ∀ k : Fin d, ‖(blockTanh y - blockTanh z) k‖ ≤ ‖(y - z) k‖ := by
    intro k
    rw [PiLp.sub_apply, PiLp.sub_apply, hpt k, hpt' k, Real.norm_eq_abs, Real.norm_eq_abs]
    exact Real.abs_tanh_sub_le (y k) (z k)
  have hsum : ∑ k, ‖(blockTanh y - blockTanh z) k‖ ^ 2 ≤ ∑ k, ‖(y - z) k‖ ^ 2 :=
    Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hbound k) 2
  rw [EuclideanSpace.norm_eq (blockTanh y - blockTanh z), EuclideanSpace.norm_eq (y - z)]
  exact Real.sqrt_le_sqrt hsum

/-- `blockTanh` est (globalement) continue, conséquence immédiate de son caractère
1-lipschitzien (`norm_blockTanh_sub_le`). Brique nécessaire à la continuité globale de
`F_A_V`/`F_A_tau` (`IWS/Core/VectorField.lean`), pour l'application de la théorie de
Carathéodory (§annexe-existence-locale) : contrairement aux bornes de type Lipschitz déjà
établies ailleurs (seulement valables sur une boule), cette continuité est globale, exactement
ce dont `IsCaratheodory.comp_continuous` (`IWS/Vendor/Caratheodory.lean`) a besoin. -/
theorem continuous_blockTanh : Continuous (fun y : InternalVec d => blockTanh y) := by
  have hlip : LipschitzWith 1 (fun y : InternalVec d => blockTanh y) :=
    LipschitzWith.of_dist_le_mul fun y z => by
      simpa [dist_eq_norm] using norm_blockTanh_sub_le y z
  exact hlip.continuous

theorem norm_tanh_matMul_sub_le (G : Graph N) (H K : Fin N → InternalVec d) :
  ‖vecTanh (matMul (normalizedAdjacencyMatrix G) H) - vecTanh (matMul (normalizedAdjacencyMatrix G) K)‖ ≤ ‖H - K‖ := by
  apply pi_norm_le_iff_of_nonneg (by positivity) |>.mpr
  intro i
  have h_tanh := norm_blockTanh_sub_le (matMul (normalizedAdjacencyMatrix G) H i) (matMul (normalizedAdjacencyMatrix G) K i)
  have h_matrix : ‖matMul (normalizedAdjacencyMatrix G) H i - matMul (normalizedAdjacencyMatrix G) K i‖ ≤ ‖H - K‖ := by
    have h_sub : matMul (normalizedAdjacencyMatrix G) H i - matMul (normalizedAdjacencyMatrix G) K i =
      (matMul (normalizedAdjacencyMatrix G) H - matMul (normalizedAdjacencyMatrix G) K) i := by rfl
    rw [h_sub]
    have h_max := norm_le_pi_norm (matMul (normalizedAdjacencyMatrix G) H - matMul (normalizedAdjacencyMatrix G) K) i
    have h_lip := normalizedAdjacencyMatrix_lipschitz G H K
    linarith
  dsimp [vecTanh, Pi.sub_apply]
  linarith

-- Solution and bound for the trace

lemma norm_blockTanh_le_sqrt (y : InternalVec d) :
    ‖blockTanh y‖ ≤ Real.sqrt d := by
  have hpt : ∀ k : Fin d, (blockTanh y) k = Real.tanh (y k) := fun _ => rfl
  have hsq : ∀ k : Fin d, ‖(blockTanh y) k‖ ^ 2 ≤ 1 := by
    intro k
    rw [hpt k, Real.norm_eq_abs, sq_abs]
    exact (Real.tanh_sq_lt_one (y k)).le
  have hsum : ∑ k : Fin d, ‖(blockTanh y) k‖ ^ 2 ≤ (d : ℝ) := by
    calc ∑ k : Fin d, ‖(blockTanh y) k‖ ^ 2 ≤ ∑ _k : Fin d, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => hsq k
      _ = (d : ℝ) := by simp
  rw [EuclideanSpace.norm_eq (blockTanh y)]
  exact Real.sqrt_le_sqrt hsum

theorem norm_tau_le_max_of_variationOfConstants
    {t0 t β α : ℝ} (hβ : 0 < β) (hα : 0 ≤ α) (ht : t0 ≤ t)
    (tau Hi : ℝ → InternalVec d)
    (hrep : tau t = Real.exp (-β * (t - t0)) • tau t0
        + α • ∫ s in t0..t, Real.exp (-β * (t - s)) • blockTanh (Hi s)) :
    ‖tau t‖ ≤ max ‖tau t0‖ (α * Real.sqrt d / β) := by
  have hderiv_phi : ∀ s : ℝ,
      HasDerivAt (fun s => Real.exp (-β * (t - s)) / β) (Real.exp (-β * (t - s))) s := by
    intro s
    have h1 : HasDerivAt (fun x => t - x) (-1 : ℝ) s := (hasDerivAt_id s).const_sub t
    have h2 : HasDerivAt (fun x => -β * (t - x)) (-β * (-1)) s := h1.const_mul (-β)
    have h2' : HasDerivAt (fun x => -β * (t - x)) β s := by
      have heq : (-β * (-1) : ℝ) = β := by ring
      rwa [heq] at h2
    have h3 : HasDerivAt (fun x => Real.exp (-β * (t - x))) (Real.exp (-β * (t - s)) * β) s :=
      h2'.exp
    have h4 := h3.div_const β
    have heq2 : Real.exp (-β * (t - s)) * β / β = Real.exp (-β * (t - s)) :=
      mul_div_cancel_right₀ _ hβ.ne'
    rwa [heq2] at h4
  have hcont_exp : Continuous (fun s : ℝ => Real.exp (-β * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hcont_g : Continuous (fun s : ℝ => Real.exp (-β * (t - s)) * Real.sqrt d) :=
    hcont_exp.mul continuous_const
  have hint_exp : (∫ s in t0..t, Real.exp (-β * (t - s)))
      = 1 / β - Real.exp (-β * (t - t0)) / β := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => Real.exp (-β * (t - s)) / β)
      (f' := fun s => Real.exp (-β * (t - s)))
      (a := t0) (b := t)
      (fun s _ => hderiv_phi s) (hcont_exp.intervalIntegrable t0 t)
    rw [hFTC, sub_self, mul_zero, Real.exp_zero]
  have hbound_pt : ∀ s : ℝ,
      ‖Real.exp (-β * (t - s)) • blockTanh (Hi s)‖ ≤ Real.exp (-β * (t - s)) * Real.sqrt d := by
    intro s
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (norm_blockTanh_le_sqrt (Hi s)) (Real.exp_pos _).le
  have hnorm_int : ‖∫ s in t0..t, Real.exp (-β * (t - s)) • blockTanh (Hi s)‖
      ≤ ∫ s in t0..t, Real.exp (-β * (t - s)) * Real.sqrt d :=
    intervalIntegral.norm_integral_le_of_norm_le ht
      (Filter.Eventually.of_forall fun s _ => hbound_pt s) (hcont_g.intervalIntegrable t0 t)
  have hint_g : (∫ s in t0..t, Real.exp (-β * (t - s)) * Real.sqrt d)
      = (1 / β - Real.exp (-β * (t - t0)) / β) * Real.sqrt d := by
    rw [intervalIntegral.integral_mul_const, hint_exp]
  have hstep : ‖tau t‖ ≤ Real.exp (-β * (t - t0)) * ‖tau t0‖
      + α * ((1 / β - Real.exp (-β * (t - t0)) / β) * Real.sqrt d) := by
    have htri : ‖tau t‖ ≤ ‖Real.exp (-β * (t - t0)) • tau t0‖
        + ‖α • ∫ s in t0..t, Real.exp (-β * (t - s)) • blockTanh (Hi s)‖ := by
      rw [hrep]; exact norm_add_le _ _
    have hterm1 : ‖Real.exp (-β * (t - t0)) • tau t0‖ = Real.exp (-β * (t - t0)) * ‖tau t0‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    have hterm2 : ‖α • ∫ s in t0..t, Real.exp (-β * (t - s)) • blockTanh (Hi s)‖
        = α * ‖∫ s in t0..t, Real.exp (-β * (t - s)) • blockTanh (Hi s)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
    have hterm3 : α * ‖∫ s in t0..t, Real.exp (-β * (t - s)) • blockTanh (Hi s)‖
        ≤ α * ((1 / β - Real.exp (-β * (t - t0)) / β) * Real.sqrt d) :=
      mul_le_mul_of_nonneg_left (hnorm_int.trans_eq hint_g) hα
    linarith [htri, hterm1, hterm2, hterm3]
  have hc0 : 0 ≤ Real.exp (-β * (t - t0)) := (Real.exp_pos _).le
  have hc1 : Real.exp (-β * (t - t0)) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hβ.le (sub_nonneg.mpr ht)]
  set c := Real.exp (-β * (t - t0))
  have hrhs_eq : c * ‖tau t0‖ + α * ((1 / β - c / β) * Real.sqrt d)
      = c * ‖tau t0‖ + (1 - c) * (α * Real.sqrt d / β) := by ring
  rw [hrhs_eq] at hstep
  have hle1 : ‖tau t0‖ ≤ max ‖tau t0‖ (α * Real.sqrt d / β) := le_max_left _ _
  have hle2 : α * Real.sqrt d / β ≤ max ‖tau t0‖ (α * Real.sqrt d / β) := le_max_right _ _
  have e1 : c * ‖tau t0‖ ≤ c * max ‖tau t0‖ (α * Real.sqrt d / β) :=
    mul_le_mul_of_nonneg_left hle1 hc0
  have e2 : (1 - c) * (α * Real.sqrt d / β) ≤ (1 - c) * max ‖tau t0‖ (α * Real.sqrt d / β) :=
    mul_le_mul_of_nonneg_left hle2 (by linarith)
  have hsum_eq : c * max ‖tau t0‖ (α * Real.sqrt d / β)
      + (1 - c) * max ‖tau t0‖ (α * Real.sqrt d / β) = max ‖tau t0‖ (α * Real.sqrt d / β) := by
    ring
  linarith [hstep, e1, e2, hsum_eq]

end IWS
