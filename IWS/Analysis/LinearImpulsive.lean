import IWS.Analysis.ODEExistence
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Systèmes linéaires non autonomes et composition impulsive (E3a.1)

Outils génériques, **limités aux besoins de l'annexe E** : matrice fondamentale d'un système
linéaire `ẋ = A(t) x` sur une période `[0, Δ]`, propagation, formule de Liouville en dimension
deux et monodromie générique `M = R Φ(Δ)` d'un système linéaire soumis à un saut linéaire `R`
à chaque fin de période.

## Hypothèses

La seule hypothèse sur `A : ℝ → Matrix n n ℝ` est la **continuité de ses coefficients sur
`[0, Δ]`** (`hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)`). Aucune régularité
lipschitzienne en temps n'est supposée, et aucune n'est utilisée.

## Méthode de construction

Les vecteurs sont dans `n → ℝ`, muni de la norme sup.

1. `exists_coeff_bound` : par compacité, `|A(t)ᵢⱼ| ≤ K` sur `[0, Δ]` ; d'où
   `‖A(t) x‖ ≤ (card n) K ‖x‖` (`norm_mulVec_le`).
2. **Troncature en l'état seulement** (`trunc R`, rabot coordonnée par coordonnée `clampR` de
   `ODEExistence`). Le champ tronqué `(t, x) ↦ A(t) · trunc_R(x)` est, sur `[0, Δ]`,
   *continu en `t` pour chaque `x`*, *lipschitzien en `x` uniformément en `t`* et *borné*. Il
   satisfait donc `IsPicardLindelof` de Mathlib **sur tout `[0, Δ]` en une seule fois** (rayon
   de boule `a = L Δ`), sans recollement ni autonomisation : le temps n'est pas tronqué, et
   aucune lipschitzianité en temps n'est requise.
3. **Grönwall** (`norm_le_of_hasDerivWithinAt_Icc`) : la solution tronquée vérifie
   `‖x(t)‖ ≤ ‖x₀‖ e^{MΔ}`. Avec `R = ‖x₀‖ e^{MΔ}`, la troncature est inactive : c'est une
   solution du système d'origine sur **toute** la période.
4. **Unicité** par Grönwall appliqué à la différence de deux solutions.

La matrice fondamentale (`fundamental`) est formée des solutions issues des vecteurs de base ;
elle n'est pas présupposée.

## Résultats

* `exists_isLinSol`, `isLinSol_unique`, `linSol`, `linSol_spec` : existence et unicité des
  solutions vectorielles sur `[0, Δ]`.
* `fundamental`, `fundamental_zero`, `hasDerivWithinAt_fundamental`,
  `continuousOn_fundamental`, `fundamental_unique` : matrice fondamentale `Φ' = A Φ`,
  `Φ(0) = I`, unicité.
* `isLinSol_fundamental_mulVec`, `eq_fundamental_mulVec` : propagation `x(t) = Φ(t) x₀`.
* `norm_fundamental_mulVec_le` : majoration uniforme du propagateur sur la période.
* `hasDerivWithinAt_det_fin_two`, `det_fundamental`, `det_fundamental_pos`,
  `isUnit_fundamental` : Liouville en dimension deux, `det Φ(t) = exp ∫₀ᵗ tr A`, sans
  inversibilité préalable ; inversibilité du propagateur continu.
* `monodromy`, `det_monodromy`, `det_monodromy_ne_zero_iff` : `M = R Φ(Δ)` ; `M` est inversible
  si et seulement si `R` l'est (le propagateur continu l'étant toujours).
* `segment`, `segment_zero`, `segment_period`, `jump_segment`, `isLinSol_segment`,
  `postState_succ`, `eq_segment_of_jumps`, `norm_segment_le` : composition impulsive.
  `R` n'est **jamais** supposée inversible (reset singulier autorisé).

## Conventions impulsives

L'état est suivi **post-saut à post-saut**. Sur la période `n`, au temps local `s ∈ [0, Δ]`,
l'état est `segment n s = Φ(s) Mⁿ z₀` : à `s = 0`, c'est l'état **post-saut** `z(nΔ⁺) = Mⁿ z₀` ;
à `s = Δ`, c'est l'état **pré-saut** `z((n+1)Δ⁻) = Φ(Δ) Mⁿ z₀` ; le saut l'envoie sur
`R Φ(Δ) Mⁿ z₀ = Mⁿ⁺¹ z₀`. D'où l'ordre `M = R Φ(Δ)` : d'abord le flot sur une période, puis le
reset. Le coefficient `A` est le même sur chaque période, en temps local.
-/

open Set Matrix Filter Topology
open scoped NNReal

namespace IWS.Analysis.LinearImpulsive

variable {n : Type*} [Fintype n]

/-! ## Majorations élémentaires -/

/-- `‖B x‖ ≤ (card n) K ‖x‖` en norme sup, si `|Bᵢⱼ| ≤ K`. -/
theorem norm_mulVec_le {B : Matrix n n ℝ} {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ i j, |B i j| ≤ K)
    (x : n → ℝ) : ‖B *ᵥ x‖ ≤ Fintype.card n * K * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  simp only [Matrix.mulVec, dotProduct]
  calc |∑ j, B i j * x j| ≤ ∑ j, |B i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : n, K * ‖x‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hK i j) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j)
          (abs_nonneg _) hK0
    _ = Fintype.card n * K * ‖x‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit [Fintype n] in
/-- **Borne des coefficients** sur la période, par compacité. -/
theorem exists_coeff_bound [Finite n] {A : ℝ → Matrix n n ℝ} {Δ : ℝ}
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) :
    ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc 0 Δ, ∀ i j, |A t i j| ≤ K := by
  have := Fintype.ofFinite n
  choose C hC using fun i j => isCompact_Icc.exists_bound_of_continuousOn (hA i j)
  refine ⟨∑ i, ∑ j, |C i j|, by positivity, fun t ht i j => ?_⟩
  have h1 : |C i j| ≤ ∑ j, |C i j| :=
    Finset.single_le_sum (f := fun j => |C i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j, |C i j| ≤ ∑ i, ∑ j, |C i j| :=
    Finset.single_le_sum (f := fun i => ∑ j, |C i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 := hC i j t ht
  rw [Real.norm_eq_abs] at h3
  linarith [le_abs_self (C i j)]

/-! ## Troncature de l'état -/

/-- Rabot coordonnée par coordonnée `x ↦ (clampR R (xᵢ))ᵢ` sur `n → ℝ`. -/
noncomputable def trunc (R : ℝ) (x : n → ℝ) : n → ℝ := fun i => clampR R (x i)

private lemma abs_le_norm (x : n → ℝ) (i : n) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x i

theorem norm_trunc_sub_le (R : ℝ) (x y : n → ℝ) : ‖trunc R x - trunc R y‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply]
  exact (abs_clampR_sub_le R (x i) (y i)).trans (by simpa using abs_le_norm (x - y) i)

theorem norm_trunc_le_norm {R : ℝ} (hR : 0 ≤ R) (x : n → ℝ) : ‖trunc R x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs]; exact (abs_clampR_le_abs hR (x i)).trans (abs_le_norm x i)

theorem norm_trunc_le {R : ℝ} (hR : 0 ≤ R) (x : n → ℝ) : ‖trunc R x‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg hR).2 fun i => by
    rw [Real.norm_eq_abs]; exact abs_clampR_le hR (x i)

theorem trunc_eq_self {R : ℝ} {x : n → ℝ} (h : ‖x‖ ≤ R) : trunc R x = x :=
  funext fun i => clampR_eq_self ((abs_le_norm x i).trans h)

/-! ## Solutions vectorielles -/

/-- `x` est solution de `ẋ = A(t) x` sur `[0, Δ]` (dérivées relatives à `[0, Δ]`). -/
def IsLinSol (A : ℝ → Matrix n n ℝ) (Δ : ℝ) (x : ℝ → n → ℝ) : Prop :=
  ∀ t ∈ Icc 0 Δ, HasDerivWithinAt x (A t *ᵥ x t) (Icc 0 Δ) t

/-- Grönwall pour un champ `‖ẋ‖ ≤ M ‖x‖ + ε` sur `[0, Δ]`, avec `ε = 0`. -/
private lemma norm_le_of_deriv {x x' : ℝ → n → ℝ} {Δ M : ℝ} (hM : 0 < M)
    (hx : ∀ t ∈ Icc 0 Δ, HasDerivWithinAt x (x' t) (Icc 0 Δ) t)
    (hb : ∀ t ∈ Icc 0 Δ, ‖x' t‖ ≤ M * ‖x t‖) :
    ∀ t ∈ Icc 0 Δ, ‖x t‖ ≤ ‖x 0‖ * Real.exp (M * Δ) := by
  intro t ht
  have := norm_le_of_hasDerivWithinAt_Icc hM (norm_nonneg (x 0)) le_rfl hx le_rfl
    (fun s hs => by rw [add_zero]; exact hb s hs) t ht
  rwa [gronwallBound_ε0, sub_zero] at this

/-- **Existence** d'une solution sur toute la période, pour `A` à coefficients continus. -/
theorem exists_isLinSol {A : ℝ → Matrix n n ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) (x₀ : n → ℝ) :
    ∃ x : ℝ → n → ℝ, x 0 = x₀ ∧ IsLinSol A Δ x := by
  obtain ⟨K, hK0, hK⟩ := exists_coeff_bound hA
  set M : ℝ := Fintype.card n * K + 1 with hMdef
  have hM : 0 < M := by positivity
  have hcK : 0 ≤ (Fintype.card n : ℝ) * K := by positivity
  set R : ℝ := ‖x₀‖ * Real.exp (M * Δ) with hRdef
  have hR : 0 ≤ R := by positivity
  set g : ℝ → (n → ℝ) → (n → ℝ) := fun t x => A t *ᵥ trunc R x with hg
  have hmv : ∀ t ∈ Icc 0 Δ, ∀ v : n → ℝ, ‖A t *ᵥ v‖ ≤ M * ‖v‖ := fun t ht v =>
    (norm_mulVec_le hK0 (hK t ht) v).trans (by nlinarith [norm_nonneg v])
  have hlip : ∀ t ∈ Icc 0 Δ, ∀ x y, ‖g t x - g t y‖ ≤ M * ‖x - y‖ := fun t ht x y => by
    simp only [hg, ← Matrix.mulVec_sub]
    exact (hmv t ht _).trans (mul_le_mul_of_nonneg_left (norm_trunc_sub_le R x y) hM.le)
  have hbd : ∀ t ∈ Icc 0 Δ, ∀ x, ‖g t x‖ ≤ M * R := fun t ht x =>
    (hmv t ht _).trans (mul_le_mul_of_nonneg_left (norm_trunc_le hR x) hM.le)
  have hcont : ∀ x, ContinuousOn (fun t => g t x) (Icc 0 Δ) := fun x =>
    continuousOn_pi.2 fun i => by
      simp only [hg, Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum _ fun j _ => (hA i j).mul continuousOn_const
  have hPL : IsPicardLindelof g (⟨0, ⟨le_rfl, hΔ⟩⟩ : Icc (0 : ℝ) Δ) x₀
      ⟨M * R * Δ, by positivity⟩ 0 ⟨M * R, by positivity⟩ ⟨M, hM.le⟩ :=
    { lipschitzOnWith := fun t ht => LipschitzOnWith.of_dist_le_mul fun x _ y _ => by
        rw [dist_eq_norm, dist_eq_norm]; exact hlip t ht x y
      continuousOn := fun x _ => hcont x
      norm_le := fun t ht x _ => hbd t ht x
      mul_max_le := by
        show M * R * max (Δ - 0) (0 - 0) ≤ M * R * Δ - 0
        simp [max_eq_left hΔ] }
  obtain ⟨γ, hγ0, hγ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hγ0' : γ 0 = x₀ := hγ0
  have hnorm : ∀ t ∈ Icc 0 Δ, ‖γ t‖ ≤ R := by
    have := norm_le_of_deriv hM hγ fun t ht =>
      (hmv t ht _).trans (mul_le_mul_of_nonneg_left (norm_trunc_le_norm hR _) hM.le)
    simpa [hγ0'] using this
  refine ⟨γ, hγ0', fun t ht => ?_⟩
  have h := hγ t ht
  simp only [hg] at h
  rwa [trunc_eq_self (hnorm t ht)] at h

/-- **Unicité** des solutions sur la période. -/
theorem isLinSol_unique {A : ℝ → Matrix n n ℝ} {Δ : ℝ}
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) {x y : ℝ → n → ℝ}
    (hx : IsLinSol A Δ x) (hy : IsLinSol A Δ y) (h0 : x 0 = y 0) :
    ∀ t ∈ Icc 0 Δ, x t = y t := by
  obtain ⟨K, hK0, hK⟩ := exists_coeff_bound hA
  have hM : 0 < (Fintype.card n : ℝ) * K + 1 := by positivity
  have hd : ∀ t ∈ Icc 0 Δ, HasDerivWithinAt (fun s => x s - y s) (A t *ᵥ (x t - y t))
      (Icc 0 Δ) t := fun t ht => by
    rw [Matrix.mulVec_sub]; exact (hx t ht).sub (hy t ht)
  have hb := norm_le_of_deriv hM hd fun t ht =>
    (norm_mulVec_le hK0 (hK t ht) _).trans (by nlinarith [norm_nonneg (x t - y t)])
  intro t ht
  have := hb t ht
  rw [h0, sub_self, norm_zero, zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- La solution issue de `x₀` (choisie ; unique sur `[0, Δ]` par `isLinSol_unique`). -/
noncomputable def linSol (A : ℝ → Matrix n n ℝ) (Δ : ℝ) (x₀ : n → ℝ) : ℝ → n → ℝ := by
  classical
  exact if h : ∃ x : ℝ → n → ℝ, x 0 = x₀ ∧ IsLinSol A Δ x then h.choose else fun _ => x₀

theorem linSol_spec {A : ℝ → Matrix n n ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) (x₀ : n → ℝ) :
    linSol A Δ x₀ 0 = x₀ ∧ IsLinSol A Δ (linSol A Δ x₀) := by
  have h := exists_isLinSol hΔ hA x₀
  unfold linSol
  split_ifs
  exact h.choose_spec

/-! ## Matrice fondamentale -/

variable [DecidableEq n]

/-- **Matrice fondamentale** : la colonne `j` est la solution issue du vecteur de base `eⱼ`. -/
noncomputable def fundamental (A : ℝ → Matrix n n ℝ) (Δ t : ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => linSol A Δ (Pi.single j 1) t i

variable {A : ℝ → Matrix n n ℝ} {Δ : ℝ}

/-- **Condition initiale** `Φ(0) = I`. -/
theorem fundamental_zero (hΔ : 0 ≤ Δ) (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) :
    fundamental A Δ 0 = 1 := by
  ext i j
  simp only [fundamental, Matrix.of_apply, (linSol_spec hΔ hA _).1, Pi.single_apply,
    Matrix.one_apply]

/-- **Équation** `Φ'(t) = A(t) Φ(t)` sur `[0, Δ]`, coefficient par coefficient. -/
theorem hasDerivWithinAt_fundamental (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) {t : ℝ} (ht : t ∈ Icc 0 Δ)
    (i j : n) :
    HasDerivWithinAt (fun s => fundamental A Δ s i j) ((A t * fundamental A Δ t) i j)
      (Icc 0 Δ) t := by
  have h := hasDerivWithinAt_pi.1 ((linSol_spec hΔ hA (Pi.single j 1)).2 t ht) i
  simpa [fundamental, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

/-- **Régularité** : les coefficients de `Φ` sont continus sur `[0, Δ]`. -/
theorem continuousOn_fundamental (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) (i j : n) :
    ContinuousOn (fun s => fundamental A Δ s i j) (Icc 0 Δ) := fun _ ht =>
  (hasDerivWithinAt_fundamental hΔ hA ht i j).continuousWithinAt

omit [DecidableEq n] in
/-- La colonne d'une matrice solution est une solution vectorielle. -/
private lemma isLinSol_col {Ψ : ℝ → Matrix n n ℝ}
    (hΨ : ∀ t ∈ Icc 0 Δ, ∀ i j, HasDerivWithinAt (fun s => Ψ s i j) ((A t * Ψ t) i j)
      (Icc 0 Δ) t) (x₀ : n → ℝ) :
    IsLinSol A Δ (fun s => Ψ s *ᵥ x₀) := fun t ht => by
  rw [Matrix.mulVec_mulVec]
  refine hasDerivWithinAt_pi.2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivWithinAt.fun_sum fun j _ => (hΨ t ht i j).mul_const (x₀ j)

/-- **Propagation** : `t ↦ Φ(t) x₀` est solution. -/
theorem isLinSol_fundamental_mulVec (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) (x₀ : n → ℝ) :
    IsLinSol A Δ (fun s => fundamental A Δ s *ᵥ x₀) :=
  isLinSol_col (fun _ ht i j => hasDerivWithinAt_fundamental hΔ hA ht i j) x₀

/-- **Propagation** : toute solution issue de `x₀` vaut `Φ(t) x₀` sur `[0, Δ]`. -/
theorem eq_fundamental_mulVec (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) {x : ℝ → n → ℝ}
    (hx : IsLinSol A Δ x) : ∀ t ∈ Icc 0 Δ, x t = fundamental A Δ t *ᵥ x 0 :=
  isLinSol_unique hA hx (isLinSol_fundamental_mulVec hΔ hA (x 0))
    (by rw [fundamental_zero hΔ hA, Matrix.one_mulVec])

/-- **Unicité de la matrice fondamentale.** -/
theorem fundamental_unique (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) {Ψ : ℝ → Matrix n n ℝ}
    (hΨ : ∀ t ∈ Icc 0 Δ, ∀ i j, HasDerivWithinAt (fun s => Ψ s i j) ((A t * Ψ t) i j)
      (Icc 0 Δ) t) (h0 : Ψ 0 = 1) : ∀ t ∈ Icc 0 Δ, Ψ t = fundamental A Δ t := by
  intro t ht
  have hcol : ∀ j, Ψ t *ᵥ Pi.single j 1 = fundamental A Δ t *ᵥ Pi.single j 1 := fun j =>
    isLinSol_unique hA (isLinSol_col hΨ _) (isLinSol_fundamental_mulVec hΔ hA _)
      (by rw [h0, fundamental_zero hΔ hA]) t ht
  ext i j
  have := congrFun (hcol j) i
  simpa [Matrix.mulVec_single] using this

/-- **Majoration uniforme du propagateur** sur la période : `‖Φ(t) x‖ ≤ C ‖x‖`. -/
theorem norm_fundamental_mulVec_le (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 Δ, ∀ x : n → ℝ, ‖fundamental A Δ t *ᵥ x‖ ≤ C * ‖x‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_coeff_bound hA
  set M : ℝ := Fintype.card n * K + 1
  have hM : 0 < M := by positivity
  refine ⟨Real.exp (M * Δ), (Real.exp_pos _).le, fun t ht x => ?_⟩
  have h := isLinSol_fundamental_mulVec hΔ hA x
  have hb := norm_le_of_deriv hM h fun s hs =>
    (norm_mulVec_le hK0 (hK s hs) _).trans (by nlinarith [norm_nonneg (fundamental A Δ s *ᵥ x)])
  have := hb t ht
  rw [fundamental_zero hΔ hA, Matrix.one_mulVec] at this
  linarith [mul_comm ‖x‖ (Real.exp (M * Δ))]

/-! ## Formule de Liouville en dimension deux -/

/-- **Liouville différentiel** : si `Φ' = A Φ` coefficient par coefficient, alors
`(det Φ)' = tr A · det Φ`. Aucune inversibilité n'est supposée. -/
theorem hasDerivWithinAt_det_fin_two {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun u => Φ u i j) ((B * Φ t) i j) s t) :
    HasDerivWithinAt (fun u => (Φ u).det) (B.trace * (Φ t).det) s t := by
  have h' := ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  simp only [Matrix.det_fin_two]
  convert h' using 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
  ring

/-- **Liouville intégré** : `det Φ(t) = exp (∫₀ᵗ tr A(s) ds)` sur `[0, Δ]`. -/
theorem det_fundamental {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) {t : ℝ} (ht : t ∈ Icc 0 Δ) :
    (fundamental A Δ t).det = Real.exp (∫ s in (0 : ℝ)..t, (A s).trace) := by
  -- Prolongement continu de `tr A` à `ℝ`, égal à `tr A` sur `[0, Δ]`.
  set τ : ℝ → ℝ := fun s => (A (projIcc 0 Δ hΔ s)).trace with hτ
  have hτc : Continuous τ := by
    have : ContinuousOn (fun s => (A s).trace) (Icc 0 Δ) := by
      simp only [Matrix.trace_fin_two]
      exact (hA 0 0).add (hA 1 1)
    exact this.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s => (projIcc 0 Δ hΔ s).2
  have hτeq : ∀ s ∈ Icc 0 Δ, τ s = (A s).trace := fun s hs => by
    simp only [hτ, projIcc_of_mem hΔ hs]
  set F : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, τ s
  have hF : ∀ u, HasDerivAt F (τ u) u := fun u => (hτc.integral_hasStrictDerivAt 0 u).hasDerivAt
  set G : ℝ → ℝ := fun u => (fundamental A Δ u).det * Real.exp (-F u)
  have hG : ∀ u ∈ Icc 0 Δ, HasDerivWithinAt G 0 (Icc 0 Δ) u := fun u hu => by
    have hd := hasDerivWithinAt_det_fin_two (hasDerivWithinAt_fundamental hΔ hA hu)
    have he := ((hF u).neg.exp).hasDerivWithinAt (s := Icc 0 Δ)
    convert hd.mul he using 1
    rw [hτeq u hu]; ring
  have hGc : ContinuousOn G (Icc 0 Δ) := fun u hu => (hG u hu).continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hGc fun u hu =>
    (hG u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
  have hG0 : G 0 = 1 := by
    simp [G, F, fundamental_zero hΔ hA]
  have h1 := hconst t ht
  rw [hG0] at h1
  have hFt : F t = ∫ s in (0 : ℝ)..t, (A s).trace := by
    refine intervalIntegral.integral_congr fun s hs => hτeq s ?_
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have : (fundamental A Δ t).det = Real.exp (F t) := by
    have hpos := Real.exp_pos (-F t)
    have h2 : (fundamental A Δ t).det * Real.exp (-F t) * Real.exp (F t) = Real.exp (F t) := by
      have h1' : (fundamental A Δ t).det * Real.exp (-F t) = 1 := h1
      rw [h1', one_mul]
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
  rw [this, hFt]

/-- Le déterminant du propagateur continu est **strictement positif**. -/
theorem det_fundamental_pos {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) {t : ℝ} (ht : t ∈ Icc 0 Δ) :
    0 < (fundamental A Δ t).det := by
  rw [det_fundamental hΔ hA ht]; exact Real.exp_pos _

/-- Le **propagateur continu est inversible** sur toute la période. -/
theorem isUnit_fundamental {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) {t : ℝ} (ht : t ∈ Icc 0 Δ) :
    IsUnit (fundamental A Δ t) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_fundamental_pos hΔ hA ht).ne')

/-! ## Monodromie et composition impulsive -/

/-- **Monodromie générique** `M = R Φ(Δ)` : flot sur une période, puis reset `R`
(post-saut vers post-saut). -/
noncomputable def monodromy (A : ℝ → Matrix n n ℝ) (Δ : ℝ) (R : Matrix n n ℝ) : Matrix n n ℝ :=
  R * fundamental A Δ Δ

/-- `det M = det R · exp (∫₀^Δ tr A)`. -/
theorem det_monodromy {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) (R : Matrix (Fin 2) (Fin 2) ℝ) :
    (monodromy A Δ R).det = R.det * Real.exp (∫ s in (0 : ℝ)..Δ, (A s).trace) := by
  rw [monodromy, Matrix.det_mul, det_fundamental hΔ hA ⟨hΔ, le_rfl⟩]

/-- **Inversibilité de la monodromie** : elle équivaut à celle du reset. Elle est donc distincte
de l'inversibilité du propagateur continu, qui est toujours acquise. -/
theorem det_monodromy_ne_zero_iff {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) (R : Matrix (Fin 2) (Fin 2) ℝ) :
    (monodromy A Δ R).det ≠ 0 ↔ R.det ≠ 0 := by
  rw [det_monodromy hΔ hA, mul_ne_zero_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, (Real.exp_pos _).ne'⟩⟩

/-- **État sur la période `n`**, au temps local `s ∈ [0, Δ]` : `Φ(s) Mⁿ z₀`. -/
noncomputable def segment (A : ℝ → Matrix n n ℝ) (Δ : ℝ) (R : Matrix n n ℝ) (z₀ : n → ℝ)
    (k : ℕ) (s : ℝ) : n → ℝ :=
  fundamental A Δ s *ᵥ (monodromy A Δ R ^ k *ᵥ z₀)

/-- Convention **post-saut** : `z(kΔ⁺) = Mᵏ z₀`. -/
theorem segment_zero (hΔ : 0 ≤ Δ) (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ))
    (R : Matrix n n ℝ) (z₀ : n → ℝ) (k : ℕ) :
    segment A Δ R z₀ k 0 = monodromy A Δ R ^ k *ᵥ z₀ := by
  rw [segment, fundamental_zero hΔ hA, Matrix.one_mulVec]

/-- Convention **pré-saut** : `z((k+1)Δ⁻) = Φ(Δ) Mᵏ z₀`. -/
theorem segment_period (R : Matrix n n ℝ) (z₀ : n → ℝ) (k : ℕ) :
    segment A Δ R z₀ k Δ = fundamental A Δ Δ *ᵥ (monodromy A Δ R ^ k *ᵥ z₀) := rfl

/-- **Saut** : le reset envoie l'état pré-saut de la période `k` sur l'état post-saut de la
période `k + 1`. -/
theorem jump_segment (hΔ : 0 ≤ Δ) (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ))
    (R : Matrix n n ℝ) (z₀ : n → ℝ) (k : ℕ) :
    R *ᵥ segment A Δ R z₀ k Δ = segment A Δ R z₀ (k + 1) 0 := by
  rw [segment_zero hΔ hA, segment, Matrix.mulVec_mulVec, ← monodromy, pow_succ',
    ← Matrix.mulVec_mulVec]

/-- Chaque segment est une solution du flot continu sur la période. -/
theorem isLinSol_segment (hΔ : 0 ≤ Δ) (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ))
    (R : Matrix n n ℝ) (z₀ : n → ℝ) (k : ℕ) : IsLinSol A Δ (segment A Δ R z₀ k) :=
  isLinSol_fundamental_mulVec hΔ hA _

/-- **Récurrence des états post-événementiels** : `z((k+1)Δ⁺) = M z(kΔ⁺)`. -/
theorem postState_succ (R : Matrix n n ℝ) (z₀ : n → ℝ) (k : ℕ) :
    monodromy A Δ R ^ (k + 1) *ᵥ z₀ = monodromy A Δ R *ᵥ (monodromy A Δ R ^ k *ᵥ z₀) := by
  rw [pow_succ', Matrix.mulVec_mulVec]

/-- **Caractérisation de l'exécution impulsive** : toute suite de solutions sur la période,
issue de `z₀` et recollée par le reset (`x_{k+1}(0) = R x_k(Δ)`), est la suite des segments :
`x_k(s) = Φ(s) Mᵏ z₀`. `R` n'est pas supposée inversible. -/
theorem eq_segment_of_jumps (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) (R : Matrix n n ℝ) (z₀ : n → ℝ)
    {x : ℕ → ℝ → n → ℝ} (hsol : ∀ k, IsLinSol A Δ (x k)) (h0 : x 0 0 = z₀)
    (hjump : ∀ k, x (k + 1) 0 = R *ᵥ x k Δ) :
    ∀ k, ∀ s ∈ Icc 0 Δ, x k s = segment A Δ R z₀ k s := by
  have hpost : ∀ k, x k 0 = monodromy A Δ R ^ k *ᵥ z₀ := by
    intro k
    induction k with
    | zero => rw [h0, pow_zero, Matrix.one_mulVec]
    | succ k ih =>
      rw [hjump, eq_fundamental_mulVec hΔ hA (hsol k) Δ ⟨hΔ, le_rfl⟩, ih, Matrix.mulVec_mulVec,
        ← monodromy, postState_succ]
  intro k s hs
  rw [eq_fundamental_mulVec hΔ hA (hsol k) s hs, hpost, segment]

/-- **Borne uniforme du facteur de propagation** : `‖Φ(s) Mᵏ z₀‖ ≤ C ‖Mᵏ z₀‖`, avec `C`
indépendant de `k` et de `s ∈ [0, Δ]`. -/
theorem norm_segment_le (hΔ : 0 ≤ Δ) (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ))
    (R : Matrix n n ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (z₀ : n → ℝ) (k : ℕ), ∀ s ∈ Icc 0 Δ,
      ‖segment A Δ R z₀ k s‖ ≤ C * ‖monodromy A Δ R ^ k *ᵥ z₀‖ := by
  obtain ⟨C, hC0, hC⟩ := norm_fundamental_mulVec_le hΔ hA
  exact ⟨C, hC0, fun z₀ k s hs => hC s hs _⟩

end IWS.Analysis.LinearImpulsive
