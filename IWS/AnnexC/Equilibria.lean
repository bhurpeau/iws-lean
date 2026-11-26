import IWS.AnnexC.Homogeneous
import IWS.AnnexC.ScalarSystem
import IWS.Analysis.Tanh

/-!
# Annexe C, C2 : classification structurelle des équilibres

On travaille en dimension interne `d` **quelconque**, avec les objets de l'Annexe A : `Gamma`,
`Mmat_apply` et `blockTanh`.

Un **équilibre structurel** est un zéro de la partie `(h, v, θ)` du champ réduit sur `Δ`
(§ « Équilibres structurels du sous-système autonome ») :

  `v = 0`,  `-Γ(θ) v - M(θ) h + ζ tanh h = 0`,  `α tanh h - β θ = 0`.

C'est exactement l'annulation de la partie structurelle du champ du réseau à un nœud, sans
entrée (`structural_F_A_bundle_eq_zero_iff`). La pression n'intervient pas.

## Résultats principaux

* **C2a** `isStructuralEquilibrium_iff` : avec `k = α/β` et
  `Λ(h) = 1 + λ k² ‖tanh h‖² / (1 + k² ‖tanh h‖²)`,

    `équilibre ⇔ v = 0 ∧ θ = k tanh h ∧ h = ζ Λ(h) tanh h`.

  L'équivalence permet aussi de **construire** des équilibres à partir des solutions de
  l'équation en `h`.
* **C2b** `abs_eq_abs_of_isStructuralEquilibrium` (amplitude commune) : si `ζ > 0`, toutes les
  composantes non nulles de `h` ont la même valeur absolue. L'argument repose sur la stricte
  croissance de `x / tanh x` (`Real.strictMonoOn_xOverTanh`).
  `amplitude_eq_of_isStructuralEquilibrium` donne l'équation de cette amplitude `x` :
  `x = ζ Λ tanh x`.
* **C2c** `eq_zero_of_isStructuralEquilibrium` (Proposition `prop:C-extinction-structurelle`) :
  si `ζ ≥ 0`, `λ ≥ 0` et `ζ(1 + λ) ≤ 1`, l'origine est le seul équilibre structurel. Ce n'est
  **pas** un résultat d'extinction dynamique (C5) : il ne dit rien de la convergence des
  trajectoires.
* **C2d** `mpar_eq_zeta_iff`, `mpar_tauIgn` et `zeta_lt_mpar_of_lt_tauIgn` /
  `mpar_lt_zeta_of_tauIgn_lt` (§ « Seuil de trace qui déstabilise le repos ») : la raideur
  effective `m(r) - ζ` change de signe en `τ_ign = √((1 - ζ)/(ζ(1+λ) - 1))` lorsque
  `1/(1+λ) < ζ < 1`. Aux paramètres de référence (`ζ = 0.8`, `λ = 2`), `τ_ign = 1/√7`
  exactement (`tauIgn_reference`). C'est un seuil sur la **raideur**, et non une frontière de
  bassin ni un seuil d'appropriation.
-/

open Real Matrix

namespace IWS.AnnexC

variable {d : ℕ}

/-! ## Définitions -/

/-- **Équilibre structurel** du sous-système autonome `(h, v, θ)`. -/
def IsStructuralEquilibrium (lam gamma0 gamma1 alpha beta zeta : ℝ) (h v θ : InternalVec d) :
    Prop :=
  v = 0 ∧ -(Gamma gamma0 gamma1 θ) • v - Mmat_apply lam θ h + zeta • blockTanh h = 0 ∧
    alpha • blockTanh h - beta • θ = 0

/-- `Λ(h) = 1 + λ k² ‖tanh h‖² / (1 + k² ‖tanh h‖²)`. -/
noncomputable def LambdaFac (lam k : ℝ) (h : InternalVec d) : ℝ :=
  1 + lam * k ^ 2 * ‖blockTanh h‖ ^ 2 / (1 + k ^ 2 * ‖blockTanh h‖ ^ 2)

@[simp] lemma blockTanh_apply (h : InternalVec d) (i : Fin d) : blockTanh h i = tanh (h i) := by
  simp [blockTanh]

@[simp] lemma Mmat_apply_apply (lam : ℝ) (θ y : InternalVec d) (i : Fin d) :
    Mmat_apply lam θ y i = (Mmat lam θ *ᵥ (⇑y : Fin d → ℝ)) i := by
  simp [Mmat_apply]

/-! ## Lien avec le réseau à un nœud -/

private lemma matMul_graph₁' (H : Fin 1 → InternalVec d) :
    matMul (normalizedAdjacencyMatrix graph₁) H 0 = H 0 := by
  have hH : H = fun _ => H 0 := by funext i; fin_cases i; rfl
  rw [hH]
  exact matMul_normalizedAdjacencyMatrix_const graph₁ (H 0) 0

/-- **Fidélité.** Les équilibres structurels sont exactement les zéros de la partie
`(H, V, τ)` du champ du réseau à un nœud, sans entrée. -/
theorem structural_F_A_bundle_eq_zero_iff
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 t : ℝ) (w : StateVec 1 d) :
    (let F := F_A_bundle graph₁ lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
        (fun _ _ => 0) t w
     F.1 0 = 0 ∧ F.2.1 0 = 0 ∧ F.2.2.1 0 = 0) ↔
      IsStructuralEquilibrium lam gamma0 gamma1 alpha beta zeta (w.1 0) (w.2.1 0) (w.2.2.1 0) := by
  simp only [F_A_bundle, F_A_H_fn, F_A_V_fn, F_A_tau_fn, F_A_H, F_A_V, F_A_tau,
    stateVecToContinuousState, matMul_graph₁', add_zero, IsStructuralEquilibrium]

/-! ## C2a : caractérisation -/

/-- `M(kθ)` agit sur une direction alignée sur la trace par un scalaire explicite :
`M(k s)(c s) = c (1 + k²‖s‖²)/(1 + (1+λ) k²‖s‖²) · s`. -/
lemma Mmat_apply_smul_smul {lam : ℝ} (hlam : 0 ≤ lam) (k c : ℝ) (s : InternalVec d) :
    Mmat_apply lam (k • s) (c • s) =
      (c * (1 + k ^ 2 * ‖s‖ ^ 2) / (1 + (1 + lam) * (k ^ 2 * ‖s‖ ^ 2))) • s := by
  have hn : ∑ j, s j * s j = ‖s‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun j _ => by ring
  have hns : ‖k • s‖ ^ 2 = k ^ 2 * ‖s‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ext i
  rw [Mmat_apply_apply, Mmat_mulVec, hns]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply]
  have hsum : ∑ j, k * s j * (c * s j) = k * c * ‖s‖ ^ 2 := by
    rw [← hn, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  have hD : 1 + (1 + lam) * (k ^ 2 * ‖s‖ ^ 2) ≠ 0 := by positivity
  have hD' : 1 + lam * k ^ 2 * ‖s‖ ^ 2 + k ^ 2 * ‖s‖ ^ 2 ≠ 0 := by
    have : 0 ≤ lam * k ^ 2 * ‖s‖ ^ 2 := by positivity
    have : 0 ≤ k ^ 2 * ‖s‖ ^ 2 := by positivity
    linarith
  field_simp
  ring

/-- `M(θ)` est injective (pour `λ ≥ 0`), d'après la borne inférieure de Loewner de l'Annexe A. -/
lemma Mmat_apply_injective {lam : ℝ} (hlam : 0 ≤ lam) (θ : InternalVec d) :
    Function.Injective (Mmat_apply lam θ) := by
  intro a b hab
  have h0 : Mmat_apply lam θ (a - b) = 0 := by rw [← Mmat_apply_sub, hab, sub_self]
  have hq := (Mmat_quadratic_bounds lam θ (a - b) hlam).1
  have hz : ∑ i, (a - b) i * (Mmat lam θ *ᵥ (⇑(a - b) : Fin d → ℝ)) i = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrArg (fun y : InternalVec d => y i) h0
    simp only [Mmat_apply_apply, PiLp.zero_apply] at this
    rw [this, mul_zero]
  rw [hz] at hq
  have hpos : 0 < 1 / (1 + lam) := by positivity
  have hnorm : ‖a - b‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖a - b‖]
  have : ‖a - b‖ = 0 := by nlinarith [norm_nonneg (a - b)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- `ζ Λ(h) · (1 + k²S)/(1 + (1+λ)k²S) = ζ`, avec `S = ‖tanh h‖²`. -/
private lemma LambdaFac_mul (lam k zeta : ℝ) (hlam : 0 ≤ lam) (h : InternalVec d) :
    zeta * LambdaFac lam k h * (1 + k ^ 2 * ‖blockTanh h‖ ^ 2) /
      (1 + (1 + lam) * (k ^ 2 * ‖blockTanh h‖ ^ 2)) = zeta := by
  unfold LambdaFac
  have h1 : 0 < 1 + k ^ 2 * ‖blockTanh h‖ ^ 2 := by positivity
  have h2 : 0 < 1 + (1 + lam) * (k ^ 2 * ‖blockTanh h‖ ^ 2) := by positivity
  field_simp
  ring

/-- **Caractérisation des équilibres structurels** (Annexe C, § « Équilibres structurels du
sous-système autonome »). Pour `λ ≥ 0` et `β > 0`, avec `k = α/β` :

  `équilibre ⇔ v = 0 ∧ θ = k tanh h ∧ h = ζ Λ(h) tanh h`. -/
theorem isStructuralEquilibrium_iff {lam gamma0 gamma1 alpha beta zeta : ℝ} (hlam : 0 ≤ lam)
    (hbeta : 0 < beta) (h v θ : InternalVec d) :
    IsStructuralEquilibrium lam gamma0 gamma1 alpha beta zeta h v θ ↔
      v = 0 ∧ θ = (alpha / beta) • blockTanh h ∧
        h = (zeta * LambdaFac lam (alpha / beta) h) • blockTanh h := by
  set k := alpha / beta
  set s := blockTanh h
  set c := zeta * LambdaFac lam k h
  have hMc : Mmat_apply lam (k • s) (c • s) = zeta • s := by
    rw [Mmat_apply_smul_smul hlam, LambdaFac_mul lam k zeta hlam h]
  have hθ_iff : alpha • s - beta • θ = 0 ↔ θ = k • s := by
    constructor
    · intro he
      have : beta • θ = alpha • s := (sub_eq_zero.mp he).symm
      calc θ = beta⁻¹ • (beta • θ) := by rw [smul_smul, inv_mul_cancel₀ hbeta.ne', one_smul]
        _ = k • s := by rw [this, smul_smul]; congr 1; simp only [k]; field_simp
    · intro he
      rw [he, smul_smul, show beta * k = alpha by simp [k]; field_simp, sub_self]
  constructor
  · rintro ⟨hv, hV, hτ⟩
    have hθ := hθ_iff.mp hτ
    refine ⟨hv, hθ, ?_⟩
    rw [hv, smul_zero, zero_sub, hθ] at hV
    have hM : Mmat_apply lam (k • s) h = zeta • s := by
      have := hV; rw [neg_add_eq_zero] at this; exact this
    exact Mmat_apply_injective hlam _ (hM.trans hMc.symm)
  · rintro ⟨hv, hθ, hh⟩
    refine ⟨hv, ?_, hθ_iff.mpr hθ⟩
    rw [hv, smul_zero, zero_sub, hθ]
    nth_rewrite 1 [hh]
    rw [hMc, neg_add_cancel]

/-! ## C2b : amplitude commune -/

/-- `Λ(h) ≥ 1`. -/
lemma one_le_LambdaFac {lam : ℝ} (hlam : 0 ≤ lam) (k : ℝ) (h : InternalVec d) :
    1 ≤ LambdaFac lam k h := by
  unfold LambdaFac
  have : 0 ≤ lam * k ^ 2 * ‖blockTanh h‖ ^ 2 / (1 + k ^ 2 * ‖blockTanh h‖ ^ 2) := by positivity
  linarith

/-- `Λ(h) ≤ 1 + λ`. -/
lemma LambdaFac_le {lam : ℝ} (hlam : 0 ≤ lam) (k : ℝ) (h : InternalVec d) :
    LambdaFac lam k h ≤ 1 + lam := by
  unfold LambdaFac
  have hS : 0 ≤ k ^ 2 * ‖blockTanh h‖ ^ 2 := by positivity
  have hD : 0 < 1 + k ^ 2 * ‖blockTanh h‖ ^ 2 := by positivity
  have : lam * k ^ 2 * ‖blockTanh h‖ ^ 2 / (1 + k ^ 2 * ‖blockTanh h‖ ^ 2) ≤ lam := by
    rw [div_le_iff₀ hD]; nlinarith
  linarith

/-- Une composante d'un point fixe `h = c tanh h` vérifie `|hᵢ| = c tanh |hᵢ|`. -/
private lemma abs_eq_mul_tanh_abs {c y : ℝ} (hy : y = c * tanh y) : |y| = c * tanh |y| := by
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h]; exact hy
  · rw [abs_of_neg h, Real.tanh_neg]; linarith

/-- **Amplitude commune** (Annexe C, § « Pourquoi toutes les composantes non nulles ont la même
amplitude »). Si `λ ≥ 0`, `β > 0` et `ζ > 0`, toutes les composantes non nulles de `h` en un
équilibre structurel ont la même valeur absolue. -/
theorem abs_eq_abs_of_isStructuralEquilibrium {lam gamma0 gamma1 alpha beta zeta : ℝ}
    (hlam : 0 ≤ lam) (hbeta : 0 < beta) {h v θ : InternalVec d}
    (he : IsStructuralEquilibrium lam gamma0 gamma1 alpha beta zeta h v θ)
    {i j : Fin d} (hi : h i ≠ 0) (hj : h j ≠ 0) : |h i| = |h j| := by
  obtain ⟨-, -, hh⟩ := (isStructuralEquilibrium_iff hlam hbeta h v θ).mp he
  set c := zeta * LambdaFac lam (alpha / beta) h
  have hcomp : ∀ m, h m = c * tanh (h m) := fun m => by
    have := congrArg (fun y : InternalVec d => y m) hh
    simpa using this
  exact Real.eq_of_eq_mul_tanh (abs_pos.mpr hi) (abs_pos.mpr hj)
    (abs_eq_mul_tanh_abs (hcomp i)) (abs_eq_mul_tanh_abs (hcomp j))

/-- **Équation de l'amplitude.** En un équilibre structurel, toute composante non nulle `hᵢ`
a une amplitude `x = |hᵢ| > 0` qui vérifie `x = ζ Λ(h) tanh x`. -/
theorem amplitude_eq_of_isStructuralEquilibrium {lam gamma0 gamma1 alpha beta zeta : ℝ}
    (hlam : 0 ≤ lam) (hbeta : 0 < beta) {h v θ : InternalVec d}
    (he : IsStructuralEquilibrium lam gamma0 gamma1 alpha beta zeta h v θ) (i : Fin d) :
    |h i| = zeta * LambdaFac lam (alpha / beta) h * tanh |h i| := by
  obtain ⟨-, -, hh⟩ := (isStructuralEquilibrium_iff hlam hbeta h v θ).mp he
  have := congrArg (fun y : InternalVec d => y i) hh
  exact abs_eq_mul_tanh_abs (by simpa using this)

/-! ## C2c : extinction structurelle -/

/-- **Extinction structurelle** (Annexe C, Proposition `prop:C-extinction-structurelle`). Si
`ζ ≥ 0`, `λ ≥ 0`, `β > 0` et `ζ(1 + λ) ≤ 1`, l'origine est le seul équilibre structurel.

C'est un énoncé **statique** : il ne dit rien de la convergence des trajectoires vers
l'origine, qui relève de l'extinction dynamique (C5). La condition est suffisante, et non
nécessaire. -/
theorem eq_zero_of_isStructuralEquilibrium {lam gamma0 gamma1 alpha beta zeta : ℝ}
    (hlam : 0 ≤ lam) (hbeta : 0 < beta) (hzeta : 0 ≤ zeta) (hext : zeta * (1 + lam) ≤ 1)
    {h v θ : InternalVec d} (he : IsStructuralEquilibrium lam gamma0 gamma1 alpha beta zeta h v θ) :
    h = 0 ∧ v = 0 ∧ θ = 0 := by
  obtain ⟨hv, hθ, -⟩ := (isStructuralEquilibrium_iff hlam hbeta h v θ).mp he
  have hc1 : zeta * LambdaFac lam (alpha / beta) h ≤ 1 :=
    (mul_le_mul_of_nonneg_left (LambdaFac_le hlam _ h) hzeta).trans hext
  have hc0 : 0 ≤ zeta * LambdaFac lam (alpha / beta) h :=
    mul_nonneg hzeta (le_trans zero_le_one (one_le_LambdaFac hlam _ h))
  have hh : h = 0 := by
    ext i
    by_contra hne
    have hx := amplitude_eq_of_isStructuralEquilibrium hlam hbeta he i
    have hpos : 0 < |h i| := abs_pos.mpr hne
    have hlt := Real.tanh_lt_self hpos
    have ht0 := (Real.tanh_pos_of_pos hpos).le
    have : zeta * LambdaFac lam (alpha / beta) h * tanh |h i| ≤ tanh |h i| := by
      nlinarith
    linarith
  refine ⟨hh, hv, ?_⟩
  rw [hθ, hh]
  ext i
  simp

/-- **Extinction structurelle, sans hypothèse de signe sur `ζ`** (Annexe C, Proposition
`prop:C-extinction-structurelle`, dans la généralité du manuscrit). Si `λ ≥ 0`, `β > 0` et
`ζ(1 + λ) ≤ 1`, l'origine est le seul équilibre structurel.

* Si `ζ ≥ 0`, c'est `eq_zero_of_isStructuralEquilibrium`.
* Si `ζ < 0`, une composante `hᵢ ≠ 0` donnerait `|hᵢ| = ζ Λ(h) tanh |hᵢ|`. Or `Λ(h) ≥ 1 > 0` et
  `tanh |hᵢ| > 0`, si bien que le membre de droite est strictement négatif, alors que `|hᵢ| > 0`.
  Contradiction. -/
theorem eq_zero_of_isStructuralEquilibrium_of_mul_le_one {lam gamma0 gamma1 alpha beta zeta : ℝ}
    (hlam : 0 ≤ lam) (hbeta : 0 < beta) (hext : zeta * (1 + lam) ≤ 1)
    {h v θ : InternalVec d} (he : IsStructuralEquilibrium lam gamma0 gamma1 alpha beta zeta h v θ) :
    h = 0 ∧ v = 0 ∧ θ = 0 := by
  rcases le_or_gt 0 zeta with hzeta | hzeta
  · exact eq_zero_of_isStructuralEquilibrium hlam hbeta hzeta hext he
  obtain ⟨hv, hθ, -⟩ := (isStructuralEquilibrium_iff hlam hbeta h v θ).mp he
  have hneg : zeta * LambdaFac lam (alpha / beta) h < 0 :=
    mul_neg_of_neg_of_pos hzeta (lt_of_lt_of_le zero_lt_one (one_le_LambdaFac hlam _ h))
  have hh : h = 0 := by
    ext i
    by_contra hne
    have hx := amplitude_eq_of_isStructuralEquilibrium hlam hbeta he i
    have hpos : 0 < |h i| := abs_pos.mpr hne
    have ht := Real.tanh_pos_of_pos hpos
    have : zeta * LambdaFac lam (alpha / beta) h * tanh |h i| < 0 := mul_neg_of_neg_of_pos hneg ht
    linarith
  refine ⟨hh, hv, ?_⟩
  rw [hθ, hh]
  ext i
  simp

/-! ## C2d : seuil de trace `τ_ign` -/

/-- **Changement de signe de la raideur effective.** Si `λ ≥ 0` et `ζ(1+λ) ≠ 1`, alors
`m(r) = ζ ⇔ r² = (1 - ζ)/(ζ(1+λ) - 1)`. -/
theorem mpar_eq_zeta_iff {lam zeta : ℝ} (hlam : 0 ≤ lam) (hne : zeta * (1 + lam) ≠ 1) (r : ℝ) :
    mpar lam r = zeta ↔ r ^ 2 = (1 - zeta) / (zeta * (1 + lam) - 1) := by
  have hD : 1 + (1 + lam) * r ^ 2 ≠ 0 := by positivity
  have hne' : zeta * (1 + lam) - 1 ≠ 0 := sub_ne_zero.mpr hne
  unfold mpar
  rw [div_eq_iff hD, eq_div_iff hne']
  constructor <;> intro h <;> linarith

/-- Le seuil `τ_ign = √((1 - ζ)/(ζ(1+λ) - 1))`. -/
noncomputable def tauIgn (lam zeta : ℝ) : ℝ := √((1 - zeta) / (zeta * (1 + lam) - 1))

/-- **Existence du seuil.** Si `1/(1+λ) < ζ < 1`, le seuil est strictement positif et
`m(τ_ign) = ζ`. -/
theorem mpar_tauIgn {lam zeta : ℝ} (hlam : 0 ≤ lam) (hlow : 1 < zeta * (1 + lam))
    (hhigh : zeta < 1) :
    0 < tauIgn lam zeta ∧ mpar lam (tauIgn lam zeta) = zeta := by
  have hq : 0 < (1 - zeta) / (zeta * (1 + lam) - 1) := div_pos (by linarith) (by linarith)
  refine ⟨Real.sqrt_pos.mpr hq, ?_⟩
  rw [mpar_eq_zeta_iff hlam (by linarith), tauIgn, Real.sq_sqrt hq.le]

/-- **En dessous du seuil, le repos reste raide** : `m(r) > ζ` pour `0 ≤ r < τ_ign`. -/
theorem zeta_lt_mpar_of_lt_tauIgn {lam zeta r : ℝ} (hlam : 0 ≤ lam)
    (hlow : 1 < zeta * (1 + lam)) (hhigh : zeta < 1) (hr : 0 ≤ r) (hlt : r < tauIgn lam zeta) :
    zeta < mpar lam r := by
  have hq : 0 < (1 - zeta) / (zeta * (1 + lam) - 1) := div_pos (by linarith) (by linarith)
  have hr2 : r ^ 2 < (1 - zeta) / (zeta * (1 + lam) - 1) := by
    have := pow_lt_pow_left₀ hlt hr (two_ne_zero)
    rwa [tauIgn, Real.sq_sqrt hq.le] at this
  rw [lt_div_iff₀ (by linarith)] at hr2
  have hD : 0 < 1 + (1 + lam) * r ^ 2 := by positivity
  unfold mpar
  rw [lt_div_iff₀ hD]
  nlinarith

/-- **Au-delà du seuil, la raideur effective devient négative** : `m(r) < ζ` pour
`r > τ_ign`. -/
theorem mpar_lt_zeta_of_tauIgn_lt {lam zeta r : ℝ} (hlam : 0 ≤ lam)
    (hlow : 1 < zeta * (1 + lam)) (hhigh : zeta < 1) (hlt : tauIgn lam zeta < r) :
    mpar lam r < zeta := by
  have hq : 0 < (1 - zeta) / (zeta * (1 + lam) - 1) := div_pos (by linarith) (by linarith)
  have h0 : 0 ≤ tauIgn lam zeta := Real.sqrt_nonneg _
  have hr2 : (1 - zeta) / (zeta * (1 + lam) - 1) < r ^ 2 := by
    have := pow_lt_pow_left₀ hlt h0 (two_ne_zero)
    rwa [tauIgn, Real.sq_sqrt hq.le] at this
  rw [div_lt_iff₀ (by linarith)] at hr2
  have hD : 0 < 1 + (1 + lam) * r ^ 2 := by positivity
  unfold mpar
  rw [div_lt_iff₀ hD]
  nlinarith

/-- **Valeur de référence.** Pour `ζ = 0.8` et `λ = 2`, `τ_ign² = 1/7`, c'est-à-dire
`τ_ign = 1/√7 ≈ 0.377964`, exactement. -/
theorem tauIgn_reference : tauIgn 2 0.8 ^ 2 = 1 / 7 := by
  rw [tauIgn, Real.sq_sqrt (by norm_num)]
  norm_num

end IWS.AnnexC
