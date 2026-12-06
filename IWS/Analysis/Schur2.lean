import LeanForControl.LinearSystems.Stability.Discrete.Schur
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Critère de Schur–Jury en dimension deux (Annexe E, E3a.2)

Outils spectraux **discrets** nécessaires à E3b, pour une matrice réelle `M` de taille `2 × 2`
(la monodromie `𝓜_g = R_V Φ_g(Δ)` de E3b). Ce module est indépendant de
`LinearImpulsive.lean` : il ne parle que de matrices, pas de propagation impulsive.

**Définition spectrale.** La stabilité spectrale stricte est `LinearSystems.IsSchur` de
LeanForControl (dépendance épinglée) : **tout** couple propre `(μ, v)`, `v ≠ 0`, de la
complexifiée `M_ℂ` vérifie `‖μ‖ < 1`. Elle ne mentionne ni trace ni déterminant ; les conditions
de Jury (`Jury`) sont une définition **séparée**, et leur équivalence (`isSchur_iff_jury`) est un
théorème démontré, non une reformulation.

**Résultats.**

1. `charpoly_complexify` : `χ_{M_ℂ}(X) = X² − tr M · X + det M` (à partir de
   `Matrix.charpoly_fin_two` de Mathlib).
2. `exists_eigenpair_iff` : `μ ∈ ℂ` est un multiplicateur de `M` (valeur propre de `M_ℂ`) si et
   seulement si `μ² − tr M · μ + det M = 0`.
3. `jury_iff` : `1 − t + d > 0 ∧ 1 + t + d > 0 ∧ 1 − d > 0 ↔ |d| < 1 ∧ |t| < 1 + d`.
4. `roots_norm_lt_one_iff_jury` : les racines complexes de `z² − t z + d` (`t, d` réels) sont
   toutes dans le disque unité ouvert si et seulement si `Jury t d`. Preuve par les racines
   explicites `(t ± s)/2`, `s² = t² − 4d`, selon le signe du discriminant.
5. `isSchur_iff_jury` : `IsSchur M ↔ Jury (tr M) (det M)`.
6. `exists_norm_pow_mulVec_le_of_jury`, `exists_norm_pow_le_of_jury` : sous Jury,
   `‖Mⁿ x‖ ≤ C rⁿ ‖x‖` et `‖Mⁿ‖ ≤ C rⁿ` avec `C > 0` et `0 < r < 1`. Le cœur est
   `LinearSystems.IsSchur.exists_norm_pow_le` (formule de Gelfand) ; **aucune** hypothèse de
   diagonalisabilité : valeurs propres doubles, matrices non diagonalisables, singulières et
   nilpotentes sont couvertes.
7. `exists_not_bddAbove_of_eigenpair` (toute dimension finie), `exists_not_bddAbove_of_root`
   (dimension deux) : un multiplicateur de module `> 1` fournit un vecteur initial **réel** à
   itérés non bornés (partie réelle ou imaginaire d'un vecteur propre complexe).

**Normes.** Sur les vecteurs `ι → ℝ` : la norme sup (instance produit de Mathlib), celle de
`LinearImpulsive.lean`. Sur les matrices (`exists_norm_pow_le_of_jury` seulement) : la norme
d'opérateur `L∞` (`Matrix.linftyOpNormedRing`, ouverte localement par
`open scoped Matrix.Norms.Operator`), subordonnée à la norme sup ; c'est celle de
LeanForControl. Sur `ℂ` : le module.

Aucun résultat non linéaire ; aucune étude du cas critique `ρ(M) = 1`.
-/

namespace IWS.Analysis.Schur2

open Matrix Filter

/-! ## Polynôme caractéristique et multiplicateurs -/

/-- Le polynôme caractéristique de la complexifiée d'une matrice réelle `2 × 2` :
`X² − tr M · X + det M`, à coefficients réels. -/
theorem charpoly_complexify (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.complexify.charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((M.trace : ℝ) : ℂ) * Polynomial.X +
        Polynomial.C ((M.det : ℝ) : ℂ) := by
  rw [Matrix.charpoly_fin_two]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]

/-- **Raccord multiplicateurs–racines** : `μ` est valeur propre de `M_ℂ` (avec un vecteur propre
complexe non nul) si et seulement si `μ` est racine de `z² − tr M · z + det M`. -/
theorem exists_eigenpair_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M.complexify *ᵥ v = μ • v) ↔
      μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = 0 := by
  have key : (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M.complexify *ᵥ v = μ • v) ↔
      (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M.complexify).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  rw [key, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.complexify_apply]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
    smul_eq_mul, mul_one, mul_zero, zero_sub, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul]
  constructor <;> intro h <;> linear_combination h

/-! ## Conditions de Jury -/

/-- **Conditions de Jury** pour `z² − t z + d` : `1 − t + d > 0`, `1 + t + d > 0`, `1 − d > 0`
(valeurs en `z = 1`, en `z = −1` au signe près, et `1 − d`). Définition algébrique, distincte
de la définition spectrale `LinearSystems.IsSchur`. -/
def Jury (t d : ℝ) : Prop := 0 < 1 - t + d ∧ 0 < 1 + t + d ∧ 0 < 1 - d

/-- Forme équivalente des conditions de Jury : `|d| < 1` et `|t| < 1 + d`. -/
theorem jury_iff (t d : ℝ) : Jury t d ↔ |d| < 1 ∧ |t| < 1 + d := by
  unfold Jury
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
    obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Les racines complexes de `z² − t z + d` sont `(t ± s)/2` dès que `s² = t² − 4d`. -/
private lemma root_iff {t d : ℝ} {s : ℂ} (hs : s * s = (t : ℂ) ^ 2 - 4 * d) (μ : ℂ) :
    μ ^ 2 - t * μ + d = 0 ↔ μ = (t + s) / 2 ∨ μ = (t - s) / 2 := by
  have h := quadratic_eq_zero_iff (a := (1 : ℂ)) (b := -(t : ℂ)) (c := (d : ℂ)) one_ne_zero
    (s := s) (by rw [discrim, hs]; ring) μ
  simp only [neg_neg, mul_one, one_mul] at h
  rw [← h]
  constructor <;> intro h' <;> linear_combination h'

/-- Cas réel (`t² − 4d ≥ 0`, `q = √(t² − 4d)`) : les deux racines réelles `(t ± q)/2` sont dans
`]−1, 1[` si et seulement si les conditions de Jury sont satisfaites. -/
private lemma real_roots_iff {t d q : ℝ} (hq : 0 ≤ q) (hq2 : q ^ 2 = t ^ 2 - 4 * d) :
    (|(t + q) / 2| < 1 ∧ |(t - q) / 2| < 1) ↔ Jury t d := by
  unfold Jury
  have hd : d = (t ^ 2 - q ^ 2) / 4 := by linarith
  subst hd
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
    obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3⟩
    -- `(2 − t)² > q²`, `(2 + t)² > q²`, `t² − q² < 4`.
    have e1 : q ^ 2 < (2 - t) ^ 2 := by nlinarith
    have e2 : q ^ 2 < (2 + t) ^ 2 := by nlinarith
    have e3 : t ^ 2 < 4 + q ^ 2 := by nlinarith
    have ht : |t| < 2 := by
      by_contra hc
      push Not at hc
      rcases le_abs'.1 hc with h | h
      · -- `t ≤ −2` : `q < −2 − t`, d'où `t² < 4 + (2 + t)²`, soit `t > −2`.
        have : q < -(2 + t) := by nlinarith
        nlinarith
      · -- `t ≥ 2` : `q < t − 2`, d'où `t² < 4 + (t − 2)²`, soit `t < 2`.
        have : q < t - 2 := by nlinarith
        nlinarith
    obtain ⟨hta, htb⟩ := abs_lt.1 ht
    have hq1 : q < 2 - t := by nlinarith
    have hq2' : q < 2 + t := by nlinarith
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-- **Localisation des racines et conditions de Jury.** Pour `t, d` réels, toutes les racines
complexes de `z² − t z + d` sont dans le disque unité ouvert si et seulement si `Jury t d`. -/
theorem roots_norm_lt_one_iff_jury (t d : ℝ) :
    (∀ μ : ℂ, μ ^ 2 - t * μ + d = 0 → ‖μ‖ < 1) ↔ Jury t d := by
  rcases le_or_gt 0 (t ^ 2 - 4 * d) with hD | hD
  · -- Discriminant positif ou nul : deux racines réelles `(t ± q)/2`.
    set q := Real.sqrt (t ^ 2 - 4 * d) with hq_def
    have hq : 0 ≤ q := Real.sqrt_nonneg _
    have hq2 : q ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt hD
    have hs : (q : ℂ) * q = (t : ℂ) ^ 2 - 4 * d := by
      rw [← Complex.ofReal_mul, ← sq, hq2]; push_cast; ring
    rw [← real_roots_iff hq hq2]
    have hp : (((t + q) / 2 : ℝ) : ℂ) = ((t : ℂ) + q) / 2 := by push_cast; ring
    have hm : (((t - q) / 2 : ℝ) : ℂ) = ((t : ℂ) - q) / 2 := by push_cast; ring
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have := h _ ((root_iff hs _).2 (Or.inl hp))
        rwa [Complex.norm_real, Real.norm_eq_abs] at this
      · have := h _ ((root_iff hs _).2 (Or.inr hm))
        rwa [Complex.norm_real, Real.norm_eq_abs] at this
    · rintro ⟨h1, h2⟩ μ hμ
      rcases (root_iff hs μ).1 hμ with rfl | rfl
      · rwa [← hp, Complex.norm_real, Real.norm_eq_abs]
      · rwa [← hm, Complex.norm_real, Real.norm_eq_abs]
  · -- Discriminant négatif : deux racines conjuguées `(t ± i q)/2`, de module carré `d`.
    set q := Real.sqrt (4 * d - t ^ 2) with hq_def
    have hq2 : q ^ 2 = 4 * d - t ^ 2 := Real.sq_sqrt (by linarith)
    have hs : (Complex.I * q) * (Complex.I * q) = (t : ℂ) ^ 2 - 4 * d := by
      have : (q : ℂ) ^ 2 = 4 * d - t ^ 2 := by exact_mod_cast hq2
      linear_combination (-1 : ℂ) * this + (q : ℂ) ^ 2 * Complex.I_sq
    have hnorm : ∀ μ : ℂ, μ ^ 2 - t * μ + d = 0 → ‖μ‖ ^ 2 = d := by
      intro μ hμ
      rw [Complex.sq_norm]
      rcases (root_iff hs μ).1 hμ with rfl | rfl
      · rw [Complex.normSq_apply]; simp; nlinarith
      · rw [Complex.normSq_apply]; simp; nlinarith
    have hroot : (((t : ℂ) + Complex.I * q) / 2) ^ 2 - t * (((t : ℂ) + Complex.I * q) / 2) +
        d = 0 := (root_iff hs _).2 (Or.inl rfl)
    have hd0 : 0 < d := by nlinarith
    unfold Jury
    constructor
    · intro h
      have h1 := h _ hroot
      have h2 := hnorm _ hroot
      have hd1 : d < 1 := by
        rw [← h2]; exact (sq_lt_one_iff₀ (norm_nonneg _)).2 h1
      refine ⟨?_, ?_, by linarith⟩ <;> nlinarith
    · rintro ⟨-, -, h3⟩ μ hμ
      exact (sq_lt_one_iff₀ (norm_nonneg _)).1 (by rw [hnorm μ hμ]; linarith)

/-- **Critère de Schur–Jury en dimension deux.** Une matrice réelle `2 × 2` est spectralement
stable au sens strict (tous ses multiplicateurs dans le disque unité ouvert) si et seulement si
`1 − tr M + det M > 0`, `1 + tr M + det M > 0` et `1 − det M > 0`. -/
theorem isSchur_iff_jury (M : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearSystems.IsSchur M ↔ Jury M.trace M.det := by
  rw [← roots_norm_lt_one_iff_jury]
  constructor
  · intro h μ hμ
    obtain ⟨v, hv, hMv⟩ := (exists_eigenpair_iff M μ).2 hμ
    exact h μ v hv hMv
  · intro h μ v hv hMv
    exact h μ ((exists_eigenpair_iff M μ).1 ⟨v, hv, hMv⟩)

/-- Variante : `IsSchur M ↔ |det M| < 1 ∧ |tr M| < 1 + det M`. -/
theorem isSchur_iff_abs (M : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearSystems.IsSchur M ↔ |M.det| < 1 ∧ |M.trace| < 1 + M.det := by
  rw [isSchur_iff_jury, jury_iff]

/-! ## Décroissance exponentielle sous le critère strict -/

/-- **Décroissance exponentielle (vecteurs).** Sous les conditions de Jury, il existe `C > 0`
et `r ∈ ]0, 1[` tels que `‖Mⁿ x‖ ≤ C rⁿ ‖x‖` pour tout `n` et tout `x` (norme sup). Aucune
hypothèse de diagonalisabilité. -/
theorem exists_norm_pow_mulVec_le_of_jury {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : Jury M.trace M.det) :
    ∃ C > (0 : ℝ), ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ (n : ℕ) (x : Fin 2 → ℝ), ‖M ^ n *ᵥ x‖ ≤ C * r ^ n * ‖x‖ := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, hb⟩ := ((isSchur_iff_jury M).2 h).exists_norm_pow_mulVec_le
  refine ⟨C, hC, max ρ (1 / 2), lt_max_of_lt_right (by norm_num),
    max_lt hρ1 (by norm_num), fun n x => (hb n x).trans ?_⟩
  gcongr
  exact le_max_left _ _

open scoped Matrix.Norms.Operator in
/-- **Décroissance exponentielle (matrices).** Sous les conditions de Jury, il existe `C > 0`
et `r ∈ ]0, 1[` tels que `‖Mⁿ‖ ≤ C rⁿ` pour tout `n`, pour la norme d'opérateur `L∞`
(subordonnée à la norme sup). -/
theorem exists_norm_pow_le_of_jury {M : Matrix (Fin 2) (Fin 2) ℝ} (h : Jury M.trace M.det) :
    ∃ C > (0 : ℝ), ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ n : ℕ, ‖M ^ n‖ ≤ C * r ^ n := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, hb⟩ := ((isSchur_iff_jury M).2 h).exists_norm_pow_le
  refine ⟨C, hC, max ρ (1 / 2), lt_max_of_lt_right (by norm_num),
    max_lt hρ1 (by norm_num), fun n => (hb n).trans ?_⟩
  gcongr
  exact le_max_left _ _

/-! ## Instabilité spectrale stricte -/

/-- **Instabilité spectrale (toute dimension finie).** Si `M_ℂ v = μ v` avec `v ≠ 0` et
`‖μ‖ > 1`, il existe un vecteur initial **réel** `x` (partie réelle ou imaginaire de `v`) dont
les itérés `Mⁿ x` sont non bornés. -/
theorem exists_not_bddAbove_of_eigenpair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0) (hMv : M.complexify *ᵥ v = μ • v)
    (hμ : 1 < ‖μ‖) :
    ∃ x : ι → ℝ, ¬ BddAbove (Set.range fun n : ℕ => ‖M ^ n *ᵥ x‖) := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hc; push Not at hc; exact hv (funext hc)
  set a : ι → ℝ := fun j => (v j).re
  set b : ι → ℝ := fun j => (v j).im
  -- `‖μ‖ⁿ ‖vᵢ‖ ≤ ‖Mⁿ a‖ + ‖Mⁿ b‖`.
  have key : ∀ n : ℕ, ‖μ‖ ^ n * ‖v i‖ ≤ ‖M ^ n *ᵥ a‖ + ‖M ^ n *ᵥ b‖ := by
    intro n
    have hre := congrFun (Matrix.complexify_mulVec_re (M ^ n) v) i
    have him := congrFun (Matrix.complexify_mulVec_im (M ^ n) v) i
    rw [Matrix.complexify_pow, Matrix.pow_mulVec_of_mulVec_eq_smul hMv] at hre him
    have hz : ‖(μ ^ n • v) i‖ ≤ |(M ^ n *ᵥ a) i| + |(M ^ n *ᵥ b) i| := by
      rw [hre, him]; exact Complex.norm_le_abs_re_add_abs_im _
    calc ‖μ‖ ^ n * ‖v i‖ = ‖(μ ^ n • v) i‖ := by
          rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow]
      _ ≤ |(M ^ n *ᵥ a) i| + |(M ^ n *ᵥ b) i| := hz
      _ ≤ ‖M ^ n *ᵥ a‖ + ‖M ^ n *ᵥ b‖ := by
          gcongr
          · exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ i)
          · exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ i)
  by_contra hc
  push Not at hc
  obtain ⟨A, hA⟩ := hc a
  obtain ⟨B, hB⟩ := hc b
  have hvi : 0 < ‖v i‖ := norm_pos_iff.2 hi
  -- `‖μ‖ⁿ → ∞` contredit la borne `(A + B)/‖vᵢ‖`.
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hμ).eventually_gt_atTop
    ((A + B) / ‖v i‖)).exists
  have h1 := hA ⟨n, rfl⟩
  have h2 := hB ⟨n, rfl⟩
  have := key n
  rw [div_lt_iff₀ hvi] at hn
  linarith

/-- **Instabilité spectrale en dimension deux.** Si une racine `μ` de
`z² − tr M · z + det M` vérifie `‖μ‖ > 1`, il existe un vecteur initial réel à itérés non
bornés. -/
theorem exists_not_bddAbove_of_root {M : Matrix (Fin 2) (Fin 2) ℝ} {μ : ℂ}
    (hμ : μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = 0) (h1 : 1 < ‖μ‖) :
    ∃ x : Fin 2 → ℝ, ¬ BddAbove (Set.range fun n : ℕ => ‖M ^ n *ᵥ x‖) := by
  obtain ⟨v, hv, hMv⟩ := (exists_eigenpair_iff M μ).2 hμ
  exact exists_not_bddAbove_of_eigenpair hv hMv h1

/-! ## Cas dégénérés (exemples, sans constante nouvelle) -/

/-- Bloc de Jordan nilpotent : `tr = 0`, `det = 0`, Jury satisfait. -/
example : Jury (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).trace
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).det := by
  simp [Jury, Matrix.trace_fin_two, Matrix.det_fin_two]

/-- Bloc de Jordan non diagonalisable, valeur propre double `1/2` : Jury satisfait. -/
example : Jury (!![1 / 2, 1; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ).trace
    (!![1 / 2, 1; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ).det := by
  simp [Jury, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num

/-- Matrice singulière non nilpotente `diag(1/2, 0)` : Jury satisfait. -/
example : Jury (!![1 / 2, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).trace
    (!![1 / 2, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).det := by
  simp [Jury, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num

/-- Valeur propre double sur le cercle (`M = I`, cas critique) : Jury **échoue**. -/
example : ¬ Jury (1 : Matrix (Fin 2) (Fin 2) ℝ).trace (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by
  simp [Jury]

end IWS.Analysis.Schur2
