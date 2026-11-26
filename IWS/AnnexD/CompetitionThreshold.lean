import IWS.AnnexC.FrozenTrace
import IWS.AnnexD.ForcedBranch
import IWS.Analysis.Tanhc

/-!
# Annexe D, D8b : le seuil de compétition, par un infimum

Annexe D, § « Seuil de compétition ». Une amplitude active `x > 0` à `q` composantes vérifie
`x = ζ Λ_q(x; k) tanh x`, c'est-à-dire `ζ = Ψ_k(x)` avec

  `Ψ_k(x) = x / (Λ_q(x; k) tanh x) = 1 / (Λ_q(x; k) tanhc x)`   (`psiComp`).

La seconde écriture prolonge `Ψ_k` continûment en `0`, par `Ψ_k(0) = 1`.

## Correction du manuscrit

Le manuscrit pose `ζ_min(k) = min_{x>0} Ψ_k(x)`. Ce minimum **n'existe pas toujours** : pour
`k = 0`, `Ψ_0(x) = x/tanh x > 1` sur `(0, ∞)`, sa borne inférieure vaut `1` et n'est pas atteinte.
On pose donc `ζ_inf(k) = inf_{x>0} Ψ_k(x)` (`zetaInf`) et l'on démontre :

* `exists_amplitude_of_zetaInf_lt` : si `ζ > ζ_inf(k)`, une amplitude active existe ;
* `not_exists_amplitude_of_lt_zetaInf` : si `ζ < ζ_inf(k)`, aucune n'existe ;
* `exists_psiComp_eq_zetaInf` : si `ζ_inf(k) < 1`, l'infimum est **atteint** en un `x > 0` ;
* `exists_amplitude_iff` : pour `ζ < 1`, une amplitude active existe **si et seulement si**
  `ζ ≥ ζ_inf(k)`, ce qui est l'énoncé du manuscrit, restreint au régime `ζ < 1`.

Dans le sous-espace antipodal (D8a), `k = (α - g)/β`. Le seuil de compétition `g_comp` est
défini par `ζ_inf((α - g_comp)/β) = ζ`. Sa valeur numérique (`0.3757`) relève de `[PROP-NUM]`.

Hypothèses : `λ ≥ 0`.
-/

open Real Set Filter Topology

namespace IWS.AnnexD

open IWS.AnnexC

variable {lam k : ℝ} {q : ℕ}

/-- `Ψ_k(x) = 1 / (Λ_q(x; k) tanhc x)`, égal à `x/(Λ_q tanh x)` pour `x ≠ 0`. -/
noncomputable def psiComp (lam k : ℝ) (q : ℕ) (x : ℝ) : ℝ := 1 / (LambdaQ lam k q x * tanhc x)

/-- L'infimum `ζ_inf(k) = inf_{x > 0} Ψ_k(x)`. -/
noncomputable def zetaInf (lam k : ℝ) (q : ℕ) : ℝ := sInf (psiComp lam k q '' Ioi 0)

lemma one_le_LambdaQ (hlam : 0 ≤ lam) (x : ℝ) : 1 ≤ LambdaQ lam k q x := by
  unfold LambdaQ
  have : 0 ≤ lam * q * k ^ 2 * tanh x ^ 2 / (1 + q * k ^ 2 * tanh x ^ 2) := by positivity
  linarith

lemma LambdaQ_le (hlam : 0 ≤ lam) (x : ℝ) : LambdaQ lam k q x ≤ 1 + lam := by
  unfold LambdaQ
  have hS : 0 ≤ (q : ℝ) * k ^ 2 * tanh x ^ 2 := by positivity
  have hD : 0 < 1 + (q : ℝ) * k ^ 2 * tanh x ^ 2 := by positivity
  rw [add_le_add_iff_left, div_le_iff₀ hD]
  nlinarith

lemma tanhc_pos (x : ℝ) : 0 < tanhc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [tanhc_zero]; norm_num
  · rw [tanhc_of_ne_zero hx]; exact (tanh_div_mem_Ioo hx).1

lemma psiComp_pos (hlam : 0 ≤ lam) (x : ℝ) : 0 < psiComp lam k q x := by
  unfold psiComp
  have := tanhc_pos x
  have := one_le_LambdaQ (k := k) (q := q) hlam x
  positivity

lemma psiComp_zero : psiComp lam k q 0 = 1 := by
  simp [psiComp, LambdaQ, tanhc_zero]

lemma psiComp_eq {x : ℝ} (hx : x ≠ 0) : psiComp lam k q x = x / (LambdaQ lam k q x * tanh x) := by
  rw [psiComp, tanhc_of_ne_zero hx, one_div, mul_div_assoc', inv_div]

lemma continuous_psiComp (hlam : 0 ≤ lam) : Continuous (psiComp lam k q) := by
  have hΛ : Continuous (LambdaQ lam k q) := by
    unfold LambdaQ
    have ht : Continuous (fun x => tanh x ^ 2) := Real.continuous_tanh.pow 2
    exact continuous_const.add ((continuous_const.mul ht).div (continuous_const.add
      (continuous_const.mul ht)) fun x =>
        (by positivity : (0 : ℝ) < 1 + (q : ℝ) * k ^ 2 * tanh x ^ 2).ne')
  have hc : Continuous tanhc := (contDiff_tanhc (n := 0)).continuous
  exact continuous_const.div (hΛ.mul hc) fun x =>
    (mul_pos (lt_of_lt_of_le one_pos (one_le_LambdaQ hlam x)) (tanhc_pos x)).ne'

/-- `Ψ_k(x) ≥ x/(1 + λ)` pour `x > 0`. -/
lemma le_psiComp (hlam : 0 ≤ lam) {x : ℝ} (hx : 0 < x) : x / (1 + lam) ≤ psiComp lam k q x := by
  rw [psiComp_eq hx.ne']
  have ht := Real.tanh_pos_of_pos hx
  have ht1 : tanh x < 1 := Real.tanh_lt_one x
  have hΛ := LambdaQ_le (k := k) (q := q) hlam x
  have hΛ1 := one_le_LambdaQ (k := k) (q := q) hlam x
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [mul_le_mul hΛ ht1.le ht.le (by linarith)]

/-- **L'équation d'amplitude est `ζ = Ψ_k(x)`** (pour `x > 0`). -/
theorem amplitude_eq_iff_psiComp (hlam : 0 ≤ lam) {ζ x : ℝ} (hx : 0 < x) :
    x = ζ * LambdaQ lam k q x * tanh x ↔ ζ = psiComp lam k q x := by
  rw [psiComp_eq hx.ne']
  have ht := Real.tanh_pos_of_pos hx
  have hΛ := lt_of_lt_of_le one_pos (one_le_LambdaQ (k := k) (q := q) hlam x)
  rw [eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

private lemma bddBelow_psi (hlam : 0 ≤ lam) : BddBelow (psiComp lam k q '' Ioi 0) :=
  ⟨0, by rintro _ ⟨x, -, rfl⟩; exact (psiComp_pos hlam x).le⟩

private lemma nonempty_psi : (psiComp lam k q '' Ioi 0).Nonempty :=
  ⟨_, 1, Set.mem_Ioi.mpr one_pos, rfl⟩

/-- **Au-dessus de l'infimum, une amplitude active existe.** -/
theorem exists_amplitude_of_zetaInf_lt (hlam : 0 ≤ lam) {ζ : ℝ} (hζ : zetaInf lam k q < ζ) :
    ∃ x > 0, x = ζ * LambdaQ lam k q x * tanh x := by
  obtain ⟨_, ⟨y, hy, rfl⟩, hyζ⟩ := exists_lt_of_csInf_lt nonempty_psi hζ
  set z := max y ((1 + lam) * ζ + 1) + 1
  have hyz : y ≤ z := by simp only [z]; linarith [le_max_left y ((1 + lam) * ζ + 1)]
  have hz0 : 0 < z := lt_of_lt_of_le hy hyz
  have hzζ : ζ < psiComp lam k q z := by
    have h1 := le_psiComp (k := k) (q := q) hlam hz0
    have h2 : ζ < z / (1 + lam) := by
      rw [lt_div_iff₀ (by linarith)]
      have := le_max_right y ((1 + lam) * ζ + 1)
      simp only [z]; nlinarith
    linarith
  obtain ⟨x, hx, hxζ⟩ := intermediate_value_Icc hyz (continuous_psiComp hlam).continuousOn
    ⟨hyζ.le, hzζ.le⟩
  have hx0 : 0 < x := lt_of_lt_of_le hy hx.1
  exact ⟨x, hx0, (amplitude_eq_iff_psiComp hlam hx0).mpr hxζ.symm⟩

/-- **Sous l'infimum, aucune amplitude active n'existe.** -/
theorem not_exists_amplitude_of_lt_zetaInf (hlam : 0 ≤ lam) {ζ : ℝ} (hζ : ζ < zetaInf lam k q) :
    ¬ ∃ x > 0, x = ζ * LambdaQ lam k q x * tanh x := by
  rintro ⟨x, hx, heq⟩
  have h := (amplitude_eq_iff_psiComp hlam hx).mp heq
  have := csInf_le (bddBelow_psi (k := k) (q := q) hlam) ⟨x, hx, rfl⟩
  unfold zetaInf at hζ
  linarith

/-- **Atteinte de l'infimum.** Si `ζ_inf(k) < 1`, il est atteint en un `x > 0`. -/
theorem exists_psiComp_eq_zetaInf (hlam : 0 ≤ lam) (h1 : zetaInf lam k q < 1) :
    ∃ x > 0, psiComp lam k q x = zetaInf lam k q := by
  set M := 2 * (1 + lam)
  have hM : 0 ≤ M := by positivity
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hM)
    (continuous_psiComp (k := k) (q := q) hlam).continuousOn
  have hle : psiComp lam k q x₀ ≤ zetaInf lam k q := by
    apply le_csInf nonempty_psi
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyM : y ≤ M
    · exact hmin ⟨le_of_lt hy, hyM⟩
    · have h0 : psiComp lam k q x₀ ≤ psiComp lam k q 0 := hmin ⟨le_rfl, hM⟩
      have hy2 : 2 ≤ psiComp lam k q y := by
        have := le_psiComp (k := k) (q := q) hlam hy
        have : 2 ≤ y / (1 + lam) := by
          rw [le_div_iff₀ (by linarith)]; push Not at hyM; simp only [M] at hyM; linarith
        linarith
      rw [psiComp_zero] at h0
      linarith
  have hx₀0 : x₀ ≠ 0 := by
    rintro rfl
    rw [psiComp_zero] at hle
    linarith
  have hx₀pos : 0 < x₀ := lt_of_le_of_ne hx₀.1 (Ne.symm hx₀0)
  refine ⟨x₀, hx₀pos, le_antisymm hle ?_⟩
  exact csInf_le (bddBelow_psi hlam) ⟨x₀, hx₀pos, rfl⟩

/-- **Existence d'un état actif pour `ζ < 1`** : une amplitude active existe si et seulement si
`ζ ≥ ζ_inf(k)`. -/
theorem exists_amplitude_iff (hlam : 0 ≤ lam) {ζ : ℝ} (hζ1 : ζ < 1) :
    (∃ x > 0, x = ζ * LambdaQ lam k q x * tanh x) ↔ zetaInf lam k q ≤ ζ := by
  constructor
  · intro h
    by_contra hlt
    exact not_exists_amplitude_of_lt_zetaInf hlam (not_le.mp hlt) h
  · intro hle
    rcases hle.lt_or_eq with hlt | heq
    · exact exists_amplitude_of_zetaInf_lt hlam hlt
    · obtain ⟨x, hx, hψ⟩ := exists_psiComp_eq_zetaInf (k := k) (q := q) hlam (heq ▸ hζ1)
      exact ⟨x, hx, (amplitude_eq_iff_psiComp hlam hx).mpr (heq ▸ hψ.symm)⟩

/-- Pour `k = 0`, la borne inférieure `1` de `Ψ_0` n'est atteinte en aucun `x > 0` : le
minimum du manuscrit n'existe pas toujours. -/
theorem psiComp_zero_k_gt_one {x : ℝ} (hx : 0 < x) : 1 < psiComp lam 0 q x := by
  rw [psiComp_eq hx.ne']
  simp only [LambdaQ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, zero_div, add_zero, one_mul]
  rw [one_lt_div (Real.tanh_pos_of_pos hx)]
  exact Real.tanh_lt_self hx

end IWS.AnnexD
