import IWS.AnnexC.Equilibria
import IWS.Analysis.Companion2

/-!
# Annexe C, C-F3 : l'équation `x = ζ Λ_q(x) tanh x` et le bloc à trace gelée

## Équation de l'amplitude à `q` composantes actives

C2 (`amplitude_eq_of_isStructuralEquilibrium`) donne `|hᵢ| = ζ Λ(h) tanh |hᵢ|`, où `Λ(h)` dépend
de tout le vecteur `h` par `‖tanh h‖²`. Si `q` composantes de `h` sont non nulles, elles ont
toutes la même amplitude `x` (`abs_eq_abs_of_isStructuralEquilibrium`), donc
`‖tanh h‖² = q tanh² x` et `Λ(h) = Λ_q(x)` avec (§ « Classification des équilibres »)

  `Λ_q(x) = 1 + λ q k² tanh² x / (1 + q k² tanh² x)`.

L'amplitude vérifie alors l'équation scalaire fermée `x = ζ Λ_q(x) tanh x`
(`amplitude_eq_LambdaQ`), et les composantes de `h` sont dans `{0, ±x}`.

## Le bloc linéaire à trace gelée (§ « Seuil de trace qui déstabilise le repos »)

Le manuscrit fige la trace à une norme `r = ‖θ‖` et regarde la position dans la direction de la
trace : `ẍ + Γ(r) ẋ + (m(r) - ζ) x = 0`, de matrice `C(m(r) - ζ, Γ(r))` (`frozenBlock`).
* `isHurwitz_frozenBlock_of_lt_tauIgn` : si `0 ≤ r < τ_ign` et `Γ(r) > 0`, le bloc est Hurwitz ;
* `hasEigenvalueRePos_frozenBlock_of_tauIgn_lt` : si `r > τ_ign`, il a une valeur propre réelle
  strictement positive ;
* `isHurwitz_frozenBlock_of_no_threshold` : si `ζ(1+λ) ≤ 1` et `ζ < 1`, le bloc est Hurwitz pour
  tout `r`. Il n'y a pas de seuil.

**Portée.** Ce sont des énoncés sur une **matrice `2 × 2` à `r` fixé**. La trace n'y est pas une
variable d'état : `r` est un paramètre. Ces résultats ne décrivent **pas** une bifurcation du
système complet `(h, v, θ)`, où `θ` évolue et où `θ = 0` à l'équilibre de repos. Ils formalisent
exactement le raisonnement « à trace momentanément fixée » du manuscrit, et rien de plus.
-/

open Real Matrix

namespace IWS.AnnexC

variable {d : ℕ}

/-! ## `Λ_q` -/

/-- `Λ_q(x) = 1 + λ q k² tanh² x / (1 + q k² tanh² x)`. -/
noncomputable def LambdaQ (lam k : ℝ) (q : ℕ) (x : ℝ) : ℝ :=
  1 + lam * q * k ^ 2 * tanh x ^ 2 / (1 + q * k ^ 2 * tanh x ^ 2)

/-- Le nombre de composantes actives (non nulles) de `h`. -/
noncomputable def activeCount (h : InternalVec d) : ℕ :=
  (Finset.univ.filter fun i => h i ≠ 0).card

/-- **Composantes dans `{0, ±x}`.** En un équilibre structurel, si `hᵢ ≠ 0`, toute composante est
nulle ou vaut `±|hᵢ|`. -/
theorem mem_zero_pm_of_isStructuralEquilibrium {lam gamma0 gamma1 alpha beta zeta : ℝ}
    (hlam : 0 ≤ lam) (hbeta : 0 < beta) {h v θ : InternalVec d}
    (he : IsStructuralEquilibrium lam gamma0 gamma1 alpha beta zeta h v θ)
    {i : Fin d} (hi : h i ≠ 0) (j : Fin d) :
    h j = 0 ∨ h j = |h i| ∨ h j = -|h i| := by
  by_cases hj : h j = 0
  · exact Or.inl hj
  · right
    have := abs_eq_abs_of_isStructuralEquilibrium hlam hbeta he hj hi
    rcases abs_choice (h j) with h' | h'
    · left; rw [← this, h']
    · right; rw [← this, h']; ring

/-- **`‖tanh h‖² = q tanh² x`** en un équilibre structurel, où `x = |hᵢ|` pour une composante
active `i` et `q` est le nombre de composantes actives. -/
theorem norm_blockTanh_sq_of_isStructuralEquilibrium {lam gamma0 gamma1 alpha beta zeta : ℝ}
    (hlam : 0 ≤ lam) (hbeta : 0 < beta) {h v θ : InternalVec d}
    (he : IsStructuralEquilibrium lam gamma0 gamma1 alpha beta zeta h v θ)
    {i : Fin d} (hi : h i ≠ 0) :
    ‖blockTanh h‖ ^ 2 = activeCount h * tanh |h i| ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ j, ‖blockTanh h j‖ ^ 2 = if h j ≠ 0 then tanh |h i| ^ 2 else 0 := by
    intro j
    rw [blockTanh_apply, Real.norm_eq_abs, sq_abs]
    by_cases hj : h j = 0
    · simp [hj]
    · simp only [ne_eq, hj, not_false_eq_true, ↓reduceIte]
      rcases mem_zero_pm_of_isStructuralEquilibrium hlam hbeta he hi j with h0 | hp | hm
      · exact absurd h0 hj
      · rw [hp]
      · rw [hm, Real.tanh_neg, neg_sq]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, activeCount]

/-- **L'équation fermée de l'amplitude** (Annexe C, `x = ζ Λ_q(x) tanh x`). En un équilibre
structurel, toute amplitude active `x = |hᵢ| > 0` vérifie `x = ζ Λ_q(x) tanh x`, avec `k = α/β`
et `q` le nombre de composantes actives. -/
theorem amplitude_eq_LambdaQ {lam gamma0 gamma1 alpha beta zeta : ℝ}
    (hlam : 0 ≤ lam) (hbeta : 0 < beta) {h v θ : InternalVec d}
    (he : IsStructuralEquilibrium lam gamma0 gamma1 alpha beta zeta h v θ)
    {i : Fin d} (hi : h i ≠ 0) :
    |h i| = zeta * LambdaQ lam (alpha / beta) (activeCount h) |h i| * tanh |h i| := by
  have hamp := amplitude_eq_of_isStructuralEquilibrium hlam hbeta he i
  have hL : LambdaFac lam (alpha / beta) h = LambdaQ lam (alpha / beta) (activeCount h) |h i| := by
    unfold LambdaFac LambdaQ
    rw [norm_blockTanh_sq_of_isStructuralEquilibrium hlam hbeta he hi]
    ring_nf
  rw [← hL]
  exact hamp

/-! ## Le bloc à trace gelée -/

/-- Le bloc linéaire `ẍ + Γ(r) ẋ + (m(r) - ζ) x = 0` à norme de trace `r` fixée. -/
noncomputable def frozenBlock (lam gamma0 gamma1 zeta r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  companion2 (mpar lam r - zeta) (gamma0 + gamma1 * r)

/-- **Sous le seuil, le bloc gelé est Hurwitz.** Si `1/(1+λ) < ζ < 1`, `0 ≤ r < τ_ign` et
`Γ(r) > 0`. -/
theorem isHurwitz_frozenBlock_of_lt_tauIgn {lam gamma0 gamma1 zeta r : ℝ} (hlam : 0 ≤ lam)
    (hlow : 1 < zeta * (1 + lam)) (hhigh : zeta < 1) (hr : 0 ≤ r) (hlt : r < tauIgn lam zeta)
    (hΓ : 0 < gamma0 + gamma1 * r) :
    LinearSystems.IsHurwitz (frozenBlock lam gamma0 gamma1 zeta r) :=
  isHurwitz_companion2 hΓ (sub_pos.mpr (zeta_lt_mpar_of_lt_tauIgn hlam hlow hhigh hr hlt))

/-- **Au-delà du seuil, le bloc gelé a une valeur propre réelle positive.** Si
`1/(1+λ) < ζ < 1` et `r > τ_ign`. Aucune hypothèse sur `Γ`. -/
theorem hasEigenvalueRePos_frozenBlock_of_tauIgn_lt {lam gamma0 gamma1 zeta r : ℝ}
    (hlam : 0 ≤ lam) (hlow : 1 < zeta * (1 + lam)) (hhigh : zeta < 1)
    (hlt : tauIgn lam zeta < r) :
    HasEigenvalueRePos (frozenBlock lam gamma0 gamma1 zeta r) :=
  hasEigenvalueRePos_companion2 _ (sub_neg.mpr (mpar_lt_zeta_of_tauIgn_lt hlam hlow hhigh hlt))

/-- **Sans seuil.** Si `ζ(1 + λ) ≤ 1` et `ζ < 1`, alors `m(r) > ζ` pour tout `r`, et le bloc gelé
est Hurwitz dès que `Γ(r) > 0`. -/
theorem isHurwitz_frozenBlock_of_no_threshold {lam gamma0 gamma1 zeta : ℝ} (hlam : 0 ≤ lam)
    (hno : zeta * (1 + lam) ≤ 1) (hhigh : zeta < 1) (r : ℝ) (hΓ : 0 < gamma0 + gamma1 * r) :
    LinearSystems.IsHurwitz (frozenBlock lam gamma0 gamma1 zeta r) := by
  refine isHurwitz_companion2 hΓ (sub_pos.mpr ?_)
  have hD : 0 < 1 + (1 + lam) * r ^ 2 := mpar_den_pos hlam r
  unfold mpar
  rw [lt_div_iff₀ hD]
  nlinarith [sq_nonneg r, mul_nonneg (sub_nonneg.mpr hno) (sq_nonneg r)]

end IWS.AnnexC
