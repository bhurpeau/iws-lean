import IWS.Analysis.Tanh
import IWS.Analysis.LocalLinearization
import IWS.Analysis.LocalChetaev
import IWS.Analysis.RouthHurwitz

/-!
# Annexe C : système scalaire, stabilité de l'origine et des équilibres actifs (C4a)

On étudie le système réduit autonome à trois variables `(x, v, ϑ)` :

  `ẋ = v`,
  `v̇ = -Γ(c|ϑ|) v - m(cϑ) x + ζ tanh x`,
  `ϑ̇ = α tanh x + u - β ϑ`,

avec `Γ(r) = γ₀ + γ₁ r` et `m(r) = (1 + r²)/(1 + (1+λ) r²)`. Le paramètre `c` est le rapport
`‖θ‖/|ϑ|` et `u` est une écriture constante dans la trace. Deux cas sont visés.

* `c = 1`, `u = 0` : le cas `d = 1` de l'Annexe C (§ « Stabilité d'un équilibre en dimension
  un »).
* `c = √2`, `u = 0` : la réduction scalaire sur la diagonale interne `𝒟` (§ « Réduction
  scalaire utilisée au Livre II »). Avec `u = gw`, c'est le système forcé de l'Annexe D.

L'expression `m(r)` coïncide avec la valeur propre `m∥(τ)` du préconditionneur de l'Annexe A
dans la direction de la trace (`Mmat_mulVec_tau`), à `r = ‖τ‖`.

## Résultats principaux

* `hasFDerivAt_fieldPlus` : la jacobienne explicite `jac p z` du champ lissé `fieldPlus`, où
  `|ϑ|` est remplacé par `ϑ`, en tout point.
* `locallyExponentiallyStable_origin` (§ « Stabilité locale de l'origine ») : si `u = 0`,
  `γ₀ > 0`, `β > 0` et `ζ < 1`, l'origine est localement exponentiellement stable. Le terme
  `γ₁ c |ϑ| v` n'est pas `C¹` près de l'origine, mais il est d'ordre deux. On applique donc la
  branche stable sous différentiabilité ponctuelle (C3).
* `charCoeffs_jac_equilibrium` : les coefficients `a₂, a₁, a₀` du polynôme caractéristique en
  un équilibre `(x*, 0, ϑ*)`. On retrouve ceux du manuscrit : `a₂ = Γ* + β`,
  `a₁ = Γ*β + m* - c*` et `a₀ = β(m* - c*) - α b* s*`.
* `locallyExponentiallyStable_equilibrium_of_routhHurwitz` : en un équilibre tel que
  `ϑ* > 0`, les conditions de Routh–Hurwitz entraînent la stabilité exponentielle locale.
* `unstable_equilibrium_of_charCoeff₀_neg` : en un tel équilibre, `a₀ < 0` entraîne
  l'instabilité.

Les valeurs numériques des racines (`x* ≈ 2.2376` et suivantes) relèvent de `[PROP-NUM]`.
Les théorèmes ci-dessous prennent les équations d'équilibre et les signes des coefficients en
hypothèses.
-/

open Real Matrix Filter Topology Set

namespace IWS.AnnexC

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Paramètres du système scalaire. `c = ‖θ‖/|ϑ|` vaut `1` si `d = 1` et `√2` sur la diagonale
`𝒟`. `u` est l'écriture constante dans la trace : `0` dans l'Annexe C, `gw` dans l'Annexe D. -/
structure ScalarParams where
  lam : ℝ
  γ₀ : ℝ
  γ₁ : ℝ
  α : ℝ
  β : ℝ
  ζ : ℝ
  c : ℝ
  u : ℝ

/-! ## Le coefficient de rappel `m` -/

/-- `m(r) = (1 + r²)/(1 + (1+λ) r²)`, la valeur propre de `M(τ)` dans la direction de `τ`
lorsque `‖τ‖ = r`. -/
noncomputable def mpar (lam r : ℝ) : ℝ := (1 + r ^ 2) / (1 + (1 + lam) * r ^ 2)

/-- `m'(r) = -2λr / (1 + (1+λ) r²)²`. -/
noncomputable def mparDeriv (lam r : ℝ) : ℝ := -(2 * lam * r) / (1 + (1 + lam) * r ^ 2) ^ 2

lemma mpar_den_pos {lam : ℝ} (hlam : 0 ≤ lam) (r : ℝ) : 0 < 1 + (1 + lam) * r ^ 2 := by
  positivity

theorem hasDerivAt_mpar {lam : ℝ} (hlam : 0 ≤ lam) (r : ℝ) :
    HasDerivAt (mpar lam) (mparDeriv lam r) r := by
  have hden := mpar_den_pos hlam r
  have hnum : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r := by
    simpa using ((hasDerivAt_id r).pow 2).const_add 1
  have hd : HasDerivAt (fun r : ℝ => 1 + (1 + lam) * r ^ 2) ((1 + lam) * (2 * r)) r := by
    simpa using (((hasDerivAt_id r).pow 2).const_mul (1 + lam)).const_add 1
  refine (hnum.div hd hden.ne').congr_deriv ?_
  unfold mparDeriv
  field_simp
  ring

theorem contDiff_mpar {lam : ℝ} (hlam : 0 ≤ lam) {n : WithTop ℕ∞} : ContDiff ℝ n (mpar lam) := by
  unfold mpar
  exact (contDiff_const.add (contDiff_id.pow 2)).div
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
    fun r => (mpar_den_pos hlam r).ne'

@[simp] lemma mpar_zero (lam : ℝ) : mpar lam 0 = 1 := by simp [mpar]

@[simp] lemma mparDeriv_zero (lam : ℝ) : mparDeriv lam 0 = 0 := by simp [mparDeriv]

/-! ## Le champ, le champ lissé et la jacobienne -/

/-- Le champ du système scalaire, avec le frottement `Γ(c|ϑ|) = γ₀ + γ₁ c |ϑ|`. -/
noncomputable def field (p : ScalarParams) (z : ℝ³) : ℝ³ :=
  !₂[z 1,
    -(p.γ₀ + p.γ₁ * (p.c * |z 2|)) * z 1 - mpar p.lam (p.c * z 2) * z 0 + p.ζ * tanh (z 0),
    p.α * tanh (z 0) + p.u - p.β * z 2]

/-- Le champ lissé, où `|ϑ|` est remplacé par `ϑ`. Il coïncide avec `field` sur `{ϑ ≥ 0}` et il
est de classe `C^∞`. -/
noncomputable def fieldPlus (p : ScalarParams) (z : ℝ³) : ℝ³ :=
  !₂[z 1,
    -(p.γ₀ + p.γ₁ * (p.c * z 2)) * z 1 - mpar p.lam (p.c * z 2) * z 0 + p.ζ * tanh (z 0),
    p.α * tanh (z 0) + p.u - p.β * z 2]

/-- La jacobienne du champ lissé au point `z`. -/
noncomputable def jac (p : ScalarParams) (z : ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0;
    -mpar p.lam (p.c * z 2) + p.ζ * (1 - tanh (z 0) ^ 2), -(p.γ₀ + p.γ₁ * (p.c * z 2)),
      -(p.γ₁ * p.c) * z 1 - p.c * mparDeriv p.lam (p.c * z 2) * z 0;
    p.α * (1 - tanh (z 0) ^ 2), 0, -p.β]

private lemma hasFDerivAt_coord (i : Fin 3) (z : ℝ³) :
    HasFDerivAt (fun w : ℝ³ => w i) (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ) z :=
  (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasFDerivAt

/-- **Jacobienne du champ lissé.** -/
theorem hasFDerivAt_fieldPlus (p : ScalarParams) (hlam : 0 ≤ p.lam) (z : ℝ³) :
    HasFDerivAt (fieldPlus p) (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (jac p z)) z := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ]
  have h0 := hasFDerivAt_coord 0 z
  have h1 := hasFDerivAt_coord 1 z
  have h2 := hasFDerivAt_coord 2 z
  have htanh := (Real.hasDerivAt_tanh (z 0)).comp_hasFDerivAt z h0
  have hm := (hasDerivAt_mpar hlam (p.c * z 2)).comp_hasFDerivAt z (h2.const_mul p.c)
  fin_cases i
  · simp only [fieldPlus]
    refine (h1.congr_fderiv ?_)
    ext w
    simp [jac, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp only [fieldPlus]
    have hd := (((((h2.const_mul p.c).const_mul p.γ₁).const_add p.γ₀).neg).mul h1).sub
      (hm.mul h0) |>.add (htanh.const_mul p.ζ)
    refine (hd.congr_fderiv ?_)
    ext w
    simp [jac, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp only [fieldPlus]
    have hd := ((htanh.const_mul p.α).add_const p.u).sub (h2.const_mul p.β)
    refine (hd.congr_fderiv ?_)
    ext w
    simp [jac, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- Le champ lissé est de classe `C^∞`. -/
theorem contDiff_fieldPlus (p : ScalarParams) (hlam : 0 ≤ p.lam) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fieldPlus p) := by
  rw [contDiff_piLp]
  have h0 : ContDiff ℝ n (fun w : ℝ³ => w 0) := (contDiff_piLp _).mp contDiff_id 0
  have h1 : ContDiff ℝ n (fun w : ℝ³ => w 1) := (contDiff_piLp _).mp contDiff_id 1
  have h2 : ContDiff ℝ n (fun w : ℝ³ => w 2) := (contDiff_piLp _).mp contDiff_id 2
  have ht : ContDiff ℝ n (fun w : ℝ³ => tanh (w 0)) := Real.contDiff_tanh.comp h0
  have hm : ContDiff ℝ n (fun w : ℝ³ => mpar p.lam (p.c * w 2)) :=
    (contDiff_mpar hlam).comp (contDiff_const.mul h2)
  intro i
  fin_cases i
  · simpa [fieldPlus] using h1
  · simp only [fieldPlus]
    exact (((contDiff_const.add (contDiff_const.mul (contDiff_const.mul h2))).neg.mul h1).sub
      (hm.mul h0)).add (contDiff_const.mul ht)
  · simp only [fieldPlus]
    exact ((contDiff_const.mul ht).add contDiff_const).sub (contDiff_const.mul h2)

/-- Le champ et le champ lissé coïncident là où `ϑ ≥ 0`. -/
lemma field_eq_fieldPlus (p : ScalarParams) {z : ℝ³} (hz : 0 ≤ z 2) : field p z = fieldPlus p z := by
  simp [field, fieldPlus, abs_of_nonneg hz]

/-! ## Stabilité de l'origine -/

/-- Le terme non lisse `-γ₁ c |ϑ| v`, isolé dans la deuxième composante. -/
private noncomputable def pert (p : ScalarParams) (z : ℝ³) : ℝ³ :=
  !₂[0, -(p.γ₁ * p.c) * (|z 2| * z 1), 0]

private lemma abs_apply_le_norm (z : ℝ³) (i : Fin 3) : |z i| ≤ ‖z‖ := by
  simpa using PiLp.norm_apply_le z i

private lemma norm_pert_le (p : ScalarParams) (z : ℝ³) :
    ‖pert p z‖ ≤ |p.γ₁ * p.c| * ‖z‖ ^ 2 := by
  have hn : ‖pert p z‖ = |p.γ₁ * p.c| * (|z 2| * |z 1|) := by
    rw [EuclideanSpace.norm_eq]
    simp [pert, Fin.sum_univ_three, abs_mul, Real.sqrt_sq_eq_abs]
  rw [hn, sq]
  gcongr
  · exact abs_apply_le_norm z 2
  · exact abs_apply_le_norm z 1

/-- Le terme `γ₁ c |ϑ| v` est Fréchet-différentiable en `0`, de différentielle nulle, car il
est d'ordre deux. -/
private lemma hasFDerivAt_pert_zero (p : ScalarParams) :
    HasFDerivAt (pert p) (0 : ℝ³ →L[ℝ] ℝ³) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hp0 : pert p 0 = 0 := by ext i; fin_cases i <;> simp [pert]
  simp only [zero_add, hp0, sub_zero, zero_apply]
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  set C := |p.γ₁ * p.c| + 1
  have hC : 0 < C := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ³) (div_pos hε hC)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  calc ‖pert p h‖ ≤ |p.γ₁ * p.c| * ‖h‖ ^ 2 := norm_pert_le p h
    _ ≤ C * ‖h‖ ^ 2 := by gcongr; linarith
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := by
      gcongr
      calc C * ‖h‖ ≤ C * (ε / C) := by gcongr
        _ = ε := by field_simp

private lemma field_eq_fieldPlus_add_pert (p : ScalarParams) :
    field p = fun z => fieldPlus { p with γ₁ := 0 } z + pert p z := by
  funext z
  ext i
  fin_cases i <;> simp [field, fieldPlus, pert]
  ring

/-- La jacobienne de l'origine, `J₀ = [[0, 1, 0], [-(1-ζ), -γ₀, 0], [α, 0, -β]]`, qui est
triangulaire par blocs. -/
lemma jac_zero (p : ScalarParams) :
    jac p 0 = !![0, 1, 0; -(1 - p.ζ), -p.γ₀, 0; p.α, 0, -p.β] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jac]
  ring

/-- La différentielle du champ à l'origine est `J₀`, alors que le champ n'est `C¹` sur aucun
voisinage de l'origine. -/
theorem hasFDerivAt_field_zero (p : ScalarParams) (hlam : 0 ≤ p.lam) :
    HasFDerivAt (field p)
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (jac { p with γ₁ := 0 } 0)) 0 := by
  have h := (hasFDerivAt_fieldPlus { p with γ₁ := 0 } hlam 0).add (hasFDerivAt_pert_zero p)
  rw [add_zero] at h
  rw [field_eq_fieldPlus_add_pert]
  exact h

/-- Sans forçage, l'origine est un équilibre. -/
lemma field_zero (p : ScalarParams) (hu : p.u = 0) : field p 0 = 0 := by
  ext i; fin_cases i <;> simp [field, hu]

private lemma continuous_pert (p : ScalarParams) : Continuous (pert p) := by
  unfold pert
  fun_prop

/-- Le terme non lisse est lipschitzien sur la boule unité. -/
private lemma lipschitzOnWith_pert (p : ScalarParams) :
    LipschitzOnWith (2 * ‖p.γ₁ * p.c‖₊) (pert p) (Metric.closedBall 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hz hw
  rw [dist_eq_norm, dist_eq_norm]
  have hn : ‖pert p z - pert p w‖ = |p.γ₁ * p.c| * |(|z 2| * z 1 - |w 2| * w 1)| := by
    rw [EuclideanSpace.norm_eq]
    simp only [pert, Fin.sum_univ_three, PiLp.sub_apply]
    simp [Real.sqrt_sq_eq_abs, ← abs_mul]
    rw [← abs_neg]
    ring_nf
  have h1 : |z 1 - w 1| ≤ ‖z - w‖ := by simpa using abs_apply_le_norm (z - w) 1
  have h2 : |(|z 2| - |w 2|)| ≤ ‖z - w‖ :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (by simpa using abs_apply_le_norm (z - w) 2)
  have hz2 : |z 2| ≤ 1 := (abs_apply_le_norm z 2).trans hz
  have hw1 : |w 1| ≤ 1 := (abs_apply_le_norm w 1).trans hw
  have hsplit : |z 2| * z 1 - |w 2| * w 1 = |z 2| * (z 1 - w 1) + w 1 * (|z 2| - |w 2|) := by
    ring
  have hbound : |(|z 2| * z 1 - |w 2| * w 1)| ≤ 2 * ‖z - w‖ := by
    rw [hsplit]
    calc |(|z 2| * (z 1 - w 1) + w 1 * (|z 2| - |w 2|))|
        ≤ |z 2| * |z 1 - w 1| + |w 1| * |(|z 2| - |w 2|)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_abs]
      _ ≤ 1 * ‖z - w‖ + 1 * ‖z - w‖ := by
          gcongr
      _ = 2 * ‖z - w‖ := by ring
  rw [hn]
  push_cast
  rw [Real.norm_eq_abs]
  calc |p.γ₁ * p.c| * |(|z 2| * z 1 - |w 2| * w 1)| ≤ |p.γ₁ * p.c| * (2 * ‖z - w‖) := by
        gcongr
    _ = 2 * |p.γ₁ * p.c| * ‖z - w‖ := by ring

/-- Le champ est continu. -/
theorem continuous_field (p : ScalarParams) (hlam : 0 ≤ p.lam) : Continuous (field p) := by
  rw [field_eq_fieldPlus_add_pert]
  exact ((contDiff_fieldPlus { p with γ₁ := 0 } hlam (n := 0)).continuous).add (continuous_pert p)

/-- Le champ est lipschitzien sur la boule unité centrée à l'origine. -/
theorem exists_lipschitzOnWith_field (p : ScalarParams) (hlam : 0 ≤ p.lam) :
    ∃ K, LipschitzOnWith K (field p) (Metric.closedBall 0 1) := by
  obtain ⟨K₀, hK₀⟩ := ((contDiff_fieldPlus { p with γ₁ := 0 } hlam (n := 1)).contDiffOn
    (s := Metric.closedBall (0 : ℝ³) 1)).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨K₀ + 2 * ‖p.γ₁ * p.c‖₊, ?_⟩
  rw [field_eq_fieldPlus_add_pert]
  exact hK₀.add (lipschitzOnWith_pert p)

/-- **Stabilité locale de l'origine** (Annexe C, § « Stabilité locale de l'origine »).
Si `u = 0`, `λ ≥ 0`, `γ₀ > 0`, `β > 0` et `ζ < 1`, l'origine est localement exponentiellement
stable. Les autres paramètres (`γ₁`, `α`, `c`) sont quelconques.

Le polynôme caractéristique de `J₀` est `(s + β)(s² + γ₀ s + 1 - ζ)`. Ici on vérifie
directement les conditions de Routh–Hurwitz sur ses coefficients `γ₀ + β`, `1 - ζ + γ₀β` et
`β(1 - ζ)`. -/
theorem locallyExponentiallyStable_origin {Y : Type*} (p : ScalarParams)
    {sys : ContinuousSystem ℝ³ Unit Y} (hF : ∀ t z, sys.F t z () = field p z)
    (hlam : 0 ≤ p.lam) (hu : p.u = 0) (hγ₀ : 0 < p.γ₀) (hβ : 0 < p.β) (hζ : p.ζ < 1) :
    sys.LocallyExponentiallyStable 0 := by
  refine locallyExponentiallyStable_of_hasFDerivAt_of_isHurwitz hF _
    (hasFDerivAt_field_zero p hlam) (field_zero p hu) ?_
  rw [jac_zero]
  have h1ζ : 0 < 1 - p.ζ := by linarith
  apply isHurwitz_fin_three_of_routhHurwitz <;>
    simp [charCoeff₂, charCoeff₁, charCoeff₀, det_fin_three]
  · linarith
  · nlinarith
  · nlinarith [mul_pos hγ₀ h1ζ, mul_pos (mul_pos hγ₀ hβ) (add_pos hγ₀ hβ)]

/-- **Instabilité de l'origine** (Annexe C, § « Stabilité locale de l'origine »). Si `u = 0`,
`λ ≥ 0`, `β > 0` et `ζ > 1`, l'origine est instable. Les autres paramètres sont quelconques.

`a₀ = β(1 - ζ) < 0`, donc `J₀` a une valeur propre réelle strictement positive. Le champ n'est
`C¹` sur aucun voisinage de l'origine. On applique donc la branche instable sous régularité
minimale (`unstable_of_hasFDerivAt_of_hasEigenvalueRePos`), qui ne demande que la continuité,
une propriété lipschitzienne locale et la différentiabilité de Fréchet à l'origine. -/
theorem unstable_origin {Y : Type*} (p : ScalarParams)
    {sys : ContinuousSystem ℝ³ Unit Y} (hF : ∀ t z, sys.F t z () = field p z)
    (hlam : 0 ≤ p.lam) (hu : p.u = 0) (hβ : 0 < p.β) (hζ : 1 < p.ζ) :
    sys.Unstable 0 := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_field p hlam
  refine unstable_of_hasFDerivAt_of_hasEigenvalueRePos hF _ (continuous_field p hlam) one_pos hK
    (field_zero p hu) (hasFDerivAt_field_zero p hlam) ?_
  apply exists_eigenpair_re_pos_fin_three_of_charCoeff₀_neg
  rw [jac_zero]
  simp [charCoeff₀, det_fin_three]
  nlinarith

/-! ## Équilibres actifs -/

/-- **Coefficients du polynôme caractéristique en un équilibre `(x*, 0, ϑ*)`.** On note
`Γ* = γ₀ + γ₁ c ϑ*`, `m* = m(cϑ*)`, `s* = sech² x* = 1 - tanh² x*`, `c* = ζ s*` et
`b* = -c m'(cϑ*) x*`. Alors :
`a₂ = Γ* + β`, `a₁ = Γ*β + (m* - c*)` et `a₀ = β(m* - c*) - α b* s*`. Pour `c = 1`, ce sont
les coefficients du manuscrit (§ « Stabilité d'un équilibre en dimension un »). -/
theorem charCoeffs_jac_equilibrium (p : ScalarParams) (x ϑ : ℝ) :
    let z : ℝ³ := !₂[x, 0, ϑ]
    let Γs := p.γ₀ + p.γ₁ * (p.c * ϑ)
    let ms := mpar p.lam (p.c * ϑ)
    let ss := 1 - tanh x ^ 2
    let cs := p.ζ * ss
    let bs := -(p.c * mparDeriv p.lam (p.c * ϑ) * x)
    charCoeff₂ (jac p z) = Γs + p.β ∧
      charCoeff₁ (jac p z) = Γs * p.β + (ms - cs) ∧
      charCoeff₀ (jac p z) = p.β * (ms - cs) - p.α * bs * ss := by
  intro z Γs ms ss cs bs
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [z, Γs, ms, ss, cs, bs, charCoeff₂, charCoeff₁, charCoeff₀, jac, det_fin_three] <;> ring

/-- Hypothèses communes en un équilibre actif `(x*, 0, ϑ*)` avec `ϑ* > 0`. -/
private lemma equilibrium_facts (p : ScalarParams) {x ϑ : ℝ} (hϑ : 0 < ϑ)
    (heq₁ : mpar p.lam (p.c * ϑ) * x = p.ζ * tanh x)
    (heq₂ : p.α * tanh x + p.u = p.β * ϑ) :
    field p !₂[x, 0, ϑ] = 0 ∧
      (field p =ᶠ[𝓝 (!₂[x, 0, ϑ] : ℝ³)] fieldPlus p) ∧
      EqOn (field p) (fieldPlus p) (Metric.ball (!₂[x, 0, ϑ] : ℝ³) ϑ) := by
  have hball : ∀ w ∈ Metric.ball (!₂[x, 0, ϑ] : ℝ³) ϑ, 0 ≤ w 2 := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h := abs_apply_le_norm (w - !₂[x, 0, ϑ]) 2
    simp at h
    have := (abs_le.mp (h.trans hw.le)).1
    linarith
  refine ⟨?_, ?_, fun w hw => field_eq_fieldPlus p (hball w hw)⟩
  · ext i; fin_cases i <;> simp [field] <;> linarith
  · filter_upwards [Metric.ball_mem_nhds _ hϑ] with w hw
    exact field_eq_fieldPlus p (hball w hw)

/-- **Équilibre actif stable** (Annexe C, § « Stabilité d'un équilibre en dimension un »).
En un équilibre `(x*, 0, ϑ*)` avec `ϑ* > 0`, les conditions de Routh–Hurwitz sur la jacobienne
entraînent la stabilité exponentielle locale. -/
theorem locallyExponentiallyStable_equilibrium_of_routhHurwitz {Y : Type*} (p : ScalarParams)
    {sys : ContinuousSystem ℝ³ Unit Y} (hF : ∀ t z, sys.F t z () = field p z)
    (hlam : 0 ≤ p.lam) {x ϑ : ℝ} (hϑ : 0 < ϑ)
    (heq₁ : mpar p.lam (p.c * ϑ) * x = p.ζ * tanh x)
    (heq₂ : p.α * tanh x + p.u = p.β * ϑ)
    (h₂ : 0 < charCoeff₂ (jac p !₂[x, 0, ϑ])) (h₀ : 0 < charCoeff₀ (jac p !₂[x, 0, ϑ]))
    (h₂₁ : charCoeff₀ (jac p !₂[x, 0, ϑ]) <
      charCoeff₂ (jac p !₂[x, 0, ϑ]) * charCoeff₁ (jac p !₂[x, 0, ϑ])) :
    sys.LocallyExponentiallyStable !₂[x, 0, ϑ] := by
  obtain ⟨hzero, hev, -⟩ := equilibrium_facts p hϑ heq₁ heq₂
  have hderiv := (hasFDerivAt_fieldPlus p hlam !₂[x, 0, ϑ]).congr_of_eventuallyEq hev
  exact locallyExponentiallyStable_of_hasFDerivAt_of_isHurwitz hF _ hderiv hzero
    (isHurwitz_fin_three_of_routhHurwitz _ h₂ h₀ h₂₁)

/-- **Équilibre actif instable.** En un équilibre `(x*, 0, ϑ*)` avec `ϑ* > 0`, si
`a₀ = -det J* < 0`, l'équilibre est instable. Dans le manuscrit, c'est le cas de la racine
basse, où `a₀ = β G'(x*) < 0`. -/
theorem unstable_equilibrium_of_charCoeff₀_neg {Y : Type*} (p : ScalarParams)
    {sys : ContinuousSystem ℝ³ Unit Y} (hF : ∀ t z, sys.F t z () = field p z)
    (hlam : 0 ≤ p.lam) {x ϑ : ℝ} (hϑ : 0 < ϑ)
    (heq₁ : mpar p.lam (p.c * ϑ) * x = p.ζ * tanh x)
    (heq₂ : p.α * tanh x + p.u = p.β * ϑ)
    (h₀ : charCoeff₀ (jac p !₂[x, 0, ϑ]) < 0) :
    sys.Unstable !₂[x, 0, ϑ] := by
  obtain ⟨hzero, hev, hon⟩ := equilibrium_facts p hϑ heq₁ heq₂
  have hderiv := (hasFDerivAt_fieldPlus p hlam !₂[x, 0, ϑ]).congr_of_eventuallyEq hev
  have hcd : ContDiffOn ℝ 1 (field p) (Metric.ball (!₂[x, 0, ϑ] : ℝ³) ϑ) :=
    (contDiff_fieldPlus p hlam).contDiffOn.congr hon
  exact unstable_of_contDiffOn_ball_of_hasEigenvalueRePos hF _ hϑ hcd hzero hderiv.fderiv
    (exists_eigenpair_re_pos_fin_three_of_charCoeff₀_neg _ h₀)

end IWS.AnnexC
