import IWS.AnnexC.ScalarSystem
import IWS.Core.Preconditioner

/-!
# Annexe C : système réduit sur `Δ` en dimension `d = 2` (C4b)

L'état est `(h, v, θ) ∈ (ℝ²)³`. On le code dans `ℝ⁶` avec les indices
`0 : h₁`, `1 : h₂`, `2 : v₁`, `3 : v₂`, `4 : θ₁`, `5 : θ₂`. Le champ est

  `ḣ = v`,
  `v̇ = -Γ(‖θ‖) v - M(θ) h + ζ tanh h`,
  `θ̇ = α tanh h - β θ`,

avec `Γ(r) = γ₀ + γ₁ r` et `M(θ) h = h - κ(‖θ‖²) (θ·h) θ`, où `κ(S) = λ/(1 + (1+λ)S)`. C'est
l'expression de `Mmat_mulVec` dans l'Annexe A.

## Résultats principaux

* `hasFDerivAt_field6` : la jacobienne explicite `jac6 p z` en tout point où `v = 0` et
  `θ ≠ 0`, ce qui couvre tous les équilibres actifs. Le champ y est `C¹` au voisinage
  (`exists_ball_contDiffOn_field6`).
* **Points d'axe** `h = (x, 0)`, `θ = (ϑ, 0)` (§ « Pourquoi les points d'axe ne sont pas
  attractifs ») :
  - `reindex_jac6_axisPt` : après renumérotation, `J = diag(J∥, J⊥)`, où `J∥` est la
    jacobienne du système scalaire avec `c = 1` et `J⊥` le bloc transverse, de
    `b⊥ = λϑx/(1 + (1+λ)ϑ²)` ;
  - `unstable_axisPt_of_transverse` : `a₀,⊥ = β(1 - ζ) - α b⊥ < 0` entraîne l'instabilité ;
  - `unstable_axisPt_of_longitudinal` et `locallyExponentiallyStable_axisPt` complètent
    l'analyse.
* **Points diagonaux** `h = (x, x)`, `θ = (ϑ, ϑ)` (§ « Stabilité des points à deux composantes
  actives ») :
  - `reindex_conj_jac6_diagPt` : dans la base `(e₊, e₋)`, `J = diag(J₊, J₋)`, où `J₊` est la
    jacobienne du système scalaire avec `c = √2` (la réduction sur `𝒟`) et `J₋` le bloc de
    désaccord interne ;
  - `locallyExponentiallyStable_diagPt` : Routh–Hurwitz sur les deux blocs entraîne la
    stabilité exponentielle locale ;
  - `unstable_diagPt_of_longitudinal` et `unstable_diagPt_of_disagreement` : `a₀ < 0` sur
    l'un des deux blocs entraîne l'instabilité.

Les racines numériques et les signes des coefficients (`[PROP-NUM]`) figurent en hypothèses.
Les autres choix de signes, par exemple `(x, -x)`, ne sont pas traités ici. Le manuscrit les
déclare isospectraux par symétrie.
-/

open Real Matrix Filter Topology Set

namespace IWS.AnnexC

local notation "ℝ⁶" => EuclideanSpace ℝ (Fin 6)

/-- Paramètres du système planaire. -/
structure PlanarParams where
  lam : ℝ
  γ₀ : ℝ
  γ₁ : ℝ
  α : ℝ
  β : ℝ
  ζ : ℝ

/-- `κ(S) = λ/(1 + (1+λ)S)`, coefficient du rang un dans `M(θ) = I - κ(‖θ‖²) θθᵀ`. -/
noncomputable def kap (lam S : ℝ) : ℝ := lam / (1 + (1 + lam) * S)

/-- `κ'(S) = -λ(1+λ)/(1 + (1+λ)S)²`. -/
noncomputable def kapDeriv (lam S : ℝ) : ℝ := -(lam * (1 + lam)) / (1 + (1 + lam) * S) ^ 2

theorem hasDerivAt_kap {lam S : ℝ} (hden : 1 + (1 + lam) * S ≠ 0) :
    HasDerivAt (kap lam) (kapDeriv lam S) S := by
  have hd : HasDerivAt (fun S : ℝ => 1 + (1 + lam) * S) (1 + lam) S := by
    simpa using ((hasDerivAt_id S).const_mul (1 + lam)).const_add 1
  refine ((hasDerivAt_const S lam).div hd hden).congr_deriv ?_
  unfold kapDeriv
  field_simp
  ring

/-- `‖θ‖² = θ₁² + θ₂²`. -/
noncomputable def sqθ (z : ℝ⁶) : ℝ := z 4 ^ 2 + z 5 ^ 2

/-- `θ·h = θ₁h₁ + θ₂h₂`. -/
noncomputable def dotθh (z : ℝ⁶) : ℝ := z 4 * z 0 + z 5 * z 1

/-- Le champ du système planaire. -/
noncomputable def field6 (p : PlanarParams) (z : ℝ⁶) : ℝ⁶ :=
  !₂[z 2, z 3,
    -(p.γ₀ + p.γ₁ * √(sqθ z)) * z 2 - (z 0 - kap p.lam (sqθ z) * dotθh z * z 4)
      + p.ζ * tanh (z 0),
    -(p.γ₀ + p.γ₁ * √(sqθ z)) * z 3 - (z 1 - kap p.lam (sqθ z) * dotθh z * z 5)
      + p.ζ * tanh (z 1),
    p.α * tanh (z 0) - p.β * z 4,
    p.α * tanh (z 1) - p.β * z 5]

/-! ### Fidélité à l'Annexe A -/

/-- La position `h = (h₁, h₂)` extraite de l'état. -/
noncomputable def hPart (z : ℝ⁶) : InternalVec 2 := !₂[z 0, z 1]

/-- La trace `θ = (θ₁, θ₂)` extraite de l'état. -/
noncomputable def θPart (z : ℝ⁶) : InternalVec 2 := !₂[z 4, z 5]

lemma norm_θPart (z : ℝ⁶) : ‖θPart z‖ = √(sqθ z) := by
  rw [EuclideanSpace.norm_eq]
  simp [θPart, sqθ, Fin.sum_univ_two]

/-- **Le champ planaire est celui de l'Annexe A.** Les équations de vitesse de `field6`
s'écrivent `v̇ᵢ = -Γ(θ) vᵢ - (M(θ) h)ᵢ + ζ tanh hᵢ`, avec le frottement `Gamma` et le
préconditionneur `Mmat` de `IWS/Core/Preconditioner.lean`. -/
theorem field6_velocity_eq_annexA (p : PlanarParams) (z : ℝ⁶) :
    field6 p z 2 = -(Gamma p.γ₀ p.γ₁ (θPart z)) * z 2
        - (Mmat p.lam (θPart z) *ᵥ (⇑(hPart z) : Fin 2 → ℝ)) 0 + p.ζ * tanh (z 0) ∧
      field6 p z 3 = -(Gamma p.γ₀ p.γ₁ (θPart z)) * z 3
        - (Mmat p.lam (θPart z) *ᵥ (⇑(hPart z) : Fin 2 → ℝ)) 1 + p.ζ * tanh (z 1) := by
  have hsq : √(z 4 ^ 2 + z 5 ^ 2) ^ 2 = z 4 ^ 2 + z 5 ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_⟩ <;>
    simp only [Mmat_mulVec, Gamma, norm_θPart] <;>
    simp [field6, kap, sqθ, dotθh, hPart, θPart, Fin.sum_univ_two, hsq] <;> ring

/-- La jacobienne du champ planaire en un point où `v = 0`. -/
noncomputable def jac6 (p : PlanarParams) (z : ℝ⁶) : Matrix (Fin 6) (Fin 6) ℝ :=
  let κ := kap p.lam (sqθ z)
  let κ' := kapDeriv p.lam (sqθ z)
  let P := dotθh z
  let Γ := p.γ₀ + p.γ₁ * √(sqθ z)
  !![0, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 0;
    -(1 - κ * z 4 * z 4) + p.ζ * (1 - tanh (z 0) ^ 2), κ * z 5 * z 4, -Γ, 0,
      κ' * (2 * z 4) * P * z 4 + κ * (z 0 * z 4 + P), κ' * (2 * z 5) * P * z 4 + κ * z 1 * z 4;
    κ * z 4 * z 5, -(1 - κ * z 5 * z 5) + p.ζ * (1 - tanh (z 1) ^ 2), 0, -Γ,
      κ' * (2 * z 4) * P * z 5 + κ * z 0 * z 5, κ' * (2 * z 5) * P * z 5 + κ * (z 1 * z 5 + P);
    p.α * (1 - tanh (z 0) ^ 2), 0, 0, 0, -p.β, 0;
    0, p.α * (1 - tanh (z 1) ^ 2), 0, 0, 0, -p.β]

private lemma hasFDerivAt_coord6 (i : Fin 6) (z : ℝ⁶) :
    HasFDerivAt (fun w : ℝ⁶ => w i) (EuclideanSpace.proj i : ℝ⁶ →L[ℝ] ℝ) z :=
  (EuclideanSpace.proj i : ℝ⁶ →L[ℝ] ℝ).hasFDerivAt

/-- **Jacobienne du champ planaire** en tout point où `v = 0` et `θ ≠ 0`. -/
theorem hasFDerivAt_field6 (p : PlanarParams) (hlam : 0 ≤ p.lam) {z : ℝ⁶}
    (hv₁ : z 2 = 0) (hv₂ : z 3 = 0) (hθ : sqθ z ≠ 0) :
    HasFDerivAt (field6 p) (Matrix.toEuclideanCLM (n := Fin 6) (𝕜 := ℝ) (jac6 p z)) z := by
  have hS0 : 0 ≤ sqθ z := by unfold sqθ; positivity
  have hden : 1 + (1 + p.lam) * sqθ z ≠ 0 := by positivity
  have h0 := hasFDerivAt_coord6 0 z
  have h1 := hasFDerivAt_coord6 1 z
  have h2 := hasFDerivAt_coord6 2 z
  have h3 := hasFDerivAt_coord6 3 z
  have h4 := hasFDerivAt_coord6 4 z
  have h5 := hasFDerivAt_coord6 5 z
  have hS : HasFDerivAt (fun w : ℝ⁶ => sqθ w) _ z := (h4.pow 2).add (h5.pow 2)
  have hP : HasFDerivAt (fun w : ℝ⁶ => dotθh w) _ z := (h4.mul h0).add (h5.mul h1)
  have hκ := (hasDerivAt_kap hden).comp_hasFDerivAt z hS
  have hN := (Real.hasDerivAt_sqrt hθ).comp_hasFDerivAt z hS
  have ht0 := (Real.hasDerivAt_tanh (z 0)).comp_hasFDerivAt z h0
  have ht1 := (Real.hasDerivAt_tanh (z 1)).comp_hasFDerivAt z h1
  have hΓ := (hN.const_mul p.γ₁).const_add p.γ₀
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · simp only [field6]
    refine h2.congr_fderiv ?_
    ext w
    simp [jac6, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · simp only [field6]
    refine h3.congr_fderiv ?_
    ext w
    simp [jac6, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · simp only [field6]
    have hd := ((hΓ.neg.mul h2).sub (h0.sub ((hκ.mul hP).mul h4))).add (ht0.const_mul p.ζ)
    refine hd.congr_fderiv ?_
    ext w
    simp [jac6, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hv₁, sqθ, dotθh]
    ring
  · simp only [field6]
    have hd := ((hΓ.neg.mul h3).sub (h1.sub ((hκ.mul hP).mul h5))).add (ht1.const_mul p.ζ)
    refine hd.congr_fderiv ?_
    ext w
    simp [jac6, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hv₂, sqθ, dotθh]
    ring
  · simp only [field6]
    refine ((ht0.const_mul p.α).sub (h4.const_mul p.β)).congr_fderiv ?_
    ext w
    simp [jac6, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  · simp only [field6]
    refine ((ht1.const_mul p.α).sub (h5.const_mul p.β)).congr_fderiv ?_
    ext w
    simp [jac6, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring

/-! ## Régularité locale -/

/-- Le champ planaire est `C¹` en tout point où `θ ≠ 0`. -/
theorem contDiffAt_field6 (p : PlanarParams) (hlam : 0 ≤ p.lam) {z : ℝ⁶} (hθ : sqθ z ≠ 0) :
    ContDiffAt ℝ 1 (field6 p) z := by
  rw [contDiffAt_piLp]
  have hc : ∀ i : Fin 6, ContDiffAt ℝ 1 (fun w : ℝ⁶ => w i) z := fun i =>
    ((contDiff_piLp _).mp contDiff_id i).contDiffAt
  have hS : ContDiffAt ℝ 1 (fun w : ℝ⁶ => sqθ w) z := ((hc 4).pow 2).add ((hc 5).pow 2)
  have hP : ContDiffAt ℝ 1 (fun w : ℝ⁶ => dotθh w) z := ((hc 4).mul (hc 0)).add ((hc 5).mul (hc 1))
  have hN : ContDiffAt ℝ 1 (fun w : ℝ⁶ => √(sqθ w)) z := hS.sqrt hθ
  have hκ : ContDiffAt ℝ 1 (fun w : ℝ⁶ => kap p.lam (sqθ w)) z := by
    unfold kap
    refine contDiffAt_const.div (contDiffAt_const.add (contDiffAt_const.mul hS)) ?_
    have : 0 ≤ sqθ z := by unfold sqθ; positivity
    positivity
  have ht : ∀ i : Fin 6, ContDiffAt ℝ 1 (fun w : ℝ⁶ => tanh (w i)) z := fun i =>
    Real.contDiff_tanh.contDiffAt.comp z (hc i)
  intro i
  fin_cases i
  · simpa [field6] using hc 2
  · simpa [field6] using hc 3
  · simp only [field6]
    exact ((((contDiffAt_const.add (contDiffAt_const.mul hN)).neg).mul (hc 2)).sub
      ((hc 0).sub ((hκ.mul hP).mul (hc 4)))).add (contDiffAt_const.mul (ht 0))
  · simp only [field6]
    exact ((((contDiffAt_const.add (contDiffAt_const.mul hN)).neg).mul (hc 3)).sub
      ((hc 1).sub ((hκ.mul hP).mul (hc 5)))).add (contDiffAt_const.mul (ht 1))
  · simp only [field6]
    exact (contDiffAt_const.mul (ht 0)).sub (contDiffAt_const.mul (hc 4))
  · simp only [field6]
    exact (contDiffAt_const.mul (ht 1)).sub (contDiffAt_const.mul (hc 5))

/-- Autour d'un point où `θ ≠ 0`, le champ est `C¹` sur une boule. -/
theorem exists_ball_contDiffOn_field6 (p : PlanarParams) (hlam : 0 ≤ p.lam) {z : ℝ⁶}
    (hθ : sqθ z ≠ 0) : ∃ ρ > 0, ContDiffOn ℝ 1 (field6 p) (Metric.ball z ρ) := by
  have hopen : IsOpen {w : ℝ⁶ | sqθ w ≠ 0} := by
    refine isOpen_ne_fun ?_ continuous_const
    unfold sqθ
    fun_prop
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hopen z hθ
  exact ⟨ρ, hρ, fun w hw => (contDiffAt_field6 p hlam (hsub hw)).contDiffWithinAt⟩

/-! ## Renumérotation par composante -/

/-- `Fin 6 ≃ Fin 3 ⊕ Fin 3` : la première composante `(h₁, v₁, θ₁)` à gauche, la seconde
`(h₂, v₂, θ₂)` à droite. -/
def splitComp : Fin 6 ≃ Fin 3 ⊕ Fin 3 where
  toFun := ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 2]
  invFun := Sum.elim ![0, 2, 4] ![1, 3, 5]
  left_inv i := by fin_cases i <;> rfl
  right_inv k := by rcases k with i | i <;> fin_cases i <;> rfl

/-- Le bloc `3 × 3` générique `[[0, 1, 0], [-κ, -Γ, b], [σ, 0, -β]]`. -/
def block3 (κ Γ b σ β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -κ, -Γ, b; σ, 0, -β]

/-- Les paramètres scalaires associés, d'échelle `c` et sans forçage. -/
def PlanarParams.toScalar (p : PlanarParams) (c : ℝ) : ScalarParams :=
  { lam := p.lam, γ₀ := p.γ₀, γ₁ := p.γ₁, α := p.α, β := p.β, ζ := p.ζ, c := c, u := 0 }

/-! ## Points d'axe -/

/-- Le point d'axe `h = (x, 0)`, `v = 0`, `θ = (ϑ, 0)`. -/
noncomputable def axisPt (x ϑ : ℝ) : ℝ⁶ := !₂[x, 0, 0, 0, ϑ, 0]

/-- Le bloc transverse `J⊥` d'un point d'axe (Annexe C, § « Pourquoi les points d'axe ne sont
pas attractifs »), avec `b⊥ = λϑx/(1 + (1+λ)ϑ²)`. -/
noncomputable def axisTransverse (p : PlanarParams) (x ϑ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  block3 (1 - p.ζ) (p.γ₀ + p.γ₁ * ϑ) (kap p.lam (ϑ ^ 2) * ϑ * x) p.α p.β

/-- **Décomposition par blocs en un point d'axe.** Après renumérotation, la jacobienne est
`diag(J∥, J⊥)`. `J∥` est la jacobienne du système scalaire avec `c = 1` (la dynamique
longitudinale), et `J⊥` est le bloc transverse. -/
theorem reindex_jac6_axisPt (p : PlanarParams) {x ϑ : ℝ} (hlam : 0 ≤ p.lam) (hϑ : 0 < ϑ) :
    reindex splitComp splitComp (jac6 p (axisPt x ϑ)) =
      fromBlocks (jac (p.toScalar 1) !₂[x, 0, ϑ]) 0 0 (axisTransverse p x ϑ) := by
  have hD : 1 + (1 + p.lam) * ϑ ^ 2 ≠ 0 := by positivity
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [splitComp, jac6, jac, axisPt, axisTransverse, block3, PlanarParams.toScalar, sqθ,
      dotθh, Real.sqrt_sq hϑ.le, kap, kapDeriv, mpar, mparDeriv] <;>
    field_simp <;> ring

/-! ## Stabilité en un équilibre où `θ ≠ 0` -/

/-- Un équilibre où `v = 0` et `θ ≠ 0`, dont la jacobienne est Hurwitz, est localement
exponentiellement stable. -/
theorem locallyExponentiallyStable_of_jac6 {Y : Type*} (p : PlanarParams)
    {sys : ContinuousSystem ℝ⁶ Unit Y} (hF : ∀ t z, sys.F t z () = field6 p z)
    (hlam : 0 ≤ p.lam) {z : ℝ⁶} (hz : field6 p z = 0) (hv₁ : z 2 = 0) (hv₂ : z 3 = 0)
    (hθ : sqθ z ≠ 0) (hJ : LinearSystems.IsHurwitz (jac6 p z)) :
    sys.LocallyExponentiallyStable z :=
  locallyExponentiallyStable_of_hasFDerivAt_of_isHurwitz hF _
    (hasFDerivAt_field6 p hlam hv₁ hv₂ hθ) hz hJ

/-- Un équilibre où `v = 0` et `θ ≠ 0`, dont la jacobienne a une valeur propre de partie
réelle strictement positive, est instable. -/
theorem unstable_of_jac6 {Y : Type*} (p : PlanarParams)
    {sys : ContinuousSystem ℝ⁶ Unit Y} (hF : ∀ t z, sys.F t z () = field6 p z)
    (hlam : 0 ≤ p.lam) {z : ℝ⁶} (hz : field6 p z = 0) (hv₁ : z 2 = 0) (hv₂ : z 3 = 0)
    (hθ : sqθ z ≠ 0) (hJ : HasEigenvalueRePos (jac6 p z)) : sys.Unstable z := by
  obtain ⟨ρ, hρ, hcd⟩ := exists_ball_contDiffOn_field6 p hlam hθ
  exact unstable_of_contDiffOn_ball_of_hasEigenvalueRePos hF _ hρ hcd hz
    (hasFDerivAt_field6 p hlam hv₁ hv₂ hθ).fderiv hJ

/-! ## Points d'axe : équilibre et stabilité -/

/-- Un point d'axe `(x, 0)`, `(ϑ, 0)` est un équilibre dès que `(x, ϑ)` vérifie les équations
scalaires avec `c = 1` : `m(ϑ) x = ζ tanh x` et `α tanh x = β ϑ`. -/
theorem field6_axisPt (p : PlanarParams) {x ϑ : ℝ} (hlam : 0 ≤ p.lam)
    (heq₁ : mpar p.lam ϑ * x = p.ζ * tanh x) (heq₂ : p.α * tanh x = p.β * ϑ) :
    field6 p (axisPt x ϑ) = 0 := by
  have hD : 1 + (1 + p.lam) * ϑ ^ 2 ≠ 0 := by positivity
  have hm : x - kap p.lam (ϑ ^ 2) * (ϑ * x) * ϑ = mpar p.lam ϑ * x := by
    unfold kap mpar; field_simp; ring
  ext i
  fin_cases i <;> simp [field6, axisPt, sqθ, dotθh] <;> linarith [hm]

/-- Le terme constant du bloc transverse : `a₀,⊥ = β(1 - ζ) - α b⊥`. -/
lemma charCoeff₀_axisTransverse (p : PlanarParams) (x ϑ : ℝ) :
    charCoeff₀ (axisTransverse p x ϑ) = p.β * (1 - p.ζ) - p.α * (kap p.lam (ϑ ^ 2) * ϑ * x) := by
  simp [charCoeff₀, axisTransverse, block3, det_fin_three]
  ring

private lemma axis_facts {x ϑ : ℝ} (hϑ : 0 < ϑ) :
    (axisPt x ϑ) 2 = 0 ∧ (axisPt x ϑ) 3 = 0 ∧ sqθ (axisPt x ϑ) ≠ 0 := by
  refine ⟨by simp [axisPt], by simp [axisPt], ?_⟩
  simp [axisPt, sqθ]
  exact hϑ.ne'

/-- **Instabilité transverse des points d'axe** (Annexe C, § « Pourquoi les points d'axe ne
sont pas attractifs »). Si `a₀,⊥ = β(1 - ζ) - α b⊥ < 0`, le point d'axe est instable,
quelle que soit sa stabilité longitudinale. Le manuscrit établit numériquement `a₀,⊥ < 0` pour
la racine haute (`[PROP-NUM]`). -/
theorem unstable_axisPt_of_transverse {Y : Type*} (p : PlanarParams)
    {sys : ContinuousSystem ℝ⁶ Unit Y} (hF : ∀ t z, sys.F t z () = field6 p z)
    (hlam : 0 ≤ p.lam) {x ϑ : ℝ} (hϑ : 0 < ϑ)
    (heq₁ : mpar p.lam ϑ * x = p.ζ * tanh x) (heq₂ : p.α * tanh x = p.β * ϑ)
    (h₀ : p.β * (1 - p.ζ) - p.α * (kap p.lam (ϑ ^ 2) * ϑ * x) < 0) :
    sys.Unstable (axisPt x ϑ) := by
  obtain ⟨hv₁, hv₂, hθ⟩ := axis_facts (x := x) hϑ
  refine unstable_of_jac6 p hF hlam (field6_axisPt p hlam heq₁ heq₂) hv₁ hv₂ hθ ?_
  rw [← hasEigenvalueRePos_reindex_iff splitComp, reindex_jac6_axisPt p hlam hϑ]
  exact HasEigenvalueRePos.fromBlocks_right _
    (exists_eigenpair_re_pos_fin_three_of_charCoeff₀_neg _
      (by rw [charCoeff₀_axisTransverse]; exact h₀))

/-- **Instabilité longitudinale des points d'axe.** Si le bloc longitudinal (le système
scalaire avec `c = 1`) a `a₀ < 0`, le point d'axe est instable. C'est le cas de la racine
basse. -/
theorem unstable_axisPt_of_longitudinal {Y : Type*} (p : PlanarParams)
    {sys : ContinuousSystem ℝ⁶ Unit Y} (hF : ∀ t z, sys.F t z () = field6 p z)
    (hlam : 0 ≤ p.lam) {x ϑ : ℝ} (hϑ : 0 < ϑ)
    (heq₁ : mpar p.lam ϑ * x = p.ζ * tanh x) (heq₂ : p.α * tanh x = p.β * ϑ)
    (h₀ : charCoeff₀ (jac (p.toScalar 1) !₂[x, 0, ϑ]) < 0) :
    sys.Unstable (axisPt x ϑ) := by
  obtain ⟨hv₁, hv₂, hθ⟩ := axis_facts (x := x) hϑ
  refine unstable_of_jac6 p hF hlam (field6_axisPt p hlam heq₁ heq₂) hv₁ hv₂ hθ ?_
  rw [← hasEigenvalueRePos_reindex_iff splitComp, reindex_jac6_axisPt p hlam hϑ]
  exact HasEigenvalueRePos.fromBlocks_left _ (exists_eigenpair_re_pos_fin_three_of_charCoeff₀_neg _ h₀)

/-- **Stabilité d'un point d'axe.** Si les deux blocs vérifient Routh–Hurwitz, le point
d'axe est localement exponentiellement stable. Aux paramètres de référence, ce n'est le cas
ni de la racine basse ni de la racine haute. -/
theorem locallyExponentiallyStable_axisPt {Y : Type*} (p : PlanarParams)
    {sys : ContinuousSystem ℝ⁶ Unit Y} (hF : ∀ t z, sys.F t z () = field6 p z)
    (hlam : 0 ≤ p.lam) {x ϑ : ℝ} (hϑ : 0 < ϑ)
    (heq₁ : mpar p.lam ϑ * x = p.ζ * tanh x) (heq₂ : p.α * tanh x = p.β * ϑ)
    (hL : LinearSystems.IsHurwitz (jac (p.toScalar 1) !₂[x, 0, ϑ]))
    (hT : LinearSystems.IsHurwitz (axisTransverse p x ϑ)) :
    sys.LocallyExponentiallyStable (axisPt x ϑ) := by
  obtain ⟨hv₁, hv₂, hθ⟩ := axis_facts (x := x) hϑ
  refine locallyExponentiallyStable_of_jac6 p hF hlam (field6_axisPt p hlam heq₁ heq₂)
    hv₁ hv₂ hθ ?_
  rw [← isHurwitz_reindex_iff splitComp, reindex_jac6_axisPt p hlam hϑ,
    isHurwitz_fromBlocks_zero_iff]
  exact ⟨hL, hT⟩

/-! ## Points à deux composantes actives -/

/-- Le point diagonal `h = (x, x)`, `v = 0`, `θ = (ϑ, ϑ)`. -/
noncomputable def diagPt (x ϑ : ℝ) : ℝ⁶ := !₂[x, x, 0, 0, ϑ, ϑ]

/-- Changement de base `(a₊, a₋) ↦ (a₊ + a₋, a₊ - a₋)` sur chacune des trois variables
`h`, `v` et `θ`, c'est-à-dire vers les directions `e₊ ∝ (1, 1)` et `e₋ ∝ (1, -1)`. -/
def pmBasis : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 1, 0, 0, 0, 0;
    1, -1, 0, 0, 0, 0;
    0, 0, 1, 1, 0, 0;
    0, 0, 1, -1, 0, 0;
    0, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 1, -1]

/-- L'inverse de `pmBasis`. -/
noncomputable def pmBasisInv : Matrix (Fin 6) (Fin 6) ℝ := (1 / 2 : ℝ) • pmBasis

lemma pmBasisInv_mul_pmBasis : pmBasisInv * pmBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pmBasisInv, pmBasis, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- Le bloc de désaccord interne `J₋` (Annexe C, § « Stabilité des points à deux composantes
actives »), avec `κ₋ = 1 - ζ s*` et `b₋ = λ r* h∥* / (1 + (1+λ) r*²) = κ(2ϑ²) · 2ϑx`. -/
noncomputable def diagDisagreement (p : PlanarParams) (x ϑ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  block3 (1 - p.ζ * (1 - tanh x ^ 2)) (p.γ₀ + p.γ₁ * (√2 * ϑ))
    (kap p.lam (2 * ϑ ^ 2) * (2 * ϑ * x)) (p.α * (1 - tanh x ^ 2)) p.β

/-- La forme symétrique de la jacobienne en un point diagonal : l'échange des deux composantes
la laisse invariante. -/
def symm6 (A B Γ C D σ β : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 0;
    A, B, -Γ, 0, C, D;
    B, A, 0, -Γ, D, C;
    σ, 0, 0, 0, -β, 0;
    0, σ, 0, 0, 0, -β]

set_option maxHeartbeats 1000000 in
-- PERF : 36 coefficients, chacun issu d'un double produit matriciel `6 × 6` développé par
-- `simp`. La limite par défaut (200000) ne suffit pas.
/-- **Décomposition générique.** Dans la base `(e₊, e₋)`, une matrice de forme `symm6` se
décompose en un bloc `+` et un bloc `-`. C'est une identité purement polynomiale. -/
theorem reindex_conj_symm6 (A B Γ C D σ β : ℝ) :
    reindex splitComp splitComp (pmBasisInv * symm6 A B Γ C D σ β * pmBasis) =
      fromBlocks (block3 (-(A + B)) Γ (C + D) σ β) 0 0 (block3 (-(A - B)) Γ (C - D) σ β) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [splitComp, symm6, block3, pmBasisInv, pmBasis] <;>
    ring

private lemma sqrt_two_mul_sq {ϑ : ℝ} (hϑ : 0 < ϑ) : √(ϑ ^ 2 + ϑ ^ 2) = √2 * ϑ := by
  rw [show ϑ ^ 2 + ϑ ^ 2 = 2 * ϑ ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq hϑ.le]

/-- En un point diagonal, la jacobienne a la forme `symm6`. -/
theorem jac6_diagPt (p : PlanarParams) {x ϑ : ℝ} (hϑ : 0 < ϑ) :
    jac6 p (diagPt x ϑ) =
      let κ := kap p.lam (2 * ϑ ^ 2)
      let κ' := kapDeriv p.lam (2 * ϑ ^ 2)
      let P := 2 * ϑ * x
      let sx := 1 - tanh x ^ 2
      symm6 (-(1 - κ * ϑ * ϑ) + p.ζ * sx) (κ * ϑ * ϑ) (p.γ₀ + p.γ₁ * (√2 * ϑ))
        (κ' * (2 * ϑ) * P * ϑ + κ * (x * ϑ + P)) (κ' * (2 * ϑ) * P * ϑ + κ * x * ϑ)
        (p.α * sx) p.β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jac6, symm6, diagPt, sqθ, dotθh, sqrt_two_mul_sq hϑ] <;> ring_nf <;> simp

/-- **Décomposition par blocs en un point diagonal.** Dans la base `(e₊, e₋)`, puis après
renumérotation, la jacobienne est `diag(J₊, J₋)`. `J₊` est la jacobienne du système scalaire
avec `c = √2` (la réduction sur `𝒟`), et `J₋` est le bloc de désaccord interne. -/
theorem reindex_conj_jac6_diagPt (p : PlanarParams) {x ϑ : ℝ} (hlam : 0 ≤ p.lam) (hϑ : 0 < ϑ) :
    reindex splitComp splitComp (pmBasisInv * jac6 p (diagPt x ϑ) * pmBasis) =
      fromBlocks (jac (p.toScalar √2) !₂[x, 0, ϑ]) 0 0 (diagDisagreement p x ϑ) := by
  rw [jac6_diagPt p hϑ]
  simp only
  rw [reindex_conj_symm6]
  have hD : 1 + (1 + p.lam) * (2 * ϑ ^ 2) ≠ 0 := by positivity
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs4 : √2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]; norm_num
  congr 1
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [block3, jac, PlanarParams.toScalar, kap, kapDeriv, mpar, mparDeriv] <;>
      field_simp <;> ring_nf <;> simp [hs2, hs4] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [block3, diagDisagreement] <;> ring

/-- **Coefficients d'un bloc `block3`** : `a₂ = Γ + β`, `a₁ = Γβ + κ` et `a₀ = βκ - bσ`. Ce
sont les coefficients `p±(s)` du manuscrit. -/
lemma charCoeffs_block3 (κ Γ b σ β : ℝ) :
    charCoeff₂ (block3 κ Γ b σ β) = Γ + β ∧ charCoeff₁ (block3 κ Γ b σ β) = Γ * β + κ ∧
      charCoeff₀ (block3 κ Γ b σ β) = β * κ - b * σ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [charCoeff₂, charCoeff₁, charCoeff₀, block3, det_fin_three] <;> ring

/-- Un point diagonal `(x, x)`, `(ϑ, ϑ)` est un équilibre dès que `(x, ϑ)` vérifie les
équations scalaires avec `c = √2` : `m(√2 ϑ) x = ζ tanh x` et `α tanh x = β ϑ`. -/
theorem field6_diagPt (p : PlanarParams) {x ϑ : ℝ} (hlam : 0 ≤ p.lam)
    (heq₁ : mpar p.lam (√2 * ϑ) * x = p.ζ * tanh x) (heq₂ : p.α * tanh x = p.β * ϑ) :
    field6 p (diagPt x ϑ) = 0 := by
  have hD : 1 + (1 + p.lam) * (2 * ϑ ^ 2) ≠ 0 := by positivity
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hm : x - kap p.lam (ϑ ^ 2 + ϑ ^ 2) * (ϑ * x + ϑ * x) * ϑ = mpar p.lam (√2 * ϑ) * x := by
    unfold kap mpar
    rw [mul_pow, hs2, show ϑ ^ 2 + ϑ ^ 2 = 2 * ϑ ^ 2 by ring]
    field_simp
    ring
  ext i
  fin_cases i <;> simp [field6, diagPt, sqθ, dotθh] <;> linarith [hm]

private lemma diag_facts {x ϑ : ℝ} (hϑ : 0 < ϑ) :
    (diagPt x ϑ) 2 = 0 ∧ (diagPt x ϑ) 3 = 0 ∧ sqθ (diagPt x ϑ) ≠ 0 := by
  refine ⟨by simp [diagPt], by simp [diagPt], ?_⟩
  simp [diagPt, sqθ]
  positivity

private lemma hasEigenvalueRePos_jac6_diagPt_iff (p : PlanarParams) {x ϑ : ℝ} (hlam : 0 ≤ p.lam)
    (hϑ : 0 < ϑ) :
    HasEigenvalueRePos (jac6 p (diagPt x ϑ)) ↔
      HasEigenvalueRePos (fromBlocks (jac (p.toScalar √2) !₂[x, 0, ϑ]) 0 0
        (diagDisagreement p x ϑ)) := by
  rw [← reindex_conj_jac6_diagPt p hlam hϑ, hasEigenvalueRePos_reindex_iff,
    hasEigenvalueRePos_conj_iff pmBasisInv_mul_pmBasis]

/-- **Instabilité longitudinale des points diagonaux** (Annexe C, § « Stabilité des points à
deux composantes actives »). Si le bloc `J₊` (le système scalaire avec `c = √2`) a `a₀,₊ < 0`,
le point est instable. C'est le cas de la racine basse `x* ≈ 0.0717` (`[PROP-NUM]`). -/
theorem unstable_diagPt_of_longitudinal {Y : Type*} (p : PlanarParams)
    {sys : ContinuousSystem ℝ⁶ Unit Y} (hF : ∀ t z, sys.F t z () = field6 p z)
    (hlam : 0 ≤ p.lam) {x ϑ : ℝ} (hϑ : 0 < ϑ)
    (heq₁ : mpar p.lam (√2 * ϑ) * x = p.ζ * tanh x) (heq₂ : p.α * tanh x = p.β * ϑ)
    (h₀ : charCoeff₀ (jac (p.toScalar √2) !₂[x, 0, ϑ]) < 0) :
    sys.Unstable (diagPt x ϑ) := by
  obtain ⟨hv₁, hv₂, hθ⟩ := diag_facts (x := x) hϑ
  refine unstable_of_jac6 p hF hlam (field6_diagPt p hlam heq₁ heq₂) hv₁ hv₂ hθ ?_
  rw [hasEigenvalueRePos_jac6_diagPt_iff p hlam hϑ]
  exact HasEigenvalueRePos.fromBlocks_left _ (exists_eigenpair_re_pos_fin_three_of_charCoeff₀_neg _ h₀)

/-- **Instabilité de désaccord des points diagonaux.** Si le bloc `J₋` a
`a₀,₋ = βκ₋ - α b₋ s* < 0`, le point est instable. -/
theorem unstable_diagPt_of_disagreement {Y : Type*} (p : PlanarParams)
    {sys : ContinuousSystem ℝ⁶ Unit Y} (hF : ∀ t z, sys.F t z () = field6 p z)
    (hlam : 0 ≤ p.lam) {x ϑ : ℝ} (hϑ : 0 < ϑ)
    (heq₁ : mpar p.lam (√2 * ϑ) * x = p.ζ * tanh x) (heq₂ : p.α * tanh x = p.β * ϑ)
    (h₀ : charCoeff₀ (diagDisagreement p x ϑ) < 0) :
    sys.Unstable (diagPt x ϑ) := by
  obtain ⟨hv₁, hv₂, hθ⟩ := diag_facts (x := x) hϑ
  refine unstable_of_jac6 p hF hlam (field6_diagPt p hlam heq₁ heq₂) hv₁ hv₂ hθ ?_
  rw [hasEigenvalueRePos_jac6_diagPt_iff p hlam hϑ]
  exact HasEigenvalueRePos.fromBlocks_right _ (exists_eigenpair_re_pos_fin_three_of_charCoeff₀_neg _ h₀)

/-- **Stabilité des points à deux composantes actives** (Annexe C, § « Stabilité des points à
deux composantes actives »). Si les blocs `J₊` et `J₋` vérifient tous deux Routh–Hurwitz, le
point est localement exponentiellement stable. Le manuscrit établit numériquement ces
conditions pour la racine haute `x* ≈ 2.2959` (`[PROP-NUM]`). -/
theorem locallyExponentiallyStable_diagPt {Y : Type*} (p : PlanarParams)
    {sys : ContinuousSystem ℝ⁶ Unit Y} (hF : ∀ t z, sys.F t z () = field6 p z)
    (hlam : 0 ≤ p.lam) {x ϑ : ℝ} (hϑ : 0 < ϑ)
    (heq₁ : mpar p.lam (√2 * ϑ) * x = p.ζ * tanh x) (heq₂ : p.α * tanh x = p.β * ϑ)
    (hL : LinearSystems.IsHurwitz (jac (p.toScalar √2) !₂[x, 0, ϑ]))
    (hD : LinearSystems.IsHurwitz (diagDisagreement p x ϑ)) :
    sys.LocallyExponentiallyStable (diagPt x ϑ) := by
  obtain ⟨hv₁, hv₂, hθ⟩ := diag_facts (x := x) hϑ
  refine locallyExponentiallyStable_of_jac6 p hF hlam (field6_diagPt p hlam heq₁ heq₂)
    hv₁ hv₂ hθ ?_
  rw [← isHurwitz_conj_iff pmBasisInv_mul_pmBasis, ← isHurwitz_reindex_iff splitComp,
    reindex_conj_jac6_diagPt p hlam hϑ, isHurwitz_fromBlocks_zero_iff]
  exact ⟨hL, hD⟩

end IWS.AnnexC
