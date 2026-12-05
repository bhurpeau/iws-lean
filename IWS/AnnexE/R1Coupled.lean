import IWS.AnnexE.Permeability
import IWS.AnnexD.RestStability
import IWS.Analysis.BlockTriangular
import IWS.Analysis.HopfSpectral

/-!
# Annexe E, E1b : transport dynamique par l'interface R1

Enrichissement E-E-R1dyn (dossier E0, V-E2). Le système couplé `(q, x, v, θ)` associe la loi de
perméabilité R1 (`Permeability`) au système réduit forcé de l'Annexe D (`ForcedSystem`), dont
l'écriture continue `g w` est remplacée par `q g w` (`annexe-r1-modele`, l. 66–84) :

  `q̇ = ρ (1 - q) - η q g w`,
  `(ẋ, v̇, θ̇) = field (forcedParams λ γ₀ γ₁ α β ζ (g q) w) (x, v, θ)`.

Le receveur, à `q` gelé, est **exactement** le système forcé de D, pris au couplage `g q` : on
réutilise `forcedParams` et `field` sans redéfinir le champ.

## Résultats

* `coupledField_q`, `isSolution_of_isTrajectoryOn`, `tendsto_q_of_isTrajectoryOn` : le
  sous-système `q` est **autonome** ; la composante `q` de toute trajectoire est une solution de
  R1 et converge vers `q∞(g)`.
* `coupledField_eq_zero_iff`, `recv_coupledRest`, `coupledField_coupledRest` : les équilibres du
  système couplé sont exactement les `(q∞(g), z)` où `z` est un équilibre du système forcé de D
  au couplage **effectif asymptotique** `g_eff^∞(g)`. Le repos couplé correspond au repos de D
  en `g_eff^∞(g)`.
* `coupledJac_eq_reindex`, `hasFDerivAt_coupledField` : la jacobienne est **triangulaire par
  blocs**, `[[-a_R(g), 0], [(0, 0, g w)ᵀ, J_D]]`.
* `eigen_coupledJac_iff`, `isHurwitz_coupledJac_iff`, `hasEigenvalueRePos_coupledJac_iff` :
  spectre `{-a_R(g)} ∪ spec J_D` ; le mode `q` est toujours stable.
* `locallyExponentiallyStable_coupledRest`, `unstable_coupledRest` : **transport dynamique**.
  Le repos couplé est localement exponentiellement stable si `g_eff^∞(g) < g_c⁰`, instable si
  `g_c⁰ < g_eff^∞(g)`, sous les hypothèses exactes de D2.
* `..._of_lt_transported`, `..._of_transported_lt`, `..._of_cap_le`, `..._zero` : corollaires
  en fonction du seuil transporté `g_c^{R1} = ρ g_c⁰ / (ρ - η w g_c⁰)`, cas protégé
  `ρ/(η w) ≤ g_c⁰`, cas `g = 0`.
* `hasFDerivAt_coupledField_of_pos`, `hopf_spectral_coupledJac`,
  `hopf_spectral_coupled_equilibrium` : **transport spectral** de la condition de Hopf, en un
  équilibre couplé de trace `> 0` (branche résistante), après correspondance des équilibres.

## Ce qui n'est pas affirmé

* Rien au seuil critique `g_eff^∞(g) = g_c⁰`, c'est-à-dire `g = g_c^{R1}`.
* Rien sur les bassins d'attraction, les allumages transitoires, la persistance après
  découplage, l'appropriation, ni l'absence d'hystérésis du système couplé complet.
* Pour Hopf : seule la condition spectrale se transporte ; aucune bifurcation, aucune orbite
  périodique, aucune stabilité d'orbite.
* Aucune valeur numérique de seuil.

## Régularité

Le champ couplé n'est pas `C¹` en général : le frottement `γ₁ √2 |θ| v` ne l'est pas en
`θ = 0`. On ne suppose donc **pas** le champ globalement `C¹`.
* Pour la stabilité, on utilise la seule différentiabilité de Fréchet au repos
  (`locallyExponentiallyStable_of_hasFDerivAt_of_isHurwitz`). Elle vaut pour `g > 0`
  (trace au repos `> 0`, champ lisse au voisinage) **et** pour `g = 0` (repos `(1, 0, 0, 0)`,
  différentiabilité ponctuelle de `hasFDerivAt_field_zero`).
* Pour l'instabilité, on utilise la régularité `C¹` sur une boule
  (`unstable_of_contDiffOn_ball_of_hasEigenvalueRePos`). Elle vaut car l'instabilité exige
  `g_eff^∞(g) > g_c⁰ > 0`, donc une trace au repos `> 0`.
-/

open Real Set Filter Topology Matrix

namespace IWS.AnnexE

open IWS.AnnexC IWS.AnnexD

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-! ## Projection sur le receveur -/

/-- La projection `(q, x, v, θ) ↦ (x, v, θ)` sur l'état du receveur. -/
noncomputable def recv : ℝ⁴ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => !₂[Z 1, Z 2, Z 3]
      map_add' := fun Z Z' => by ext i; fin_cases i <;> simp
      map_smul' := fun c Z => by ext i; fin_cases i <;> simp }

@[simp] lemma recv_apply (Z : ℝ⁴) : recv Z = !₂[Z 1, Z 2, Z 3] := rfl

namespace R1Params

variable (P : R1Params) (lam γ₀ γ₁ α β ζ : ℝ)

/-! ## Le système couplé -/

/-- Le champ couplé `(q, x, v, θ)` : la loi R1 sur `q`, et le système forcé de D au couplage
`g q` sur le receveur. -/
noncomputable def coupledField (g : ℝ) (Z : ℝ⁴) : ℝ⁴ :=
  !₂[P.field g (Z 0),
    AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ (g * Z 0) P.w) (recv Z) 0,
    AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ (g * Z 0) P.w) (recv Z) 1,
    AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ (g * Z 0) P.w) (recv Z) 2]

/-- Le repos couplé `(q∞(g), 0, 0, g_eff^∞(g) w / β)`. -/
noncomputable def coupledRest (g : ℝ) : ℝ⁴ := !₂[P.qInf g, 0, 0, P.gEffInf g * P.w / β]

/-- La jacobienne du système couplé, construite à partir d'une jacobienne `J` du receveur. -/
noncomputable def coupledJac (g : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![-P.aR g, 0, 0, 0;
    0, J 0 0, J 0 1, J 0 2;
    0, J 1 0, J 1 1, J 1 2;
    g * P.w, J 2 0, J 2 1, J 2 2]

/-! ## Autonomie du sous-système `q` -/

/-- **Autonomie.** La composante `q` du champ couplé ne dépend que de `q`. -/
theorem coupledField_q (g : ℝ) (Z : ℝ⁴) :
    P.coupledField lam γ₀ γ₁ α β ζ g Z 0 = P.field g (Z 0) := rfl

/-- **Le receveur est le système forcé de D**, au couplage `g q`. -/
theorem recv_coupledField (g : ℝ) (Z : ℝ⁴) :
    recv (P.coupledField lam γ₀ γ₁ α β ζ g Z) =
      AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ (g * Z 0) P.w) (recv Z) := by
  ext i; fin_cases i <;> rfl

/-- La composante `q` d'une trajectoire du système couplé est une solution de R1. -/
theorem isSolution_of_isTrajectoryOn {Y : Type*} {sys : ContinuousSystem ℝ⁴ Unit Y} {g : ℝ}
    (hF : ∀ t Z, sys.F t Z () = P.coupledField lam γ₀ γ₁ α β ζ g Z) {Z : ℝ → ℝ⁴}
    (hZ : sys.IsTrajectoryOn (fun _ => ()) Z (Ici 0)) :
    P.IsSolution g (fun t => Z t 0) := by
  intro t ht
  have h := (EuclideanSpace.proj (0 : Fin 4) : ℝ⁴ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hZ t ht)
  convert h using 1
  · rfl
  · simp only [ContinuousSystem.vectorField, hF]; rfl

/-- La composante `q` de toute trajectoire définie sur `[0, ∞)` converge vers `q∞(g)`,
indépendamment de l'état du receveur. -/
theorem tendsto_q_of_isTrajectoryOn (hP : P.Hyp) {Y : Type*} {sys : ContinuousSystem ℝ⁴ Unit Y}
    {g : ℝ} (hg : 0 ≤ g) (hF : ∀ t Z, sys.F t Z () = P.coupledField lam γ₀ γ₁ α β ζ g Z)
    {Z : ℝ → ℝ⁴} (hZ : sys.IsTrajectoryOn (fun _ => ()) Z (Ici 0)) :
    Tendsto (fun t => Z t 0) atTop (𝓝 (P.qInf g)) :=
  tendsto_of_isSolution hP hg (P.isSolution_of_isTrajectoryOn lam γ₀ γ₁ α β ζ hF hZ)

/-! ## Équilibres et repos couplé -/

/-- **Correspondance des équilibres.** `Z` est un équilibre du système couplé si et seulement
si `q = q∞(g)` et `(x, v, θ)` est un équilibre du système forcé de D au couplage effectif
asymptotique `g_eff^∞(g)`. -/
theorem coupledField_eq_zero_iff (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) (Z : ℝ⁴) :
    P.coupledField lam γ₀ γ₁ α β ζ g Z = 0 ↔
      Z 0 = P.qInf g ∧ AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ (P.gEffInf g) P.w) (recv Z) = 0 := by
  constructor
  · intro h
    have h0 : Z 0 = P.qInf g := (field_eq_zero_iff hP hg _).1 (by
      simpa [coupledField_q] using congrFun (congrArg (⇑) h) 0)
    refine ⟨h0, ?_⟩
    have := P.recv_coupledField lam γ₀ γ₁ α β ζ g Z
    rw [h, map_zero, h0] at this
    exact this.symm
  · rintro ⟨h0, hR⟩
    have hrc : recv (P.coupledField lam γ₀ γ₁ α β ζ g Z) = 0 := by
      rw [recv_coupledField, h0]; exact hR
    ext i
    fin_cases i
    · simpa [coupledField_q] using (field_eq_zero_iff hP hg _).2 h0
    · exact congrArg (fun v : ℝ³ => v 0) hrc
    · exact congrArg (fun v : ℝ³ => v 1) hrc
    · exact congrArg (fun v : ℝ³ => v 2) hrc

/-- Le repos couplé se projette sur le repos de D au couplage `g_eff^∞(g)`. -/
theorem recv_coupledRest (g : ℝ) :
    recv (P.coupledRest β g) = restPoint β (P.gEffInf g) P.w := by
  ext i; fin_cases i <;> simp [coupledRest, restPoint]

/-- Le repos couplé est un équilibre. -/
theorem coupledField_coupledRest (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) (hβ : 0 < β) :
    P.coupledField lam γ₀ γ₁ α β ζ g (P.coupledRest β g) = 0 := by
  rw [coupledField_eq_zero_iff P lam γ₀ γ₁ α β ζ hP hg, recv_coupledRest]
  refine ⟨by simp [coupledRest], ?_⟩
  ext i
  fin_cases i <;> simp [AnnexC.field, restPoint, forcedParams, hβ.ne', mul_div_cancel₀]

/-! ## Jacobienne triangulaire par blocs -/

/-- Le bloc de couplage `∂θ̇/∂q = g w`. -/
def couplingCol (g : ℝ) : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; g * P.w]

/-- **Structure triangulaire par blocs.** À la renumérotation `Fin 1 ⊕ Fin 3 ≃ Fin 4` près,
la jacobienne couplée est `[[-a_R(g), 0], [(0, 0, g w)ᵀ, J]]`. -/
theorem coupledJac_eq_reindex (g : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) :
    P.coupledJac g J =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks !![-P.aR g] 0 (P.couplingCol g) J) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-! ## Différentiabilité du champ couplé -/

/-- Le forçage n'entre que par une constante dans `θ̇`. -/
private lemma field_forced_eq (G w : ℝ) (z : ℝ³) :
    AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ G w) z =
      AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ 0 w) z + !₂[0, 0, G * w] := by
  ext i; fin_cases i <;> simp [AnnexC.field, forcedParams]
  ring

/-- Le champ couplé, réécrit avec le receveur non forcé et le terme de couplage `g q w`. -/
private lemma coupledField_eq' (g : ℝ) :
    P.coupledField lam γ₀ γ₁ α β ζ g = fun Y : ℝ⁴ =>
      !₂[P.ρ - P.aR g * Y 0,
        AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ 0 P.w) (recv Y) 0,
        AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ 0 P.w) (recv Y) 1,
        AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ 0 P.w) (recv Y) 2 + g * Y 0 * P.w] := by
  funext Y
  rw [coupledField, field_forced_eq lam γ₀ γ₁ α β ζ (g * Y 0), field_eq]
  ext i; fin_cases i <;> simp [mul_assoc]

/-- **Jacobienne du champ couplé.** Si le champ forcé de D, au couplage gelé `g q`, est
Fréchet-différentiable en `(x, v, θ)` de jacobienne `J`, alors le champ couplé est
Fréchet-différentiable en `(q, x, v, θ)`, de jacobienne `coupledJac g J`. Aucune régularité
n'est demandée hors du point. -/
theorem hasFDerivAt_coupledField (g : ℝ) {Z : ℝ⁴} {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : HasFDerivAt (AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ (g * Z 0) P.w))
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) J) (recv Z)) :
    HasFDerivAt (P.coupledField lam γ₀ γ₁ α β ζ g)
      (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (P.coupledJac g J)) Z := by
  have hJ0 : HasFDerivAt (AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ 0 P.w))
      (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) J) (recv Z) := by
    have hfun : AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ 0 P.w) = fun z =>
        AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ (g * Z 0) P.w) z - !₂[0, 0, g * Z 0 * P.w] := by
      funext z
      rw [field_forced_eq lam γ₀ γ₁ α β ζ (g * Z 0), add_sub_cancel_right]
    rw [hfun]
    exact hJ.sub_const _
  have hR := hJ0.comp Z recv.hasFDerivAt
  have hk : ∀ k : Fin 3, HasFDerivAt
      (fun Y : ℝ⁴ => AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ 0 P.w) (recv Y) k)
      ((EuclideanSpace.proj k : ℝ³ →L[ℝ] ℝ).comp
        ((Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) J).comp recv)) Z :=
    fun k => (EuclideanSpace.proj k : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp Z hR
  have h0 := (EuclideanSpace.proj (0 : Fin 4) : ℝ⁴ →L[ℝ] ℝ).hasFDerivAt (x := Z)
  rw [coupledField_eq', ← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine ((hasFDerivAt_const P.ρ Z).sub (h0.const_mul (P.aR g))).congr_fderiv ?_
    ext h
    simp [coupledJac, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · refine (hk 0).congr_fderiv ?_
    ext h
    simp [coupledJac, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
  · refine (hk 1).congr_fderiv ?_
    ext h
    simp [coupledJac, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
  · refine ((hk 2).add ((h0.const_mul g).mul_const P.w)).congr_fderiv ?_
    ext h
    simp [coupledJac, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
    ring

/-- Un champ forcé de D est Fréchet-différentiable, de jacobienne `jac`, en tout point de trace
strictement positive : il y coïncide avec le champ lissé au voisinage. -/
theorem hasFDerivAt_field_of_pos (p : ScalarParams) (hlam : 0 ≤ p.lam) {z : ℝ³}
    (hz : 0 < z 2) :
    HasFDerivAt (AnnexC.field p) (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (jac p z)) z := by
  have hopen : IsOpen {y : ℝ³ | 0 < y 2} :=
    isOpen_lt continuous_const ((EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).continuous)
  have hev : AnnexC.field p =ᶠ[𝓝 z] fieldPlus p := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    exact field_eq_fieldPlus p (le_of_lt hy)
  exact (hasFDerivAt_fieldPlus p hlam z).congr_of_eventuallyEq hev

/-! ## Spectre de la jacobienne couplée -/

/-- La jacobienne de D ne dépend pas du forçage. -/
theorem jac_forcedParams (G G' w : ℝ) (z : ℝ³) :
    jac (forcedParams lam γ₀ γ₁ α β ζ G w) z = jac (forcedParams lam γ₀ γ₁ α β ζ G' w) z := rfl

/-- Les valeurs propres de la matrice `1 × 1` `[-a]`. -/
private lemma eigen_one_iff (a : ℝ) (μ : ℂ) :
    (∃ x : Fin 1 → ℂ, x ≠ 0 ∧ (!![-a] : Matrix (Fin 1) (Fin 1) ℝ).complexify *ᵥ x = μ • x) ↔
      μ = -a := by
  constructor
  · rintro ⟨x, hx, heig⟩
    have hx0 : x 0 ≠ 0 := fun h => hx (funext fun i => by fin_cases i; exact h)
    have h := congrFun heig 0
    simp [Matrix.mulVec, dotProduct, Matrix.complexify_apply] at h
    rw [← neg_mul] at h
    exact (mul_right_cancel₀ hx0 h).symm
  · rintro rfl
    refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), ?_⟩
    funext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct, Matrix.complexify_apply]

/-- **Spectre de la jacobienne couplée** : `{-a_R(g)} ∪ spec J`. -/
theorem eigen_coupledJac_iff (g : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℂ) :
    (∃ v : Fin 4 → ℂ, v ≠ 0 ∧ (P.coupledJac g J).complexify *ᵥ v = μ • v) ↔
      μ = -(P.aR g : ℂ) ∨ ∃ y : Fin 3 → ℂ, y ≠ 0 ∧ J.complexify *ᵥ y = μ • y := by
  have hre : (∃ v : Fin 4 → ℂ, v ≠ 0 ∧ (P.coupledJac g J).complexify *ᵥ v = μ • v) ↔
      ∃ w : Fin 1 ⊕ Fin 3 → ℂ, w ≠ 0 ∧
        (fromBlocks !![-P.aR g] 0 (P.couplingCol g) J).complexify *ᵥ w = μ • w := by
    rw [coupledJac_eq_reindex]
    constructor
    · rintro ⟨v, hv, heig⟩
      obtain ⟨hv', heig'⟩ := eigenpair_reindex finSumFinEquiv.symm hv heig
      rw [show reindex finSumFinEquiv.symm finSumFinEquiv.symm
          (reindex finSumFinEquiv finSumFinEquiv
            (fromBlocks !![-P.aR g] 0 (P.couplingCol g) J)) =
          fromBlocks !![-P.aR g] 0 (P.couplingCol g) J by simp] at heig'
      exact ⟨_, hv', heig'⟩
    · rintro ⟨w, hw, heig⟩
      obtain ⟨hw', heig'⟩ := eigenpair_reindex finSumFinEquiv hw heig
      exact ⟨_, hw', heig'⟩
  rw [hre, eigen_fromBlocks_lower_iff, eigen_one_iff]

/-- Le mode `q` est stable : `[-a_R(g)]` est Hurwitz. -/
private lemma isHurwitz_negAR (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) :
    LinearSystems.IsHurwitz (!![-P.aR g] : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro μ x hx heig
  rw [(eigen_one_iff _ μ).1 ⟨x, hx, heig⟩]
  simp [aR_pos hP hg]

/-- **La jacobienne couplée est Hurwitz si et seulement si celle du receveur l'est.** -/
theorem isHurwitz_coupledJac_iff (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g)
    (J : Matrix (Fin 3) (Fin 3) ℝ) :
    LinearSystems.IsHurwitz (P.coupledJac g J) ↔ LinearSystems.IsHurwitz J := by
  rw [coupledJac_eq_reindex, isHurwitz_reindex_iff, isHurwitz_fromBlocks_lower_iff]
  exact and_iff_right (P.isHurwitz_negAR hP hg)

/-- **La jacobienne couplée a une valeur propre de partie réelle `> 0` si et seulement si celle
du receveur en a une.** -/
theorem hasEigenvalueRePos_coupledJac_iff (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g)
    (J : Matrix (Fin 3) (Fin 3) ℝ) :
    HasEigenvalueRePos (P.coupledJac g J) ↔ HasEigenvalueRePos J := by
  rw [coupledJac_eq_reindex, hasEigenvalueRePos_reindex_iff,
    hasEigenvalueRePos_fromBlocks_lower_iff]
  refine or_iff_right ?_
  rintro ⟨μ, x, hx, heig, hre⟩
  exact absurd hre (not_lt.2 (P.isHurwitz_negAR hP hg μ x hx heig).le)

/-! ## Spectre du repos de D -/

/-- Le seuil `g_c⁰` de D est strictement positif sous les hypothèses de D2. -/
theorem gCrit_pos {lam β ζ w : ℝ} (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1)
    (hβ : 0 < β) (hw : 0 < w) : 0 < gCrit lam β ζ w := by
  have := (mpar_tauIgn hlam hlow hhigh).1
  unfold gCrit
  positivity

/-- **Spectre du repos de D sous le seuil.** Pour `0 ≤ G < g_c⁰`, la jacobienne du système
forcé de D au repos `restPoint β G w` est Hurwitz. C'est le contenu spectral de
`locallyExponentiallyStable_rest_of_lt_gc` (D2), que ce théorème n'expose pas : la
vérification de Routh–Hurwitz est refaite à partir des mêmes lemmes (`r0_lt_tauIgn_iff`,
`zeta_lt_mpar_of_lt_tauIgn`, `charCoeffs_jac_equilibrium`), y compris pour `G = 0`. -/
theorem isHurwitz_jac_restPoint {lam γ₀ γ₁ α β ζ w G : ℝ} (hlam : 0 ≤ lam)
    (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hγ₀ : 0 < γ₀) (hγ₁ : 0 ≤ γ₁) (hβ : 0 < β)
    (hw : 0 < w) (hG : 0 ≤ G) (hGc : G < gCrit lam β ζ w) :
    LinearSystems.IsHurwitz (jac (forcedParams lam γ₀ γ₁ α β ζ G w) (restPoint β G w)) := by
  rw [show restPoint β G w = !₂[0, 0, G * w / β] from rfl]
  set p := forcedParams lam γ₀ γ₁ α β ζ G w
  have hr : 0 ≤ √2 * (G * w / β) := by positivity
  have hm : ζ < mpar lam (√2 * (G * w / β)) :=
    zeta_lt_mpar_of_lt_tauIgn hlam hlow hhigh hr ((r0_lt_tauIgn_iff hβ hw).mpr hGc)
  have hΓ : 0 < γ₀ + γ₁ * (√2 * (G * w / β)) := by positivity
  have e2 : charCoeff₂ (jac p !₂[0, 0, G * w / β]) = γ₀ + γ₁ * (√2 * (G * w / β)) + β := by
    rw [(charCoeffs_jac_equilibrium p 0 (G * w / β)).1]; simp [p, forcedParams]
  have e1 : charCoeff₁ (jac p !₂[0, 0, G * w / β]) =
      (γ₀ + γ₁ * (√2 * (G * w / β))) * β + (mpar lam (√2 * (G * w / β)) - ζ) := by
    rw [(charCoeffs_jac_equilibrium p 0 (G * w / β)).2.1]; simp [p, forcedParams]
  have e0 : charCoeff₀ (jac p !₂[0, 0, G * w / β]) = β * (mpar lam (√2 * (G * w / β)) - ζ) := by
    rw [(charCoeffs_jac_equilibrium p 0 (G * w / β)).2.2]; simp [p, forcedParams]
  exact isHurwitz_fin_three_of_routhHurwitz _ (by rw [e2]; linarith) (by rw [e0]; nlinarith)
    (by rw [e0, e2, e1]; nlinarith [mul_pos hΓ hβ, mul_pos (mul_pos hΓ hΓ) hβ,
      mul_pos hΓ (sub_pos.mpr hm), mul_pos (mul_pos hΓ hβ) hβ])

/-- **Spectre du repos de D au-dessus du seuil.** Pour `G > g_c⁰`, la jacobienne du système
forcé de D au repos a une valeur propre réelle strictement positive (contenu spectral de
`unstable_rest_of_gc_lt`, D2). -/
theorem hasEigenvalueRePos_jac_restPoint {lam γ₀ γ₁ α β ζ w G : ℝ} (hlam : 0 ≤ lam)
    (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hβ : 0 < β) (hw : 0 < w)
    (hGc : gCrit lam β ζ w < G) :
    HasEigenvalueRePos (jac (forcedParams lam γ₀ γ₁ α β ζ G w) (restPoint β G w)) := by
  rw [show restPoint β G w = !₂[0, 0, G * w / β] from rfl]
  set p := forcedParams lam γ₀ γ₁ α β ζ G w
  have hm : mpar lam (√2 * (G * w / β)) < ζ :=
    mpar_lt_zeta_of_tauIgn_lt hlam hlow hhigh ((tauIgn_lt_r0_iff hβ hw).mpr hGc)
  have e0 : charCoeff₀ (jac p !₂[0, 0, G * w / β]) = β * (mpar lam (√2 * (G * w / β)) - ζ) := by
    rw [(charCoeffs_jac_equilibrium p 0 (G * w / β)).2.2]; simp [p, forcedParams]
  exact exists_eigenpair_re_pos_fin_three_of_charCoeff₀_neg _ (by rw [e0]; nlinarith)

/-! ## Différentiabilité au repos couplé, y compris pour `g = 0` -/

/-- Pour `g = 0`, le repos couplé est `(1, 0, 0, 0)`. -/
theorem coupledRest_zero (hP : P.Hyp) : P.coupledRest β 0 = !₂[1, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [coupledRest, qInf_zero hP, gEffInf]

/-- **Jacobienne au repos couplé.** Pour tout `g ≥ 0`, le champ couplé est
Fréchet-différentiable au repos couplé, de jacobienne
`coupledJac g (jac (forcedParams … (g_eff^∞(g)) w) (restPoint β (g_eff^∞(g)) w))`.
* Pour `g > 0`, la trace au repos est `> 0` et le champ y est lisse au voisinage.
* Pour `g = 0`, le repos est `(1, 0, 0, 0)` : la trace est nulle et le champ n'est `C¹` sur aucun
  voisinage ; on utilise la différentiabilité ponctuelle `hasFDerivAt_field_zero`. -/
theorem hasFDerivAt_coupledField_coupledRest (hP : P.Hyp) (hlam : 0 ≤ lam) (hβ : 0 < β)
    {g : ℝ} (hg : 0 ≤ g) :
    HasFDerivAt (P.coupledField lam γ₀ γ₁ α β ζ g)
      (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (P.coupledJac g
        (jac (forcedParams lam γ₀ γ₁ α β ζ (P.gEffInf g) P.w)
          (restPoint β (P.gEffInf g) P.w)))) (P.coupledRest β g) := by
  apply hasFDerivAt_coupledField
  rw [recv_coupledRest]
  rcases hg.eq_or_lt with rfl | hgpos
  · have h0 : restPoint β (P.gEffInf 0) P.w = 0 := by
      ext k; fin_cases k <;> simp [restPoint, gEffInf]
    rw [h0]
    have h := hasFDerivAt_field_zero
      (forcedParams lam γ₀ γ₁ α β ζ (0 * P.coupledRest β 0 0) P.w) hlam
    convert h using 2
    rw [jac_zero, jac_zero]
    rfl
  · have hθ : 0 < (restPoint β (P.gEffInf g) P.w) 2 := by
      have := gEffInf_nonneg hP hg
      have hq := qInf_pos hP hg
      simp only [restPoint, gEffInf]
      have := hP.w_pos
      simpa using (by positivity : 0 < g * P.qInf g * P.w / β)
    exact hasFDerivAt_field_of_pos _ hlam hθ

/-! ## Transport dynamique de `g_c` -/

/-- **Stabilité du repos couplé sous le seuil effectif.** Sous les hypothèses exactes de
`locallyExponentiallyStable_rest_of_lt_gc` (D2), où `g` est remplacé par `g_eff^∞(g)` : si
`0 ≤ g` et `g_eff^∞(g) < g_c⁰`, le repos couplé est localement exponentiellement stable pour la
dynamique non linéaire complète `(q, x, v, θ)`. Le cas `g = 0` est inclus. -/
theorem locallyExponentiallyStable_coupledRest (hP : P.Hyp) {Y : Type*}
    {sys : ContinuousSystem ℝ⁴ Unit Y} {g : ℝ}
    (hF : ∀ t Z, sys.F t Z () = P.coupledField lam γ₀ γ₁ α β ζ g Z)
    (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hγ₀ : 0 < γ₀) (hγ₁ : 0 ≤ γ₁)
    (hβ : 0 < β) (hg : 0 ≤ g) (hgc : P.gEffInf g < gCrit lam β ζ P.w) :
    sys.LocallyExponentiallyStable (P.coupledRest β g) :=
  locallyExponentiallyStable_of_hasFDerivAt_of_isHurwitz hF _
    (P.hasFDerivAt_coupledField_coupledRest lam γ₀ γ₁ α β ζ hP hlam hβ hg)
    (P.coupledField_coupledRest lam γ₀ γ₁ α β ζ hP hg hβ)
    ((P.isHurwitz_coupledJac_iff hP hg _).2
      (isHurwitz_jac_restPoint hlam hlow hhigh hγ₀ hγ₁ hβ hP.w_pos (gEffInf_nonneg hP hg) hgc))

/-- Sur la boule de rayon `θ₀ > 0` centrée en un point de trace `θ₀`, la trace reste `≥ 0`. -/
private lemma coord3_nonneg_of_mem_ball {Z₀ Y : ℝ⁴} (hY : Y ∈ Metric.ball Z₀ (Z₀ 3)) :
    0 ≤ Y 3 := by
  rw [Metric.mem_ball, dist_eq_norm] at hY
  have h := PiLp.norm_apply_le (Y - Z₀) 3
  rw [Real.norm_eq_abs] at h
  have := (abs_le.mp (h.trans hY.le)).1
  simp only [PiLp.sub_apply] at this
  linarith

/-- **Instabilité du repos couplé au-dessus du seuil effectif.** Sous les hypothèses exactes de
`unstable_rest_of_gc_lt` (D2), où `g` est remplacé par `g_eff^∞(g)` : si `0 ≤ g` et
`g_c⁰ < g_eff^∞(g)`, le repos couplé est instable. -/
theorem unstable_coupledRest (hP : P.Hyp) {Y : Type*} {sys : ContinuousSystem ℝ⁴ Unit Y}
    {g : ℝ} (hF : ∀ t Z, sys.F t Z () = P.coupledField lam γ₀ γ₁ α β ζ g Z)
    (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hβ : 0 < β) (hg : 0 ≤ g)
    (hgc : gCrit lam β ζ P.w < P.gEffInf g) :
    sys.Unstable (P.coupledRest β g) := by
  have hw := hP.w_pos
  have hθ : 0 < P.coupledRest β g 3 := by
    have hE : 0 < P.gEffInf g := (gCrit_pos hlam hlow hhigh hβ hw).trans hgc
    simp only [coupledRest]
    simpa using (by positivity : 0 < P.gEffInf g * P.w / β)
  -- le champ couplé coïncide avec un champ lisse sur la boule `B(repos, θ₀)`
  set p₀ := forcedParams lam γ₀ γ₁ α β ζ 0 P.w
  have hsmooth : ContDiff ℝ 1 (fun Y : ℝ⁴ =>
      (!₂[P.ρ - P.aR g * Y 0, fieldPlus p₀ (recv Y) 0, fieldPlus p₀ (recv Y) 1,
        fieldPlus p₀ (recv Y) 2 + g * Y 0 * P.w] : ℝ⁴)) := by
    have hplus : ContDiff ℝ 1 (fun Y : ℝ⁴ => fieldPlus p₀ (recv Y)) :=
      (contDiff_fieldPlus p₀ hlam).comp recv.contDiff
    have hk : ∀ k : Fin 3, ContDiff ℝ 1 (fun Y : ℝ⁴ => fieldPlus p₀ (recv Y) k) := fun k =>
      (EuclideanSpace.proj k : ℝ³ →L[ℝ] ℝ).contDiff.comp hplus
    have h0 : ContDiff ℝ 1 (fun Y : ℝ⁴ => Y 0) :=
      (EuclideanSpace.proj (0 : Fin 4) : ℝ⁴ →L[ℝ] ℝ).contDiff
    rw [contDiff_piLp]
    intro i
    fin_cases i
    · exact contDiff_const.sub (contDiff_const.mul h0)
    · exact hk 0
    · exact hk 1
    · exact (hk 2).add ((contDiff_const.mul h0).mul contDiff_const)
  have hcd : ContDiffOn ℝ 1 (P.coupledField lam γ₀ γ₁ α β ζ g)
      (Metric.ball (P.coupledRest β g) (P.coupledRest β g 3)) := by
    refine hsmooth.contDiffOn.congr fun Y hY => ?_
    have h3 : 0 ≤ (recv Y) 2 := coord3_nonneg_of_mem_ball hY
    rw [coupledField_eq']
    beta_reduce
    rw [field_eq_fieldPlus _ h3]
  have hA := (P.hasEigenvalueRePos_coupledJac_iff hP hg _).2
    (hasEigenvalueRePos_jac_restPoint (γ₀ := γ₀) (γ₁ := γ₁) (α := α) hlam hlow hhigh hβ hw hgc)
  exact unstable_of_contDiffOn_ball_of_hasEigenvalueRePos hF _ hθ hcd
    (P.coupledField_coupledRest lam γ₀ γ₁ α β ζ hP hg hβ)
    (P.hasFDerivAt_coupledField_coupledRest lam γ₀ γ₁ α β ζ hP hlam hβ hg).fderiv hA

/-! ## Corollaires en fonction du seuil transporté -/

/-- **Cas accessible, sous le seuil transporté.** Si `g_c⁰ < ρ/(η w)` et
`0 ≤ g < g_c^{R1} = ρ g_c⁰ / (ρ - η w g_c⁰)`, le repos couplé est localement exponentiellement
stable. -/
theorem locallyExponentiallyStable_coupledRest_of_lt_transported (hP : P.Hyp) {Y : Type*}
    {sys : ContinuousSystem ℝ⁴ Unit Y} {g : ℝ}
    (hF : ∀ t Z, sys.F t Z () = P.coupledField lam γ₀ γ₁ α β ζ g Z)
    (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hγ₀ : 0 < γ₀) (hγ₁ : 0 ≤ γ₁)
    (hβ : 0 < β) (hc : gCrit lam β ζ P.w < P.cap) (hg : 0 ≤ g)
    (hgT : g < P.transported (gCrit lam β ζ P.w)) :
    sys.LocallyExponentiallyStable (P.coupledRest β g) :=
  P.locallyExponentiallyStable_coupledRest lam γ₀ γ₁ α β ζ hP hF hlam hlow hhigh hγ₀ hγ₁ hβ hg
    ((gEffInf_lt_iff_lt_transported hP (gCrit_pos hlam hlow hhigh hβ hP.w_pos) hc hg).2 hgT)

/-- **Cas accessible, au-dessus du seuil transporté.** Si `g_c⁰ < ρ/(η w)` et `g > g_c^{R1}`, le
repos couplé est instable. -/
theorem unstable_coupledRest_of_transported_lt (hP : P.Hyp) {Y : Type*}
    {sys : ContinuousSystem ℝ⁴ Unit Y} {g : ℝ}
    (hF : ∀ t Z, sys.F t Z () = P.coupledField lam γ₀ γ₁ α β ζ g Z)
    (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hβ : 0 < β)
    (hc : gCrit lam β ζ P.w < P.cap) (hgT : P.transported (gCrit lam β ζ P.w) < g) :
    sys.Unstable (P.coupledRest β g) := by
  have hgc := gCrit_pos hlam hlow hhigh hβ hP.w_pos
  have hg : 0 ≤ g := (transported_pos hP hgc hc).le.trans hgT.le
  have hle : gCrit lam β ζ P.w ≤ P.gEffInf g :=
    not_lt.1 fun h => absurd ((gEffInf_lt_iff_lt_transported hP hgc hc hg).1 h) (not_lt.2 hgT.le)
  have hne : P.gEffInf g ≠ gCrit lam β ζ P.w := fun h =>
    hgT.ne' ((gEffInf_eq_iff_eq_transported hP hgc hc hg).1 h)
  exact P.unstable_coupledRest lam γ₀ γ₁ α β ζ hP hF hlam hlow hhigh hβ hg
    (lt_of_le_of_ne hle hne.symm)

/-- **Cas protégé.** Si `ρ/(η w) ≤ g_c⁰`, le repos couplé est localement exponentiellement
stable pour **tout** `g ≥ 0`. -/
theorem locallyExponentiallyStable_coupledRest_of_cap_le (hP : P.Hyp) {Y : Type*}
    {sys : ContinuousSystem ℝ⁴ Unit Y} {g : ℝ}
    (hF : ∀ t Z, sys.F t Z () = P.coupledField lam γ₀ γ₁ α β ζ g Z)
    (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hγ₀ : 0 < γ₀) (hγ₁ : 0 ≤ γ₁)
    (hβ : 0 < β) (hc : P.cap ≤ gCrit lam β ζ P.w) (hg : 0 ≤ g) :
    sys.LocallyExponentiallyStable (P.coupledRest β g) :=
  P.locallyExponentiallyStable_coupledRest lam γ₀ γ₁ α β ζ hP hF hlam hlow hhigh hγ₀ hγ₁ hβ hg
    (gEffInf_lt_of_cap_le hP hc hg)

/-- **Cas `g = 0`.** Sans exposition, le repos couplé `(1, 0, 0, 0)` est localement
exponentiellement stable, sous les hypothèses de D2. -/
theorem locallyExponentiallyStable_coupledRest_zero (hP : P.Hyp) {Y : Type*}
    {sys : ContinuousSystem ℝ⁴ Unit Y}
    (hF : ∀ t Z, sys.F t Z () = P.coupledField lam γ₀ γ₁ α β ζ 0 Z)
    (hlam : 0 ≤ lam) (hlow : 1 < ζ * (1 + lam)) (hhigh : ζ < 1) (hγ₀ : 0 < γ₀) (hγ₁ : 0 ≤ γ₁)
    (hβ : 0 < β) :
    sys.LocallyExponentiallyStable (!₂[1, 0, 0, 0] : ℝ⁴) := by
  rw [← P.coupledRest_zero β hP]
  refine P.locallyExponentiallyStable_coupledRest lam γ₀ γ₁ α β ζ hP hF hlam hlow hhigh hγ₀ hγ₁
    hβ le_rfl ?_
  simpa [gEffInf] using gCrit_pos hlam hlow hhigh hβ hP.w_pos

/-! ## Transport spectral de la condition de Hopf -/

/-- **Jacobienne en un point de trace positive.** En tout `Z` avec `θ > 0` (par exemple un
équilibre de la branche résistante), le champ couplé est Fréchet-différentiable, de jacobienne
`coupledJac g (jac (forcedParams … (g_eff^∞(g)) w) (x, v, θ))`. La jacobienne de D ne dépend pas
du forçage (`jac_forcedParams`). -/
theorem hasFDerivAt_coupledField_of_pos (hlam : 0 ≤ lam) (g : ℝ) {Z : ℝ⁴} (hθ : 0 < Z 3) :
    HasFDerivAt (P.coupledField lam γ₀ γ₁ α β ζ g)
      (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
        (P.coupledJac g (jac (forcedParams lam γ₀ γ₁ α β ζ (P.gEffInf g) P.w) (recv Z)))) Z :=
  P.hasFDerivAt_coupledField lam γ₀ γ₁ α β ζ g (hasFDerivAt_field_of_pos _ hlam hθ)

/-- **Transport spectral de Hopf.** Soit `J` une jacobienne `3 × 3` du receveur vérifiant la
condition spectrale de Hopf de D (`c₂ c₁ = c₀`, `c₁ > 0`, `hopf_spectral_condition`). Alors
les valeurs propres de la jacobienne couplée sont **exactement** `-a_R(g)`, `-c₂` et `±i√c₁`.
La paire imaginaire est conservée ; le mode `q` ajoute la seule valeur propre réelle
`-a_R(g) < 0`.

Appliqué en un équilibre couplé `(q∞(g), z)` avec `J = jac(z)`, où `z` est un équilibre de D
au couplage `g_eff^∞(g)` (`coupledField_eq_zero_iff`), c'est le transport de la **seule**
condition spectrale. Ce n'est pas un théorème de bifurcation : ni transversalité, ni
coefficient de Lyapunov, ni orbite périodique, ni stabilité d'orbite. -/
theorem hopf_spectral_coupledJac (g : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (hb : charCoeff₂ J * charCoeff₁ J = charCoeff₀ J) (h₁ : 0 < charCoeff₁ J) (μ : ℂ) :
    (∃ v : Fin 4 → ℂ, v ≠ 0 ∧ (P.coupledJac g J).complexify *ᵥ v = μ • v) ↔
      μ = -(P.aR g : ℂ) ∨ μ = -charCoeff₂ J ∨ μ = (√(charCoeff₁ J) : ℝ) * Complex.I ∨
        μ = -((√(charCoeff₁ J) : ℝ) * Complex.I) := by
  rw [eigen_coupledJac_iff, hopf_spectral_condition J hb h₁ μ]

/-- **Transport spectral de Hopf en un équilibre couplé.** Soit `Z` un équilibre du système
couplé, de trace `θ > 0`. Alors :
1. `(x, v, θ)` est un équilibre du système forcé de D au couplage effectif `g_eff^∞(g)`, et
   `q = q∞(g)` ;
2. le champ couplé est Fréchet-différentiable en `Z`, de jacobienne `coupledJac g J`, où `J` est
   la jacobienne de D en cet équilibre ;
3. si `J` vérifie la condition spectrale de Hopf, les valeurs propres de la jacobienne couplée
   sont exactement `-a_R(g)`, `-c₂` et `±i√c₁`. -/
theorem hopf_spectral_coupled_equilibrium (hP : P.Hyp) (hlam : 0 ≤ lam) {g : ℝ} (hg : 0 ≤ g)
    {Z : ℝ⁴} (hZ : P.coupledField lam γ₀ γ₁ α β ζ g Z = 0) (hθ : 0 < Z 3) :
    let J := jac (forcedParams lam γ₀ γ₁ α β ζ (P.gEffInf g) P.w) (recv Z)
    (Z 0 = P.qInf g ∧
      AnnexC.field (forcedParams lam γ₀ γ₁ α β ζ (P.gEffInf g) P.w) (recv Z) = 0) ∧
    HasFDerivAt (P.coupledField lam γ₀ γ₁ α β ζ g)
      (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (P.coupledJac g J)) Z ∧
    (charCoeff₂ J * charCoeff₁ J = charCoeff₀ J → 0 < charCoeff₁ J → ∀ μ : ℂ,
      ((∃ v : Fin 4 → ℂ, v ≠ 0 ∧ (P.coupledJac g J).complexify *ᵥ v = μ • v) ↔
        μ = -(P.aR g : ℂ) ∨ μ = -charCoeff₂ J ∨ μ = (√(charCoeff₁ J) : ℝ) * Complex.I ∨
          μ = -((√(charCoeff₁ J) : ℝ) * Complex.I))) :=
  ⟨(P.coupledField_eq_zero_iff lam γ₀ γ₁ α β ζ hP hg Z).1 hZ,
    P.hasFDerivAt_coupledField_of_pos lam γ₀ γ₁ α β ζ hlam g hθ,
    fun hb h₁ μ => P.hopf_spectral_coupledJac g _ hb h₁ μ⟩

end R1Params

end IWS.AnnexE
