import IWS.AnnexC.GlobalExtinction
import IWS.Analysis.SymmetricSpectrum

/-!
# Annexe C, C-F8 : réduction modale du flot linéarisé à graphe figé

Annexe C, § « Portée pour le réseau complet ». À graphe **figé**, la stabilité transverse d'un
état homogène se lit mode par mode, sur les vecteurs propres de `Ã`.

## Résultats

* `hasDerivAt_nodeStruct_modal` (**réduction modale**) : en un état homogène
  `x* = (h*, 0, θ*, p)`, le long d'une direction `φ ⊗ (ξ, η, χ)` avec `Ãφ = ρφ`, la dérivée de
  la partie structurelle du champ au nœud `i` vaut `φᵢ · J(ρ)(ξ, η, χ)`, où
  `J(ρ)(ξ, η, χ) = (η, -Γ* η - M* ξ - D* χ + ζρ S* ξ, αρ S* ξ - β χ)` (`modalBlock`), avec
  `S* = diag(sech² h*ₖ)` (`sechSq`) et `D* χ = DM(θ*)[χ] h*` (`Dstar`).
* `transpose_degSqrt_mul_normalizedAdjacencyMatrix` : `Deg^{1/2} Ã Deg^{-1/2}` est symétrique,
  et `im_eq_zero_of_eigenpair_normalizedAdjacencyMatrix` en déduit que les modes `ρ` sont réels.

Le mode `ρ = 1` (`φ` constant) redonne la jacobienne homogène. Les modes `ρ ≠ 1` sont les
**modes transverses au réseau**, à ne pas confondre avec le bloc de désaccord interne `J₋` de
C4, qui compare les deux composantes internes d'un même état réduit.

## Périmètre

* **Flot continu, graphe fixé.** Il s'agit d'une dérivée directionnelle du champ de
  l'Annexe A, le graphe étant un paramètre. Rien n'est dit de la stabilité du système hybride
  avec recâblage : ni sensibilité des instants Kairos, ni matrices de saltation.
* La pression est exclue : `Ṗ` contient `‖Vᵢ‖`, qui n'est pas différentiable en `V = 0`, et
  `P` n'agit pas sur `(H, V, τ)` pendant le flot.
* Aucune hypothèse d'équilibre n'est requise, ni `θ* ≠ 0`. Le frottement `Γ(θ)V` en `V* = 0`
  est traité par `hasDerivAt_smul_of_continuousAt_of_eq_zero`, qui ne demande que la continuité
  de `Γ`.
* La décroissance numérique des modes transverses relève de `[PROP-NUM]` et n'est pas
  formalisée.
-/

open Set Filter Topology Real Asymptotics Matrix

namespace IWS.AnnexC

variable {N d : ℕ}

/-! ## Outils génériques -/

/-- Dérivée d'un produit `c(t) • g(t)` où `c` est seulement **continue** en `x` et `g` s'annule
en `x` : `(c • g)'(x) = c(x) • g'(x)`. Sert pour `Γ(θ) V` en `V = 0`, alors que
`θ ↦ Γ(θ) = γ₀ + γ₁‖θ‖` n'est pas différentiable en `θ = 0`. -/
theorem hasDerivAt_smul_of_continuousAt_of_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {c : ℝ → ℝ} {g : ℝ → F} {g' : F} {x : ℝ} (hc : ContinuousAt c x)
    (hg : HasDerivAt g g' x) (hg0 : g x = 0) :
    HasDerivAt (fun t => c t • g t) (c x • g') x := by
  rw [hasDerivAt_iff_isLittleO]
  have h1 : (fun t => c t - c x) =o[𝓝 x] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr hc.tendsto)
  have h2 : (fun t => g t - g x) =O[𝓝 x] fun t => t - x := hg.isBigO_sub
  have h3 : (fun t => (c t - c x) • (g t - g x)) =o[𝓝 x] fun t => t - x := by
    simpa using h1.smul_isBigO h2
  have h4 := (hasDerivAt_iff_isLittleO.mp hg).const_smul_left (c x)
  refine (h3.add h4).congr_left (fun t => ?_)
  simp only [Pi.smul_apply, hg0, sub_zero, smul_zero, smul_sub, sub_smul, smul_comm (c x) t g',
    smul_comm (c x) x g']
  abel

/-- Dérivée d'une fonction à valeurs dans `InternalVec d`, coordonnée par coordonnée. -/
theorem hasDerivAt_internalVec {f : ℝ → InternalVec d} {f' : InternalVec d} {x : ℝ}
    (h : ∀ k, HasDerivAt (fun t => f t k) (f' k) x) : HasDerivAt f f' x := by
  have hpi : HasDerivAt (fun t => (WithLp.ofLp (f t) : Fin d → ℝ)) (WithLp.ofLp f') x :=
    hasDerivAt_pi.2 h
  have := (EuclideanSpace.equiv (Fin d) ℝ).symm.hasFDerivAt.comp_hasDerivAt x hpi
  convert this using 1
  · funext t; simp
  · simp

/-! ## Les trois termes du champ le long d'une droite -/

/-- `sech²(h) ⊙ ξ`, c'est-à-dire `S* ξ` avec `S* = diag(sech² h*ₖ)`. -/
noncomputable def sechSq (h ξ : InternalVec d) : InternalVec d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun k => (1 - tanh (h k) ^ 2) * ξ k

/-- `D*(χ) = DM(θ*)[χ] h*`. -/
noncomputable def Dstar (lam : ℝ) (θ h χ : InternalVec d) : InternalVec d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (DMmat lam θ χ *ᵥ (⇑h : Fin d → ℝ))

theorem hasDerivAt_blockTanh_line (h ξ : InternalVec d) :
    HasDerivAt (fun t : ℝ => blockTanh (h + t • ξ)) (sechSq h ξ) 0 := by
  refine hasDerivAt_internalVec fun k => ?_
  have hl : HasDerivAt (fun t : ℝ => h k + t * ξ k) (ξ k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ξ k)).const_add (h k)
  have ht : HasDerivAt tanh (1 - tanh (h k) ^ 2) ((fun t : ℝ => h k + t * ξ k) 0) := by
    simpa using Real.hasDerivAt_tanh (h k)
  have hc := HasDerivAt.comp (h := fun t : ℝ => h k + t * ξ k) (h₂ := tanh) 0 ht hl
  have e1 : (fun t : ℝ => (blockTanh (h + t • ξ)) k) = tanh ∘ fun t => h k + t * ξ k :=
    funext fun t => by simp [blockTanh_apply]
  have e2 : (sechSq h ξ) k = (1 - tanh (h k) ^ 2) * ξ k := by simp [sechSq]
  rw [e1, e2]
  exact hc

theorem hasDerivAt_Mmat_apply_line (lam : ℝ) (hlam : 0 ≤ lam) (θ a h b : InternalVec d) :
    HasDerivAt (fun t : ℝ => Mmat_apply lam (θ + t • a) (h + t • b))
      (Dstar lam θ h a + Mmat_apply lam θ b) 0 := by
  refine hasDerivAt_internalVec fun k => ?_
  have hterm : ∀ j, HasDerivAt (fun t : ℝ => Mmat lam (θ + t • a) k j * (h + t • b) j)
      (DMmat lam θ a k j * h j + Mmat lam θ k j * b j) 0 := by
    intro j
    have hM := hasDerivAt_Mmat_entry_eq_DMmat lam θ a hlam k j
    have hy : HasDerivAt (fun t : ℝ => (h + t • b) j) (b j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b j)).const_add (h j)
    convert hM.fun_mul hy using 1
    simp
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
  simp only [Mmat_apply_apply]
  convert hsum using 1
  · funext t; simp [Matrix.mulVec, dotProduct]
  · simp [Dstar, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

lemma sechSq_smul (h ξ : InternalVec d) (c : ℝ) : sechSq h (c • ξ) = c • sechSq h ξ := by
  ext k; simp [sechSq]; ring

lemma DMmat_smul (lam : ℝ) (θ χ : InternalVec d) (c : ℝ) :
    DMmat lam θ (c • χ) = c • DMmat lam θ χ := by
  ext a b
  simp only [DMmat_apply, Matrix.smul_apply, smul_eq_mul, PiLp.smul_apply]
  rw [show ∑ k, θ k * (c * χ k) = c * ∑ k, θ k * χ k by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  ring

lemma Dstar_smul (lam : ℝ) (θ h χ : InternalVec d) (c : ℝ) :
    Dstar lam θ h (c • χ) = c • Dstar lam θ h χ := by
  ext k; simp [Dstar, DMmat_smul, Matrix.smul_mulVec]

lemma Mmat_apply_smul' (lam : ℝ) (θ y : InternalVec d) (c : ℝ) :
    Mmat_apply lam θ (c • y) = c • Mmat_apply lam θ y := by
  ext k; simp [Mmat_apply, Matrix.mulVec_smul]

/-! ## La réduction modale -/

/-- L'état homogène `(h*, 0, θ*, p)` du réseau. -/
def homState (N : ℕ) (h θ : InternalVec d) (p : ℝ) : StateVec N d :=
  (fun _ => h, fun _ => 0, fun _ => θ, fun _ => p)

/-- La direction modale `φ ⊗ (ξ, η, χ)`, sans composante de pression. -/
def modalDir (φ : Fin N → ℝ) (ξ η χ : InternalVec d) : StateVec N d :=
  (fun j => φ j • ξ, fun j => φ j • η, fun j => φ j • χ, 0)

/-- La partie structurelle `(Hᵢ, Vᵢ, τᵢ)` d'un état du réseau au nœud `i`. -/
def nodeStruct (w : StateVec N d) (i : Fin N) : StructState d := (w.1 i, w.2.1 i, w.2.2.1 i)

/-- **Le bloc modal `J(ρ)`** de l'Annexe C (§ « Portée pour le réseau complet ») :
`(ξ, η, χ) ↦ (η, -Γ* η - M* ξ - D* χ + ζ ρ S* ξ, α ρ S* ξ - β χ)`. -/
noncomputable def modalBlock (lam γ₀ γ₁ α β ζ ρ : ℝ) (h θ : InternalVec d) (w : StructState d) :
    StructState d :=
  (w.2.1,
    -(Gamma γ₀ γ₁ θ) • w.2.1 - Mmat_apply lam θ w.1 - Dstar lam θ h w.2.2
      + (ζ * ρ) • sechSq h w.1,
    (α * ρ) • sechSq h w.1 - β • w.2.2)

private lemma matMul_modal (G : Graph N) (φ : Fin N → ℝ) (ρ : ℝ)
    (hφ : ∀ i, ∑ j, normalizedAdjacencyMatrix G i j * φ j = ρ * φ i) (h ξ : InternalVec d)
    (t : ℝ) (i : Fin N) :
    matMul (normalizedAdjacencyMatrix G) ((fun _ => h) + t • fun j => φ j • ξ) i =
      h + t • ((ρ * φ i) • ξ) := by
  have hf : ((fun _ => h) + t • fun j => φ j • ξ) = fun j => h + t • (φ j • ξ) := by
    funext j; simp
  rw [hf]
  have h1 := matMul_normalizedAdjacencyMatrix_const G h i
  unfold matMul at h1 ⊢
  simp only [smul_add, Finset.sum_add_distrib, h1, smul_smul]
  congr 1
  rw [← Finset.sum_smul, ← hφ i, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Réduction modale du flot linéarisé à graphe figé** (Annexe C, § « Portée pour le réseau
complet »). Soit `φ` un vecteur propre de `Ã`, `Ãφ = ρφ`, et soit l'état homogène
`x* = (h*, 0, θ*, p)`. Le long de la direction modale `δ = φ ⊗ (ξ, η, χ)`, la dérivée en `t = 0`
de la partie structurelle au nœud `i` du champ (sans entrée) est

  `φᵢ · J(ρ)(ξ, η, χ)`.

Les sous-espaces modaux sont donc préservés par la linéarisation, qui y agit par `J(ρ)`. Le
mode `ρ = 1` (`φ` constant) est le mode homogène. Les modes `ρ ≠ 1` sont les modes
transverses au réseau.

**Périmètre.** C'est une dérivée **directionnelle** du **flot continu** à graphe **fixé**. La
pression n'est pas incluse : `Ṗ` contient `‖Vᵢ‖`, non différentiable en `V = 0`, et `P`
n'agit pas sur `(H, V, τ)` pendant le flot. On ne dit rien de la stabilité du système hybride
avec recâblage : ni sensibilité des instants Kairos, ni matrices de saltation. Aucune
hypothèse d'équilibre n'est requise, ni `θ* ≠ 0` : le frottement `Γ(θ)V` est traité par
`hasDerivAt_smul_of_continuousAt_of_eq_zero`, puisque `V* = 0`. -/
theorem hasDerivAt_nodeStruct_modal (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 s : ℝ) (hlam : 0 ≤ lam)
    (h θ : InternalVec d) (p : ℝ) (φ : Fin N → ℝ) (ρ : ℝ)
    (hφ : ∀ i, ∑ j, normalizedAdjacencyMatrix G i j * φ j = ρ * φ i)
    (ξ η χ : InternalVec d) (i : Fin N) :
    HasDerivAt (fun t : ℝ => nodeStruct (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
        kappa3 (fun _ _ => 0) s (homState N h θ p + t • modalDir φ ξ η χ)) i)
      (φ i • modalBlock lam gamma0 gamma1 alpha beta zeta ρ h θ (ξ, η, χ)) 0 := by
  set a := φ i • χ
  set b := φ i • ξ
  set c := φ i • η
  set e := (ρ * φ i) • ξ
  have hline : (fun t : ℝ => nodeStruct (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
        kappa3 (fun _ _ => 0) s (homState N h θ p + t • modalDir φ ξ η χ)) i) =
      fun t : ℝ => (t • c,
        -(Gamma gamma0 gamma1 (θ + t • a)) • (t • c) - Mmat_apply lam (θ + t • a) (h + t • b)
          + zeta • blockTanh (h + t • e),
        alpha • blockTanh (h + t • e) - beta • (θ + t • a)) := by
    funext t
    have hm := matMul_modal G φ ρ hφ h ξ t i
    simp only [nodeStruct, F_A_bundle, F_A_H_fn, F_A_V_fn, F_A_tau_fn, F_A_H, F_A_V, F_A_tau,
      stateVecToContinuousState, homState, modalDir, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, zero_add, add_zero]
    rw [hm]
  rw [hline]
  -- les dérivées des trois composantes
  have hlin : ∀ v : InternalVec d, HasDerivAt (fun t : ℝ => t • v) v 0 := fun v => by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hΓc : ContinuousAt (fun t : ℝ => Gamma gamma0 gamma1 (θ + t • a)) 0 := by
    unfold Gamma
    exact (continuous_const.add (continuous_const.mul
      ((continuous_const.add (continuous_id.smul continuous_const)).norm))).continuousAt
  have hΓ := hasDerivAt_smul_of_continuousAt_of_eq_zero hΓc (hlin c) (by simp)
  have hM := hasDerivAt_Mmat_apply_line lam hlam θ a h b
  have hT := hasDerivAt_blockTanh_line h e
  have hθ : HasDerivAt (fun t : ℝ => θ + t • a) a 0 := by simpa using (hlin a).const_add θ
  have hV := (hΓ.neg.sub hM).add (hT.const_smul zeta)
  have hτ := (hT.const_smul alpha).sub (hθ.const_smul beta)
  have hall := (hlin c).prodMk (hV.prodMk hτ)
  convert hall using 1
  · funext t; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, neg_smul]
  · simp only [modalBlock, Prod.smul_mk, a, b, c, e, sechSq_smul, Dstar_smul, Mmat_apply_smul',
      zero_smul, add_zero]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only
      module
    · simp only
      module

/-! ## Les valeurs propres de `Ã` sont réelles -/

/-- `Deg(A + I)^{1/2}`. -/
noncomputable def degSqrt (G : Graph N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i => √(rowSums (adjPlusIdentity G) i)

/-- `Deg(A + I)^{-1/2}`. -/
noncomputable def degSqrtInv (G : Graph N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i => (√(rowSums (adjPlusIdentity G) i))⁻¹

lemma degSqrt_mul_degSqrtInv (G : Graph N) : degSqrt G * degSqrtInv G = 1 := by
  rw [degSqrt, degSqrtInv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (rowSums_adjPlusIdentity_pos G i)).ne'

/-- **`Ã` est semblable à une matrice symétrique** (Annexe C, § « Portée pour le réseau
complet ») : `Deg^{1/2} Ã Deg^{-1/2} = Deg^{-1/2} (A + I) Deg^{-1/2}`, qui est symétrique
puisque le graphe est non orienté. -/
theorem transpose_degSqrt_mul_normalizedAdjacencyMatrix (G : Graph N) :
    (degSqrt G * normalizedAdjacencyMatrix G * degSqrtInv G)ᵀ =
      degSqrt G * normalizedAdjacencyMatrix G * degSqrtInv G := by
  have hentry : ∀ i j, (degSqrt G * normalizedAdjacencyMatrix G * degSqrtInv G) i j =
      adjPlusIdentity G i j /
        (√(rowSums (adjPlusIdentity G) i) * √(rowSums (adjPlusIdentity G) j)) := by
    intro i j
    have hi := rowSums_adjPlusIdentity_pos G i
    have hsi : √(rowSums (adjPlusIdentity G) i) ^ 2 = rowSums (adjPlusIdentity G) i :=
      Real.sq_sqrt hi.le
    have hsi0 : 0 < √(rowSums (adjPlusIdentity G) i) := Real.sqrt_pos.mpr hi
    have hsj0 : 0 < √(rowSums (adjPlusIdentity G) j) :=
      Real.sqrt_pos.mpr (rowSums_adjPlusIdentity_pos G j)
    simp only [degSqrt, degSqrtInv, normalizedAdjacencyMatrix, inverseDegMatrix,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    field_simp
    rw [hsi]
  have hsymm : ∀ i j, adjPlusIdentity G i j = adjPlusIdentity G j i := by
    intro i j
    simp only [adjPlusIdentity, adjacencyMatrix, Matrix.add_apply, Matrix.one_apply]
    rw [G.adj_comm i j]
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  ext i j
  rw [Matrix.transpose_apply, hentry, hentry, hsymm, mul_comm]

/-- **Les valeurs propres de `Ã` sont réelles.** Toute valeur propre complexe de la matrice
relationnelle normalisée est réelle : les modes `ρ` de la réduction modale sont réels. -/
theorem im_eq_zero_of_eigenpair_normalizedAdjacencyMatrix (G : Graph N) {μ : ℂ}
    {v : Fin N → ℂ} (hv : v ≠ 0)
    (heig : (normalizedAdjacencyMatrix G).complexify *ᵥ v = μ • v) : μ.im = 0 :=
  im_eq_zero_of_eigenpair_of_conj_symm (degSqrt_mul_degSqrtInv G)
    (transpose_degSqrt_mul_normalizedAdjacencyMatrix G) hv heig

end IWS.AnnexC
