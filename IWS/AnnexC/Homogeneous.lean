import IWS.Core.Hybrid.GlobalFlow
import IWS.Core.NonExplosion.FiniteHorizonExistence

/-!
# Annexe C, C1a : invariance de `Δ` le long du flot

`Δ` est l'ensemble des états homogènes, où `Hᵢ = h`, `Vᵢ = v`, `τᵢ = θ` et `Pᵢ = p` pour
tout nœud `i`.

**Idée directrice.** Le système réduit sur `Δ` est *exactement* le réseau de l'Annexe A à un
seul nœud (`N = 1`, graphe vide). En effet, la matrice relationnelle normalisée `Ã` est
stochastique par lignes, donc `(Ã (h, …, h))ᵢ = h` quel que soit le graphe. Le plongement
diagonal `ι_Δ : StateVec 1 d → StateVec N d` entrelace alors les deux champs :

  `F_A(G, t, ι_Δ w) = ι_Δ (F_A(⊥, t, w))`   (`F_A_bundle_liftΔ`).

On en déduit l'invariance par un argument d'existence et d'unicité, tous deux déjà démontrés
dans l'Annexe A :
1. `exists_caratheodorySolutionOn_finite_horizon`, appliqué au réseau à un nœud, donne une
   solution réduite `w` ;
2. `ι_Δ ∘ w` est alors une solution du réseau complet (`isCaratheodorySolutionOn_liftΔ`) ;
3. `eqOn_of_caratheodorySolutionOn_finite_horizon` identifie toute solution du réseau issue
   de `Δ` à `ι_Δ ∘ w`.

Ce n'est donc pas un simple constat que les dérivées coïncident à un instant donné : la
trajectoire homogène est construite, puis identifiée par unicité.

L'hypothèse essentielle est une **entrée uniforme**, `uᵢ(t) = u(t)` pour tout `i`. La
conclusion vaut pour **tout graphe** : elle ne dépend que de la stochasticité par lignes de `Ã`
(Proposition `prop:C-invariance-flot-delta`).
-/

open Set MeasureTheory

namespace IWS.AnnexC

variable {N d : ℕ}

/-- Le graphe à un seul nœud (sans arête). -/
abbrev graph₁ : Graph 1 := ⊥

/-! ## Le plongement diagonal `ι_Δ` -/

/-- Le plongement diagonal `ι_Δ(h, v, θ, p) = ((h)ᵢ, (v)ᵢ, (θ)ᵢ, (p)ᵢ)`. -/
def liftΔ (N : ℕ) (w : StateVec 1 d) : StateVec N d :=
  (fun _ => w.1 0, fun _ => w.2.1 0, fun _ => w.2.2.1 0, fun _ => w.2.2.2 0)

/-- La projection sur le nœud `0`, inverse à gauche de `ι_Δ`. -/
def projΔ [NeZero N] (x : StateVec N d) : StateVec 1 d :=
  (fun _ => x.1 0, fun _ => x.2.1 0, fun _ => x.2.2.1 0, fun _ => x.2.2.2 0)

/-- `x` est homogène : `x ∈ Δ`. -/
def InDelta (x : StateVec N d) : Prop := ∃ w : StateVec 1 d, x = liftΔ N w

lemma projΔ_liftΔ [NeZero N] (w : StateVec 1 d) : projΔ (liftΔ N w) = w := by
  obtain ⟨a, b, c, e⟩ := w
  simp only [projΔ, liftΔ, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

/-- `ι_Δ` comme application linéaire. -/
def liftΔₗ (N : ℕ) : StateVec 1 d →ₗ[ℝ] StateVec N d where
  toFun := liftΔ N
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `projΔ` comme application linéaire. -/
def projΔₗ [NeZero N] : StateVec N d →ₗ[ℝ] StateVec 1 d where
  toFun := projΔ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `ι_Δ` est continue, car linéaire en dimension finie. -/
noncomputable def liftΔL (N : ℕ) : StateVec 1 d →L[ℝ] StateVec N d :=
  LinearMap.toContinuousLinearMap (liftΔₗ N)

/-- `projΔ` est continue. -/
noncomputable def projΔL [NeZero N] : StateVec N d →L[ℝ] StateVec 1 d :=
  LinearMap.toContinuousLinearMap projΔₗ

@[simp] lemma liftΔL_apply (w : StateVec 1 d) : liftΔL N w = liftΔ N w := rfl

/-- Une application linéaire continue qui admet un inverse à gauche commute avec l'intégrale,
**sans hypothèse d'intégrabilité**. Si `f` n'est pas intégrable, `L ∘ f` ne l'est pas non plus,
et les deux intégrales sont nulles. -/
lemma intervalIntegral_comp_of_leftInverse {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (π : F →L[ℝ] E) (hπ : ∀ x, π (L x) = x) (f : ℝ → E) (a b : ℝ) :
    ∫ t in a..b, L (f t) = L (∫ t in a..b, f t) := by
  by_cases hf : IntervalIntegrable f volume a b
  · exact L.intervalIntegral_comp_comm hf
  · have hLf : ¬ IntervalIntegrable (fun t => L (f t)) volume a b := by
      intro hLf
      apply hf
      have h := intervalIntegrable_iff.mpr (π.integrable_comp (intervalIntegrable_iff.mp hLf))
      simpa [hπ] using h
    rw [intervalIntegral.integral_undef hf, intervalIntegral.integral_undef hLf, map_zero]

/-! ## Compatibilité des champs -/

/-- **Stochasticité par lignes.** `Ã` fixe les vecteurs constants : `(Ã (h, …, h))ᵢ = h`, pour
tout graphe. -/
lemma matMul_normalizedAdjacencyMatrix_const (G : Graph N) (h : InternalVec d) (i : Fin N) :
    matMul (normalizedAdjacencyMatrix G) (fun _ => h) i = h := by
  unfold matMul
  rw [← Finset.sum_smul, (Matrix.mem_rowStochastic_iff_sum.mp
    (normalizedAdjacencyMatrix_rowStochastic G)).2 i, one_smul]

/-- L'entrée uniforme `uᵢ(t) = u(t)`, obtenue à partir de l'entrée d'un réseau à un nœud. -/
def uniformInput (N : ℕ) (u₁ : ℝ → Fin 1 → InternalVec d) : ℝ → Fin N → InternalVec d :=
  fun t _ => u₁ t 0

/-- **Entrelacement des champs.** Sous une entrée uniforme, le champ du réseau complet évalué
en un état homogène est l'état homogène du champ du réseau à un nœud :
`F_A(G, t, ι_Δ w) = ι_Δ (F_A(⊥, t, w))`, pour tout graphe `G`. -/
theorem F_A_bundle_liftΔ (G : Graph N) (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u₁ : ℝ → Fin 1 → InternalVec d) (t : ℝ) (w : StateVec 1 d) :
    F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 (uniformInput N u₁) t
        (liftΔ N w) =
      liftΔ N (F_A_bundle graph₁ lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u₁ t w) := by
  have hG : ∀ i, matMul (normalizedAdjacencyMatrix G) (fun _ : Fin N => w.1 0) i = w.1 0 :=
    matMul_normalizedAdjacencyMatrix_const G (w.1 0)
  have h₁ : matMul (normalizedAdjacencyMatrix graph₁) w.1 0 = w.1 0 := by
    have hw : w.1 = fun _ => w.1 0 := by funext i; fin_cases i; rfl
    rw [hw]
    exact matMul_normalizedAdjacencyMatrix_const graph₁ (w.1 0) 0
  simp only [F_A_bundle, liftΔ, F_A_H_fn, F_A_V_fn, F_A_tau_fn, F_A_P_fn, F_A_H, F_A_V, F_A_tau,
    F_A_P, stateVecToContinuousState, Prod.mk.injEq]
  refine ⟨rfl, ?_, ?_, rfl⟩ <;> funext i <;>
    simp only [F_A_V_fn, F_A_tau_fn, F_A_V, F_A_tau, stateVecToContinuousState, uniformInput] <;>
    rw [hG i, h₁]

/-- **Relèvement des solutions.** Si `w` est une solution de Carathéodory du réseau à un nœud,
alors `ι_Δ ∘ w` est une solution de Carathéodory du réseau complet, pour tout graphe et sous
entrée uniforme. -/
theorem isCaratheodorySolutionOn_liftΔ [NeZero N] (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ) (u₁ : ℝ → Fin 1 → InternalVec d)
    {w : ℝ → StateVec 1 d} {t₀ : ℝ} {w₀ : StateVec 1 d} {s : Set ℝ}
    (hw : IsCaratheodorySolutionOn w
      (F_A_bundle graph₁ lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u₁) t₀ w₀ s) :
    IsCaratheodorySolutionOn (fun t => liftΔ N (w t))
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 (uniformInput N u₁))
      t₀ (liftΔ N w₀) s := by
  intro t ht
  have hcomm := intervalIntegral_comp_of_leftInverse (liftΔL N) (projΔL (N := N))
    (fun x => projΔ_liftΔ x)
    (fun τ => F_A_bundle graph₁ lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u₁ τ (w τ))
    t₀ t
  simp only [liftΔL_apply] at hcomm
  show liftΔ N (w t) = _
  rw [hw t ht]
  simp only [F_A_bundle_liftΔ]
  rw [hcomm]
  rfl

/-! ## Invariance de `Δ` -/

/-- **Invariance de `Δ` le long du flot** (Annexe C, Proposition `prop:C-invariance-flot-delta`).

Pour tout graphe `G`, toute entrée uniforme mesurable et bornée, et tout état initial
homogène `ι_Δ w₀`, toute solution de Carathéodory continue du réseau sur `[t₀, T]` reste dans
`Δ`. Plus précisément, elle coïncide avec le relèvement `ι_Δ ∘ w` d'une solution `w` du réseau
à un nœud, c'est-à-dire du système réduit sur `Δ`. -/
theorem eqOn_liftΔ_of_caratheodorySolutionOn [NeZero N] (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ)
    (u₁ : ℝ → Fin 1 → InternalVec d) (hu : ∀ i, Measurable (fun t => u₁ t i))
    (hu_umax : ∀ t i, ‖u₁ t i‖ ≤ umax)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3) (humax : 0 ≤ umax)
    (t₀ T : ℝ) (hT : t₀ ≤ T) (w₀ : StateVec 1 d) (γ : ℝ → StateVec N d) (hγ : Continuous γ)
    (hsol : IsCaratheodorySolutionOn γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 (uniformInput N u₁))
      t₀ (liftΔ N w₀) (Icc t₀ T)) :
    ∃ w : ℝ → StateVec 1 d, Continuous w ∧ w t₀ = w₀ ∧
      IsCaratheodorySolutionOn w
        (F_A_bundle graph₁ lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u₁) t₀ w₀
        (Icc t₀ T) ∧
      EqOn γ (fun t => liftΔ N (w t)) (Icc t₀ T) := by
  obtain ⟨w, hwc, hw0, hwsol⟩ := exists_caratheodorySolutionOn_finite_horizon graph₁
    lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u₁ hu hu_umax hlam hgamma0
    hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax t₀ T hT (stateVecToContinuousState w₀)
  rw [continuousStateToStateVec_stateVecToContinuousState] at hw0 hwsol
  refine ⟨w, hwc, hw0, hwsol, ?_⟩
  have hlift := isCaratheodorySolutionOn_liftΔ G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
    kappa3 u₁ hwsol
  have hcont : Continuous (fun t => liftΔ N (w t)) := (liftΔL N).continuous.comp hwc
  have key := eqOn_of_caratheodorySolutionOn_finite_horizon G lam gamma0 gamma1 alpha beta zeta
    kappa1 kappa2 kappa3 umax (uniformInput N u₁) (fun _ => hu 0) (fun t _ => hu_umax t 0)
    hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax t₀ T hT
    (stateVecToContinuousState (liftΔ N w₀)) γ (fun t => liftΔ N (w t)) hγ hcont
    (by rwa [continuousStateToStateVec_stateVecToContinuousState])
    (by rwa [continuousStateToStateVec_stateVecToContinuousState])
  exact key

/-- **Corollaire : la trajectoire reste dans `Δ`.** -/
theorem inDelta_of_caratheodorySolutionOn [NeZero N] (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ)
    (u₁ : ℝ → Fin 1 → InternalVec d) (hu : ∀ i, Measurable (fun t => u₁ t i))
    (hu_umax : ∀ t i, ‖u₁ t i‖ ≤ umax)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3) (humax : 0 ≤ umax)
    (t₀ T : ℝ) (hT : t₀ ≤ T) (w₀ : StateVec 1 d) (γ : ℝ → StateVec N d) (hγ : Continuous γ)
    (hsol : IsCaratheodorySolutionOn γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 (uniformInput N u₁))
      t₀ (liftΔ N w₀) (Icc t₀ T)) :
    ∀ t ∈ Icc t₀ T, InDelta (γ t) := by
  obtain ⟨w, -, -, -, heq⟩ := eqOn_liftΔ_of_caratheodorySolutionOn G lam gamma0 gamma1 alpha beta
    zeta kappa1 kappa2 kappa3 umax u₁ hu hu_umax hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2
    hkappa3 humax t₀ T hT w₀ γ hγ hsol
  exact fun t ht => ⟨w t, heq ht⟩

end IWS.AnnexC
