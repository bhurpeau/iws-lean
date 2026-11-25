import IWS.Core.NonExplosion.FiniteHorizonExistence

/-! # Flot global à graphe fixé (B1c, `prop:A-non-explosion-flot`)

Annexe A, §`annexe-existence-non-explosion` : « For a fixed graph, the unique Carathéodory solution
extends to all positive times ». B1b (`FiniteHorizonExistence.lean`) fournit l'existence et
l'unicité sur tout horizon fini `[t0,T]` ; on recolle ici ces solutions pour `T = t0 + n`,
`n → ∞`, en une unique solution sur `[t0,+∞)`.

On établit aussi, pour un segment de flot quelconque `[a,b]` (fonction seulement continue SUR le
segment, solution intégrale de Carathéodory sur ce segment), les faits utilisés par l'exécution
hybride : borne de Grönwall sur `Y`, positivité de `P`, et projection vers les composantes
(dérivée p.p., continuité, équation de Volterra pour `P`).

Pour alléger les énoncés, les hypothèses du cœur sont regroupées dans `FlowHyp`. -/

namespace IWS

open MeasureTheory Filter Topology Set intervalIntegral
open scoped NNReal

variable {N d : ℕ}

/-- Hypothèses standard du cœur (signes des paramètres, entrée mesurable et bornée). -/
structure FlowHyp (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ)
    (u : ℝ → Fin N → InternalVec d) : Prop where
  hu : ∀ i, Measurable (fun t => u t i)
  hu_umax : ∀ t i, ‖u t i‖ ≤ umax
  hlam : 0 ≤ lam
  hgamma0 : 0 ≤ gamma0
  hgamma1 : 0 ≤ gamma1
  halpha : 0 ≤ alpha
  hbeta : 0 < beta
  hkappa1 : 0 ≤ kappa1
  hkappa2 : 0 ≤ kappa2
  hkappa3 : 0 < kappa3
  humax : 0 ≤ umax

/-! ## Troncature d'une trajectoire à un segment -/

/-- Trajectoire « gelée » hors de `[a,b]`. -/
def clampIcc {E : Type*} (a b : ℝ) (γ : ℝ → E) : ℝ → E :=
  fun t => γ (max a (min t b))

theorem clampIcc_eqOn {E : Type*} (a b : ℝ) (γ : ℝ → E) :
    EqOn (clampIcc a b γ) γ (Icc a b) := by
  intro t ht
  show γ (max a (min t b)) = γ t
  rw [min_eq_left ht.2, max_eq_right ht.1]

theorem clampIcc_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : max a (min t b) ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

theorem continuous_clampIcc {E : Type*} [TopologicalSpace E] {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → E} (hγ : ContinuousOn γ (Icc a b)) : Continuous (clampIcc a b γ) := by
  have hc : Continuous (fun t : ℝ => max a (min t b)) :=
    continuous_const.max (continuous_id.min continuous_const)
  exact hγ.comp_continuous hc (clampIcc_mem hab)

/-- Une solution intégrale ne dépend que des valeurs sur `[t₀,t]` : elle se transporte à toute
fonction qui coïncide avec elle sur un domaine `s` « en étoile » depuis `t₀`. -/
theorem solOn_congr {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {γ γ' : ℝ → E} {s : Set ℝ}
    (hsol : IsCaratheodorySolutionOn γ f t₀ x₀ s)
    (hs : ∀ t ∈ s, t₀ ≤ t ∧ Icc t₀ t ⊆ s) (heq : EqOn γ' γ s) :
    IsCaratheodorySolutionOn γ' f t₀ x₀ s := by
  intro t ht
  rw [heq ht, hsol t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (hs t ht).1] at hr
  show f r (γ r) = f r (γ' r)
  rw [heq ((hs t ht).2 hr)]

theorem Icc_star {a b : ℝ} : ∀ t ∈ Icc a b, a ≤ t ∧ Icc a t ⊆ Icc a b :=
  fun _ ht => ⟨ht.1, Icc_subset_Icc_right ht.2⟩

theorem Ici_star {a : ℝ} : ∀ t ∈ Ici a, a ≤ t ∧ Icc a t ⊆ Ici a :=
  fun _ ht => ⟨ht, Icc_subset_Ici_self⟩

theorem solOn_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {γ : ℝ → E} {s s' : Set ℝ}
    (hsol : IsCaratheodorySolutionOn γ f t₀ x₀ s) (h : s' ⊆ s) :
    IsCaratheodorySolutionOn γ f t₀ x₀ s' :=
  fun t ht => hsol t (h ht)

section Uniqueness

variable [NeZero N] {G : Graph N}
  {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ}
  {u : ℝ → Fin N → InternalVec d}

/-- **Unicité sur un segment** pour des trajectoires seulement continues SUR le segment
(réduction à `eqOn_of_caratheodorySolutionOn_finite_horizon` par troncature). -/
theorem eqOn_Icc_of_caratheodorySolutionOn
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    {a b : ℝ} (hab : a ≤ b) (w : StateVec N d) {γ1 γ2 : ℝ → StateVec N d}
    (hc1 : ContinuousOn γ1 (Icc a b)) (hc2 : ContinuousOn γ2 (Icc a b))
    (hs1 : IsCaratheodorySolutionOn γ1
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) a w (Icc a b))
    (hs2 : IsCaratheodorySolutionOn γ2
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) a w (Icc a b)) :
    EqOn γ1 γ2 (Icc a b) := by
  have hw : continuousStateToStateVec (stateVecToContinuousState w) = w :=
    continuousStateToStateVec_stateVecToContinuousState w
  have hs1' := solOn_congr hs1 Icc_star (clampIcc_eqOn a b γ1)
  have hs2' := solOn_congr hs2 Icc_star (clampIcc_eqOn a b γ2)
  rw [← hw] at hs1' hs2'
  have key := eqOn_of_caratheodorySolutionOn_finite_horizon G lam gamma0 gamma1 alpha beta zeta
    kappa1 kappa2 kappa3 umax u hp.hu hp.hu_umax hp.hlam hp.hgamma0 hp.hgamma1 hp.halpha
    hp.hbeta hp.hkappa1 hp.hkappa2 hp.hkappa3 hp.humax a b hab (stateVecToContinuousState w)
    _ _ (continuous_clampIcc hab hc1) (continuous_clampIcc hab hc2) hs1' hs2'
  intro t ht
  rw [← clampIcc_eqOn a b γ1 ht, ← clampIcc_eqOn a b γ2 ht]
  exact key ht

/-- **Unicité sur `[a,+∞)`**. -/
theorem eqOn_Ici_of_caratheodorySolutionOn
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (a : ℝ) (w : StateVec N d) {γ1 γ2 : ℝ → StateVec N d}
    (hc1 : ContinuousOn γ1 (Ici a)) (hc2 : ContinuousOn γ2 (Ici a))
    (hs1 : IsCaratheodorySolutionOn γ1
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) a w (Ici a))
    (hs2 : IsCaratheodorySolutionOn γ2
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) a w (Ici a)) :
    EqOn γ1 γ2 (Ici a) := by
  intro t ht
  have hsub : Icc a t ⊆ Ici a := Icc_subset_Ici_self
  exact eqOn_Icc_of_caratheodorySolutionOn hp (show a ≤ t from ht) w (hc1.mono hsub)
    (hc2.mono hsub) (solOn_mono hs1 hsub) (solOn_mono hs2 hsub) ⟨ht, le_rfl⟩

end Uniqueness

/-! ## Existence globale (`prop:A-non-explosion-flot`) -/

section GlobalExistence

variable [NeZero N] (G : Graph N)
  {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ}
  {u : ℝ → Fin N → InternalVec d}

/-- **Proposition `prop:A-non-explosion-flot`** : à graphe fixé, pour toute donnée initiale, la
solution de Carathéodory existe sur `[t0,+∞)` tout entier (aucune explosion en temps fini). -/
theorem exists_global_caratheodorySolution
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (t0 : ℝ) (w0 : StateVec N d) :
    ∃ γ : ℝ → StateVec N d, Continuous γ ∧
      IsCaratheodorySolutionOn γ
        (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) t0 w0 (Ici t0) := by
  set F := F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u with hFdef
  have hw : continuousStateToStateVec (stateVecToContinuousState w0) = w0 :=
    continuousStateToStateVec_stateVecToContinuousState w0
  have hex : ∀ n : ℕ, ∃ γ : ℝ → StateVec N d, Continuous γ ∧
      IsCaratheodorySolutionOn γ F t0 w0 (Icc t0 (t0 + n)) := by
    intro n
    obtain ⟨γ, hγc, -, hγs⟩ := exists_caratheodorySolutionOn_finite_horizon G lam gamma0 gamma1
      alpha beta zeta kappa1 kappa2 kappa3 umax u hp.hu hp.hu_umax hp.hlam hp.hgamma0
      hp.hgamma1 hp.halpha hp.hbeta hp.hkappa1 hp.hkappa2 hp.hkappa3 hp.humax t0 (t0 + n)
      (by have := n.cast_nonneg (α := ℝ); linarith) (stateVecToContinuousState w0)
    rw [hw] at hγs
    exact ⟨γ, hγc, hγs⟩
  choose γn hγnc hγns using hex
  have hle : ∀ n : ℕ, t0 ≤ t0 + n := fun n => by
    have := n.cast_nonneg (α := ℝ); linarith
  set g : ℕ → ℝ → StateVec N d := fun n => clampIcc t0 (t0 + n) (γn n) with hgdef
  have hgc : ∀ n, Continuous (g n) := fun n => continuous_clampIcc (hle n) (hγnc n).continuousOn
  have hgs : ∀ n, IsCaratheodorySolutionOn (g n) F t0 w0 (Icc t0 (t0 + n)) := fun n =>
    solOn_congr (hγns n) Icc_star (clampIcc_eqOn _ _ _)
  have hg_left : ∀ n, ∀ t ≤ t0, g n t = w0 := by
    intro n t ht
    show γn n (max t0 (min t (t0 + n))) = w0
    have h1 : min t (t0 + n) ≤ t0 := (min_le_left _ _).trans ht
    rw [max_eq_left h1]
    exact (hγns n).initial ⟨le_rfl, hle n⟩
  have hagree : ∀ m n : ℕ, m ≤ n → EqOn (g m) (g n) (Iic (t0 + m)) := by
    intro m n hmn t ht
    rcases le_total t t0 with h | h
    · rw [hg_left m t h, hg_left n t h]
    · have hmn' : t0 + (m : ℝ) ≤ t0 + n := by
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith
      exact eqOn_Icc_of_caratheodorySolutionOn hp (hle m) w0 (hgc m).continuousOn
        (hgc n).continuousOn (hgs m) (solOn_mono (hgs n) (Icc_subset_Icc_right hmn'))
        ⟨h, ht⟩
  set γ : ℝ → StateVec N d := fun t => g (⌈t - t0⌉₊) t with hγdef
  have hγeq : ∀ n : ℕ, EqOn γ (g n) (Iic (t0 + n)) := by
    intro n t ht
    have hk : ⌈t - t0⌉₊ ≤ n := Nat.ceil_le.mpr (by simp only [mem_Iic] at ht; linarith)
    have hk' : t ∈ Iic (t0 + (⌈t - t0⌉₊ : ℝ)) := by
      have := Nat.le_ceil (t - t0); simp only [mem_Iic]; linarith
    exact hagree _ _ hk hk'
  refine ⟨γ, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (t - t0)
    have hev : g n =ᶠ[𝓝 t] γ := by
      have hmem : Iio (t0 + n) ∈ 𝓝 t := isOpen_Iio.mem_nhds (show t < t0 + n by linarith)
      filter_upwards [hmem] with s hs
      exact (hγeq n (show s ≤ t0 + n from le_of_lt hs)).symm
    exact ((hgc n).continuousAt).congr hev
  · have hsol : ∀ n : ℕ, IsCaratheodorySolutionOn γ F t0 w0 (Icc t0 (t0 + n)) := fun n =>
      solOn_congr (hgs n) Icc_star (fun t ht => hγeq n ht.2)
    intro t ht
    have hn : t ∈ Icc t0 (t0 + (⌈t - t0⌉₊ : ℝ)) :=
      ⟨ht, by have := Nat.le_ceil (t - t0); linarith⟩
    exact hsol _ t hn

end GlobalExistence

end IWS
