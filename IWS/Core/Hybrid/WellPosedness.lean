import IWS.Core.Hybrid.SegmentFacts

/-! # Exécutions hybrides de Carathéodory : borne sur horizon fini, absence de Zénon, unicité

Annexe A, §`annexe-existence-borne-horizon-fini`, §`annexe-existence-non-zenon`,
§`annexe-existence-hybride`.

`IsFlowSegment` (`HybridContinuation.lean`) n'exige qu'une dérivée PRESQUE PARTOUT : cela ne
suffit pas pour l'unicité (une fonction continue à dérivée nulle p.p., type escalier de Cantor,
pourrait être ajoutée à `H`). On introduit donc ici la notion naturelle de segment de
Carathéodory — trajectoire continue sur le segment et solution de l'ÉQUATION INTÉGRALE — et on
montre qu'elle entraîne `IsFlowSegment` (`isFlowSegment_of_caratheodory`), ce qui permet de
réutiliser l'assemblage anti-Zénon déjà établi (`isNonZeno_of_hasInfiniteJumps`). -/

namespace IWS

open MeasureTheory Filter Topology Set intervalIntegral
open scoped NNReal

variable {N d : ℕ}

/-- État admissible appartenant au domaine de flot `C` : pressions dans `[0,Θ]`. Sur de tels
états, la garde nodale `P_i ≥ Θ` du noyau coïncide avec la garde `P_i = Θ` de `GuardActive`, et
le reset `r_P P_i^-` du noyau avec le reset `r_P Θ` de `fullJumpStep`. -/
def ContinuousState.FlowAdmissible (z : ContinuousState N d) (Θ : ℝ) : Prop :=
  z.Admissible ∧ ∀ i, z.P i ≤ Θ

section Definitions

variable {G0 : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV : ℝ} {t0 : ℝ} {x0 : StateVec N d}

/-- **Segment de flot de Carathéodory** : `state j` est continue sur
`[segStart j, segStart (j+1)]`, y résout l'équation intégrale de `F_A_bundle (graph j)`, et le
garde n'est actif nulle part sur `[segStart j, segStart (j+1))`. -/
def IsCaratheodoryFlowSegment
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) (j : ℕ) : Prop :=
  ContinuousOn (e.state j) (Icc (e.segStart j) (e.segStart (j + 1)))
  ∧ IsCaratheodorySolutionOn (e.state j)
      (F_A_bundle (e.graph j) lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u)
      (e.segStart j) (e.state j (e.segStart j)) (Icc (e.segStart j) (e.segStart (j + 1)))
  ∧ ∀ t ∈ Ico (e.segStart j) (e.segStart (j + 1)), ¬ GuardActive (e.state j t) Theta

/-- **Flot final de Carathéodory** : solution intégrale continue sur `[segStart j, +∞)`, sans
aucune activation du garde. -/
def IsCaratheodoryFinalFlow
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) (j : ℕ) : Prop :=
  ContinuousOn (e.state j) (Ici (e.segStart j))
  ∧ IsCaratheodorySolutionOn (e.state j)
      (F_A_bundle (e.graph j) lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u)
      (e.segStart j) (e.state j (e.segStart j)) (Ici (e.segStart j))
  ∧ ∀ t ≥ e.segStart j, ¬ GuardActive (e.state j t) Theta

/-- Un pas hybride : segment de flot de Carathéodory suivi d'un saut activé. -/
def IsCaratheodoryStep
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) (j : ℕ) : Prop :=
  IsCaratheodoryFlowSegment e j ∧ IsEnabledJump e j

/-- **Exécution hybride de Carathéodory** : soit une infinité de pas, soit un nombre fini de pas
suivis d'un flot final. -/
def IsCaratheodoryExecution
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) : Prop :=
  (∀ j, IsCaratheodoryStep e j)
  ∨ ∃ j0, (∀ j < j0, IsCaratheodoryStep e j) ∧ IsCaratheodoryFinalFlow e j0

/-- **Domaine hybride valide** d'une exécution : les points `(t,j)` d'un indice actif `j` (tous
les indices précédents sont des pas) avec `t` dans le segment physique de `j` —
`[segStart j, segStart (j+1)]` pour un pas, `[segStart j, +∞)` pour le flot final. Hors de ce
domaine, les valeurs des fonctions Lean `state j : ℝ → StateVec N d` n'ont aucun sens physique. -/
def hybridDomain
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) : Set (ℝ × ℕ) :=
  {p | (∀ k < p.2, IsCaratheodoryStep e k)
    ∧ ((IsCaratheodoryStep e p.2 ∧ p.1 ∈ Icc (e.segStart p.2) (e.segStart (p.2 + 1)))
      ∨ (IsCaratheodoryFinalFlow e p.2 ∧ p.1 ∈ Ici (e.segStart p.2)))}

/-- Troncature de chaque `state j` à son propre segment. -/
def HybridExecution.clamp
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) :
    HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0 where
  segStart := e.segStart
  segStart_zero := e.segStart_zero
  segStart_mono := e.segStart_mono
  graph := e.graph
  graph_zero := e.graph_zero
  state := fun j => clampIcc (e.segStart j) (e.segStart (j + 1)) (e.state j)
  state_zero_t0 := by
    show e.state 0 (max (e.segStart 0) (min t0 (e.segStart 1))) = x0
    have h1 : t0 ≤ e.segStart 1 := by
      have := e.segStart_mono (Nat.zero_le 1); rwa [e.segStart_zero] at this
    rw [min_eq_left h1, e.segStart_zero, max_self]
    exact e.state_zero_t0

end Definitions

section Basic

variable {G0 : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV : ℝ} {t0 : ℝ} {x0 : StateVec N d}
  (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
    t0 x0)

theorem HybridExecution.segStart_le_succ (j : ℕ) : e.segStart j ≤ e.segStart (j + 1) :=
  e.segStart_mono (Nat.le_succ j)

theorem HybridExecution.clamp_state_eqOn (j : ℕ) :
    EqOn (e.clamp.state j) (e.state j) (Icc (e.segStart j) (e.segStart (j + 1))) :=
  clampIcc_eqOn _ _ _

theorem HybridExecution.clamp_state_mem (j : ℕ) (t : ℝ) :
    ∃ s ∈ Icc (e.segStart j) (e.segStart (j + 1)), e.clamp.state j t = e.state j s :=
  ⟨_, clampIcc_mem (e.segStart_le_succ j) t, rfl⟩

theorem isCaratheodoryFlowSegment_clamp {j : ℕ} (h : IsCaratheodoryFlowSegment e j) :
    IsCaratheodoryFlowSegment e.clamp j := by
  obtain ⟨hc, hs, hg⟩ := h
  have heq := e.clamp_state_eqOn j
  have hab := e.segStart_le_succ j
  refine ⟨(continuous_clampIcc hab hc).continuousOn, ?_, ?_⟩
  · show IsCaratheodorySolutionOn (e.clamp.state j) _ (e.segStart j)
      (e.clamp.state j (e.segStart j)) (Icc (e.segStart j) (e.segStart (j + 1)))
    rw [heq ⟨le_rfl, hab⟩]
    exact solOn_congr hs Icc_star heq
  · intro t ht
    show ¬ GuardActive (e.clamp.state j t) Theta
    rw [heq (Ico_subset_Icc_self ht)]
    exact hg t ht

theorem isEnabledJump_clamp {j : ℕ} (h : IsEnabledJump e j) : IsEnabledJump e.clamp j := by
  have e1 : e.clamp.state j (e.segStart (j + 1)) = e.state j (e.segStart (j + 1)) :=
    e.clamp_state_eqOn j ⟨e.segStart_le_succ j, le_rfl⟩
  have e2 : e.clamp.state (j + 1) (e.segStart (j + 1)) = e.state (j + 1) (e.segStart (j + 1)) :=
    e.clamp_state_eqOn (j + 1) ⟨le_rfl, e.segStart_le_succ (j + 1)⟩
  show ∃ h : GuardActive (e.clamp.state j (e.segStart (j + 1))) Theta,
    e.graph (j + 1) = rewiredGraph (e.graph j)
      (stateVecToContinuousState (e.clamp.state j (e.segStart (j + 1))))
      (jumpNode (stateVecToContinuousState (e.clamp.state j (e.segStart (j + 1)))) Theta h)
    ∧ e.clamp.state (j + 1) (e.segStart (j + 1)) = continuousStateToStateVec
        (fullJumpStep (stateVecToContinuousState (e.clamp.state j (e.segStart (j + 1))))
          Theta rP rV)
  rw [e1, e2]
  exact h

/-- Un pas et un flot final ne peuvent pas coexister au même indice. -/
theorem not_step_and_finalFlow {j : ℕ} (hs : IsCaratheodoryStep e j)
    (hf : IsCaratheodoryFinalFlow e j) : False := by
  obtain ⟨-, ⟨hguard, -⟩⟩ := hs
  exact hf.2.2 _ (e.segStart_le_succ j) hguard

/-- À un indice actif (tous les indices précédents sont des pas), une exécution de Carathéodory
fait soit un pas, soit un flot final. -/
theorem IsCaratheodoryExecution.step_or_final (h : IsCaratheodoryExecution e) {j : ℕ}
    (hact : ∀ k < j, IsCaratheodoryStep e k) :
    IsCaratheodoryStep e j ∨ IsCaratheodoryFinalFlow e j := by
  rcases h with hinf | ⟨j0, hlt, hfin⟩
  · exact Or.inl (hinf j)
  · rcases lt_trichotomy j j0 with hj | hj | hj
    · exact Or.inl (hlt j hj)
    · exact Or.inr (hj ▸ hfin)
    · exact (not_step_and_finalFlow e (hact j0 hj) hfin).elim

end Basic

/-! ## Du segment de Carathéodory aux prédicats faibles de `HybridContinuation.lean` -/

section Weakening

variable [NeZero N] {G0 : Graph N}
  {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV : ℝ} {t0 : ℝ} {x0 : StateVec N d}
  (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
    t0 x0)

theorem isFlowSegment_of_caratheodory
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u) {j : ℕ}
    (h : IsCaratheodoryFlowSegment e j) : IsFlowSegment e j := by
  obtain ⟨hc, hs, hg⟩ := h
  have hfacts := segment_facts hp (e.segStart_le_succ j) hc hs
  refine ⟨hfacts.2.2.1, hg, fun i => ⟨continuousOn_H_of_bundle _ _ i hc,
    continuousOn_V_of_bundle _ _ i hc, continuousOn_P_of_bundle _ _ i hc, hfacts.2.2.2 i⟩⟩

theorem isFinalFlow_of_caratheodory
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u) {j : ℕ}
    (h : IsCaratheodoryFinalFlow e j) : IsFinalFlow e j := by
  obtain ⟨hc, hs, hg⟩ := h
  refine ⟨?_, hg⟩
  set a := e.segStart j
  have hn : ∀ n : ℕ, ∀ᵐ t ∂volume, t ∈ Ico a (a + n) → HasDerivWithinAt (e.state j)
      (F_A_bundle (e.graph j) lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t
        (e.state j t)) (Ici a) t := by
    intro n
    have hab : a ≤ a + n := by have := n.cast_nonneg (α := ℝ); linarith
    have hsub : Icc a (a + n) ⊆ Ici a := Icc_subset_Ici_self
    have hfacts := segment_facts hp hab (hc.mono hsub) (solOn_mono hs hsub)
    have h1 := hfacts.2.2.1
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at h1
    filter_upwards [h1] with t ht htmem
    have hd := ht (Ico_subset_Icc_self htmem)
    rw [← Ici_inter_Iic] at hd
    exact (hasDerivWithinAt_inter (Iic_mem_nhds htmem.2)).mp hd
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ici]
  filter_upwards [ae_all_iff.mpr hn] with t ht htmem
  obtain ⟨n, hn'⟩ := exists_nat_gt (t - a)
  exact ht n ⟨htmem, by linarith⟩

theorem isMaximalExecution_of_caratheodory
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (h : IsCaratheodoryExecution e) : IsMaximalExecution e := by
  rcases h with hinf | ⟨j0, hlt, hfin⟩
  · exact Or.inl fun j => ⟨isFlowSegment_of_caratheodory e hp (hinf j).1, (hinf j).2⟩
  · exact Or.inr ⟨j0, fun j hj => ⟨isFlowSegment_of_caratheodory e hp (hlt j hj).1,
      (hlt j hj).2⟩, isFinalFlow_of_caratheodory e hp hfin⟩

end Weakening

/-! ## Borne sur un horizon fini malgré les sauts (§`annexe-existence-borne-horizon-fini`)

`Y(t,j) ≤ (Y(0,0)+B)e^{t-t0}-B` le long de toute exécution de Carathéodory : la borne de
Grönwall de chaque segment se propage, car un saut n'augmente pas `Y`
(`stateY_fullJumpStep_le`). La positivité des pressions se propage de même. -/

section HorizonBound

variable [NeZero N] {G0 : Graph N}
  {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV : ℝ} {t0 : ℝ} {x0 : StateVec N d}
  (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
    t0 x0)

/-- Rayon de Grönwall `R(t) = (Y₀+B)e^{t-t0}-B`. -/
noncomputable def hybridRadius (zeta umax t0 : ℝ) (x0 : StateVec N d) (t : ℝ) : ℝ :=
  (stateY (stateVecToContinuousState x0) + (|zeta| * Real.sqrt d + umax)) * Real.exp (t - t0)
    - (|zeta| * Real.sqrt d + umax)

theorem stateY_nonneg (z : ContinuousState N d) : 0 ≤ stateY z :=
  (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (le_stateY z 0)

theorem hybridRadius_mono {zeta umax t0 : ℝ} (humax : 0 ≤ umax) (x0 : StateVec N d)
    {s t : ℝ} (hst : s ≤ t) :
    hybridRadius zeta umax t0 x0 s ≤ hybridRadius zeta umax t0 x0 t := by
  unfold hybridRadius
  have hc : 0 ≤ stateY (stateVecToContinuousState x0) + (|zeta| * Real.sqrt d + umax) :=
    add_nonneg (stateY_nonneg _)
      (add_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) humax)
  have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : s - t0 ≤ t - t0)) hc
  linarith

/-- Propagation d'un segment : si `Y` en début de segment est majoré par `R(a)`, alors `Y(t)` est
majoré par `R(t)` sur tout le segment. -/
theorem stateY_le_hybridRadius_of_segment
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u) {G : Graph N}
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → StateVec N d} (hc : ContinuousOn γ (Icc a b))
    (hs : IsCaratheodorySolutionOn γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) a (γ a) (Icc a b))
    (h0 : stateY (stateVecToContinuousState (γ a)) ≤ hybridRadius zeta umax t0 x0 a) :
    ∀ t ∈ Icc a b, stateY (stateVecToContinuousState (γ t)) ≤ hybridRadius zeta umax t0 x0 t := by
  intro t ht
  have h1 := (segment_facts hp hab hc hs).1 t ht
  unfold hybridRadius at h0 ⊢
  set B := |zeta| * Real.sqrt d + umax
  set Y0 := stateY (stateVecToContinuousState x0)
  have h2 : stateY (stateVecToContinuousState (γ a)) + B ≤ (Y0 + B) * Real.exp (a - t0) := by
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (t - a)).le
  have h4 : (Y0 + B) * Real.exp (a - t0) * Real.exp (t - a) = (Y0 + B) * Real.exp (t - t0) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  linarith

/-- **Borne hybride aux points de base** : pour tout indice actif `j`,
`Y(segStart j, j) ≤ R(segStart j)` et toutes les pressions y sont positives. -/
theorem base_bounds
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (hTheta : 0 ≤ Theta) (hrP0 : 0 ≤ rP) (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1)
    (hx0 : (stateVecToContinuousState x0).Admissible) :
    ∀ j, (∀ k < j, IsCaratheodoryStep e k) →
      stateY (stateVecToContinuousState (e.state j (e.segStart j)))
        ≤ hybridRadius zeta umax t0 x0 (e.segStart j)
      ∧ (stateVecToContinuousState (e.state j (e.segStart j))).Admissible := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [e.segStart_zero, e.state_zero_t0]
    refine ⟨?_, hx0⟩
    unfold hybridRadius
    simp
  | succ j ih =>
    intro hact
    obtain ⟨hY, hP⟩ := ih (fun k hk => hact k (Nat.lt_succ_of_lt hk))
    obtain ⟨⟨hc, hs, -⟩, ⟨hguard, -, hjump⟩⟩ := hact j (Nat.lt_succ_self j)
    have hab := e.segStart_le_succ j
    have hbmem : e.segStart (j + 1) ∈ Icc (e.segStart j) (e.segStart (j + 1)) := ⟨hab, le_rfl⟩
    have hYb := stateY_le_hybridRadius_of_segment hp hab hc hs hY _ hbmem
    have hPb := fun i => (segment_facts hp hab hc hs).2.1 i _ hbmem (hP i)
    rw [hjump, stateVecToContinuousState_continuousStateToStateVec]
    refine ⟨(stateY_fullJumpStep_le _ Theta rP rV hguard hrV0 hrV1).trans hYb, ?_⟩
    intro i
    have hg' : ∃ i, (stateVecToContinuousState (e.state j (e.segStart (j + 1)))).P i = Theta :=
      hguard
    unfold fullJumpStep
    rw [dif_pos hg']
    show 0 ≤ (if i = _ then rP * Theta else _)
    split_ifs
    · exact mul_nonneg hrP0 hTheta
    · exact hPb i

/-- **Borne sur un horizon fini malgré les sauts** (`annexe-existence-borne-horizon-fini`) :
sur tout segment actif, `Y(t,j) ≤ (Y(0,0)+B)e^{t-t0}-B`, et les pressions restent positives. -/
theorem segment_bounds
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (hTheta : 0 ≤ Theta) (hrP0 : 0 ≤ rP) (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1)
    (hx0 : (stateVecToContinuousState x0).Admissible) {j : ℕ}
    (hact : ∀ k < j, IsCaratheodoryStep e k) (hj : IsCaratheodoryFlowSegment e j) :
    ∀ t ∈ Icc (e.segStart j) (e.segStart (j + 1)),
      stateY (stateVecToContinuousState (e.state j t)) ≤ hybridRadius zeta umax t0 x0 t
      ∧ (stateVecToContinuousState (e.state j t)).Admissible := by
  obtain ⟨hY, hP⟩ := base_bounds e hp hTheta hrP0 hrV0 hrV1 hx0 j hact
  obtain ⟨hc, hs, -⟩ := hj
  have hab := e.segStart_le_succ j
  intro t ht
  exact ⟨stateY_le_hybridRadius_of_segment hp hab hc hs hY t ht,
    fun i => (segment_facts hp hab hc hs).2.1 i t ht (hP i)⟩

/-- Même borne le long d'un flot final. -/
theorem finalFlow_bounds
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (hTheta : 0 ≤ Theta) (hrP0 : 0 ≤ rP) (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1)
    (hx0 : (stateVecToContinuousState x0).Admissible) {j : ℕ}
    (hact : ∀ k < j, IsCaratheodoryStep e k) (hj : IsCaratheodoryFinalFlow e j) :
    ∀ t ≥ e.segStart j,
      stateY (stateVecToContinuousState (e.state j t)) ≤ hybridRadius zeta umax t0 x0 t
      ∧ (stateVecToContinuousState (e.state j t)).Admissible := by
  obtain ⟨hY, hP⟩ := base_bounds e hp hTheta hrP0 hrV0 hrV1 hx0 j hact
  obtain ⟨hc, hs, -⟩ := hj
  intro t ht
  have hsub : Icc (e.segStart j) t ⊆ Ici (e.segStart j) := Icc_subset_Ici_self
  have hc' := hc.mono hsub
  have hs' := solOn_mono hs hsub
  have hmem : t ∈ Icc (e.segStart j) t := ⟨ht, le_rfl⟩
  exact ⟨stateY_le_hybridRadius_of_segment hp ht hc' hs' hY t hmem,
    fun i => (segment_facts hp ht hc' hs').2.1 i t hmem (hP i)⟩

omit [NeZero N] in
/-- Sur un segment de flot sans garde active sur `[a,b)`, une pression partant `≤ Θ` reste
`≤ Θ` (valeurs intermédiaires). -/
theorem P_le_Theta_of_noGuard {γ : ℝ → StateVec N d} {a b : ℝ}
    (hc : ContinuousOn γ (Icc a b))
    (hg : ∀ t ∈ Ico a b, ¬ GuardActive (γ t) Theta) (i : Fin N)
    (h0 : (stateVecToContinuousState (γ a)).P i ≤ Theta) :
    ∀ t ∈ Icc a b, (stateVecToContinuousState (γ t)).P i ≤ Theta := by
  intro t ht
  by_contra hlt
  push Not at hlt
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  obtain ⟨s, hs, hsP⟩ := intermediate_value_Icc ht.1
    ((continuousOn_P_of_bundle γ _ i hc).mono hsub) ⟨h0, hlt.le⟩
  rcases lt_or_eq_of_le (hs.2.trans ht.2) with hsb | hsb
  · exact hg s ⟨hs.1, hsb⟩ ⟨i, hsP⟩
  · have hst : s = t := le_antisymm hs.2 (hsb ▸ ht.2)
    rw [hst] at hsP
    exact absurd hsP (ne_of_gt hlt)

/-- **Les états atteints restent dans le domaine de flot** aux points de base. -/
theorem base_flowAdmissible
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (hTheta : 0 ≤ Theta) (hrP0 : 0 ≤ rP) (hrP1 : rP ≤ 1) (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1)
    (hx0 : (stateVecToContinuousState x0).FlowAdmissible Theta) :
    ∀ j, (∀ k < j, IsCaratheodoryStep e k) →
      (stateVecToContinuousState (e.state j (e.segStart j))).FlowAdmissible Theta := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [e.segStart_zero, e.state_zero_t0]
    exact hx0
  | succ j ih =>
    intro hact
    have hprev : ∀ k < j, IsCaratheodoryStep e k := fun k hk => hact k (Nat.lt_succ_of_lt hk)
    have hFA := ih hprev
    have hadm := (base_bounds e hp hTheta hrP0 hrV0 hrV1 hx0.1 (j + 1) hact).2
    obtain ⟨⟨hc, -, hng⟩, ⟨hguard, -, hjump⟩⟩ := hact j (Nat.lt_succ_self j)
    have hab := e.segStart_le_succ j
    have hPb := fun i => P_le_Theta_of_noGuard hc hng i (hFA.2 i) _ ⟨hab, le_rfl⟩
    refine ⟨hadm, ?_⟩
    have hg' : ∃ i, (stateVecToContinuousState (e.state j (e.segStart (j + 1)))).P i = Theta :=
      hguard
    rw [hjump, stateVecToContinuousState_continuousStateToStateVec]
    intro i
    unfold fullJumpStep
    rw [dif_pos hg']
    show (if i = _ then rP * Theta else _) ≤ Theta
    split_ifs
    · nlinarith
    · exact hPb i

/-- **Toute l'exécution reste dans le domaine de flot `C`** : en tout point du domaine hybride,
les pressions sont dans `[0,Θ]`. -/
theorem flowAdmissible_of_mem_hybridDomain
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (hTheta : 0 ≤ Theta) (hrP0 : 0 ≤ rP) (hrP1 : rP ≤ 1) (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1)
    (hx0 : (stateVecToContinuousState x0).FlowAdmissible Theta) :
    ∀ q ∈ hybridDomain e,
      (stateVecToContinuousState (e.state q.2 q.1)).FlowAdmissible Theta := by
  rintro ⟨t, j⟩ ⟨hact, hcase⟩
  have hFA := base_flowAdmissible e hp hTheta hrP0 hrP1 hrV0 hrV1 hx0 j hact
  rcases hcase with ⟨hstep, ht⟩ | ⟨hfin, ht⟩
  · refine ⟨(segment_bounds e hp hTheta hrP0 hrV0 hrV1 hx0.1 hact hstep.1 t ht).2, ?_⟩
    obtain ⟨hc, -, hng⟩ := hstep.1
    exact fun i => P_le_Theta_of_noGuard hc hng i (hFA.2 i) t ht
  · refine ⟨(finalFlow_bounds e hp hTheta hrP0 hrV0 hrV1 hx0.1 hact hfin t ht).2, ?_⟩
    obtain ⟨hc, -, hng⟩ := hfin
    have ht' : e.segStart j ≤ t := ht
    exact fun i => P_le_Theta_of_noGuard (hc.mono Icc_subset_Ici_self)
      (fun s hs => hng s hs.1) i (hFA.2 i) t ⟨ht', le_rfl⟩

end HorizonBound

/-! ## Absence de Zénon (`prop:A-absence-zenon`) -/

section NonZeno

variable [NeZero N] {G0 : Graph N}
  {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV : ℝ} {t0 : ℝ} {x0 : StateVec N d}
  (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
    t0 x0)

/-- **Proposition `prop:A-absence-zenon`** : une exécution de Carathéodory partant d'un état
admissible, avec `r_P < 1`, ne peut pas comporter une infinité de sauts sur un intervalle de
temps continu fini. La borne uniforme `R_T` exigée par `isNonZeno_of_hasInfiniteJumps` n'est plus
une hypothèse : elle est fournie par `segment_bounds`. -/
theorem isNonZeno_of_caratheodory_infinite
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (hTheta : 0 < Theta) (hrP0 : 0 ≤ rP) (hrP1 : rP < 1) (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1)
    (hkappa : 0 < kappa1 + kappa2)
    (hx0 : (stateVecToContinuousState x0).Admissible)
    (hinf : ∀ j, IsCaratheodoryStep e j) : IsNonZeno e := by
  by_contra hzeno
  unfold IsNonZeno at hzeno
  push Not at hzeno
  obtain ⟨T, hT⟩ := hzeno
  set RT : ℝ := max 1 (hybridRadius zeta umax t0 x0 T) with hRTdef
  have hinf' : HasInfiniteJumps e.clamp := fun j =>
    ⟨isFlowSegment_of_caratheodory e.clamp hp (isCaratheodoryFlowSegment_clamp e (hinf j).1),
      isEnabledJump_clamp e (hinf j).2⟩
  have hbounds : ∀ (m : ℕ) (t : ℝ),
      stateY (stateVecToContinuousState (e.clamp.state m t)) ≤ RT
      ∧ (stateVecToContinuousState (e.clamp.state m t)).Admissible := by
    intro m t
    obtain ⟨s, hs, hst⟩ := e.clamp_state_mem m t
    rw [hst]
    obtain ⟨hY, hP⟩ := segment_bounds e hp hTheta.le hrP0 hrV0 hrV1 hx0
      (fun k _ => hinf k) (hinf m).1 s hs
    refine ⟨hY.trans ((hybridRadius_mono hp.humax x0 (hs.2.trans (hT (m + 1)))).trans
      (le_max_right _ _)), hP⟩
  have hnz := isNonZeno_of_hasInfiniteJumps e.clamp hTheta hrP1 hp.hkappa1 hp.hkappa2
    hp.hkappa3.le RT (mul_pos hkappa (lt_of_lt_of_le one_pos (le_max_left _ _))) hinf'
    (fun i m t => (hbounds m t).2 i)
    (fun i m t => ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans
        ((le_stateY _ i).trans (hbounds m t).1),
      (le_add_of_nonneg_left (norm_nonneg _)).trans ((le_stateY _ i).trans (hbounds m t).1)⟩)
  obtain ⟨j, hj⟩ := hnz T
  exact absurd (hT j) (not_le.mpr hj)

/-! ### Cas `K_T = 0` (`κ₁ = κ₂ = 0`)

Le `.tex` : « If `K_T = 0`, no pressure can rise again after a jump ». Sans source, chaque
pression décroît le long du flot ; après son saut, un nœud reste à `r_PΘ < Θ` et ne peut plus
sauter. Les nœuds sauteurs sont donc deux à deux distincts, ce qui interdit une infinité de
sauts. -/

/-- Sans source (`κ₁ = κ₂ = 0`), une pression positive décroît le long d'un segment de flot. -/
theorem P_le_of_segment_noSource
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (hk1 : kappa1 = 0) (hk2 : kappa2 = 0) {G : Graph N}
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → StateVec N d} (hc : ContinuousOn γ (Icc a b))
    (hs : IsCaratheodorySolutionOn γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) a (γ a) (Icc a b))
    (i : Fin N) (hP0 : 0 ≤ (stateVecToContinuousState (γ a)).P i) :
    ∀ t ∈ Icc a b, (stateVecToContinuousState (γ t)).P i
      ≤ (stateVecToContinuousState (γ a)).P i := by
  intro t ht
  have hfacts := segment_facts hp hab hc hs
  rw [hfacts.2.2.2 i t ht]
  have hint : (∫ s in a..t, F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (γ s)) i)
      ≤ 0 := by
    have hneg : 0 ≤ ∫ s in a..t,
        -F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (γ s)) i := by
      apply intervalIntegral.integral_nonneg ht.1
      intro s hs'
      have hPs := hfacts.2.1 i s ⟨hs'.1, hs'.2.trans ht.2⟩ hP0
      show 0 ≤ -(kappa1 * _ + kappa2 * _ - kappa3 * _)
      rw [hk1, hk2]
      nlinarith [hp.hkappa3]
    rw [intervalIntegral.integral_neg] at hneg
    linarith
  linarith

/-- Sans source, une exécution de Carathéodory admissible n'a qu'un nombre fini de sauts. -/
theorem not_forall_step_of_noSource
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (hTheta : 0 < Theta) (hrP0 : 0 ≤ rP) (hrP1 : rP < 1) (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1)
    (hk1 : kappa1 = 0) (hk2 : kappa2 = 0)
    (hx0 : (stateVecToContinuousState x0).Admissible) :
    ¬ ∀ j, IsCaratheodoryStep e j := by
  intro hinf
  let node : ℕ → Fin N := fun k =>
    jumpNode (stateVecToContinuousState (e.state k (e.segStart (k + 1)))) Theta (hinf k).2.fst
  have hrPT : rP * Theta < Theta := by nlinarith
  -- invariant : tout nœud ayant déjà sauté est à pression `≤ r_PΘ`
  have hinv : ∀ j, ∀ k < j, (stateVecToContinuousState (e.state j (e.segStart j))).P (node k)
      ≤ rP * Theta := by
    intro j
    induction j with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
    | succ j ih =>
      intro k hk
      obtain ⟨⟨hc, hs, -⟩, ⟨hguard, -, hjump⟩⟩ := hinf j
      have hg' : ∃ i, (stateVecToContinuousState (e.state j (e.segStart (j + 1)))).P i = Theta :=
        hguard
      rw [hjump, stateVecToContinuousState_continuousStateToStateVec]
      unfold fullJumpStep
      rw [dif_pos hg']
      show (if node k = _ then rP * Theta else _) ≤ rP * Theta
      split_ifs with hnk
      · exact le_rfl
      · have hkj : k < j := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
          · exact h
          · exact absurd (h ▸ rfl) hnk
        have hP := (base_bounds e hp hTheta.le hrP0 hrV0 hrV1 hx0 j (fun m _ => hinf m)).2
        exact (P_le_of_segment_noSource hp hk1 hk2 (e.segStart_le_succ j) hc hs (node k)
          (hP (node k)) _ ⟨e.segStart_le_succ j, le_rfl⟩).trans (ih k hkj)
  have hdistinct : ∀ k j, k < j → node k ≠ node j := by
    intro k j hkj heq
    obtain ⟨⟨hc, hs, -⟩, -⟩ := hinf j
    have hP := (base_bounds e hp hTheta.le hrP0 hrV0 hrV1 hx0 j (fun m _ => hinf m)).2
    have h1 := jumpNode_eq_Theta (stateVecToContinuousState (e.state j (e.segStart (j + 1))))
      Theta (hinf j).2.fst
    have h2 := (P_le_of_segment_noSource hp hk1 hk2 (e.segStart_le_succ j) hc hs (node j)
      (hP (node j)) _ ⟨e.segStart_le_succ j, le_rfl⟩)
    have h3 := hinv j k hkj
    rw [heq] at h3
    have : Theta ≤ rP * Theta := by
      calc Theta = _ := h1.symm
        _ ≤ _ := h2
        _ ≤ rP * Theta := h3
    linarith
  have hinj : Function.Injective (fun k : Fin (N + 1) => node k) := by
    intro k k' hkk'
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hdistinct _ _ h hkk'
    · exact hdistinct _ _ h hkk'.symm
  have := Fintype.card_le_of_injective _ hinj
  simp at this

/-- **Proposition `prop:A-absence-zenon`, forme générale** (sans hypothèse sur `κ₁+κ₂`). -/
theorem isNonZeno_of_caratheodory_steps
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (hTheta : 0 < Theta) (hrP0 : 0 ≤ rP) (hrP1 : rP < 1) (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1)
    (hx0 : (stateVecToContinuousState x0).Admissible)
    (hinf : ∀ j, IsCaratheodoryStep e j) : IsNonZeno e := by
  rcases lt_or_eq_of_le (add_nonneg hp.hkappa1 hp.hkappa2) with h | h
  · exact isNonZeno_of_caratheodory_infinite e hp hTheta hrP0 hrP1 hrV0 hrV1 h hx0 hinf
  · exact (not_forall_step_of_noSource e hp hTheta hrP0 hrP1 hrV0 hrV1
      (by linarith [hp.hkappa1, hp.hkappa2]) (by linarith [hp.hkappa1, hp.hkappa2]) hx0
      hinf).elim

end NonZeno

/-! ## Unicité de l'exécution hybride (`prop:A-execution-hybride-unique`, partie unicité) -/

section Uniqueness

variable [NeZero N] {G0 : Graph N}
  {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV : ℝ} {t0 : ℝ} {x0 : StateVec N d}

omit [NeZero N] in
private theorem jumpNode_congr {z z' : ContinuousState N d} (hz : z = z') (Θ : ℝ)
    (h : ∃ i, z.P i = Θ) (h' : ∃ i, z'.P i = Θ) : jumpNode z Θ h = jumpNode z' Θ h' := by
  subst hz; rfl

variable (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
  (e1 e2 : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta
    rP rV t0 x0)
include hp

/-- Un pas de `e1` et un flot final de `e2` partant des mêmes données sont incompatibles. -/
theorem step_finalFlow_incompatible {j : ℕ} (hs : e1.segStart j = e2.segStart j)
    (hg : e1.graph j = e2.graph j)
    (hx : e1.state j (e1.segStart j) = e2.state j (e2.segStart j))
    (h1 : IsCaratheodoryStep e1 j) (h2 : IsCaratheodoryFinalFlow e2 j) : False := by
  obtain ⟨⟨hc1, hs1, -⟩, ⟨hguard, -⟩⟩ := h1
  obtain ⟨hc2, hs2, hg2⟩ := h2
  have hab := e1.segStart_le_succ j
  rw [← hs] at hc2 hs2 hg2 hx
  rw [← hx, ← hg] at hs2
  have hsub : Icc (e1.segStart j) (e1.segStart (j + 1)) ⊆ Ici (e1.segStart j) :=
    Icc_subset_Ici_self
  have heq := eqOn_Icc_of_caratheodorySolutionOn hp hab _ hc1 (hc2.mono hsub)
    hs1 (solOn_mono hs2 hsub)
  have := heq ⟨hab, le_rfl⟩
  rw [this] at hguard
  exact hg2 _ hab hguard

/-- Deux pas partant des mêmes données ont la même fin de segment, coïncident sur le segment, et
produisent les mêmes données au point de base suivant. -/
theorem step_step_agree {j : ℕ} (hs : e1.segStart j = e2.segStart j)
    (hg : e1.graph j = e2.graph j)
    (hx : e1.state j (e1.segStart j) = e2.state j (e2.segStart j))
    (h1 : IsCaratheodoryStep e1 j) (h2 : IsCaratheodoryStep e2 j) :
    e1.segStart (j + 1) = e2.segStart (j + 1)
    ∧ EqOn (e1.state j) (e2.state j) (Icc (e1.segStart j) (e1.segStart (j + 1)))
    ∧ e1.graph (j + 1) = e2.graph (j + 1)
    ∧ e1.state (j + 1) (e1.segStart (j + 1)) = e2.state (j + 1) (e2.segStart (j + 1)) := by
  obtain ⟨⟨hc1, hs1, hng1⟩, ⟨hguard1, hgr1, hst1⟩⟩ := h1
  obtain ⟨⟨hc2, hs2, hng2⟩, ⟨hguard2, hgr2, hst2⟩⟩ := h2
  have hab1 := e1.segStart_le_succ j
  have hab2 := e2.segStart_le_succ j
  rw [← hs] at hab2 hc2 hs2 hng2 hx
  rw [← hx, ← hg] at hs2
  -- coïncidence sur le plus petit des deux segments
  have hagree : ∀ b, b ≤ e1.segStart (j + 1) → b ≤ e2.segStart (j + 1) →
      EqOn (e1.state j) (e2.state j) (Icc (e1.segStart j) b) := by
    intro b hb1 hb2 t ht
    have hsub1 : Icc (e1.segStart j) t ⊆ Icc (e1.segStart j) (e1.segStart (j + 1)) := Icc_subset_Icc_right (ht.2.trans hb1)
    have hsub2 : Icc (e1.segStart j) t ⊆ Icc (e1.segStart j) (e2.segStart (j + 1)) := Icc_subset_Icc_right (ht.2.trans hb2)
    exact eqOn_Icc_of_caratheodorySolutionOn hp ht.1 _ (hc1.mono hsub1) (hc2.mono hsub2)
      (solOn_mono hs1 hsub1) (solOn_mono hs2 hsub2) ⟨ht.1, le_rfl⟩
  have hend : e1.segStart (j + 1) = e2.segStart (j + 1) := by
    rcases lt_trichotomy (e1.segStart (j + 1)) (e2.segStart (j + 1)) with hlt | heq | hgt
    · exfalso
      have := hagree _ le_rfl hlt.le ⟨hab1, le_rfl⟩
      rw [this] at hguard1
      exact hng2 _ ⟨hab1, hlt⟩ hguard1
    · exact heq
    · exfalso
      have := hagree _ hgt.le le_rfl ⟨hab2, le_rfl⟩
      rw [← this] at hguard2
      exact hng1 _ ⟨hab2, hgt⟩ hguard2
  have hagree' := hagree _ le_rfl hend.le
  have hb : e1.state j (e1.segStart (j + 1)) = e2.state j (e2.segStart (j + 1)) := by
    rw [← hend]; exact hagree' ⟨hab1, le_rfl⟩
  refine ⟨hend, hagree', ?_, ?_⟩
  · rw [hgr1, hgr2, hg]
    have hz := congrArg stateVecToContinuousState hb
    congr 1
    · exact jumpNode_congr hz Theta _ _
  · rw [hst1, hst2, hb]

/-- Deux flots finals partant des mêmes données coïncident. -/
theorem final_final_agree {j : ℕ} (hs : e1.segStart j = e2.segStart j)
    (hg : e1.graph j = e2.graph j)
    (hx : e1.state j (e1.segStart j) = e2.state j (e2.segStart j))
    (h1 : IsCaratheodoryFinalFlow e1 j) (h2 : IsCaratheodoryFinalFlow e2 j) :
    EqOn (e1.state j) (e2.state j) (Ici (e1.segStart j)) := by
  obtain ⟨hc1, hs1, -⟩ := h1
  obtain ⟨hc2, hs2, -⟩ := h2
  rw [← hs] at hc2 hs2 hx
  rw [← hx, ← hg] at hs2
  exact eqOn_Ici_of_caratheodorySolutionOn hp _ _ hc1 hc2 hs1 hs2

/-- **Unicité de l'exécution hybride** (`prop:A-execution-hybride-unique`) : deux exécutions de
Carathéodory de mêmes données ont les mêmes indices actifs ; à chacun, mêmes temps de base, même
graphe, et soit deux pas de même fin coïncidant sur le segment, soit deux flots finals
coïncidant sur `[segStart j, +∞)`. Le déterminisme provient des conventions du modèle : priorité
du saut, plus petit indice (`jumpNode`), départage des similarités par indice
(`rewiredGraph`). -/
theorem caratheodoryExecution_unique (h1 : IsCaratheodoryExecution e1)
    (h2 : IsCaratheodoryExecution e2) (j : ℕ) (hact : ∀ k < j, IsCaratheodoryStep e1 k) :
    (∀ k < j, IsCaratheodoryStep e2 k)
    ∧ e1.segStart j = e2.segStart j ∧ e1.graph j = e2.graph j
    ∧ ((IsCaratheodoryStep e1 j ∧ IsCaratheodoryStep e2 j
          ∧ e1.segStart (j + 1) = e2.segStart (j + 1)
          ∧ EqOn (e1.state j) (e2.state j) (Icc (e1.segStart j) (e1.segStart (j + 1))))
      ∨ (IsCaratheodoryFinalFlow e1 j ∧ IsCaratheodoryFinalFlow e2 j
          ∧ EqOn (e1.state j) (e2.state j) (Ici (e1.segStart j)))) := by
  -- invariant sur les points de base
  have base : ∀ j, (∀ k < j, IsCaratheodoryStep e1 k) →
      (∀ k < j, IsCaratheodoryStep e2 k) ∧ e1.segStart j = e2.segStart j
      ∧ e1.graph j = e2.graph j ∧ e1.state j (e1.segStart j) = e2.state j (e2.segStart j) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun k hk => absurd hk (Nat.not_lt_zero k), by rw [e1.segStart_zero,
        e2.segStart_zero], by rw [e1.graph_zero, e2.graph_zero], ?_⟩
      rw [e1.segStart_zero, e2.segStart_zero, e1.state_zero_t0, e2.state_zero_t0]
    | succ j ih =>
      intro hact
      obtain ⟨hact2, hs, hg, hx⟩ := ih (fun k hk => hact k (Nat.lt_succ_of_lt hk))
      have hstep1 := hact j (Nat.lt_succ_self j)
      have hstep2 : IsCaratheodoryStep e2 j := by
        rcases h2.step_or_final e2 hact2 with h | h
        · exact h
        · exact (step_finalFlow_incompatible hp e1 e2 hs hg hx hstep1 h).elim
      obtain ⟨hs', -, hg', hx'⟩ := step_step_agree hp e1 e2 hs hg hx hstep1 hstep2
      refine ⟨fun k hk => ?_, hs', hg', hx'⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
      · exact hact2 k hk
      · exact hk ▸ hstep2
  obtain ⟨hact2, hs, hg, hx⟩ := base j hact
  refine ⟨hact2, hs, hg, ?_⟩
  rcases h1.step_or_final e1 hact with hst1 | hfin1 <;>
    rcases h2.step_or_final e2 hact2 with hst2 | hfin2
  · obtain ⟨hs', heq, -, -⟩ := step_step_agree hp e1 e2 hs hg hx hst1 hst2
    exact Or.inl ⟨hst1, hst2, hs', heq⟩
  · exact (step_finalFlow_incompatible hp e1 e2 hs hg hx hst1 hfin2).elim
  · exact (step_finalFlow_incompatible hp e2 e1 hs.symm hg.symm hx.symm hst2 hfin1).elim
  · exact Or.inr ⟨hfin1, hfin2, final_final_agree hp e1 e2 hs hg hx hfin1 hfin2⟩

/-- **Unicité sur les domaines hybrides** : deux exécutions de Carathéodory de mêmes données
ont le MÊME domaine hybride valide. -/
theorem hybridDomain_subset (h1 : IsCaratheodoryExecution e1)
    (h2 : IsCaratheodoryExecution e2) : hybridDomain e1 ⊆ hybridDomain e2 := by
  rintro ⟨t, j⟩ ⟨hact, hcase⟩
  obtain ⟨hact2, hs, -, hdisj⟩ := caratheodoryExecution_unique hp e1 e2 h1 h2 j hact
  refine ⟨hact2, ?_⟩
  rcases hcase with ⟨hst1, ht⟩ | ⟨hfin1, ht⟩ <;>
    rcases hdisj with ⟨hst1', hst2, hs', -⟩ | ⟨hfin1', hfin2, -⟩
  · exact Or.inl ⟨hst2, by simpa [hs, hs'] using ht⟩
  · exact (not_step_and_finalFlow e1 hst1 hfin1').elim
  · exact (not_step_and_finalFlow e1 hst1' hfin1).elim
  · exact Or.inr ⟨hfin2, by simpa [hs] using ht⟩

theorem hybridDomain_eq (h1 : IsCaratheodoryExecution e1)
    (h2 : IsCaratheodoryExecution e2) : hybridDomain e1 = hybridDomain e2 :=
  (hybridDomain_subset hp e1 e2 h1 h2).antisymm (hybridDomain_subset hp e2 e1 h2 h1)

/-- **Unicité de l'arc hybride** : sur le domaine hybride commun, les deux exécutions ont le même
graphe et le même état. Rien n'est affirmé hors du domaine, où les fonctions Lean sont des
prolongements arbitraires. -/
theorem eq_on_hybridDomain (h1 : IsCaratheodoryExecution e1)
    (h2 : IsCaratheodoryExecution e2) :
    ∀ q ∈ hybridDomain e1, e1.graph q.2 = e2.graph q.2 ∧ e1.state q.2 q.1 = e2.state q.2 q.1 := by
  rintro ⟨t, j⟩ ⟨hact, hcase⟩
  obtain ⟨-, -, hg, hdisj⟩ := caratheodoryExecution_unique hp e1 e2 h1 h2 j hact
  refine ⟨hg, ?_⟩
  rcases hcase with ⟨hst1, ht⟩ | ⟨hfin1, ht⟩ <;>
    rcases hdisj with ⟨hst1', -, -, heq⟩ | ⟨hfin1', -, heq⟩
  · exact heq ht
  · exact (not_step_and_finalFlow e1 hst1 hfin1').elim
  · exact (not_step_and_finalFlow e1 hst1' hfin1).elim
  · exact heq ht

end Uniqueness

end IWS
