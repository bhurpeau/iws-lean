import IWS.AnnexB.FlowEstimate

/-!
# Annexe B, B3a : temps de séjour et comptage des sauts

Référence : `Volume_I/Annexes/IWS_ANNEXE_B.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
section `annexe-energie-temps-sejour`. Dossiers : `docs/AnnexB/B0_conception.md`,
`docs/AnnexB/B0_propositions.md` (PD-B-ν), `docs/AnnexB/B2_rapport.md`.

## Contenu

* Bornes `‖H_i‖ ≤ √(2K/(c⁻m₀))`, `‖V_i‖ ≤ √(2K/c⁻)` sous l'enveloppe `ℒ ≤ K`, et majoration
  `Ṗ_i ≤ ν(K)` du champ de pression (le terme `-κ₃P_i` est supprimé grâce à `P_i ≥ 0`).
* Croissance intégrée de la pression sur un segment de Carathéodory (forme de Volterra de A).
* Effet des sauts : `P_i⁺ = r_PΘ` pour le nœud qui saute, `P_i` inchangée pour les autres,
  `P_i⁺ ≤ P_i⁻` dans tous les cas.
* Accumulation entre deux sauts et **inégalité de temps de séjour sans division**
  `(1-r_P)Θ ≤ ν(K)·(t_k - t_j)`, puis spécialisations `ν(K) > 0` (`δ(K) ≤ t_k - t_j`) et
  `ν(K) = 0` (aucune répétition).
* Pas de répétition d'un nœud dans une cascade, au plus un saut par nœud et au plus `N` sauts dans
  une fenêtre semi-ouverte `[s, s+T)` avec `T > 0` et `T·ν(K) ≤ (1-r_P)Θ` (PD-B-ν).

## Conventions hybrides

* Le saut d'indice hybride `j` est celui de l'état `state j` à l'instant `segStart (j+1)` ; son
  **temps continu** est `segStart (j+1)`. Plusieurs sauts d'indices distincts peuvent avoir le
  même temps continu (cascade) : l'ordre hybride est celui des indices.
* `JumpsAt e j i` : le saut d'indice `j` est déclenché par le nœud `i` (`jumpNode` de A).
* Une fenêtre `[s, s+T)` contient le saut `j` si `segStart (j+1) ∈ Ico s (s+T)`.

## Hypothèse d'enveloppe (précaution pour B3b)

L'enveloppe `ℒ ≤ K` n'est requise que sur les **états précédant** le saut considéré : pour deux
sauts d'indices `j < k`, sur les segments d'indices `m` avec `j < m ≤ k`, temps de segment
compris, donc jusqu'à l'état pré-saut `state k (segStart (k+1))`. L'état **après** le dernier
saut n'est jamais supposé dans l'enveloppe. Aucun retard n'est supposé pour le premier saut d'un
nœud.

B3a établit un comptage **conditionnel** sous une enveloppe déclarée ; la préservation de cette
enveloppe relève de B3b.
-/

namespace IWS.AnnexB

open IWS _root_.Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

variable {N d : ℕ}

/-! ## Bornes sous enveloppe énergétique -/

section Envelope

variable {P : EnergyParams N d} (h : EnergyHyp P)
include h

/-- `‖H_i‖ ≤ √(2K/(c⁻m₀))` sous `ℒ ≤ K`. -/
theorem norm_H_le_of_lyapL_le {K : ℝ} {z : ContinuousState N d}
    (hK : lyapL P.lam P.eps z ≤ K) (i : Fin N) :
    ‖z.H i‖ ≤ √(2 * K / (P.cminus * P.m0)) :=
  (h.norm_H_le_lyapL z i).trans (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (by linarith) (mul_pos h.cminus_pos h.m0_pos).le))

/-- `‖V_i‖ ≤ √(2K/c⁻)` sous `ℒ ≤ K`. -/
theorem norm_V_le_of_lyapL_le {K : ℝ} {z : ContinuousState N d}
    (hK : lyapL P.lam P.eps z ≤ K) (i : Fin N) :
    ‖z.V i‖ ≤ √(2 * K / P.cminus) :=
  (h.norm_V_le_lyapL z i).trans (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (by linarith) h.cminus_pos.le))

/-- **Majoration du champ de pression** : `κ₁‖H_i‖ + κ₂‖V_i‖ - κ₃P_i ≤ ν(K)` sous `ℒ ≤ K`,
`P_i ≥ 0` et `κ₁, κ₂, κ₃ ≥ 0`. -/
theorem F_A_P_le_nu {kappa3 : ℝ} (hk1 : 0 ≤ P.kappa1) (hk2 : 0 ≤ P.kappa2) (hk3 : 0 ≤ kappa3)
    {K : ℝ} {z : ContinuousState N d} (hK : lyapL P.lam P.eps z ≤ K) {i : Fin N}
    (hP : 0 ≤ z.P i) : F_A_P P.kappa1 P.kappa2 kappa3 z i ≤ P.nu K := by
  unfold F_A_P EnergyParams.nu
  have h1 := mul_le_mul_of_nonneg_left (norm_H_le_of_lyapL_le h hK i) hk1
  have h2 := mul_le_mul_of_nonneg_left (norm_V_le_of_lyapL_le h hK i) hk2
  nlinarith [mul_nonneg hk3 hP]

end Envelope

/-! ## Croissance de la pression sur un segment -/

section Segment

variable {G : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ}
  {u : ℝ → Fin N → InternalVec d}

/-- **Estimation intégrée de la croissance de pression** : sur un segment de Carathéodory, si le
champ de pression du nœud `i` est majoré par `c` sur `[s,t] ⊆ [a,b]`, alors
`P_i(t) ≤ P_i(s) + c(t-s)`. Forme intégrale de Volterra (`segment_facts`, A). -/
theorem P_le_add_segment [NeZero N]
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → StateVec N d} (hc : ContinuousOn γ (Icc a b))
    (hs : IsCaratheodorySolutionOn γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) a (γ a) (Icc a b))
    (i : Fin N) {c s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hbound : ∀ r ∈ Icc s t,
      F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (γ r)) i ≤ c) :
    (stateVecToContinuousState (γ t)).P i
      ≤ (stateVecToContinuousState (γ s)).P i + c * (t - s) := by
  have hV := (segment_facts hp hab hc hs).2.2.2 i
  set f : ℝ → ℝ := fun r => F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (γ r)) i
    with hf
  have hfc : ContinuousOn f (Icc a b) := by
    have hH := continuousOn_H_of_bundle γ _ i hc
    have hVc := continuousOn_V_of_bundle γ _ i hc
    have hPc := continuousOn_P_of_bundle γ _ i hc
    exact ((continuousOn_const.mul hH.norm).add (continuousOn_const.mul hVc.norm)).sub
      (continuousOn_const.mul hPc)
  have hint : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, IntervalIntegrable f volume x y :=
    fun x hx y hy => (hfc.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hsm : s ∈ Icc a b := ⟨has, hst.trans htb⟩
  have htm : t ∈ Icc a b := ⟨has.trans hst, htb⟩
  rw [hV t htm, hV s hsm]
  have hsub : (∫ r in a..t, f r) - (∫ r in a..s, f r) = ∫ r in s..t, f r :=
    intervalIntegral.integral_interval_sub_left (hint a ha t htm) (hint a ha s hsm)
  have hle : ∫ r in s..t, f r ≤ ∫ _ in s..t, c :=
    intervalIntegral.integral_mono_on hst (hint s hsm t htm) intervalIntegrable_const hbound
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

end Segment

/-! ## Effet des sauts sur la pression -/

section JumpPressure

/-- Le nœud qui saute repart de `r_PΘ`. -/
theorem fullJumpStep_P_jumpNode (z : ContinuousState N d) (Θ rP rV : ℝ) (h : ∃ i, z.P i = Θ) :
    (fullJumpStep z Θ rP rV).P (jumpNode z Θ h) = rP * Θ := by
  simp [fullJumpStep, h]

/-- La pression des autres nœuds est inchangée. -/
theorem fullJumpStep_P_of_ne (z : ContinuousState N d) (Θ rP rV : ℝ) (h : ∃ i, z.P i = Θ)
    {i : Fin N} (hi : i ≠ jumpNode z Θ h) : (fullJumpStep z Θ rP rV).P i = z.P i := by
  simp [fullJumpStep, h, hi]

/-- Un saut ne fait jamais croître une pression, dès que `r_PΘ ≤ Θ`. -/
theorem fullJumpStep_P_le (z : ContinuousState N d) {Θ rP : ℝ} (rV : ℝ) (hΘ : rP * Θ ≤ Θ)
    (i : Fin N) : (fullJumpStep z Θ rP rV).P i ≤ z.P i := by
  by_cases h : ∃ i, z.P i = Θ
  · by_cases hi : i = jumpNode z Θ h
    · subst hi; rw [fullJumpStep_P_jumpNode, jumpNode_eq_Theta]; exact hΘ
    · rw [fullJumpStep_P_of_ne z Θ rP rV h hi]
  · simp [fullJumpStep, h]

/-- Un saut préserve la positivité des pressions, dès que `0 ≤ r_PΘ`. -/
theorem fullJumpStep_P_nonneg (z : ContinuousState N d) {Θ rP : ℝ} (rV : ℝ) (hΘ : 0 ≤ rP * Θ)
    {i : Fin N} (hz : 0 ≤ z.P i) : 0 ≤ (fullJumpStep z Θ rP rV).P i := by
  by_cases h : ∃ i, z.P i = Θ
  · by_cases hi : i = jumpNode z Θ h
    · subst hi; rw [fullJumpStep_P_jumpNode]; exact hΘ
    · rw [fullJumpStep_P_of_ne z Θ rP rV h hi]; exact hz
  · simpa [fullJumpStep, h] using hz

end JumpPressure

/-! ## Sauts d'une exécution hybride -/

section Execution

variable {G0 : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV t0 : ℝ} {x0 : StateVec N d}

/-- **Le saut d'indice hybride `j` est déclenché par le nœud `i`** : le garde est actif dans
l'état pré-saut `state j (segStart (j+1))` et le nœud sélectionné par `jumpNode` (A) est `i`. -/
def JumpsAt
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) (j : ℕ) (i : Fin N) : Prop :=
  ∃ h : GuardActive (e.state j (e.segStart (j + 1))) Theta,
    jumpNode (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta h = i

variable {e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta
  rP rV t0 x0}

/-- Tout saut activé est déclenché par un nœud. -/
theorem exists_jumpsAt {j : ℕ} (hj : IsEnabledJump e j) : ∃ i, JumpsAt e j i := by
  obtain ⟨h, -, -⟩ := hj
  exact ⟨_, h, rfl⟩

/-- Le nœud déclencheur est unique. -/
theorem JumpsAt.unique {j : ℕ} {i i' : Fin N} (hi : JumpsAt e j i) (hi' : JumpsAt e j i') :
    i = i' := by
  obtain ⟨h, rfl⟩ := hi
  obtain ⟨h', rfl⟩ := hi'
  rfl

/-- Le nœud déclencheur est au seuil dans l'état pré-saut. -/
theorem JumpsAt.P_before {j : ℕ} {i : Fin N} (hi : JumpsAt e j i) :
    (stateVecToContinuousState (e.state j (e.segStart (j + 1)))).P i = Theta := by
  obtain ⟨h, rfl⟩ := hi
  exact jumpNode_eq_Theta _ Theta h

/-- État post-saut, exprimé par `fullJumpStep` (A). -/
theorem stateAfterJump {j : ℕ} (hj : IsEnabledJump e j) :
    stateVecToContinuousState (e.state (j + 1) (e.segStart (j + 1)))
      = fullJumpStep (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta rP rV := by
  obtain ⟨-, -, hjump⟩ := hj
  rw [hjump, stateVecToContinuousState_continuousStateToStateVec]

/-- **Pression du nœud après son propre saut** : `P_i⁺ = r_PΘ`. -/
theorem P_after_own_jump {j : ℕ} {i : Fin N} (hj : IsEnabledJump e j) (hi : JumpsAt e j i) :
    (stateVecToContinuousState (e.state (j + 1) (e.segStart (j + 1)))).P i = rP * Theta := by
  rw [stateAfterJump hj]
  obtain ⟨h, rfl⟩ := hi
  exact fullJumpStep_P_jumpNode _ Theta rP rV h

/-- **Invariance de la pression aux sauts des autres nœuds**. -/
theorem P_after_jump_of_ne {j : ℕ} {i n : Fin N} (hj : IsEnabledJump e j) (hn : JumpsAt e j n)
    (hin : i ≠ n) :
    (stateVecToContinuousState (e.state (j + 1) (e.segStart (j + 1)))).P i
      = (stateVecToContinuousState (e.state j (e.segStart (j + 1)))).P i := by
  rw [stateAfterJump hj]
  obtain ⟨h, rfl⟩ := hn
  exact fullJumpStep_P_of_ne _ Theta rP rV h hin

/-- Aucune pression ne croît à un saut (`r_PΘ ≤ Θ`). -/
theorem P_after_jump_le {j : ℕ} (hj : IsEnabledJump e j) (hΘ : rP * Theta ≤ Theta) (i : Fin N) :
    (stateVecToContinuousState (e.state (j + 1) (e.segStart (j + 1)))).P i
      ≤ (stateVecToContinuousState (e.state j (e.segStart (j + 1)))).P i := by
  rw [stateAfterJump hj]
  exact fullJumpStep_P_le _ rV hΘ i

variable (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
include hp

/-- Positivité des pressions aux débuts de segment, depuis un état initial admissible. -/
theorem P_nonneg_segStart (hrPΘ : 0 ≤ rP * Theta)
    (h0 : ∀ i, 0 ≤ (stateVecToContinuousState x0).P i) (i : Fin N) :
    ∀ j, (∀ k < j, IsCaratheodoryStep e k) →
      0 ≤ (stateVecToContinuousState (e.state j (e.segStart j))).P i
  | 0, _ => by rw [e.segStart_zero, e.state_zero_t0]; exact h0 i
  | j + 1, hk => by
    obtain ⟨⟨hc, hs, -⟩, hjump⟩ := hk j (Nat.lt_succ_self j)
    have ih := P_nonneg_segStart hrPΘ h0 i j
      (fun k hk' => hk k (hk'.trans (Nat.lt_succ_self j)))
    have hab : e.segStart j ≤ e.segStart (j + 1) := e.segStart_mono (Nat.le_succ j)
    have : NeZero N := ⟨fun hN => by subst hN; exact i.elim0⟩
    have hseg := (segment_facts hp hab hc hs).2.1 i (e.segStart (j + 1)) ⟨hab, le_rfl⟩ ih
    rw [stateAfterJump hjump]
    exact fullJumpStep_P_nonneg _ rV hrPΘ hseg

/-- Positivité des pressions sur tout segment d'un pas. -/
theorem P_nonneg_step (hrPΘ : 0 ≤ rP * Theta)
    (h0 : ∀ i, 0 ≤ (stateVecToContinuousState x0).P i) {j : ℕ}
    (hsteps : ∀ m ≤ j, IsCaratheodoryStep e m) (i : Fin N) {t : ℝ}
    (ht : t ∈ Icc (e.segStart j) (e.segStart (j + 1))) :
    0 ≤ (stateVecToContinuousState (e.state j t)).P i := by
  obtain ⟨⟨hc, hs, -⟩, -⟩ := hsteps j le_rfl
  have : NeZero N := ⟨fun hN => by subst hN; exact i.elim0⟩
  exact (segment_facts hp (e.segStart_mono (Nat.le_succ j)) hc hs).2.1 i t ht
    (P_nonneg_segStart hp hrPΘ h0 i j fun k hk => hsteps k hk.le)

end Execution

/-! ## Accumulation et temps de séjour -/

section Dwell

variable {G0 : Graph N} {kappa3 : ℝ} {u : ℝ → Fin N → InternalVec d} {rV t0 : ℝ}
  {x0 : StateVec N d} {P : EnergyParams N d}
  {e : HybridExecution G0 P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 u
    P.Theta P.rP rV t0 x0}

/-- **Accumulation de la pression** à partir d'un début de segment `j₀` : sous l'enveloppe
`ℒ ≤ K` sur les segments `j₀, …, k`, `P_i(t) ≤ P_i(segStart j₀) + ν(K)(t - segStart j₀)` pour tout
`t` du segment `k`. Les sauts intermédiaires (de `i` ou d'autres nœuds) ne font pas croître `P_i`. -/
theorem P_le_accum (h : EnergyHyp P)
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    (hTheta : 0 < P.Theta) (hrP0 : 0 ≤ P.rP) (hrP1 : P.rP < 1)
    (h0 : ∀ i, 0 ≤ (stateVecToContinuousState x0).P i) {K : ℝ} (i : Fin N) (j0 : ℕ) :
    ∀ k, j0 ≤ k → (∀ m ≤ k, IsCaratheodoryStep e m) →
      (∀ m, j0 ≤ m → m ≤ k → ∀ t ∈ Icc (e.segStart m) (e.segStart (m + 1)),
        lyapL P.lam P.eps (stateVecToContinuousState (e.state m t)) ≤ K) →
      ∀ t ∈ Icc (e.segStart k) (e.segStart (k + 1)),
        (stateVecToContinuousState (e.state k t)).P i
          ≤ (stateVecToContinuousState (e.state j0 (e.segStart j0))).P i
            + P.nu K * (t - e.segStart j0) := by
  have : NeZero N := ⟨fun hN => by subst hN; exact i.elim0⟩
  have hrPΘ : 0 ≤ P.rP * P.Theta := mul_nonneg hrP0 hTheta.le
  have hΘ : P.rP * P.Theta ≤ P.Theta := by nlinarith
  -- croissance sur le segment `m`, de `segStart m` à `t`
  have hseg : ∀ m, (∀ m' ≤ m, IsCaratheodoryStep e m') →
      (∀ t ∈ Icc (e.segStart m) (e.segStart (m + 1)),
        lyapL P.lam P.eps (stateVecToContinuousState (e.state m t)) ≤ K) →
      ∀ t ∈ Icc (e.segStart m) (e.segStart (m + 1)),
        (stateVecToContinuousState (e.state m t)).P i
          ≤ (stateVecToContinuousState (e.state m (e.segStart m))).P i
            + P.nu K * (t - e.segStart m) := by
    intro m hsteps hK t ht
    obtain ⟨⟨hc, hs, -⟩, -⟩ := hsteps m le_rfl
    exact P_le_add_segment hp (e.segStart_mono (Nat.le_succ m)) hc hs i le_rfl ht.1 ht.2
      fun r hr => F_A_P_le_nu h hp.hkappa1 hp.hkappa2 hp.hkappa3.le
        (hK r ⟨hr.1, hr.2.trans ht.2⟩)
        (P_nonneg_step hp hrPΘ h0 hsteps i ⟨hr.1, hr.2.trans ht.2⟩)
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro hsteps hK t ht
    exact hseg j0 hsteps (hK j0 le_rfl le_rfl) t ht
  | succ k hjk ih =>
    intro hsteps hK t ht
    have hprev : ∀ m ≤ k, IsCaratheodoryStep e m := fun m hm => hsteps m (hm.trans k.le_succ)
    have hend : e.segStart (k + 1) ∈ Icc (e.segStart k) (e.segStart (k + 1)) :=
      ⟨e.segStart_mono k.le_succ, le_rfl⟩
    have h1 := ih hprev (fun m hm1 hm2 => hK m hm1 (hm2.trans k.le_succ)) _ hend
    have h2 := P_after_jump_le (hsteps k k.le_succ).2 hΘ i
    have h3 := hseg (k + 1) hsteps (hK (k + 1) (hjk.trans k.le_succ) le_rfl) t ht
    linarith

/-- **Inégalité de temps de séjour, sans division** : si le nœud `i` déclenche les sauts
d'indices `j < k`, et si l'enveloppe `ℒ ≤ K` vaut sur les états pré-saut des segments
`j < m ≤ k`, alors `(1-r_P)Θ ≤ ν(K)·(t_k - t_j)`, où `t_j = segStart (j+1)` est le temps continu
du saut `j`. L'état qui suit le saut `k` n'est pas supposé dans l'enveloppe. -/
theorem dwell_le (h : EnergyHyp P)
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    (hTheta : 0 < P.Theta) (hrP0 : 0 ≤ P.rP) (hrP1 : P.rP < 1)
    (h0 : ∀ i, 0 ≤ (stateVecToContinuousState x0).P i) {K : ℝ} {i : Fin N} {j k : ℕ}
    (hjk : j < k) (hsteps : ∀ m ≤ k, IsCaratheodoryStep e m) (hij : JumpsAt e j i)
    (hik : JumpsAt e k i)
    (hK : ∀ m, j < m → m ≤ k → ∀ t ∈ Icc (e.segStart m) (e.segStart (m + 1)),
      lyapL P.lam P.eps (stateVecToContinuousState (e.state m t)) ≤ K) :
    (1 - P.rP) * P.Theta ≤ P.nu K * (e.segStart (k + 1) - e.segStart (j + 1)) := by
  have hacc := P_le_accum h hp hTheta hrP0 hrP1 h0 i (j + 1) k hjk hsteps
    (fun m hm1 hm2 => hK m hm1 hm2) (e.segStart (k + 1))
    ⟨e.segStart_mono k.le_succ, le_rfl⟩
  rw [hik.P_before, P_after_own_jump (hsteps j hjk.le).2 hij] at hacc
  linarith

/-- **Spécialisation `ν(K) > 0`** : deux sauts du même nœud sont séparés d'au moins `δ(K)`. -/
theorem delta_le_dwell (h : EnergyHyp P)
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    (hTheta : 0 < P.Theta) (hrP0 : 0 ≤ P.rP) (hrP1 : P.rP < 1)
    (h0 : ∀ i, 0 ≤ (stateVecToContinuousState x0).P i) {K : ℝ} (hnu : 0 < P.nu K) {i : Fin N}
    {j k : ℕ} (hjk : j < k) (hsteps : ∀ m ≤ k, IsCaratheodoryStep e m) (hij : JumpsAt e j i)
    (hik : JumpsAt e k i)
    (hK : ∀ m, j < m → m ≤ k → ∀ t ∈ Icc (e.segStart m) (e.segStart (m + 1)),
      lyapL P.lam P.eps (stateVecToContinuousState (e.state m t)) ≤ K) :
    P.delta K ≤ e.segStart (k + 1) - e.segStart (j + 1) := by
  have hd := dwell_le h hp hTheta hrP0 hrP1 h0 hjk hsteps hij hik hK
  unfold EnergyParams.delta
  rw [div_le_iff₀ hnu]
  linarith

/-- **Cas `ν(K) = 0`** : sous l'enveloppe, un nœud ne saute jamais deux fois. -/
theorem not_two_jumps_of_nu_eq_zero (h : EnergyHyp P)
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    (hTheta : 0 < P.Theta) (hrP0 : 0 ≤ P.rP) (hrP1 : P.rP < 1)
    (h0 : ∀ i, 0 ≤ (stateVecToContinuousState x0).P i) {K : ℝ} (hnu : P.nu K = 0) {i : Fin N}
    {j k : ℕ} (hjk : j < k) (hsteps : ∀ m ≤ k, IsCaratheodoryStep e m) (hij : JumpsAt e j i)
    (hik : JumpsAt e k i)
    (hK : ∀ m, j < m → m ≤ k → ∀ t ∈ Icc (e.segStart m) (e.segStart (m + 1)),
      lyapL P.lam P.eps (stateVecToContinuousState (e.state m t)) ≤ K) : False := by
  have hd := dwell_le h hp hTheta hrP0 hrP1 h0 hjk hsteps hij hik hK
  rw [hnu, zero_mul] at hd
  nlinarith

/-- **Pas de répétition dans une cascade** : deux sauts d'indices distincts au même temps continu
ne sont pas déclenchés par le même nœud (sous l'enveloppe ; vaut pour toute valeur de `ν(K)`). -/
theorem not_two_jumps_same_time (h : EnergyHyp P)
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    (hTheta : 0 < P.Theta) (hrP0 : 0 ≤ P.rP) (hrP1 : P.rP < 1)
    (h0 : ∀ i, 0 ≤ (stateVecToContinuousState x0).P i) {K : ℝ} {i : Fin N} {j k : ℕ}
    (hjk : j < k) (hsteps : ∀ m ≤ k, IsCaratheodoryStep e m) (hij : JumpsAt e j i)
    (hik : JumpsAt e k i) (htime : e.segStart (j + 1) = e.segStart (k + 1))
    (hK : ∀ m, j < m → m ≤ k → ∀ t ∈ Icc (e.segStart m) (e.segStart (m + 1)),
      lyapL P.lam P.eps (stateVecToContinuousState (e.state m t)) ≤ K) : False := by
  have hd := dwell_le h hp hTheta hrP0 hrP1 h0 hjk hsteps hij hik hK
  rw [htime, sub_self, mul_zero] at hd
  nlinarith

end Dwell

/-! ## Comptage des sauts dans une fenêtre semi-ouverte -/

section Counting

variable {G0 : Graph N} {kappa3 : ℝ} {u : ℝ → Fin N → InternalVec d} {rV t0 : ℝ}
  {x0 : StateVec N d} {P : EnergyParams N d}
  {e : HybridExecution G0 P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 u
    P.Theta P.rP rV t0 x0}

/-- **Au plus un saut par nœud** dans une fenêtre semi-ouverte `[s, s+T)` admissible
(`T > 0`, `T·ν(K) ≤ (1-r_P)Θ`, cas `ν(K) = 0` compris). -/
theorem eq_of_jumpsAt_window (h : EnergyHyp P)
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    (hTheta : 0 < P.Theta) (hrP0 : 0 ≤ P.rP) (hrP1 : P.rP < 1)
    (h0 : ∀ i, 0 ≤ (stateVecToContinuousState x0).P i) {K s T : ℝ}
    (hwin : T * P.nu K ≤ (1 - P.rP) * P.Theta) {i : Fin N} {j k : ℕ}
    (hj : e.segStart (j + 1) ∈ Ico s (s + T)) (hk : e.segStart (k + 1) ∈ Ico s (s + T))
    (hstepsj : ∀ m ≤ j, IsCaratheodoryStep e m) (hstepsk : ∀ m ≤ k, IsCaratheodoryStep e m)
    (hij : JumpsAt e j i) (hik : JumpsAt e k i)
    (hK : ∀ m, min j k < m → m ≤ max j k → ∀ t ∈ Icc (e.segStart m) (e.segStart (m + 1)),
      lyapL P.lam P.eps (stateVecToContinuousState (e.state m t)) ≤ K) : j = k := by
  have hnu : 0 ≤ P.nu K := P.nu_nonneg hp.hkappa1 hp.hkappa2 K
  have hgap : 0 < (1 - P.rP) * P.Theta := mul_pos (by linarith) hTheta
  -- deux sauts `a < b` du même nœud dans la fenêtre sont impossibles
  have key : ∀ a b, a < b → e.segStart (a + 1) ∈ Ico s (s + T) →
      e.segStart (b + 1) ∈ Ico s (s + T) → (∀ m ≤ b, IsCaratheodoryStep e m) →
      JumpsAt e a i → JumpsAt e b i →
      (∀ m, a < m → m ≤ b → ∀ t ∈ Icc (e.segStart m) (e.segStart (m + 1)),
        lyapL P.lam P.eps (stateVecToContinuousState (e.state m t)) ≤ K) → False := by
    intro a b hab ha hb hsteps hia hib hKab
    have hd := dwell_le h hp hTheta hrP0 hrP1 h0 hab hsteps hia hib hKab
    have hΔ : e.segStart (b + 1) - e.segStart (a + 1) < T := by
      linarith [ha.1, hb.2]
    rcases hnu.lt_or_eq with hpos | hzero
    · nlinarith [mul_lt_mul_of_pos_left hΔ hpos]
    · rw [← hzero, zero_mul] at hd; linarith
  rcases lt_trichotomy j k with hlt | heq | hgt
  · exact (key j k hlt hj hk hstepsk hij hik fun m h1 h2 => hK m
      (by rwa [min_eq_left hlt.le]) (by rwa [max_eq_right hlt.le])).elim
  · exact heq
  · exact (key k j hgt hk hj hstepsj hik hij fun m h1 h2 => hK m
      (by rwa [min_eq_right hgt.le]) (by rwa [max_eq_left hgt.le])).elim

/-- **Comptage des sauts d'un nœud** : dans une fenêtre admissible, tout ensemble fini d'indices
de sauts du nœud `i` a au plus un élément. -/
theorem card_jumpsOf_window_le_one (h : EnergyHyp P)
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    (hTheta : 0 < P.Theta) (hrP0 : 0 ≤ P.rP) (hrP1 : P.rP < 1)
    (h0 : ∀ i, 0 ≤ (stateVecToContinuousState x0).P i) {K s T : ℝ}
    (hwin : T * P.nu K ≤ (1 - P.rP) * P.Theta) (i : Fin N) (S : Finset ℕ)
    (hS : ∀ j ∈ S, e.segStart (j + 1) ∈ Ico s (s + T) ∧ JumpsAt e j i)
    (hsteps : ∀ k ∈ S, ∀ m ≤ k, IsCaratheodoryStep e m)
    (hK : ∀ j ∈ S, ∀ k ∈ S, ∀ m, j < m → m ≤ k →
      ∀ t ∈ Icc (e.segStart m) (e.segStart (m + 1)),
        lyapL P.lam P.eps (stateVecToContinuousState (e.state m t)) ≤ K) :
    S.card ≤ 1 := by
  refine Finset.card_le_one.2 fun j hj k hk => ?_
  refine eq_of_jumpsAt_window h hp hTheta hrP0 hrP1 h0 hwin (hS j hj).1 (hS k hk).1
    (hsteps j hj) (hsteps k hk) (hS j hj).2 (hS k hk).2 fun m h1 h2 => ?_
  rcases le_total j k with hle | hle
  · exact hK j hj k hk m (by rwa [min_eq_left hle] at h1) (by rwa [max_eq_right hle] at h2)
  · exact hK k hk j hj m (by rwa [min_eq_right hle] at h1) (by rwa [max_eq_left hle] at h2)

/-- **Au plus `N` sauts dans une fenêtre semi-ouverte** `[s, s+T)` admissible : tout ensemble fini
`S` d'indices de sauts (pas de Carathéodory jusqu'à chacun d'eux) dont les temps continus
`segStart (j+1)` sont dans la fenêtre a au plus `N` éléments. Les sauts simultanés (cascades) sont
comptés séparément, selon l'ordre hybride. L'enveloppe n'est requise que sur les états pré-saut
des segments `m` avec `j < m ≤ k`, `j, k ∈ S`. -/
theorem card_jumps_window_le (h : EnergyHyp P)
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    (hTheta : 0 < P.Theta) (hrP0 : 0 ≤ P.rP) (hrP1 : P.rP < 1)
    (h0 : ∀ i, 0 ≤ (stateVecToContinuousState x0).P i) {K s T : ℝ}
    (hwin : T * P.nu K ≤ (1 - P.rP) * P.Theta) (S : Finset ℕ)
    (hS : ∀ j ∈ S, e.segStart (j + 1) ∈ Ico s (s + T))
    (hsteps : ∀ k ∈ S, ∀ m ≤ k, IsCaratheodoryStep e m)
    (hK : ∀ j ∈ S, ∀ k ∈ S, ∀ m, j < m → m ≤ k →
      ∀ t ∈ Icc (e.segStart m) (e.segStart (m + 1)),
        lyapL P.lam P.eps (stateVecToContinuousState (e.state m t)) ≤ K) :
    S.card ≤ N := by
  classical
  have hex : ∀ j ∈ S, ∃ i, JumpsAt e j i := fun j hj => exists_jumpsAt (hsteps j hj j le_rfl).2
  rcases S.eq_empty_or_nonempty with hS0 | ⟨j0, hj0⟩
  · simp [hS0]
  obtain ⟨i0, -⟩ := hex j0 hj0
  have : Nonempty (Fin N) := ⟨i0⟩
  choose! g hg using hex
  have hinj : Set.InjOn g S := by
    intro j hj k hk hgk
    have hik : JumpsAt e k (g j) := hgk ▸ hg k hk
    refine eq_of_jumpsAt_window h hp hTheta hrP0 hrP1 h0 hwin (hS j hj) (hS k hk)
      (hsteps j hj) (hsteps k hk) (hg j hj) hik fun m h1 h2 => ?_
    rcases le_total j k with hle | hle
    · exact hK j hj k hk m (by rwa [min_eq_left hle] at h1) (by rwa [max_eq_right hle] at h2)
    · exact hK k hk j hj m (by rwa [min_eq_right hle] at h1) (by rwa [max_eq_left hle] at h2)
  calc S.card ≤ (Finset.univ : Finset (Fin N)).card :=
        Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
    _ = N := by simp

/-- Forme ensembliste : l'ensemble des indices de sauts dans la fenêtre est **fini**, de cardinal
au plus `N`. -/
theorem jumps_window_finite_ncard_le (h : EnergyHyp P)
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    (hTheta : 0 < P.Theta) (hrP0 : 0 ≤ P.rP) (hrP1 : P.rP < 1)
    (h0 : ∀ i, 0 ≤ (stateVecToContinuousState x0).P i) {K s T : ℝ}
    (hwin : T * P.nu K ≤ (1 - P.rP) * P.Theta) (J : Set ℕ)
    (hJ : ∀ j ∈ J, e.segStart (j + 1) ∈ Ico s (s + T))
    (hsteps : ∀ k ∈ J, ∀ m ≤ k, IsCaratheodoryStep e m)
    (hK : ∀ j ∈ J, ∀ k ∈ J, ∀ m, j < m → m ≤ k →
      ∀ t ∈ Icc (e.segStart m) (e.segStart (m + 1)),
        lyapL P.lam P.eps (stateVecToContinuousState (e.state m t)) ≤ K) :
    J.Finite ∧ J.ncard ≤ N := by
  have hfin : ∀ S : Finset ℕ, ↑S ⊆ J → S.card ≤ N := fun S hSJ =>
    card_jumps_window_le h hp hTheta hrP0 hrP1 h0 hwin S (fun j hj => hJ j (hSJ hj))
      (fun k hk => hsteps k (hSJ hk)) (fun j hj k hk => hK j (hSJ hj) k (hSJ hk))
  have hJf : J.Finite := by
    by_contra hinf
    obtain ⟨S, hSJ, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    have := hfin S hSJ
    omega
  refine ⟨hJf, ?_⟩
  rw [Set.ncard_eq_toFinset_card J hJf]
  exact hfin _ (by simp)

end Counting

end IWS.AnnexB
