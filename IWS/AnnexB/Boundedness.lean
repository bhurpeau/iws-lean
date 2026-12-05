import IWS.AnnexB.Dwell
import IWS.Core.Hybrid.Existence

/-!
# Annexe B, B3b : combinaison énergétique et bornitude conditionnelle

Référence : `Volume_I/Annexes/IWS_ANNEXE_B.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
sections `annexe-energie-combinaison`, `annexe-energie-resultat-final`
(`prop:B-bornitude-conditionnelle`), `annexe-energie-correction-formulation`. Dossiers :
`docs/AnnexB/B0_conception.md`, `docs/AnnexB/B0_propositions.md` (CN-B-ZR, CN-B-ζ, PD-B-ν,
PR-B-A, PR-B-franch), rapports B1, B2, B3a.

## Structure

1. **Application affine de flot** `F_T(x) = e^{-2aT}x + R_∞(1-e^{-2aT})` (`flowBound`) :
   composition, monotonie, majoration par `max(x, R_∞)`, `F_T(Jx) ≤ J F_T(x)` pour `J ≥ 1`.
2. **Combinaison sur un préfixe hybride** (`lyapL_le_prefix`) :
   `ℒ(t₂,j₂) ≤ (1+q)^{j₂-j₁} F_{t₂-t₁}(ℒ(t₁,j₁))`, facteur exact conservé.
3. **Fenêtres** `[w, w+T)`, `w = t₀ + nT` (`winStart`), et **invariant d'enveloppe**
   (`EnvInv`) en tout point `(t,j)` du domaine :
   `ℒ(t,j) ≤ (1+q)^{c} F_{t-w(t)}(R)` et `c ≤ N`, où `c` est le nombre de sauts d'indice
   `< j` dont le temps continu est dans `[w(t), t]`.
4. **Récurrence sur l'indice hybride** : prolongement par un segment de flot (fenêtres coupant le
   segment, retour sous `R` aux frontières, segments de durée nulle) et prolongement par un saut
   (comptage de B3a **avant** le saut, puis borne de saut).
5. **Proposition finale** (`lyapL_le_Rhat`) : `ℒ ≤ R̂` en tout point du domaine hybride, bornes
   sur `H_i`, `V_i`, corollaires `(Z_R^♯)` et existence (A).
6. **Témoin de non-vacuité** sans forçage.

## Non-circularité

Le saut d'indice `j` est compté (B3a, `card_jumps_window_le`) à l'aide de l'enveloppe sur les
seuls états **pré-saut** d'indices `≤ j`, déjà contrôlés par l'hypothèse de récurrence. L'état
post-saut n'est contrôlé qu'**ensuite**, par la borne de saut `ℒ⁺ ≤ (1+q)ℒ⁻` (B1) et le compte
`c + 1 ≤ N` ainsi obtenu. La récurrence porte sur l'indice hybride ; tout point du domaine a un
indice fini, si bien qu'aucune hypothèse de non-Zénonicité n'est nécessaire.
-/

namespace IWS.AnnexB

open IWS _root_.Real MeasureTheory Set Filter Topology

variable {N d : ℕ}

/-! ## Application affine de flot -/

section FlowBound

variable (P : EnergyParams N d)

/-- `F_T(x) = e^{-2aT}x + R_∞(1-e^{-2aT})` : majorant de flot de durée `T` (B2). -/
noncomputable def flowBound (T x : ℝ) : ℝ :=
  Real.exp (-2 * P.a * T) * x + P.Rinf * (1 - Real.exp (-2 * P.a * T))

variable {P}

theorem flowBound_zero (x : ℝ) : flowBound P 0 x = x := by simp [flowBound]

/-- **Composition** : `F_{T₁} ∘ F_{T₂} = F_{T₁+T₂}`. -/
theorem flowBound_comp (T1 T2 x : ℝ) :
    flowBound P T1 (flowBound P T2 x) = flowBound P (T1 + T2) x := by
  unfold flowBound
  have h : Real.exp (-2 * P.a * (T1 + T2))
      = Real.exp (-2 * P.a * T1) * Real.exp (-2 * P.a * T2) := by
    rw [← Real.exp_add]; ring_nf
  rw [h]; ring

/-- **Monotonie** en `x`. -/
theorem flowBound_mono (T : ℝ) {x y : ℝ} (hxy : x ≤ y) : flowBound P T x ≤ flowBound P T y := by
  unfold flowBound
  have := Real.exp_pos (-2 * P.a * T)
  nlinarith

theorem exp_neg_two_a_le_one (h : EnergyHyp P) {T : ℝ} (hT : 0 ≤ T) :
    Real.exp (-2 * P.a * T) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [h.a_pos])

/-- **Majoration par `max(x, R_∞)`**. -/
theorem flowBound_le_max (h : EnergyHyp P) {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    flowBound P T x ≤ max x P.Rinf := by
  unfold flowBound
  have h1 := exp_neg_two_a_le_one h hT
  have h0 := Real.exp_pos (-2 * P.a * T)
  have hx := le_max_left x P.Rinf
  have hr := le_max_right x P.Rinf
  nlinarith

/-- **`F_T(Jx) ≤ J F_T(x)`** pour `J ≥ 1`, `T ≥ 0` (`R_∞ ≥ 0`). -/
theorem flowBound_mul_le (h : EnergyHyp P) {T J : ℝ} (hT : 0 ≤ T) (hJ : 1 ≤ J) (x : ℝ) :
    flowBound P T (J * x) ≤ J * flowBound P T x := by
  unfold flowBound
  have h1 := exp_neg_two_a_le_one h hT
  have hR := h.Rinf_nonneg
  nlinarith [mul_nonneg (mul_nonneg hR (sub_nonneg.2 h1)) (sub_nonneg.2 hJ)]

theorem flowBound_nonneg (h : EnergyHyp P) {T x : ℝ} (hT : 0 ≤ T) (hx : 0 ≤ x) :
    0 ≤ flowBound P T x := by
  unfold flowBound
  have h1 := exp_neg_two_a_le_one h hT
  have h0 := Real.exp_pos (-2 * P.a * T)
  have hR := h.Rinf_nonneg
  nlinarith

/-- Si `R_∞ ≤ x`, le flot ne fait pas croître le majorant. -/
theorem flowBound_le_self (h : EnergyHyp P) {T x : ℝ} (hT : 0 ≤ T) (hx : P.Rinf ≤ x) :
    flowBound P T x ≤ x :=
  (flowBound_le_max h hT x).trans (max_le le_rfl hx)

/-- Forme du manuscrit : `F_T(x) ≤ e^{-2aT}x + R_∞`. -/
theorem flowBound_le_weak (h : EnergyHyp P) (T x : ℝ) :
    flowBound P T x ≤ Real.exp (-2 * P.a * T) * x + P.Rinf := by
  unfold flowBound
  have h0 := Real.exp_pos (-2 * P.a * T)
  have hR := h.Rinf_nonneg
  nlinarith

/-- `(1+q)^c ≤ r_J` pour `c ≤ N`. -/
theorem pow_one_add_q_le_rJ (h : EnergyHyp P) {c : ℕ} (hc : c ≤ N) : (1 + P.q) ^ c ≤ P.rJ :=
  pow_le_pow_right₀ (by linarith [h.q_nonneg]) hc

theorem one_le_pow_one_add_q (h : EnergyHyp P) (c : ℕ) : 1 ≤ (1 + P.q) ^ c :=
  one_le_pow₀ (by linarith [h.q_nonneg])

end FlowBound

/-! ## Fenêtres semi-ouvertes -/

section Windows

/-- Début de la fenêtre `[t₀ + nT, t₀ + (n+1)T)` contenant `t` (`n = ⌊(t-t₀)/T⌋`). -/
noncomputable def winStart (t0 T t : ℝ) : ℝ := t0 + (⌊(t - t0) / T⌋₊ : ℝ) * T

variable {t0 T : ℝ}

theorem winStart_eq (hT : 0 < T) {t : ℝ} (n : ℕ) (h1 : t0 + n * T ≤ t) (h2 : t < t0 + n * T + T) :
    winStart t0 T t = t0 + n * T := by
  unfold winStart
  have hx : (n : ℝ) ≤ (t - t0) / T := by rw [le_div_iff₀ hT]; linarith
  have hx' : (t - t0) / T < n + 1 := by rw [div_lt_iff₀ hT]; linarith
  rw [(Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hx)).2 ⟨hx, hx'⟩]

theorem winStart_le (hT : 0 < T) {t : ℝ} (ht : t0 ≤ t) : winStart t0 T t ≤ t := by
  unfold winStart
  have h := Nat.floor_le (div_nonneg (sub_nonneg.2 ht) hT.le)
  have := (le_div_iff₀ hT).1 h
  linarith

theorem lt_winStart_add (hT : 0 < T) (t : ℝ) : t < winStart t0 T t + T := by
  unfold winStart
  have h := Nat.lt_floor_add_one ((t - t0) / T)
  have := (div_lt_iff₀ hT).1 h
  linarith

theorem le_winStart (hT : 0 < T) {t : ℝ} : t0 ≤ winStart t0 T t := by
  unfold winStart; have := Nat.cast_nonneg (α := ℝ) ⌊(t - t0) / T⌋₊; nlinarith

/-- Deux instants `a ≤ t` avec `w(t) ≤ a` sont dans la même fenêtre. -/
theorem winStart_eq_of_le (hT : 0 < T) {a t : ℝ} (hw : winStart t0 T t ≤ a)
    (hat : a ≤ t) : winStart t0 T a = winStart t0 T t := by
  have h2 : a < t0 + (⌊(t - t0) / T⌋₊ : ℝ) * T + T := by
    have := lt_winStart_add (t0 := t0) hT t; unfold winStart at this; linarith
  rw [winStart_eq hT _ hw h2]; rfl

end Windows

/-! ## Un segment de flot coupé par des frontières de fenêtres -/

section SegmentWindows

variable {P : EnergyParams N d}

/-- Fin de fenêtre (CN-B-ZR) : `r_J F_T(R) ≤ R`, d'où `(1+q)^c F_T(R) ≤ R` pour `c ≤ N`. -/
theorem pow_mul_flowBound_le (h : EnergyHyp P) {R T : ℝ} {c : ℕ} (hc : c ≤ N) (hT : 0 ≤ T)
    (hR : 0 ≤ R) (hcontr : P.rJ * Real.exp (-2 * P.a * T) ≤ 1 / 2)
    (hRb : 2 * P.rJ * P.Rinf ≤ R) : (1 + P.q) ^ c * flowBound P T R ≤ R := by
  have hF := flowBound_nonneg h hT hR
  have h1 : (1 + P.q) ^ c * flowBound P T R ≤ P.rJ * flowBound P T R :=
    mul_le_mul_of_nonneg_right (pow_one_add_q_le_rJ h hc) hF
  have h2 : P.rJ * flowBound P T R ≤ P.rJ * (Real.exp (-2 * P.a * T) * R + P.Rinf) :=
    mul_le_mul_of_nonneg_left (flowBound_le_weak h T R) h.rJ_pos.le
  have h3 := window_step (b := P.b) h.a_pos hR hcontr
    (by rw [← P.two_rJ_Rinf_eq h.a_pos]; exact hRb)
  have h4 : P.Rinf = P.b / (2 * P.a) := rfl
  rw [h4] at h2
  linarith

/-- **Prolongement par un segment de flot** (abstrait). `L` vérifie l'estimation de flot sur
`[a,b]` ; en `a`, `L a ≤ (1+q)^c F_{a-w(a)}(R)` avec `c ≤ N`. Alors en tout `t ∈ [a,b]` :
* si `w(t) ≤ a` (même fenêtre que `a`), `L t ≤ (1+q)^c F_{t-w(t)}(R)` ;
* sinon (le segment franchit la frontière `w(t)`), `L t ≤ F_{t-w(t)}(R)` : retour sous `R` à
  chaque frontière intérieure au segment. -/
theorem segment_window (h : EnergyHyp P) {t0 T R a b : ℝ} {L : ℝ → ℝ} {c : ℕ} (hT : 0 < T)
    (hta : t0 ≤ a) (hR : 0 ≤ R) (hcontr : P.rJ * Real.exp (-2 * P.a * T) ≤ 1 / 2)
    (hRb : 2 * P.rJ * P.Rinf ≤ R)
    (hflow : ∀ t1 t2, a ≤ t1 → t1 ≤ t2 → t2 ≤ b → L t2 ≤ flowBound P (t2 - t1) (L t1))
    (ha : L a ≤ (1 + P.q) ^ c * flowBound P (a - winStart t0 T a) R) (hc : c ≤ N) :
    ∀ t ∈ Icc a b, L t ≤ (1 + P.q) ^ (if winStart t0 T t ≤ a then c else 0)
      * flowBound P (t - winStart t0 T t) R := by
  have hJ : 1 ≤ (1 + P.q) ^ c := one_le_pow_one_add_q h c
  have hRinf : P.Rinf ≤ R := by
    have := h.one_le_rJ; have := h.Rinf_nonneg; nlinarith
  have hend := pow_mul_flowBound_le h hc hT.le hR hcontr hRb
  -- chaîne : flot depuis `a` dans la fenêtre `[w, w+T)` de `a`
  have chain : ∀ t, a ≤ t → t ≤ b → winStart t0 T a ≤ a →
      L t ≤ (1 + P.q) ^ c * flowBound P (t - winStart t0 T a) R := by
    intro t hat htb hwa
    calc L t ≤ flowBound P (t - a) (L a) := hflow a t le_rfl hat htb
      _ ≤ flowBound P (t - a) ((1 + P.q) ^ c * flowBound P (a - winStart t0 T a) R) :=
          flowBound_mono _ ha
      _ ≤ (1 + P.q) ^ c * flowBound P (t - a) (flowBound P (a - winStart t0 T a) R) :=
          flowBound_mul_le h (by linarith) hJ _
      _ = (1 + P.q) ^ c * flowBound P (t - winStart t0 T a) R := by
          rw [flowBound_comp]; ring_nf
  -- frontières intérieures au segment : retour sous `R`
  have Q : ∀ n : ℕ, a < t0 + n * T → t0 + n * T ≤ b → L (t0 + n * T) ≤ R := by
    intro n
    induction n with
    | zero => intro h1; simp at h1; linarith
    | succ n ih =>
      intro h1 h2
      push_cast at h1 h2 ⊢
      by_cases hn : t0 + n * T ≤ a
      · have hw : winStart t0 T a = t0 + n * T := winStart_eq hT n hn (by linarith)
        have := chain (t0 + (n + 1) * T) h1.le h2 (hw ▸ hn)
        rw [hw, show t0 + (n + 1) * T - (t0 + n * T) = T by ring] at this
        linarith
      · rw [not_le] at hn
        have hprev := ih hn (by nlinarith)
        calc L (t0 + (n + 1) * T)
            ≤ flowBound P (t0 + (n + 1) * T - (t0 + n * T)) (L (t0 + n * T)) :=
              hflow _ _ hn.le (by nlinarith) h2
          _ ≤ flowBound P T R := by
              rw [show t0 + (n + 1) * T - (t0 + n * T) = T by ring]
              exact flowBound_mono _ hprev
          _ ≤ R := flowBound_le_self h hT.le hRinf
  intro t ht
  split_ifs with hw
  · have hwa := winStart_eq_of_le hT hw ht.1
    have := chain t ht.1 ht.2 (hwa ▸ hw)
    rwa [hwa] at this
  · rw [not_le] at hw
    have hwt : winStart t0 T t ≤ t := winStart_le hT (hta.trans ht.1)
    have hQ := Q ⌊(t - t0) / T⌋₊ hw (hwt.trans ht.2)
    rw [pow_zero, one_mul]
    calc L t ≤ flowBound P (t - winStart t0 T t) (L (winStart t0 T t)) :=
          hflow _ _ hw.le hwt ht.2
      _ ≤ flowBound P (t - winStart t0 T t) R := flowBound_mono _ hQ

end SegmentWindows

/-! ## Hypothèses de la proposition finale -/

/-- **Hypothèses de `prop:B-bornitude-conditionnelle`**, dans leur forme corrigée :
* `EnergyHyp P` : `λ ≥ 0`, `γ₁ ≥ 0`, `α ≥ 0`, `β ≥ 0`, `τ̄ ≥ 0` et le choix admissible de `ε`
  (`EpsAdm`, qui contient `(S)`) ;
* `0 ≤ ζ` (**CN-B-ζ**, forme du manuscrit pour `B`) ;
* `FlowHyp` (A) : entrée mesurable bornée par `u_max`, signes des paramètres ;
* paramètres de saut de A : `Θ > 0`, `0 ≤ r_P < 1`, `0 ≤ r_V ≤ 1` ;
* état initial : `P_i(x₀) ≥ 0`, `‖τ_i(x₀)‖ ≤ τ̄`, `α√d/β ≤ τ̄`, `ℒ(x₀) ≤ R` ;
La condition de fenêtre **`ZRwin R T`** (CN-B-ZR, PD-B-ν : `T > 0`, `T·ν(R̂) ≤ (1-r_P)Θ`,
`r_J e^{-2aT} ≤ 1/2`, `R ≥ 2r_J R_∞`) est une hypothèse séparée des théorèmes. -/
structure BoundednessHyp (P : EnergyParams N d) (kappa3 rV : ℝ) (u : ℝ → Fin N → InternalVec d)
    (x0 : StateVec N d) (R : ℝ) : Prop where
  energy : EnergyHyp P
  hzeta : 0 ≤ P.zeta
  flow : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u
  hTheta : 0 < P.Theta
  hrP0 : 0 ≤ P.rP
  hrP1 : P.rP < 1
  hrV0 : 0 ≤ rV
  hrV1 : rV ≤ 1
  hP0 : ∀ i, 0 ≤ (stateVecToContinuousState x0).P i
  htau0 : ∀ i, ‖(stateVecToContinuousState x0).tau i‖ ≤ P.taubar
  htaubar : P.alpha * Real.sqrt d / P.beta ≤ P.taubar
  hL0 : lyapL P.lam P.eps (stateVecToContinuousState x0) ≤ R

namespace BoundednessHyp

variable {P : EnergyParams N d} {kappa3 rV : ℝ} {u : ℝ → Fin N → InternalVec d}
  {x0 : StateVec N d} {R T : ℝ}

theorem R_nonneg (H : BoundednessHyp P kappa3 rV u x0 R) (hZ : P.ZRwin R T) : 0 ≤ R := by
  have := H.energy.one_le_rJ; have := H.energy.Rinf_nonneg; have := hZ.2.2.2; nlinarith

end BoundednessHyp

/-! ## Invariant d'enveloppe le long de l'exécution -/

section Invariant

variable {G0 : Graph N} {kappa3 : ℝ} {u : ℝ → Fin N → InternalVec d} {rV t0 : ℝ}
  {x0 : StateVec N d} {P : EnergyParams N d}
  {e : HybridExecution G0 P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 u
    P.Theta P.rP rV t0 x0} {R T : ℝ}

variable (e T) in
/-- Nombre de sauts d'indice `< j` dont le temps continu `segStart (m+1)` est dans la fenêtre
courante `[w(t), t]` (ordre hybride : un saut au temps `t` d'indice `< j` a déjà eu lieu). -/
noncomputable def jumpsInWindow (j : ℕ) (t : ℝ) : ℕ :=
  ((Finset.range j).filter (fun m => winStart t0 T t ≤ e.segStart (m + 1))).card

variable (e R T) in
/-- **Invariant d'enveloppe** au point `(t,j)` : `ℒ(t,j) ≤ (1+q)^c F_{t-w(t)}(R)`, `c ≤ N`, où `c`
est le nombre de sauts déjà effectués dans la fenêtre courante. -/
def EnvInv (j : ℕ) (t : ℝ) : Prop :=
  lyapL P.lam P.eps (stateVecToContinuousState (e.state j t))
      ≤ (1 + P.q) ^ jumpsInWindow e T j t * flowBound P (t - winStart t0 T t) R
    ∧ jumpsInWindow e T j t ≤ N

theorem t0_le_segStart (j : ℕ) : t0 ≤ e.segStart j := by
  exact e.segStart_zero.symm.le.trans (e.segStart_mono (Nat.zero_le j))

/-- L'invariant entraîne l'enveloppe `ℒ ≤ R̂ = r_J(R + R_∞)`. -/
theorem EnvInv.le_Rhat (H : BoundednessHyp P kappa3 rV u x0 R) (hZ : P.ZRwin R T) {j : ℕ} {t : ℝ} (ht : t0 ≤ t)
    (hI : EnvInv e R T j t) :
    lyapL P.lam P.eps (stateVecToContinuousState (e.state j t)) ≤ P.Rhat R := by
  have h := H.energy
  have hT0 : 0 ≤ t - winStart t0 T t := sub_nonneg.2 (winStart_le hZ.1 ht)
  have hF := flowBound_nonneg h hT0 (H.R_nonneg hZ)
  have h1 := mul_le_mul_of_nonneg_right (pow_one_add_q_le_rJ h hI.2) hF
  have h2 := flowBound_le_max h hT0 R
  have h3 : max R P.Rinf ≤ R + P.Rinf :=
    max_le (by linarith [h.Rinf_nonneg]) (by linarith [(H.R_nonneg hZ)])
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) h.rJ_pos.le
  unfold EnergyParams.Rhat
  linarith [hI.1]

/-- Invariant au point initial `(t₀, 0)`. -/
theorem envInv_start (H : BoundednessHyp P kappa3 rV u x0 R) (hZ : P.ZRwin R T) : EnvInv e R T 0 t0 := by
  have hw : winStart t0 T t0 = t0 := by
    simpa using winStart_eq (t0 := t0) hZ.1 0 (by simp) (by simp [hZ.1])
  refine ⟨?_, by simp [jumpsInWindow]⟩
  simp only [jumpsInWindow, Finset.range_zero, Finset.filter_empty, Finset.card_empty, pow_zero,
    one_mul, hw, sub_self, flowBound_zero]
  rw [e.state_zero_t0]
  exact H.hL0

/-- **Prolongement par un saut** (non circulaire). Si l'invariant vaut sur tous les segments
d'indices `≤ j` (états pré-saut), le saut `j` est compté dans la fenêtre courante par B3a
(`card_jumps_window_le`), **sans** hypothèse sur l'état post-saut ; puis la borne de saut
`ℒ⁺ ≤ (1+q)ℒ⁻` (B1) donne l'invariant en `(segStart (j+1), j+1)`. -/
theorem envInv_after_jump (H : BoundednessHyp P kappa3 rV u x0 R) (hZ : P.ZRwin R T) {j : ℕ}
    (hsteps : ∀ m ≤ j, IsCaratheodoryStep e m)
    (hinv : ∀ m ≤ j, ∀ t ∈ Icc (e.segStart m) (e.segStart (m + 1)), EnvInv e R T m t) :
    EnvInv e R T (j + 1) (e.segStart (j + 1)) := by
  have h := H.energy
  set t := e.segStart (j + 1) with htdef
  set w := winStart t0 T t with hwdef
  have hwt : w ≤ t := winStart_le hZ.1 (t0_le_segStart (j + 1))
  have htw : t < w + T := lt_winStart_add hZ.1 t
  set S := (Finset.range (j + 1)).filter (fun m => w ≤ e.segStart (m + 1)) with hSdef
  -- comptage (B3a) : uniquement des états pré-saut d'indices `≤ j`
  have hcard : S.card ≤ N := by
    refine card_jumps_window_le (e := e) (s := w) h H.flow H.hTheta H.hrP0 H.hrP1 H.hP0 hZ.2.1 S
      (fun m hm => ?_) (fun k hk m hmk => ?_) (fun j1 _ k1 hk1 m _ hmk τ hτ => ?_)
    · obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
      exact ⟨hm2, (e.segStart_mono (by simp at hm1; omega)).trans_lt htw⟩
    · have := (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)
      exact hsteps m (by omega)
    · have := (Finset.mem_range.1 (Finset.mem_filter.1 hk1).1)
      exact (hinv m (by omega) τ hτ).le_Rhat H hZ ((t0_le_segStart m).trans hτ.1)
  -- le compte après le saut est celui d'avant, plus un
  have hSeq : S = insert j ((Finset.range j).filter (fun m => w ≤ e.segStart (m + 1))) := by
    rw [hSdef, Finset.range_add_one, Finset.filter_insert]; simp [show w ≤ e.segStart (j + 1) from hwt]
  have hnot : j ∉ (Finset.range j).filter (fun m => w ≤ e.segStart (m + 1)) := by simp
  have hcount : jumpsInWindow e T (j + 1) t = jumpsInWindow e T j t + 1 := by
    simp only [jumpsInWindow, ← hwdef]
    rw [← hSdef, hSeq, Finset.card_insert_of_notMem hnot]
  have hpre := hinv j le_rfl t ⟨e.segStart_mono j.le_succ, le_rfl⟩
  refine ⟨?_, by rw [show jumpsInWindow e T (j + 1) t = S.card from rfl]; exact hcard⟩
  rw [hcount, stateAfterJump (hsteps j le_rfl).2]
  calc lyapL P.lam P.eps (fullJumpStep (stateVecToContinuousState (e.state j t)) P.Theta P.rP rV)
      ≤ (1 + P.q) * lyapL P.lam P.eps (stateVecToContinuousState (e.state j t)) :=
        h.lyapL_fullJumpStep_le _ _ _ _ H.hrV0 H.hrV1
    _ ≤ (1 + P.q) * ((1 + P.q) ^ jumpsInWindow e T j t * flowBound P (t - w) R) :=
        mul_le_mul_of_nonneg_left hpre.1 (by linarith [h.q_nonneg])
    _ = (1 + P.q) ^ (jumpsInWindow e T j t + 1) * flowBound P (t - w) R := by ring

/-- **Prolongement par un segment de flot** `[segStart j, b]` (pas, flot final, ou segment de
durée nulle d'une cascade) : l'invariant en `segStart j` se propage à tout le segment, y compris
à travers les frontières de fenêtres qui le coupent. -/
theorem envInv_segment (H : BoundednessHyp P kappa3 rV u x0 R) (hZ : P.ZRwin R T) {j : ℕ} {b : ℝ}
    (hflow : ∀ t1 t2, e.segStart j ≤ t1 → t1 ≤ t2 → t2 ≤ b →
      lyapL P.lam P.eps (stateVecToContinuousState (e.state j t2))
        ≤ flowBound P (t2 - t1) (lyapL P.lam P.eps (stateVecToContinuousState (e.state j t1))))
    (h0 : EnvInv e R T j (e.segStart j)) :
    ∀ t ∈ Icc (e.segStart j) b, EnvInv e R T j t := by
  have h := H.energy
  set a := e.segStart j with hadef
  have key := segment_window h hZ.1 (t0_le_segStart j) (H.R_nonneg hZ) hZ.2.2.1 hZ.2.2.2
    hflow h0.1 h0.2
  intro t ht
  have hc := key t ht
  split_ifs at hc with hw
  · have hwa := winStart_eq_of_le hZ.1 hw ht.1
    have hcnt : jumpsInWindow e T j t = jumpsInWindow e T j a := by
      simp only [jumpsInWindow, show winStart t0 T a = winStart t0 T t from hwa]
    exact ⟨by rw [hcnt]; exact hc, hcnt ▸ h0.2⟩
  · rw [not_le] at hw
    have hcnt : jumpsInWindow e T j t = 0 := by
      simp only [jumpsInWindow, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
        Finset.mem_range, not_le]
      intro m hm
      exact ((e.segStart_mono (Nat.succ_le_of_lt hm)).trans_lt hw)
    exact ⟨by rw [hcnt]; exact hc, by rw [hcnt]; exact Nat.zero_le N⟩

theorem flowBound_eq (P : EnergyParams N d) (T x : ℝ) :
    flowBound P T x = Real.exp (-2 * P.a * T) * x + P.b / (2 * P.a) * (1 - Real.exp (-2 * P.a * T)) :=
  rfl

variable [NeZero N]

/-- **Récurrence sur l'indice hybride** : l'invariant vaut sur tous les segments des pas
d'indices `≤ k`. -/
theorem envInv_steps (H : BoundednessHyp P kappa3 rV u x0 R) (hZ : P.ZRwin R T) :
    ∀ k, (∀ m ≤ k, IsCaratheodoryStep e m) →
      ∀ m ≤ k, ∀ t ∈ Icc (e.segStart m) (e.segStart (m + 1)), EnvInv e R T m t := by
  have hflowStep : ∀ m, (∀ m' ≤ m, IsCaratheodoryStep e m') →
      ∀ t1 t2, e.segStart m ≤ t1 → t1 ≤ t2 → t2 ≤ e.segStart (m + 1) →
        lyapL P.lam P.eps (stateVecToContinuousState (e.state m t2))
          ≤ flowBound P (t2 - t1) (lyapL P.lam P.eps (stateVecToContinuousState (e.state m t1))) := by
    intro m hs t1 t2 h1 h12 h2
    rw [flowBound_eq]
    exact lyapL_le_step H.energy H.hzeta H.flow e H.htau0 H.htaubar
      (fun k hk => hs k hk.le) (hs m le_rfl) h1 h12 h2
  intro k
  induction k with
  | zero =>
    intro hs m hm t ht
    obtain rfl := Nat.le_zero.1 hm
    have h0 : EnvInv e R T 0 (e.segStart 0) := by rw [e.segStart_zero]; exact envInv_start H hZ
    exact envInv_segment H hZ (hflowStep 0 hs) h0 t ht
  | succ k ih =>
    intro hs m hm t ht
    have hsk : ∀ m ≤ k, IsCaratheodoryStep e m := fun m hm => hs m (hm.trans k.le_succ)
    rcases Nat.le_succ_iff.1 hm with hm' | rfl
    · exact ih hsk m hm' t ht
    · exact envInv_segment H hZ (hflowStep (k + 1) hs) (envInv_after_jump H hZ hsk (ih hsk)) t ht

/-- Invariant en tout début de segment d'indice `j` précédé de pas. -/
theorem envInv_segStart (H : BoundednessHyp P kappa3 rV u x0 R) (hZ : P.ZRwin R T) :
    ∀ j, (∀ k < j, IsCaratheodoryStep e k) → EnvInv e R T j (e.segStart j)
  | 0, _ => by rw [e.segStart_zero]; exact envInv_start H hZ
  | k + 1, hs => by
    have hsk : ∀ m ≤ k, IsCaratheodoryStep e m := fun m hm => hs m (Nat.lt_succ_of_le hm)
    exact envInv_after_jump H hZ hsk (envInv_steps H hZ k hsk)

/-- **Invariant en tout point du domaine hybride** (pas et flot final). -/
theorem envInv_of_mem (H : BoundednessHyp P kappa3 rV u x0 R) (hZ : P.ZRwin R T) {p : ℝ × ℕ}
    (hpD : p ∈ hybridDomain e) : EnvInv e R T p.2 p.1 := by
  obtain ⟨hprev, ⟨hstep, ht⟩ | ⟨hfin, ht⟩⟩ := hpD
  · refine envInv_steps H hZ p.2 (fun m hm => ?_) p.2 le_rfl p.1 ht
    rcases hm.lt_or_eq with hlt | rfl
    · exact hprev m hlt
    · exact hstep
  · refine envInv_segment H hZ (b := p.1) (fun t1 t2 h1 h12 _ => ?_)
      (envInv_segStart H hZ p.2 hprev) p.1 ⟨ht, le_rfl⟩
    rw [flowBound_eq]
    exact lyapL_le_finalFlow H.energy H.hzeta H.flow e H.htau0 H.htaubar hprev hfin h1 h12

end Invariant

/-! ## Proposition finale -/

section Final

variable {G0 : Graph N} {kappa3 : ℝ} {u : ℝ → Fin N → InternalVec d} {rV t0 : ℝ}
  {x0 : StateVec N d} {P : EnergyParams N d}
  {e : HybridExecution G0 P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 u
    P.Theta P.rP rV t0 x0} {R T : ℝ}

theorem t0_le_of_mem {p : ℝ × ℕ} (hpD : p ∈ hybridDomain e) : t0 ≤ p.1 := by
  obtain ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩ := hpD
  · exact (t0_le_segStart p.2).trans ht.1
  · exact (t0_le_segStart p.2).trans ht

variable [NeZero N]

/-- **Proposition `prop:B-bornitude-conditionnelle`**, forme corrigée (CN-B-ZR, CN-B-ζ,
PD-B-ν) : sous `BoundednessHyp` et `ZRwin R T`, `ℒ ≤ R̂ = r_J(R + R_∞)` en **tout** point du
domaine hybride de **toute** exécution hybride de Carathéodory (pas, sauts, cascades, flot
final). Bornitude seulement : ni convergence, ni stabilité, ni attracteur. -/
theorem lyapL_le_Rhat (H : BoundednessHyp P kappa3 rV u x0 R) (hZ : P.ZRwin R T)
    {p : ℝ × ℕ} (hpD : p ∈ hybridDomain e) :
    lyapL P.lam P.eps (stateVecToContinuousState (e.state p.2 p.1)) ≤ P.Rhat R :=
  (envInv_of_mem H hZ hpD).le_Rhat H hZ (t0_le_of_mem hpD)

/-- Borne individuelle `‖H_i‖ ≤ √(2R̂/(c⁻m₀))` sur tout le domaine hybride. -/
theorem norm_H_le_of_mem (H : BoundednessHyp P kappa3 rV u x0 R) (hZ : P.ZRwin R T)
    {p : ℝ × ℕ} (hpD : p ∈ hybridDomain e) (i : Fin N) :
    ‖(stateVecToContinuousState (e.state p.2 p.1)).H i‖
      ≤ √(2 * P.Rhat R / (P.cminus * P.m0)) :=
  norm_H_le_of_lyapL_le H.energy (lyapL_le_Rhat H hZ hpD) i

/-- Borne individuelle `‖V_i‖ ≤ √(2R̂/c⁻)` sur tout le domaine hybride. -/
theorem norm_V_le_of_mem (H : BoundednessHyp P kappa3 rV u x0 R) (hZ : P.ZRwin R T)
    {p : ℝ × ℕ} (hpD : p ∈ hybridDomain e) (i : Fin N) :
    ‖(stateVecToContinuousState (e.state p.2 p.1)).V i‖ ≤ √(2 * P.Rhat R / P.cminus) :=
  norm_V_le_of_lyapL_le H.energy (lyapL_le_Rhat H hZ hpD) i

/-- **Retour sous `R` aux frontières de fenêtres.** État de référence de la fenêtre commençant
en `t₀ + nT` : tout état du domaine à cet instant qui **précède** les sauts ayant lieu à cet
instant (aucun saut d'indice `< j` n'a lieu au temps `t₀ + nT`). -/
theorem lyapL_le_R_at_window_start (H : BoundednessHyp P kappa3 rV u x0 R) (hZ : P.ZRwin R T)
    {p : ℝ × ℕ} (hpD : p ∈ hybridDomain e) (n : ℕ) (ht : p.1 = t0 + n * T)
    (hfirst : ∀ m < p.2, e.segStart (m + 1) < p.1) :
    lyapL P.lam P.eps (stateVecToContinuousState (e.state p.2 p.1)) ≤ R := by
  have hI := (envInv_of_mem H hZ hpD).1
  have hw : winStart t0 T p.1 = p.1 := by
    rw [winStart_eq hZ.1 n ht.symm.le (by rw [ht]; linarith [hZ.1]), ht]
  have hcnt : jumpsInWindow e T p.2 p.1 = 0 := by
    simp only [jumpsInWindow, hw, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Finset.mem_range, not_le]
    exact hfirst
  rwa [hcnt, hw, sub_self, flowBound_zero, pow_zero, one_mul] at hI

/-- **Corollaire `(Z_R^♯)`** (forme `δ(R̂)`, CN-B-ZR), lorsque `ν(R̂) > 0`. -/
theorem lyapL_le_Rhat_of_ZRsharp (H : BoundednessHyp P kappa3 rV u x0 R)
    (hnu : 0 < P.nu (P.Rhat R)) (hZ : P.ZRsharp R) {p : ℝ × ℕ} (hpD : p ∈ hybridDomain e) :
    lyapL P.lam P.eps (stateVecToContinuousState (e.state p.2 p.1)) ≤ P.Rhat R :=
  lyapL_le_Rhat H (P.ZRwin_of_ZRsharp hnu H.hrP1 H.hTheta hZ) hpD

omit [NeZero N] in
/-- Un même indice ne peut être à la fois un pas et le flot final. -/
theorem not_step_and_finalFlow {j : ℕ} (hs : IsCaratheodoryStep e j)
    (hf : IsCaratheodoryFinalFlow e j) : False := by
  obtain ⟨-, hg, -⟩ := hs
  exact hf.2.2 (e.segStart (j + 1)) (e.segStart_mono j.le_succ) hg

/-- Estimation de flot entre deux points d'un même indice du domaine. -/
theorem lyapL_le_flow_of_mem (h : EnergyHyp P) (hzeta : 0 ≤ P.zeta)
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    (h0 : ∀ i, ‖(stateVecToContinuousState x0).tau i‖ ≤ P.taubar)
    (hα : P.alpha * Real.sqrt d / P.beta ≤ P.taubar) {j : ℕ} {t1 t2 : ℝ}
    (h2 : (t2, j) ∈ hybridDomain e) (h1 : e.segStart j ≤ t1) (h12 : t1 ≤ t2) :
    lyapL P.lam P.eps (stateVecToContinuousState (e.state j t2))
      ≤ flowBound P (t2 - t1) (lyapL P.lam P.eps (stateVecToContinuousState (e.state j t1))) := by
  rw [flowBound_eq]
  obtain ⟨hprev, ⟨hstep, ht⟩ | ⟨hfin, -⟩⟩ := h2
  · exact lyapL_le_step h hzeta hp e h0 hα hprev hstep h1 h12 ht.2
  · exact lyapL_le_finalFlow h hzeta hp e h0 hα hprev hfin h1 h12

/-- **Combinaison sur un préfixe hybride** (`annexe-energie-combinaison`, facteur exact) : entre
deux points `(t₁,j₁)` et `(t₂,j₂)` du domaine, `j₁ ≤ j₂`, `t₁ ≤ t₂`,
`ℒ(t₂,j₂) ≤ (1+q)^{j₂-j₁} F_{t₂-t₁}(ℒ(t₁,j₁))` : `t₂ - t₁` est la durée cumulée de flot (les
sauts sont instantanés) et `j₂ - j₁` le nombre de sauts. -/
theorem lyapL_le_prefix (h : EnergyHyp P) (hzeta : 0 ≤ P.zeta)
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1)
    (h0 : ∀ i, ‖(stateVecToContinuousState x0).tau i‖ ≤ P.taubar)
    (hα : P.alpha * Real.sqrt d / P.beta ≤ P.taubar) {t1 : ℝ} {j1 : ℕ}
    (h1 : (t1, j1) ∈ hybridDomain e) {j2 : ℕ} (hj : j1 ≤ j2) :
    ∀ t2, (t2, j2) ∈ hybridDomain e → t1 ≤ t2 →
      lyapL P.lam P.eps (stateVecToContinuousState (e.state j2 t2))
        ≤ (1 + P.q) ^ (j2 - j1)
          * flowBound P (t2 - t1) (lyapL P.lam P.eps (stateVecToContinuousState (e.state j1 t1))) := by
  have ht1 : e.segStart j1 ≤ t1 := by
    obtain ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩ := h1
    · exact ht.1
    · exact ht
  induction j2, hj using Nat.le_induction with
  | base =>
    intro t2 h2 h12
    rw [Nat.sub_self, pow_zero, one_mul]
    exact lyapL_le_flow_of_mem h hzeta hp h0 hα h2 ht1 h12
  | succ k hjk ih =>
    intro t2 h2 h12
    obtain ⟨hprev2, hrest⟩ := h2
    have hstepk : IsCaratheodoryStep e k := hprev2 k k.lt_succ_self
    set s := e.segStart (k + 1) with hsdef
    have hsD : (s, k) ∈ hybridDomain e :=
      ⟨fun m hm => hprev2 m (hm.trans k.lt_succ_self),
        Or.inl ⟨hstepk, e.segStart_mono k.le_succ, le_rfl⟩⟩
    have ht1s : t1 ≤ s := by
      have hstep1 : IsCaratheodoryStep e j1 := hprev2 j1 (Nat.lt_succ_of_le hjk)
      obtain ⟨-, ⟨-, ht⟩ | ⟨hf, -⟩⟩ := h1
      · exact ht.2.trans (e.segStart_mono (by omega))
      · exact (not_step_and_finalFlow hstep1 hf).elim
    have hs2 : s ≤ t2 := by
      rcases hrest with ⟨-, ht⟩ | ⟨-, ht⟩
      · exact ht.1
      · exact ht
    have hIH := ih s hsD ht1s
    have hjump : lyapL P.lam P.eps (stateVecToContinuousState (e.state (k + 1) s))
        ≤ (1 + P.q) * lyapL P.lam P.eps (stateVecToContinuousState (e.state k s)) := by
      rw [stateAfterJump hstepk.2]
      exact h.lyapL_fullJumpStep_le _ _ _ _ hrV0 hrV1
    have hflow := lyapL_le_flow_of_mem h hzeta hp h0 hα ⟨hprev2, hrest⟩ le_rfl hs2
    have hJ : 1 ≤ (1 + P.q) * (1 + P.q) ^ (k - j1) := by
      have := one_le_pow_one_add_q h (k - j1); have := h.q_nonneg; nlinarith
    have hq0 : 0 ≤ 1 + P.q := by linarith [h.q_nonneg]
    calc lyapL P.lam P.eps (stateVecToContinuousState (e.state (k + 1) t2))
        ≤ flowBound P (t2 - s) (lyapL P.lam P.eps (stateVecToContinuousState (e.state (k + 1) s))) :=
          hflow
      _ ≤ flowBound P (t2 - s) ((1 + P.q) * (1 + P.q) ^ (k - j1)
            * flowBound P (s - t1) (lyapL P.lam P.eps (stateVecToContinuousState (e.state j1 t1)))) :=
          flowBound_mono _ (hjump.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hIH hq0))
      _ ≤ (1 + P.q) * (1 + P.q) ^ (k - j1) * flowBound P (t2 - s)
            (flowBound P (s - t1) (lyapL P.lam P.eps (stateVecToContinuousState (e.state j1 t1)))) :=
          flowBound_mul_le h (by linarith) hJ _
      _ = (1 + P.q) ^ (k + 1 - j1)
            * flowBound P (t2 - t1) (lyapL P.lam P.eps (stateVecToContinuousState (e.state j1 t1))) := by
          rw [flowBound_comp, show k + 1 - j1 = (k - j1) + 1 by omega, pow_succ]
          ring_nf

/-- Forme du manuscrit : `ℒ_fin ≤ (1+q)^k [e^{-2aT}ℒ_début + b/(2a)]`. -/
theorem lyapL_le_prefix_weak (h : EnergyHyp P) (hzeta : 0 ≤ P.zeta)
    (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
    (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1)
    (h0 : ∀ i, ‖(stateVecToContinuousState x0).tau i‖ ≤ P.taubar)
    (hα : P.alpha * Real.sqrt d / P.beta ≤ P.taubar) {t1 t2 : ℝ} {j1 j2 : ℕ}
    (h1 : (t1, j1) ∈ hybridDomain e) (h2 : (t2, j2) ∈ hybridDomain e) (hj : j1 ≤ j2)
    (h12 : t1 ≤ t2) :
    lyapL P.lam P.eps (stateVecToContinuousState (e.state j2 t2))
      ≤ (1 + P.q) ^ (j2 - j1) * (Real.exp (-2 * P.a * (t2 - t1))
          * lyapL P.lam P.eps (stateVecToContinuousState (e.state j1 t1)) + P.b / (2 * P.a)) :=
  (lyapL_le_prefix h hzeta hp hrV0 hrV1 h0 hα h1 hj t2 h2 h12).trans
    (mul_le_mul_of_nonneg_left (flowBound_le_weak h _ _)
      (pow_nonneg (by linarith [h.q_nonneg]) _))

/-- **Existence et bornitude** : pour un état initial admissible de A (`0 ≤ P_i(x₀) ≤ Θ`), l'unique
exécution de Carathéodory de A (`exists_unique_caratheodoryExecution`), définie pour tout
`t ≥ t₀`, reste dans l'enveloppe `ℒ ≤ R̂`. -/
theorem exists_execution_lyapL_le_Rhat (H : BoundednessHyp P kappa3 rV u x0 R)
    (hZ : P.ZRwin R T) (G0 : Graph N) (t0 : ℝ)
    (hx0 : ∀ i, (stateVecToContinuousState x0).P i ≤ P.Theta) :
    ∃ e : HybridExecution G0 P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2
        kappa3 u P.Theta P.rP rV t0 x0,
      IsCaratheodoryExecution e ∧ (∀ t ≥ t0, ∃ j, (t, j) ∈ hybridDomain e)
      ∧ ∀ p ∈ hybridDomain e,
          lyapL P.lam P.eps (stateVecToContinuousState (e.state p.2 p.1)) ≤ P.Rhat R := by
  obtain ⟨e, hexec, -, -, hcover, -, -⟩ := exists_unique_caratheodoryExecution H.flow H.hTheta
    H.hrP0 H.hrP1 H.hrV0 H.hrV1 G0 t0 x0 ⟨H.hP0, hx0⟩
  exact ⟨e, hexec, hcover, fun p hp => lyapL_le_Rhat H hZ hp⟩

end Final

/-! ## Témoin de non-vacuité (sans forçage) -/

section Witness

/-- Paramètres témoins : `λ = 0`, `γ₀ = 1`, `γ₁ = 0`, `α = β = 1`, **`ζ = 0`, `u_max = 0`**
(sans forçage), `κ₁ = κ₂ = 1`, seuil `Θ`, `r_P = 1/2`, `τ̄ = √d`, `ε = 1/8`. Régime `λ = 0` :
**aucun** résultat n'est revendiqué pour le régime principal `λ = 2`. -/
noncomputable def witnessParams (N d : ℕ) (Θ : ℝ) : EnergyParams N d :=
  ⟨0, 1, 0, 1, 1, 0, 0, 1, 1, Θ, 1 / 2, Real.sqrt d, 1 / 8⟩

/-- Les hypothèses de B1 sont satisfaites : `μ = 0`, `m₀ = 1`, `Γ̄ = 1`, `0 < 1/8 < 1/4`. -/
theorem witness_energyHyp (Θ : ℝ) : EnergyHyp (witnessParams N d Θ) where
  hlam := le_rfl
  hgamma1 := le_rfl
  halpha := zero_le_one
  hbeta := zero_le_one
  htaubar := Real.sqrt_nonneg _
  heps := by
    simp only [EnergyParams.EpsAdm, EnergyParams.mu, EnergyParams.m0, EnergyParams.Gbar, L_M,
      witnessParams]
    norm_num

/-- Sans forçage, `B = 0`, donc `b = 0` et `R_∞ = 0`. -/
theorem witness_Rinf (Θ : ℝ) : (witnessParams N d Θ).Rinf = 0 := by
  simp [EnergyParams.Rinf, EnergyParams.b, EnergyParams.B, witnessParams]

/-- **Témoin conjoint de non-vacuité.** Pour tout état initial `x₀` de trace nulle et de pressions
positives (`H`, `V` quelconques), il existe des paramètres admissibles de A et de B (sans
forçage, `κ₁, κ₂ > 0`), un niveau `R > 0` avec `ν(R̂) > 0`, et une fenêtre `T` tels que
**toutes** les hypothèses de la proposition finale soient satisfaites — conditions énergétiques
(`EnergyHyp`, donc `(S)`), de séjour (`T·ν(R̂) ≤ (1-r_P)Θ`), de contraction
(`r_J e^{-2aT} ≤ 1/2`), `R ≥ 2r_J R_∞`, borne initiale `ℒ(x₀) ≤ R` — et que l'unique exécution de
Carathéodory de A issue de `x₀`, définie pour tout `t ≥ t₀`, reste dans `ℒ ≤ R̂`. -/
theorem exists_witness [NeZero N] (G0 : Graph N) (t0 : ℝ) (x0 : StateVec N d)
    (hτ : ∀ i, (stateVecToContinuousState x0).tau i = 0)
    (hP : ∀ i, 0 ≤ (stateVecToContinuousState x0).P i) :
    ∃ (P : EnergyParams N d) (R T : ℝ),
      P.lam = 0 ∧ P.zeta = 0 ∧ P.umax = 0 ∧ 0 < P.kappa1 ∧ 0 < P.kappa2 ∧ 0 < R
      ∧ 0 < P.nu (P.Rhat R)
      ∧ BoundednessHyp P 1 (1 / 2) (fun _ _ => 0) x0 R ∧ P.ZRwin R T
      ∧ (∀ i, (stateVecToContinuousState x0).P i ≤ P.Theta)
      ∧ ∃ e : HybridExecution G0 P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2
          1 (fun _ _ => 0) P.Theta P.rP (1 / 2) t0 x0,
        IsCaratheodoryExecution e ∧ (∀ t ≥ t0, ∃ j, (t, j) ∈ hybridDomain e)
        ∧ ∀ p ∈ hybridDomain e,
            lyapL P.lam P.eps (stateVecToContinuousState (e.state p.2 p.1)) ≤ P.Rhat R := by
  set P1 := witnessParams N d 1 with hP1
  have h1 : EnergyHyp P1 := witness_energyHyp 1
  set R := lyapL P1.lam P1.eps (stateVecToContinuousState x0) + 1 with hRdef
  have hR : 0 < R := by have := h1.lyapL_nonneg (stateVecToContinuousState x0); linarith
  have hRhat : 0 < P1.Rhat R := by
    unfold EnergyParams.Rhat; rw [witness_Rinf]; have := h1.rJ_pos; positivity
  have hν : 0 < P1.nu (P1.Rhat R) := by
    unfold EnergyParams.nu
    have hpos : 0 < Real.sqrt (2 * P1.Rhat R / (P1.cminus * P1.m0)) :=
      Real.sqrt_pos.2 (div_pos (by linarith) (mul_pos h1.cminus_pos h1.m0_pos))
    have := Real.sqrt_nonneg (2 * P1.Rhat R / P1.cminus)
    simp only [hP1, witnessParams, one_mul] at hpos this ⊢
    linarith
  set T := Real.log (2 * P1.rJ) / (2 * P1.a) with hTdef
  have hrJ := h1.one_le_rJ
  have ha := h1.a_pos
  have hT : 0 < T := div_pos (Real.log_pos (by linarith)) (by linarith)
  have hcontr : P1.rJ * Real.exp (-2 * P1.a * T) ≤ 1 / 2 := by
    have e1 : -2 * P1.a * T = -Real.log (2 * P1.rJ) := by rw [hTdef]; field_simp
    rw [e1, Real.exp_neg, Real.exp_log (by linarith)]
    field_simp; rfl
  set Θ := 2 * T * P1.nu (P1.Rhat R) + ∑ i, (stateVecToContinuousState x0).P i + 1 with hΘ
  have hsum0 : 0 ≤ ∑ i, (stateVecToContinuousState x0).P i := Finset.sum_nonneg fun i _ => hP i
  have hsum : ∀ i, (stateVecToContinuousState x0).P i ≤ ∑ i, (stateVecToContinuousState x0).P i :=
    fun i => Finset.single_le_sum (fun j _ => hP j) (Finset.mem_univ i)
  have hΘpos : 0 < Θ := by have := mul_pos (mul_pos two_pos hT) hν; linarith
  set P := witnessParams N d Θ with hPdef
  have hPflow : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 1 P.umax
      (fun (_ : ℝ) (_ : Fin N) => (0 : InternalVec d)) := by
    refine ⟨fun _ => measurable_const, fun _ _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hPdef, witnessParams]
  have H : BoundednessHyp P 1 (1 / 2) (fun _ _ => 0) x0 R :=
    { energy := witness_energyHyp Θ
      hzeta := by simp [hPdef, witnessParams]
      flow := hPflow
      hTheta := hΘpos
      hrP0 := by simp [hPdef, witnessParams]
      hrP1 := by simp [hPdef, witnessParams]; norm_num
      hrV0 := by norm_num
      hrV1 := by norm_num
      hP0 := hP
      htau0 := fun i => by rw [hτ i, norm_zero]; exact Real.sqrt_nonneg _
      htaubar := by simp [hPdef, witnessParams]
      hL0 := by rw [hRdef]; exact (le_add_iff_nonneg_right _).2 zero_le_one }
  have hZ : P.ZRwin R T := by
    refine ⟨hT, ?_, hcontr, ?_⟩
    · show T * P1.nu (P1.Rhat R) ≤ (1 - 1 / 2) * Θ
      rw [hΘ]; nlinarith
    · rw [witness_Rinf]; linarith
  have hx0 : ∀ i, (stateVecToContinuousState x0).P i ≤ P.Theta := fun i => by
    show _ ≤ Θ; have := mul_pos (mul_pos two_pos hT) hν; linarith [hsum i]
  obtain ⟨e, hexec, hcover, hbound⟩ := exists_execution_lyapL_le_Rhat H hZ G0 t0 hx0
  exact ⟨P, R, T, rfl, rfl, rfl, by simp [hPdef, witnessParams], by simp [hPdef, witnessParams],
    hR, hν, H, hZ, hx0, e, hexec, hcover, hbound⟩

end Witness

end IWS.AnnexB
