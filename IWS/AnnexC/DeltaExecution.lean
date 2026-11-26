import IWS.AnnexC.Cascade
import IWS.AnnexC.HomogeneousSegment

/-!
# Annexe C, C-F2 : invariance de `Δ` le long d'une exécution hybride

C1a montre que `Δ` est invariant le long d'**un** segment de flot, et C1b qu'une cascade issue
d'un état homogène au seuil ramène dans `Δ` après exactement `N` sauts élémentaires. On
enchaîne ici ces deux faits le long d'une exécution de Carathéodory complète.

## Structure d'une exécution issue de `Δ`

Sous une entrée uniforme, et si `x₀ ∈ Δ`, les indices de segment se regroupent par paquets de
`N` :
* l'indice `mN` porte un **vrai segment de flot** (ou le flot final) ;
* les indices `mN + 1, …, mN + N - 1` sont les maillons de la cascade : ils sont de durée nulle,
  et les états correspondants ne sont **pas** homogènes en général (un saut élémentaire ne
  touche qu'un nœud).

## Résultats

* `inDelta_segStart_mul` : à chaque indice actif `mN`, l'état initial du segment est dans `Δ` ;
* `segStart_succ_mul_eq` : la cascade qui suit le segment `mN` est instantanée,
  `segStart ((m+1)N) = segStart (mN + 1)` ;
* `inDelta_of_mem_hybridDomain` (énoncé principal) : pour tout `m` et tout `t` tel que
  `(t, mN)` appartienne au domaine hybride, `state (mN) t ∈ Δ`.

**Périmètre.** Les états intermédiaires de cascade (indices `mN + r`, `0 < r < N`) sont exclus
par construction de l'énoncé : ils sortent de `Δ`. Le graphe est recâblé à chaque saut et
n'intervient pas ici, car C1a vaut pour tout graphe. L'entrée est supposée uniforme.
-/

open Set

namespace IWS.AnnexC

variable {N d : ℕ}

private lemma guardActive_liftΔ_iff' [NeZero N] (w : StateVec 1 d) (Θ : ℝ) :
    GuardActive (liftΔ N w) Θ ↔ w.2.2.2 0 = Θ := by
  constructor
  · rintro ⟨i, hi⟩; simpa [liftΔ, stateVecToContinuousState] using hi
  · intro h; exact ⟨0, by simpa [liftΔ, stateVecToContinuousState] using h⟩

/-- Un état homogène au seuil est l'état initial `cascadePartial … 0` de la cascade. -/
private lemma liftΔ_eq_cascadePartial_zero (w : StateVec 1 d) {Θ rP rV : ℝ}
    (hw : w.2.2.2 0 = Θ) :
    liftΔ N w = continuousStateToStateVec
      (cascadePartial N (w.1 0) (w.2.1 0) (w.2.2.1 0) Θ rP rV 0) := by
  rw [cascadePartial_zero]
  simp [liftΔ, continuousStateToStateVec, hw]

variable {G0 : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ}
  {u₁ : ℝ → Fin 1 → InternalVec d} {Θ rP rV t0 : ℝ} {x0 : StateVec N d}

/-- **`Δ` le long d'un segment actif.** Si l'état initial du segment actif `j` est dans `Δ`,
tout l'état du segment physique est dans `Δ`, que ce segment soit un pas ou le flot final. -/
theorem inDelta_of_segment [NeZero N]
    {e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      (uniformInput N u₁) Θ rP rV t0 x0}
    (hu : ∀ i, Measurable (fun t => u₁ t i)) (hu_umax : ∀ t i, ‖u₁ t i‖ ≤ umax)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3) (humax : 0 ≤ umax)
    {j : ℕ} {w₀ : StateVec 1 d} (hw₀ : e.state j (e.segStart j) = liftΔ N w₀) :
    (IsCaratheodoryStep e j →
      ∀ t ∈ Icc (e.segStart j) (e.segStart (j + 1)), InDelta (e.state j t)) ∧
    (IsCaratheodoryFinalFlow e j → ∀ t ∈ Ici (e.segStart j), InDelta (e.state j t)) := by
  constructor
  · rintro ⟨⟨hc, hs, -⟩, -⟩
    rw [hw₀] at hs
    exact inDelta_of_caratheodorySolutionOn_continuousOn (e.graph j) lam gamma0 gamma1 alpha
      beta zeta kappa1 kappa2 kappa3 umax u₁ hu hu_umax hlam hgamma0 hgamma1 halpha hbeta
      hkappa1 hkappa2 hkappa3 humax _ _ (e.segStart_le_succ j) w₀ (e.state j) hc hs
  · rintro ⟨hc, hs, -⟩ t ht
    rw [hw₀] at hs
    exact inDelta_of_caratheodorySolutionOn_continuousOn (e.graph j) lam gamma0 gamma1 alpha
      beta zeta kappa1 kappa2 kappa3 umax u₁ hu hu_umax hlam hgamma0 hgamma1 halpha hbeta
      hkappa1 hkappa2 hkappa3 humax _ t ht w₀ (e.state j) (hc.mono Icc_subset_Ici_self)
      (solOn_mono hs Icc_subset_Ici_self) t ⟨ht, le_rfl⟩

/-- **Une période : flot dans `Δ`, puis cascade.** Si l'état initial du segment actif `j` est
dans `Δ` et que `j` est un pas, alors la cascade qui suit est instantanée et l'état initial du
segment `j + N` est de nouveau dans `Δ`. -/
theorem inDelta_period [NeZero N]
    {e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      (uniformInput N u₁) Θ rP rV t0 x0}
    (he : IsCaratheodoryExecution e) (hΘ : 0 < Θ) (hrP : rP < 1)
    (hu : ∀ i, Measurable (fun t => u₁ t i)) (hu_umax : ∀ t i, ‖u₁ t i‖ ≤ umax)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3) (humax : 0 ≤ umax)
    {j : ℕ} (hact : ∀ k < j, IsCaratheodoryStep e k) (hj : IsCaratheodoryStep e j)
    (hD : InDelta (e.state j (e.segStart j))) :
    e.segStart (j + N) = e.segStart (j + 1) ∧ InDelta (e.state (j + N) (e.segStart (j + N))) := by
  obtain ⟨w₀, hw₀⟩ := hD
  obtain ⟨w, hw⟩ := (inDelta_of_segment hu hu_umax hlam hgamma0 hgamma1 halpha hbeta hkappa1
    hkappa2 hkappa3 humax hw₀).1 hj _ ⟨e.segStart_le_succ j, le_rfl⟩
  obtain ⟨hg, -⟩ := hj.2
  rw [hw, guardActive_liftΔ_iff'] at hg
  have hpre := hw.trans (liftΔ_eq_cascadePartial_zero (rP := rP) (rV := rV) w hg)
  obtain ⟨hseg, hpost, -⟩ := inDelta_after_cascade he hΘ hrP hact hj hpre
  exact ⟨hseg, _, hpost⟩

/-- **`Δ` aux débuts de période.** Si `x₀ ∈ Δ`, alors pour tout `m` tel que l'indice `mN` soit
actif, l'état initial du segment `mN` est dans `Δ`. -/
theorem inDelta_segStart_mul [NeZero N]
    {e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      (uniformInput N u₁) Θ rP rV t0 x0}
    (he : IsCaratheodoryExecution e) (hΘ : 0 < Θ) (hrP : rP < 1)
    (hu : ∀ i, Measurable (fun t => u₁ t i)) (hu_umax : ∀ t i, ‖u₁ t i‖ ≤ umax)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3) (humax : 0 ≤ umax)
    (hx0 : InDelta x0) (m : ℕ) (hact : ∀ k < m * N, IsCaratheodoryStep e k) :
    InDelta (e.state (m * N) (e.segStart (m * N))) := by
  induction m with
  | zero => rw [zero_mul, e.segStart_zero, e.state_zero_t0]; exact hx0
  | succ m ih =>
    have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hidx : (m + 1) * N = m * N + N := Nat.succ_mul m N
    rw [hidx] at hact ⊢
    have hact' : ∀ k < m * N, IsCaratheodoryStep e k := fun k hk => hact k (by omega)
    exact (inDelta_period he hΘ hrP hu hu_umax hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2
      hkappa3 humax hact' (hact _ (by omega)) (ih hact')).2

/-- **La cascade qui suit un segment de période est instantanée** :
`segStart ((m+1)N) = segStart (mN + 1)`. Les `N - 1` maillons intermédiaires ne prennent
aucun temps physique. -/
theorem segStart_succ_mul_eq [NeZero N]
    {e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      (uniformInput N u₁) Θ rP rV t0 x0}
    (he : IsCaratheodoryExecution e) (hΘ : 0 < Θ) (hrP : rP < 1)
    (hu : ∀ i, Measurable (fun t => u₁ t i)) (hu_umax : ∀ t i, ‖u₁ t i‖ ≤ umax)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3) (humax : 0 ≤ umax)
    (hx0 : InDelta x0) (m : ℕ) (hact : ∀ k ≤ m * N, IsCaratheodoryStep e k) :
    e.segStart ((m + 1) * N) = e.segStart (m * N + 1) := by
  have hact' : ∀ k < m * N, IsCaratheodoryStep e k := fun k hk => hact k hk.le
  rw [Nat.succ_mul]
  exact (inDelta_period he hΘ hrP hu hu_umax hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2
    hkappa3 humax hact' (hact _ le_rfl)
    (inDelta_segStart_mul he hΘ hrP hu hu_umax hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2
      hkappa3 humax hx0 m hact')).1

/-- **Invariance de `Δ` le long d'une exécution** (C-F2). Sous une entrée uniforme, si
`x₀ ∈ Δ`, alors pour tout `m` et tout `t` tel que `(t, mN)` appartienne au domaine hybride
valide, `state (mN) t ∈ Δ`. Les états intermédiaires de cascade (indices `mN + r`, `0 < r < N`)
ne sont pas concernés. -/
theorem inDelta_of_mem_hybridDomain [NeZero N]
    {e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      (uniformInput N u₁) Θ rP rV t0 x0}
    (he : IsCaratheodoryExecution e) (hΘ : 0 < Θ) (hrP : rP < 1)
    (hu : ∀ i, Measurable (fun t => u₁ t i)) (hu_umax : ∀ t i, ‖u₁ t i‖ ≤ umax)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3) (humax : 0 ≤ umax)
    (hx0 : InDelta x0) {m : ℕ} {t : ℝ} (hdom : (t, m * N) ∈ hybridDomain e) :
    InDelta (e.state (m * N) t) := by
  obtain ⟨hact, hseg⟩ := hdom
  obtain ⟨w₀, hw₀⟩ := inDelta_segStart_mul he hΘ hrP hu hu_umax hlam hgamma0 hgamma1 halpha hbeta
    hkappa1 hkappa2 hkappa3 humax hx0 m hact
  have hS := inDelta_of_segment hu hu_umax hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2
    hkappa3 humax hw₀
  rcases hseg with ⟨hs, ht⟩ | ⟨hf, ht⟩
  · exact hS.1 hs t ht
  · exact hS.2 hf t ht

end IWS.AnnexC
