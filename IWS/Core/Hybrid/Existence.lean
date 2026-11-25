import IWS.Core.Hybrid.WellPosedness

/-! # Existence et unicité de l'exécution hybride (`prop:A-execution-hybride-unique`)

Annexe A, §`annexe-existence-hybride`. On construit explicitement l'exécution par récurrence sur
les indices hybrides, en suivant les six points de l'assemblage du `.tex` :

1. à graphe fixé, le flot a une unique solution globale (`exists_global_caratheodorySolution`) ;
2. le premier instant de saut est le plus petit instant `≥ t_j` où le garde s'active (il est
   atteint, l'ensemble correspondant étant fermé par continuité des pressions) ;
3. le nœud et le recâblage sont déterministes (`jumpNode`, `rewiredGraph`) ;
4. une cascade simultanée est une suite de pas de durée nulle (traitée sans cas particulier) ;
5. il n'y a pas d'accumulation de sauts (`isNonZeno_of_caratheodory_infinite`) ;
6. entre deux sauts, rien n'explose (flot global).

Lorsque le garde ne s'active plus jamais, l'exécution se termine par un flot final ; les indices
suivants sont alors du pur remplissage (marqueur `stop`), avancé d'une unité de temps à chaque
indice afin que `IsNonZeno` reste vrai. -/

namespace IWS

open MeasureTheory Filter Topology Set intervalIntegral

variable {N d : ℕ}

/-- Point de base d'un indice hybride : temps, graphe, état, et marqueur de fin d'exécution. -/
structure HybridPoint (N d : ℕ) where
  t : ℝ
  G : Graph N
  x : StateVec N d
  stop : Bool

section Construction

variable (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
  (u : ℝ → Fin N → InternalVec d) (Theta rP rV : ℝ)

/-- Le flot global (choisi) issu d'un point de base. -/
noncomputable def flowOf (p : HybridPoint N d) : ℝ → StateVec N d :=
  Classical.epsilon (fun γ : ℝ → StateVec N d => Continuous γ ∧
    IsCaratheodorySolutionOn γ
      (F_A_bundle p.G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) p.t p.x (Ici p.t))

/-- Instants `≥ t` où le garde est actif le long du flot. -/
def hitSet (p : HybridPoint N d) : Set ℝ :=
  {s | p.t ≤ s ∧
    GuardActive (flowOf lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u p s) Theta}

/-- Premier instant d'activation du garde. -/
noncomputable def hitTime (p : HybridPoint N d) : ℝ :=
  sInf (hitSet lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p)

/-- État (structuré) au premier instant d'activation du garde. -/
noncomputable def hitState (p : HybridPoint N d) : ContinuousState N d :=
  stateVecToContinuousState (flowOf lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u p
    (hitTime lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p))

open scoped Classical in
/-- Point de base suivant : saut au premier instant d'activation du garde s'il existe, sinon fin
de l'exécution. -/
noncomputable def nextPoint (p : HybridPoint N d) : HybridPoint N d :=
  if p.stop then ⟨p.t + 1, p.G, p.x, true⟩
  else if (hitSet lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p).Nonempty then
    if h : ∃ i,
        (hitState lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p).P i = Theta
    then
      ⟨hitTime lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p,
        rewiredGraph p.G (hitState lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p)
          (jumpNode (hitState lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p)
            Theta h),
        continuousStateToStateVec (fullJumpStep
          (hitState lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p) Theta rP rV),
        false⟩
    else ⟨p.t + 1, p.G, p.x, true⟩
  else ⟨p.t + 1, p.G, p.x, true⟩

/-- Suite des points de base. -/
noncomputable def hybridPoints (t0 : ℝ) (G0 : Graph N) (x0 : StateVec N d) :
    ℕ → HybridPoint N d
  | 0 => ⟨t0, G0, x0, false⟩
  | j + 1 => nextPoint lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      (hybridPoints t0 G0 x0 j)

end Construction

section Properties

variable [NeZero N] {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV : ℝ}

theorem flowOf_spec (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (p : HybridPoint N d) :
    Continuous (flowOf lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u p)
    ∧ IsCaratheodorySolutionOn (flowOf lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u p)
      (F_A_bundle p.G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) p.t p.x
      (Ici p.t) :=
  Classical.epsilon_spec (exists_global_caratheodorySolution p.G hp p.t p.x)

theorem flowOf_initial
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (p : HybridPoint N d) :
    flowOf lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u p p.t = p.x :=
  (flowOf_spec hp p).2.initial self_mem_Ici

theorem isClosed_hitSet
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (p : HybridPoint N d) :
    IsClosed (hitSet lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p) := by
  have hc := (flowOf_spec hp p).1
  have hset : hitSet lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p
      = Ici p.t ∩ ⋃ i : Fin N, (fun s =>
        (stateVecToContinuousState
          (flowOf lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u p s)).P i) ⁻¹'
          {Theta} := by
    ext s
    simp only [hitSet, GuardActive, mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_iUnion,
      mem_preimage, mem_singleton_iff]
  rw [hset]
  refine isClosed_Ici.inter (isClosed_iUnion_of_finite fun i => ?_)
  exact isClosed_singleton.preimage (continuousOn_univ.mp
    (continuousOn_P_of_bundle _ univ i hc.continuousOn))

/-- Le premier instant d'activation du garde est atteint. -/
theorem sInf_hitSet_mem
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (p : HybridPoint N d)
    (hne : (hitSet lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p).Nonempty) :
    sInf (hitSet lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p)
      ∈ hitSet lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p :=
  (isClosed_hitSet hp p).csInf_mem hne ⟨p.t, fun _ hs => hs.1⟩

omit [NeZero N] in
theorem not_guard_of_lt_sInf_hitSet (p : HybridPoint N d) {s : ℝ} (hs1 : p.t ≤ s)
    (hs2 : s < sInf (hitSet lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p)) :
    ¬ GuardActive (flowOf lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u p s) Theta :=
  fun hg => by
    have hb : BddBelow (hitSet lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p) :=
      ⟨p.t, fun _ h => h.1⟩
    exact absurd (csInf_le hb ⟨hs1, hg⟩) (not_le.mpr hs2)

/-- Calcul du point suivant dans le cas d'un saut. -/
theorem nextPoint_of_hit
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (p : HybridPoint N d) (hstop : p.stop = false)
    (hne : (hitSet lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p).Nonempty) :
    ∃ h : ∃ i,
        (hitState lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p).P i = Theta,
      nextPoint lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV p
        = ⟨hitTime lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p,
          rewiredGraph p.G
            (hitState lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p)
            (jumpNode (hitState lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p)
              Theta h),
          continuousStateToStateVec (fullJumpStep
            (hitState lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p)
            Theta rP rV),
          false⟩ := by
  have hg : ∃ i,
      (hitState lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p).P i = Theta :=
    (sInf_hitSet_mem hp p hne).2
  refine ⟨hg, ?_⟩
  unfold nextPoint
  rw [if_neg (by simp [hstop]), if_pos hne, dif_pos hg]

omit [NeZero N] in
theorem nextPoint_of_stop (p : HybridPoint N d) (hstop : p.stop = true) :
    nextPoint lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV p
      = ⟨p.t + 1, p.G, p.x, true⟩ := by
  unfold nextPoint
  rw [if_pos hstop]

omit [NeZero N] in
theorem nextPoint_of_not_hit (p : HybridPoint N d) (hstop : p.stop = false)
    (hne : ¬ (hitSet lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta p).Nonempty) :
    nextPoint lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV p
      = ⟨p.t + 1, p.G, p.x, true⟩ := by
  unfold nextPoint
  rw [if_neg (by simp [hstop]), if_neg hne]

omit [NeZero N] in
theorem le_nextPoint_t (p : HybridPoint N d) :
    p.t ≤ (nextPoint lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV p).t := by
  unfold nextPoint
  split_ifs with h1 h2 h3
  · show p.t ≤ p.t + 1; linarith
  · exact le_csInf h2 (fun _ hs => hs.1)
  · show p.t ≤ p.t + 1; linarith
  · show p.t ≤ p.t + 1; linarith

end Properties

/-! ## Assemblage -/

section Assembly

variable [NeZero N] {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV : ℝ}

/-- **Existence** (`prop:A-execution-hybride-unique`, partie existence) : pour toute condition
initiale admissible et toute entrée mesurable essentiellement bornée, le cœur définit une
exécution hybride de Carathéodory, maximale et sans Zénon, couvrant donc tout le temps continu
positif. -/
theorem exists_caratheodoryExecution
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (hTheta : 0 < Theta) (hrP0 : 0 ≤ rP) (hrP1 : rP < 1) (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1)
    (G0 : Graph N) (t0 : ℝ) (x0 : StateVec N d)
    (hx0 : (stateVecToContinuousState x0).Admissible) :
    ∃ e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
        t0 x0,
      IsCaratheodoryExecution e ∧ IsMaximalExecution e ∧ IsNonZeno e := by
  set pts := hybridPoints lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
    t0 G0 x0 with hptsdef
  have hpts_succ : ∀ j, pts (j + 1)
      = nextPoint lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV (pts j) :=
    fun j => rfl
  have hpts0 : pts 0 = ⟨t0, G0, x0, false⟩ := rfl
  set fl := flowOf lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u with hfldef
  have hflinit : ∀ p : HybridPoint N d, fl p p.t = p.x := flowOf_initial hp
  let e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0 :=
    { segStart := fun j => (pts j).t
      segStart_zero := rfl
      segStart_mono := monotone_nat_of_le_succ fun j => by
        rw [hpts_succ]; exact le_nextPoint_t _
      graph := fun j => (pts j).G
      graph_zero := rfl
      state := fun j => fl (pts j)
      state_zero_t0 := flowOf_initial hp (pts 0) }
  set H := hitSet lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta with hHdef
  -- un indice non arrêté où le garde s'active donne un pas
  have hstep : ∀ j, (pts j).stop = false → (H (pts j)).Nonempty →
      IsCaratheodoryStep e j ∧ (pts (j + 1)).stop = false := by
    intro j hstop hne
    obtain ⟨hg, hnext⟩ := nextPoint_of_hit (rP := rP) (rV := rV) hp (pts j) hstop hne
    have hsucc := (hpts_succ j).trans hnext
    obtain ⟨hc, hs⟩ := flowOf_spec hp (pts j)
    have hab : (pts j).t ≤ (pts (j + 1)).t := by
      rw [hsucc]; exact le_csInf hne (fun _ h => h.1)
    have hst : e.segStart (j + 1) = sInf (H (pts j)) := by
      show (pts (j + 1)).t = _; rw [hsucc]; rfl
    refine ⟨⟨⟨hc.continuousOn, ?_, ?_⟩, ?_⟩, by rw [hsucc]⟩
    · show IsCaratheodorySolutionOn (fl (pts j)) _ (pts j).t (fl (pts j) (pts j).t)
        (Icc (pts j).t (pts (j + 1)).t)
      rw [hflinit (pts j)]
      exact solOn_mono hs Icc_subset_Ici_self
    · intro t ht
      have ht2 : t < sInf (H (pts j)) := hst ▸ ht.2
      exact not_guard_of_lt_sInf_hitSet (pts j) ht.1 ht2
    · show ∃ h : GuardActive (fl (pts j) (e.segStart (j + 1))) Theta, _
      rw [hst]
      refine ⟨hg, ?_, ?_⟩
      · show (pts (j + 1)).G = _
        rw [hsucc]; rfl
      · show fl (pts (j + 1)) (sInf (H (pts j))) = _
        have hT : sInf (H (pts j)) = (pts (j + 1)).t := hst.symm
        conv_lhs => rw [hT, hflinit (pts (j + 1)), hsucc]
        rfl
  -- tant que le garde s'active, les indices ne sont pas arrêtés
  have hnotstop : ∀ j, (∀ k < j, (H (pts k)).Nonempty) → (pts j).stop = false := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hall
      have h1 := ih (fun k hk => hall k (Nat.lt_succ_of_lt hk))
      exact (hstep j h1 (hall j (Nat.lt_succ_self j))).2
  have hnonzenoHyp := fun he => isNonZeno_of_caratheodory_steps e hp hTheta hrP0 hrP1 hrV0
    hrV1 hx0 he
  by_cases hall : ∀ j, (H (pts j)).Nonempty
  · have hinf : ∀ j, IsCaratheodoryStep e j := fun j =>
      (hstep j (hnotstop j (fun k _ => hall k)) (hall j)).1
    have hexec : IsCaratheodoryExecution e := Or.inl hinf
    exact ⟨e, hexec, isMaximalExecution_of_caratheodory e hp hexec, hnonzenoHyp hinf⟩
  · push Not at hall
    classical
    let j0 := Nat.find hall
    have hj0 : ¬ (H (pts j0)).Nonempty := by
      rw [not_nonempty_iff_eq_empty]; exact Nat.find_spec hall
    have hlt : ∀ k < j0, (H (pts k)).Nonempty := fun k hk => by
      have := Nat.find_min hall hk
      rwa [← ne_eq, ← nonempty_iff_ne_empty] at this
    have hstop0 : (pts j0).stop = false := hnotstop j0 hlt
    have hfinal : IsCaratheodoryFinalFlow e j0 := by
      obtain ⟨hc, hs⟩ := flowOf_spec hp (pts j0)
      refine ⟨hc.continuousOn, ?_, ?_⟩
      · show IsCaratheodorySolutionOn (fl (pts j0)) _ (pts j0).t (fl (pts j0) (pts j0).t) _
        rw [hflinit (pts j0)]
        exact hs
      · intro t ht hg
        exact hj0 ⟨t, ht, hg⟩
    have hexec : IsCaratheodoryExecution e :=
      Or.inr ⟨j0, fun k hk => (hstep k (hnotstop k (fun m hm => hlt m (hm.trans hk)))
        (hlt k hk)).1, hfinal⟩
    refine ⟨e, hexec, isMaximalExecution_of_caratheodory e hp hexec, ?_⟩
    -- après la fin, le temps de base avance d'une unité par indice
    have hsucc0 : pts (j0 + 1) = ⟨(pts j0).t + 1, (pts j0).G, (pts j0).x, true⟩ :=
      (hpts_succ j0).trans (nextPoint_of_not_hit (pts j0) hstop0 hj0)
    have hpad : ∀ k : ℕ, (pts (j0 + 1 + k)).stop = true
        ∧ (pts (j0 + 1 + k)).t = (pts (j0 + 1)).t + k := by
      intro k
      induction k with
      | zero => rw [hsucc0]; simp
      | succ k ih =>
        have h := (hpts_succ (j0 + 1 + k)).trans (nextPoint_of_stop _ ih.1)
        rw [← add_assoc, h]
        refine ⟨rfl, ?_⟩
        show (pts (j0 + 1 + k)).t + 1 = _
        rw [ih.2]; push_cast; ring
    intro T
    obtain ⟨k, hk⟩ := exists_nat_gt (T - (pts (j0 + 1)).t)
    refine ⟨j0 + 1 + k, ?_⟩
    show T < (pts (j0 + 1 + k)).t
    rw [(hpad k).2]; linarith

omit [NeZero N] in
/-- Si les `m` premiers indices sont des pas et `t0 ≤ t < segStart m`, alors `t` appartient au
segment d'un indice `j < m`. -/
theorem exists_segment_of_lt
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) {t : ℝ} (ht0 : t0 ≤ t) {m : ℕ} (hm : t < e.segStart m) :
    ∃ j < m, t ∈ Icc (e.segStart j) (e.segStart (j + 1)) := by
  classical
  have hex : ∃ j, t < e.segStart j := ⟨m, hm⟩
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ m := Nat.find_min' hex hm
  rcases hfind : Nat.find hex with _ | i
  · rw [hfind, e.segStart_zero] at hspec; linarith
  · rw [hfind] at hspec hle
    have hi : ¬ t < e.segStart i := Nat.find_min hex (by omega)
    exact ⟨i, by omega, not_lt.mp hi, hspec.le⟩

omit [NeZero N] in
/-- **L'exécution couvre tout le temps continu positif** : tout `t ≥ t0` est le temps d'un point
du domaine hybride valide. Dans le cas d'une infinité de sauts, c'est exactement l'absence de
Zénon. -/
theorem exists_mem_hybridDomain
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) (hexec : IsCaratheodoryExecution e) (hnz : IsNonZeno e) :
    ∀ t ≥ t0, ∃ j, (t, j) ∈ hybridDomain e := by
  intro t ht0
  have hseg : ∀ m, (∀ k < m, IsCaratheodoryStep e k) → t < e.segStart m →
      ∃ j, (t, j) ∈ hybridDomain e := by
    intro m hsteps hm
    obtain ⟨j, hjm, hj⟩ := exists_segment_of_lt e ht0 hm
    exact ⟨j, fun k hk => hsteps k (hk.trans hjm), Or.inl ⟨hsteps j hjm, hj⟩⟩
  rcases hexec with hinf | ⟨j0, hlt, hfin⟩
  · obtain ⟨m, hm⟩ := hnz t
    exact hseg m (fun k _ => hinf k) hm
  · by_cases htj : t < e.segStart j0
    · exact hseg j0 hlt htj
    · exact ⟨j0, hlt, Or.inr ⟨hfin, not_lt.mp htj⟩⟩

/-- **Proposition `prop:A-execution-hybride-unique`** : pour toute condition initiale dans le
domaine de flot (`0 ≤ P_i ≤ Θ`) et toute entrée mesurable essentiellement bornée, le cœur définit
une exécution hybride de Carathéodory, maximale et sans Zénon, dont le domaine hybride valide
couvre tout le temps continu `t ≥ t0` et le long de laquelle l'état reste dans le domaine de flot.
Elle est unique au sens des domaines hybrides : toute autre exécution de Carathéodory de mêmes
données a le même domaine hybride et y prend les mêmes graphes et les mêmes états. -/
theorem exists_unique_caratheodoryExecution
    (hp : FlowHyp lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u)
    (hTheta : 0 < Theta) (hrP0 : 0 ≤ rP) (hrP1 : rP < 1) (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1)
    (G0 : Graph N) (t0 : ℝ) (x0 : StateVec N d)
    (hx0 : (stateVecToContinuousState x0).FlowAdmissible Theta) :
    ∃ e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
        t0 x0,
      IsCaratheodoryExecution e ∧ IsMaximalExecution e ∧ IsNonZeno e
      ∧ (∀ t ≥ t0, ∃ j, (t, j) ∈ hybridDomain e)
      ∧ (∀ q ∈ hybridDomain e,
          (stateVecToContinuousState (e.state q.2 q.1)).FlowAdmissible Theta)
      ∧ ∀ e' : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta
          rP rV t0 x0, IsCaratheodoryExecution e' →
        hybridDomain e' = hybridDomain e
        ∧ ∀ q ∈ hybridDomain e, e'.graph q.2 = e.graph q.2 ∧ e'.state q.2 q.1 = e.state q.2 q.1 := by
  obtain ⟨e, hexec, hmax, hnz⟩ := exists_caratheodoryExecution hp hTheta hrP0 hrP1 hrV0 hrV1
    G0 t0 x0 hx0.1
  refine ⟨e, hexec, hmax, hnz, exists_mem_hybridDomain e hexec hnz,
    flowAdmissible_of_mem_hybridDomain e hp hTheta.le hrP0 hrP1.le hrV0 hrV1 hx0,
    fun e' hexec' => ⟨hybridDomain_eq hp e' e hexec' hexec, fun q hq => ?_⟩⟩
  obtain ⟨hg, hs⟩ := eq_on_hybridDomain hp e e' hexec hexec' q hq
  exact ⟨hg.symm, hs.symm⟩

end Assembly

end IWS
