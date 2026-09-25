import IWS.Core.NonExplosion.HybridContinuation

set_option linter.style.header false

namespace IWS

open MeasureTheory Set Filter Topology
open scoped Matrix NNReal RealInnerProductSpace

variable {N d : ℕ}

/-! ## Longueur d'une cascade d'exécution hybride

Chaînon manquant entre `HybridExecution` et l'ingrédient combinatoire pur déjà établi
(`thresholdSet_cascadeState_eq_empty_of_le_N`, section `SimultaneousEvents`) : ce dernier porte
sur l'itération pure de `jumpStep` (qui ne modifie que `P`), tandis qu'un maillon de cascade
d'`HybridExecution` (`IsInstantStep`, `segStart` constant) avance via `fullJumpStep` (qui modifie
aussi `V`). Les deux coïncident sur la composante `P` — donc sur `thresholdSet`, qui n'en dépend
que — via `fullJumpStep_P_eq_jumpStep_P`, déjà prouvé. On en déduit qu'une cascade
d'`HybridExecution` ne peut pas non plus dépasser `N` sauts, exactement comme `cascadeState`
(`annexe-existence-evenements-simultanes`). -/

section HybridCascadeBound

variable {G0 : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV : ℝ} {t0 : ℝ} {x0 : StateVec N d}
  (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
    t0 x0)
  (j : ℕ)

/-- **Le long d'un maillon de cascade, le cardinal de `thresholdSet` décroît comme pour
`cascadeState`.** Chaque pas activé (`IsEnabledJump`) fait strictement diminuer le nombre de
nœuds au seuil, exactement comme `card_thresholdSet_cascadeState_le` pour l'itération pure de
`jumpStep` — via `fullJumpStep_P_eq_jumpStep_P`, qui identifie les deux sur la composante `P`. -/
theorem card_thresholdSet_hybridCascade_le
    (hTheta : 0 < Theta) (hrP1 : rP < 1) (K : ℕ)
    (hinstant : ∀ m ≤ K, e.segStart (j + m) = e.segStart j)
    (hjump : ∀ m < K, IsEnabledJump e (j + m)) :
    ∀ k ≤ K,
      (thresholdSet (stateVecToContinuousState (e.state (j + k) (e.segStart j))) Theta).card
        ≤ (thresholdSet (stateVecToContinuousState (e.state j (e.segStart j))) Theta).card - k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ n ih =>
    intro hk
    show (thresholdSet (stateVecToContinuousState (e.state (j + n + 1) (e.segStart j))) Theta).card
        ≤ (thresholdSet (stateVecToContinuousState (e.state j (e.segStart j))) Theta).card
          - (n + 1)
    have hnK : n < K := hk
    have hnleK : n ≤ K := by omega
    obtain ⟨h, -, hstate⟩ := hjump n hnK
    have hts1 : e.segStart (j + n + 1) = e.segStart j := hinstant (n + 1) hk
    rw [hts1] at h hstate
    have hstateP : (stateVecToContinuousState (e.state (j + n + 1) (e.segStart j))).P
        = (jumpStep (stateVecToContinuousState (e.state (j + n) (e.segStart j))) Theta rP).P := by
      rw [hstate, stateVecToContinuousState_continuousStateToStateVec]
      apply fullJumpStep_P_eq_jumpStep_P
    have hts_eq : thresholdSet (stateVecToContinuousState (e.state (j + n + 1) (e.segStart j)))
        Theta = thresholdSet
          (jumpStep (stateVecToContinuousState (e.state (j + n) (e.segStart j))) Theta rP)
          Theta := by
      apply Finset.ext
      intro i
      rw [mem_thresholdSet, mem_thresholdSet, hstateP]
    rw [hts_eq, card_thresholdSet_jumpStep hTheta hrP1
      (stateVecToContinuousState (e.state (j + n) (e.segStart j))) h]
    have hih := ih hnleK
    omega

/-- **Une cascade d'exécution hybride (`segStart` constant) comporte au plus `N` sauts activés**
(`annexe-existence-evenements-simultanes`, transposé à `HybridExecution`). Si `N+1` sauts activés
consécutifs partageaient tous le même temps physique, `thresholdSet` serait vide après `N` pas
(`card_thresholdSet_hybridCascade_le` + `card_thresholdSet_le`), contredisant l'activation du
`(N+1)`-ième. -/
theorem false_of_hybridCascade_length_gt_N
    (hTheta : 0 < Theta) (hrP1 : rP < 1)
    (hinstant : ∀ m ≤ N + 1, e.segStart (j + m) = e.segStart j)
    (hjump : ∀ m ≤ N, IsEnabledJump e (j + m)) :
    False := by
  have hcard := card_thresholdSet_hybridCascade_le e j hTheta hrP1 (N + 1) hinstant
    (fun m hm => hjump m (by omega)) N (by omega)
  have hcardj : (thresholdSet (stateVecToContinuousState (e.state j (e.segStart j))) Theta).card
      ≤ N := card_thresholdSet_le _ Theta
  have hcardeq0 : (thresholdSet (stateVecToContinuousState (e.state (j + N) (e.segStart j)))
      Theta).card = 0 := by omega
  have hempty := Finset.card_eq_zero.mp hcardeq0
  obtain ⟨h, -, -⟩ := hjump N (by omega)
  have hts1 : e.segStart (j + N + 1) = e.segStart j := hinstant (N + 1) (by omega)
  rw [hts1] at h
  have hnonempty := (thresholdSet_nonempty_iff
    (stateVecToContinuousState (e.state (j + N) (e.segStart j))) Theta).mpr h
  rw [hempty] at hnonempty
  simp at hnonempty

/-- **Le seuil ne peut que rétrécir le long d'un maillon de cascade** (aucun nouvel indice n'y
entre sans écoulement du temps physique, `annexe-existence-evenements-simultanes`) : si
`k≤K`, tout nœud encore au seuil à l'étape `k` y était déjà à l'étape `0`. Même induction que
`card_thresholdSet_hybridCascade_le`, en suivant `⊆` plutôt que le cardinal — sert de pont
indices/temps pour l'assemblage final de `prop:A-absence-zenon`. -/
theorem thresholdSet_hybridCascade_subset
    (hTheta : 0 < Theta) (hrP1 : rP < 1) (K : ℕ)
    (hinstant : ∀ m ≤ K, e.segStart (j + m) = e.segStart j)
    (hjump : ∀ m < K, IsEnabledJump e (j + m)) :
    ∀ k, k ≤ K →
      thresholdSet (stateVecToContinuousState (e.state (j + k) (e.segStart j))) Theta
        ⊆ thresholdSet (stateVecToContinuousState (e.state j (e.segStart j))) Theta := by
  intro k
  induction k with
  | zero => intro _; exact Finset.Subset.refl _
  | succ n ih =>
    intro hk
    show thresholdSet (stateVecToContinuousState (e.state (j + n + 1) (e.segStart j))) Theta
        ⊆ thresholdSet (stateVecToContinuousState (e.state j (e.segStart j))) Theta
    have hnK : n < K := hk
    have hnleK : n ≤ K := by omega
    obtain ⟨h, -, hstate⟩ := hjump n hnK
    have hts1 : e.segStart (j + n + 1) = e.segStart j := hinstant (n + 1) hk
    rw [hts1] at h hstate
    have hstateP : (stateVecToContinuousState (e.state (j + n + 1) (e.segStart j))).P
        = (jumpStep (stateVecToContinuousState (e.state (j + n) (e.segStart j))) Theta rP).P := by
      rw [hstate, stateVecToContinuousState_continuousStateToStateVec]
      apply fullJumpStep_P_eq_jumpStep_P
    have hts_eq : thresholdSet (stateVecToContinuousState (e.state (j + n + 1) (e.segStart j)))
        Theta = thresholdSet
          (jumpStep (stateVecToContinuousState (e.state (j + n) (e.segStart j))) Theta rP)
          Theta := by
      apply Finset.ext
      intro i
      rw [mem_thresholdSet, mem_thresholdSet, hstateP]
    rw [hts_eq, thresholdSet_jumpStep hTheta hrP1
      (stateVecToContinuousState (e.state (j + n) (e.segStart j))) h]
    exact (Finset.erase_subset _ _).trans (ih hnleK)

/-- **Le nœud sélectionné à l'étape `j`** d'une exécution à sauts infinis (`HasInfiniteJumps`
donne le témoin de garde actif à CHAQUE étape, sans condition). -/
noncomputable def nodeAt (hinf : HasInfiniteJumps e) (j : ℕ) : Fin N :=
  jumpNode (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta (hinf j).2.choose

theorem mem_thresholdSet_nodeAt (hinf : HasInfiniteJumps e) (j : ℕ) :
    nodeAt e hinf j
      ∈ thresholdSet (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta :=
  jumpNode_mem_thresholdSet _ Theta (hinf j).2.choose

/-- **Le nœud sélectionné sort du seuil dès son propre saut** : traduction de `thresholdSet_
jumpStep` (déjà prouvé) via le pont `fullJumpStep`/`jumpStep` sur `P`, exactement comme dans
`thresholdSet_hybridCascade_subset`. -/
theorem notMem_thresholdSet_succ_nodeAt
    (hTheta : 0 < Theta) (hrP1 : rP < 1) (hinf : HasInfiniteJumps e) (j : ℕ) :
    nodeAt e hinf j
      ∉ thresholdSet (stateVecToContinuousState (e.state (j + 1) (e.segStart (j + 1)))) Theta := by
  have hstate := ((hinf j).2.choose_spec).2
  have hstateP : (stateVecToContinuousState (e.state (j + 1) (e.segStart (j + 1)))).P
      = (jumpStep (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta rP).P := by
    rw [hstate, stateVecToContinuousState_continuousStateToStateVec]
    apply fullJumpStep_P_eq_jumpStep_P
  have hts_eq : thresholdSet (stateVecToContinuousState (e.state (j + 1) (e.segStart (j + 1))))
      Theta = thresholdSet
        (jumpStep (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta rP)
        Theta := by
    apply Finset.ext
    intro x
    rw [mem_thresholdSet, mem_thresholdSet, hstateP]
  rw [hts_eq, thresholdSet_jumpStep hTheta hrP1
    (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) (hinf j).2.choose]
  exact Finset.notMem_erase _ _

/-- **Au sein d'une exécution à sauts infinis, un nœud ne peut sauter deux fois au même temps
physique.** Combine `thresholdSet_hybridCascade_subset` (le seuil ne fait que rétrécir entre deux
indices partageant le même temps, via la monotonie de `segStart`) avec
`notMem_thresholdSet_succ_nodeAt` (un nœud sort du seuil dès son propre saut) : le pont
indices/temps nécessaire pour transformer « au plus `1+T/δ_T` TEMPS de saut par nœud » en
« au plus `1+T/δ_T` INDICES de saut par nœud », dans l'assemblage final de
`prop:A-absence-zenon`. -/
theorem nodeAt_injOn_of_segStart_succ_eq
    (hTheta : 0 < Theta) (hrP1 : rP < 1) (hinf : HasInfiniteJumps e) (j' : ℕ)
    (heq : e.segStart (j + 1) = e.segStart (j' + 1))
    (hnode : nodeAt e hinf j = nodeAt e hinf j') :
    j = j' := by
  rcases lt_trichotomy j j' with hlt | heqjj' | hgt
  · exfalso
    have hconst : ∀ m, j + 1 ≤ m → m ≤ j' + 1 → e.segStart m = e.segStart (j + 1) := by
      intro m hm1 hm2
      have h1 : e.segStart (j + 1) ≤ e.segStart m := e.segStart_mono hm1
      have h2 : e.segStart m ≤ e.segStart (j' + 1) := e.segStart_mono hm2
      linarith [heq]
    have hinstant : ∀ m ≤ j' - (j + 1), e.segStart (j + 1 + m) = e.segStart (j + 1) := by
      intro m hm
      apply hconst
      · omega
      · omega
    have hjump : ∀ m < j' - (j + 1), IsEnabledJump e (j + 1 + m) := fun m _ => (hinf (j+1+m)).2
    have hsub := thresholdSet_hybridCascade_subset e (j + 1) hTheta hrP1 (j' - (j + 1))
      hinstant hjump (j' - (j + 1)) (le_refl _)
    have hidx : j + 1 + (j' - (j + 1)) = j' := by omega
    rw [hidx] at hsub
    have hmemj' : nodeAt e hinf j'
        ∈ thresholdSet (stateVecToContinuousState (e.state j' (e.segStart (j + 1)))) Theta := by
      have := mem_thresholdSet_nodeAt e hinf j'
      rwa [← heq] at this
    have hmemj1 : nodeAt e hinf j'
        ∈ thresholdSet (stateVecToContinuousState (e.state (j + 1) (e.segStart (j + 1)))) Theta :=
      hsub hmemj'
    rw [← hnode] at hmemj1
    exact notMem_thresholdSet_succ_nodeAt e hTheta hrP1 hinf j hmemj1
  · exact heqjj'
  · exfalso
    have hconst : ∀ m, j' + 1 ≤ m → m ≤ j + 1 → e.segStart m = e.segStart (j' + 1) := by
      intro m hm1 hm2
      have h1 : e.segStart (j' + 1) ≤ e.segStart m := e.segStart_mono hm1
      have h2 : e.segStart m ≤ e.segStart (j + 1) := e.segStart_mono hm2
      linarith [heq]
    have hinstant : ∀ m ≤ j - (j' + 1), e.segStart (j' + 1 + m) = e.segStart (j' + 1) := by
      intro m hm
      apply hconst
      · omega
      · omega
    have hjump : ∀ m < j - (j' + 1), IsEnabledJump e (j' + 1 + m) := fun m _ => (hinf (j'+1+m)).2
    have hsub := thresholdSet_hybridCascade_subset e (j' + 1) hTheta hrP1 (j - (j' + 1))
      hinstant hjump (j - (j' + 1)) (le_refl _)
    have hidx : j' + 1 + (j - (j' + 1)) = j := by omega
    rw [hidx] at hsub
    have hmemj : nodeAt e hinf j
        ∈ thresholdSet (stateVecToContinuousState (e.state j (e.segStart (j' + 1)))) Theta := by
      have := mem_thresholdSet_nodeAt e hinf j
      rwa [heq] at this
    have hmemj'1 : nodeAt e hinf j
        ∈ thresholdSet (stateVecToContinuousState (e.state (j' + 1) (e.segStart (j' + 1))))
          Theta := hsub hmemj
    rw [hnode] at hmemj'1
    exact notMem_thresholdSet_succ_nodeAt e hTheta hrP1 hinf j' hmemj'1

end HybridCascadeBound

/-! ## Continuité de `P_i` à travers le Kairos d'un autre nœud

Dernier ingrédient avant l'assemblage du délai anti-Zénon (`P_lt_Theta_on_delay_window`) sur une
`HybridExecution` : la fenêtre de délai `[t_*,t_*+δ)` peut chevaucher plusieurs maillons `j→j+1`
si un AUTRE nœud franchit le seuil entre-temps. Comme `fullJumpStep` laisse `P` inchangée pour tout
nœud différent du nœud sélectionné (`jumpStep_P_eq_self`, `fullJumpStep_P_eq_jumpStep_P`), `P_i`
ne « voit » pas ces sauts d'autres nœuds : elle reste continue à travers eux. Ce recollement porte
uniquement sur `P_i` (pas `H_i`,`V_i` : `fullJumpStep_H` montre que `H` n'est JAMAIS modifiée par
un saut, quel que soit le nœud). -/

section AntiZenoGluing

variable {G0 : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV : ℝ} {t0 : ℝ} {x0 : StateVec N d}
  (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
    t0 x0)
  (j : ℕ)

/-- **`P_i` continue à travers un maillon `j→j+1` si `i` n'est pas le nœud sauteur.** Quand
`IsEnabledJump e j` est réalisé et que `i` diffère du nœud sélectionné à cette étape, la pression
de `i` à la fin du segment `j` et au début du segment `j+1` coïncide. -/
theorem state_succ_P_eq_of_isEnabledJump_of_ne_jumpNode
    (hjump : IsEnabledJump e j) (i : Fin N)
    (hi : i ≠ jumpNode (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta
      hjump.choose) :
    (stateVecToContinuousState (e.state (j + 1) (e.segStart (j + 1)))).P i
      = (stateVecToContinuousState (e.state j (e.segStart (j + 1)))).P i := by
  obtain ⟨h, _, hstate⟩ := hjump
  rw [hstate, stateVecToContinuousState_continuousStateToStateVec]
  have hP := congrFun (fullJumpStep_P_eq_jumpStep_P
    (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta rP rV) i
  rw [hP]
  exact jumpStep_P_eq_self (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta rP
    h i hi

/-- **Recollement du saut.** Si `P_i` est STRICTEMENT sous `Θ` juste avant le maillon `m→m+1`,
alors `i` n'est pas le nœud sélectionné à cette étape (sinon `GuardActive`/`mem_thresholdSet`
donneraient `P_i=Θ`, contredisant la stricte inégalité) — donc `P_i` continue inchangée
(`state_succ_P_eq_of_isEnabledJump_of_ne_jumpNode`) et hérite de toute majoration déjà acquise
juste avant le saut. Ingrédient central du recollement multi-segments : ne suppose JAMAIS que `i`
n'est pas le nœud sauteur, le déduit à chaque étape de la majoration déjà en main. -/
theorem carry_P_bound_across_step
    (hinf : HasInfiniteJumps e) (m : ℕ) (i : Fin N) (V : ℝ)
    (hstrict : (stateVecToContinuousState (e.state m (e.segStart (m + 1)))).P i < Theta)
    (hle : (stateVecToContinuousState (e.state m (e.segStart (m + 1)))).P i ≤ V) :
    (stateVecToContinuousState (e.state (m + 1) (e.segStart (m + 1)))).P i ≤ V := by
  have hjump : IsEnabledJump e m := (hinf m).2
  have hne : i ≠ jumpNode (stateVecToContinuousState (e.state m (e.segStart (m + 1)))) Theta
      hjump.choose := by
    intro heq
    have hmem := jumpNode_mem_thresholdSet
      (stateVecToContinuousState (e.state m (e.segStart (m + 1)))) Theta hjump.choose
    rw [← heq, mem_thresholdSet] at hmem
    exact absurd hmem (ne_of_lt hstrict)
  rw [state_succ_P_eq_of_isEnabledJump_of_ne_jumpNode e m hjump i hne]
  exact hle

/-- **Délai anti-Zénon pour un nœud fixé, le long d'une `HybridExecution`.** Si `i` est le nœud
sélectionné à l'étape `j0` (`nodeAt e hinf j0 = i`), alors tant que le temps physique reste dans
la fenêtre `[t_\star,t_\star+\delta)` (`t_\star:=segStart(j0+1)`, l'instant du saut — `state j0`
porte la valeur PRÉ-saut, `state (j0+1)` la valeur POST-saut, à ne jamais confondre : la
contradiction ci-dessous compare toujours deux valeurs PRÉ-saut de la MÊME fonction `state`),
`P_i` reste majorée par la droite affine `B(t)=r_PΘ+(κ₁+κ₂)R_T(t-t_\star)`.

Récurrence sur l'indice hybride `m` à partir de `j0+1` — PAS sur un nombre de segments connu à
l'avance. À chaque étape, maillon de cascade ou véritable segment de flot, LE FAIT QUE `i` NE SOIT
PAS LE NŒUD SAUTEUR à cette étape n'est jamais supposé : il est déduit (`carry_P_bound_across_step`)
de la majoration STRICTE déjà acquise, qui exclurait `GuardActive`/`P_i=Θ` si `i` avait été
sélectionné. Pour un véritable segment, la majoration est prolongée jusqu'à la fin du segment via
`image_le_of_deriv_right_le_deriv_boundary`, alimenté par `hasDerivWithinAt_P_of_volterra_on` +
`hasDerivWithinAt_Ici_of_Icc`.

**Admissibilité (`hPnonneg`) et borne uniforme (`hRT`) sont prises en hypothèses**, comme `R_T`
l'était déjà dans `P_lt_Theta_on_delay_window` : leur instanciation depuis l'existence globale du
flot (pièce A) n'est pas le sujet de cet incrément.

**Extension d'une majoration affine du début à la fin d'un segment.** Si `P_i` est majorée par
`B(t):=r_PΘ+K(t-t_\star)` au DÉBUT du segment `j` (`state j` en `segStart j`), et que
`segStart(j+1)` reste dans la fenêtre (`segStart(j+1)<t_\star+\delta`), alors `P_i` reste majorée
par `B` — en particulier strictement sous `Θ` une fois combiné avec la fenêtre — à la FIN du
segment `j` (`state j` en `segStart(j+1)`, la valeur PRÉ-saut). Couvre uniformément les deux cas
`IsInstantStep`/`IsGenuineFlowStep` : cascade (`segStart j=segStart(j+1)`, trivial par
réécriture) et vrai segment de flot (`image_le_of_deriv_right_le_deriv_boundary`, alimenté par
`hasDerivWithinAt_P_of_volterra_on`+`hasDerivWithinAt_Ici_of_Icc`). Extrait de l'ancien cas
`succ` de `P_le_affine_on_delay_window_of_hybridExecution`, dont c'était le véritable contenu
local à UN segment — ici sans aucune mention de `HasInfiniteJumps`/`nodeAt` : la dynamique des
sauts n'intervient qu'en amont (valeur `hle_start`) et en aval (`carry_P_bound_across_step`). -/
theorem P_le_affine_at_segment_end_of_le_at_start
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) (RT : ℝ)
    (j : ℕ) (i : Fin N) (tstar : ℝ)
    (hflow : IsFlowSegment e j)
    (hPnonneg : ∀ t : ℝ, 0 ≤ (stateVecToContinuousState (e.state j t)).P i)
    (hRT : ∀ t : ℝ, ‖(stateVecToContinuousState (e.state j t)).H i‖ ≤ RT
      ∧ ‖(stateVecToContinuousState (e.state j t)).V i‖ ≤ RT)
    (hle_start : (stateVecToContinuousState (e.state j (e.segStart j))).P i
      ≤ rP * Theta + (kappa1 + kappa2) * RT * (e.segStart j - tstar))
    (hwin : e.segStart (j + 1) < tstar + (1 - rP) * Theta / ((kappa1 + kappa2) * RT)) :
    (stateVecToContinuousState (e.state j (e.segStart (j + 1)))).P i
      ≤ rP * Theta + (kappa1 + kappa2) * RT * (e.segStart (j + 1) - tstar) := by
  have hBderiv : ∀ x : ℝ, HasDerivAt
      (fun t => rP * Theta + (kappa1 + kappa2) * RT * (t - tstar))
      ((kappa1 + kappa2) * RT) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y - tstar) (1 : ℝ) x :=
      (hasDerivAt_id x).sub_const tstar
    have h2 : HasDerivAt (fun y : ℝ => (kappa1 + kappa2) * RT * (y - tstar))
        ((kappa1 + kappa2) * RT) x := by
      simpa using h1.const_mul ((kappa1 + kappa2) * RT)
    simpa using h2.const_add (rP * Theta)
  have hBcont : Continuous (fun t => rP * Theta + (kappa1 + kappa2) * RT * (t - tstar)) :=
    continuous_iff_continuousAt.mpr (fun x => (hBderiv x).continuousAt)
  by_cases hcasc : e.segStart j = e.segStart (j + 1)
  · have hval : (stateVecToContinuousState (e.state j (e.segStart (j + 1)))).P i
        = (stateVecToContinuousState (e.state j (e.segStart j))).P i := by
      rw [hcasc]
    rw [hval, ← hcasc]
    exact hle_start
  · have hgenuine : e.segStart j < e.segStart (j + 1) :=
      lt_of_le_of_ne (e.segStart_mono (Nat.le_succ j)) hcasc
    have hcontH := (hflow.2.2 i).1
    have hcontV := (hflow.2.2 i).2.1
    have hcontP := (hflow.2.2 i).2.2.1
    have hvolt := (hflow.2.2 i).2.2.2
    have hf' : ∀ x ∈ Ico (e.segStart j) (e.segStart (j + 1)),
        HasDerivWithinAt (fun s => (stateVecToContinuousState (e.state j s)).P i)
          (F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (e.state j x)) i)
          (Ici x) x := by
      intro x hx
      have hIcc := hasDerivWithinAt_P_of_volterra_on kappa1 kappa2 kappa3
        (fun s => stateVecToContinuousState (e.state j s)) i
        (e.segStart j) (e.segStart (j + 1))
        hcontH hcontV hcontP hvolt x ⟨hx.1, hx.2.le⟩
      exact hasDerivWithinAt_Ici_of_Icc hx.1 hx.2 hIcc
    have hB' : ∀ x ∈ Ico (e.segStart j) (e.segStart (j + 1)),
        HasDerivWithinAt (fun t => rP * Theta + (kappa1 + kappa2) * RT * (t - tstar))
          ((kappa1 + kappa2) * RT) (Ici x) x :=
      fun x _ => (hBderiv x).hasDerivWithinAt
    have hbound : ∀ x ∈ Ico (e.segStart j) (e.segStart (j + 1)),
        F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (e.state j x)) i
          ≤ (kappa1 + kappa2) * RT := by
      intro x _
      have hRTx := hRT x
      have hPnn := hPnonneg x
      show kappa1 * ‖(stateVecToContinuousState (e.state j x)).H i‖
        + kappa2 * ‖(stateVecToContinuousState (e.state j x)).V i‖
        - kappa3 * (stateVecToContinuousState (e.state j x)).P i
        ≤ (kappa1 + kappa2) * RT
      have h1 : kappa1 * ‖(stateVecToContinuousState (e.state j x)).H i‖
          ≤ kappa1 * RT := mul_le_mul_of_nonneg_left hRTx.1 hkappa1
      have h2 : kappa2 * ‖(stateVecToContinuousState (e.state j x)).V i‖
          ≤ kappa2 * RT := mul_le_mul_of_nonneg_left hRTx.2 hkappa2
      have h3 : 0 ≤ kappa3 * (stateVecToContinuousState (e.state j x)).P i :=
        mul_nonneg hkappa3 hPnn
      nlinarith [h1, h2, h3]
    exact image_le_of_deriv_right_le_deriv_boundary hcontP hf' hle_start hBcont.continuousOn hB'
      hbound (right_mem_Icc.mpr hgenuine.le)

theorem P_le_affine_on_delay_window_of_hybridExecution
    (hTheta : 0 < Theta) (hrP1 : rP < 1)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (RT : ℝ) (hK : 0 < (kappa1 + kappa2) * RT)
    (hinf : HasInfiniteJumps e) (j0 : ℕ) (i : Fin N) (hj0 : nodeAt e hinf j0 = i)
    (hPnonneg : ∀ (m : ℕ) (t : ℝ), 0 ≤ (stateVecToContinuousState (e.state m t)).P i)
    (hRT : ∀ (m : ℕ) (t : ℝ), ‖(stateVecToContinuousState (e.state m t)).H i‖ ≤ RT
      ∧ ‖(stateVecToContinuousState (e.state m t)).V i‖ ≤ RT) :
    ∀ m : ℕ, e.segStart (j0 + 1 + m)
        < e.segStart (j0 + 1) + (1 - rP) * Theta / ((kappa1 + kappa2) * RT) →
      (stateVecToContinuousState (e.state (j0 + 1 + m) (e.segStart (j0 + 1 + m)))).P i
        ≤ rP * Theta
          + (kappa1 + kappa2) * RT * (e.segStart (j0 + 1 + m) - e.segStart (j0 + 1)) := by
  intro m
  induction m with
  | zero =>
    intro _
    have hPeq : (stateVecToContinuousState (e.state (j0 + 1) (e.segStart (j0 + 1)))).P i
        = rP * Theta := by
      have hstate := (hinf j0).2.choose_spec.2
      rw [hstate, stateVecToContinuousState_continuousStateToStateVec]
      have hP := congrFun (fullJumpStep_P_eq_jumpStep_P
        (stateVecToContinuousState (e.state j0 (e.segStart (j0 + 1)))) Theta rP rV) i
      rw [hP, ← hj0]
      exact jumpStep_P_jumpNode
        (stateVecToContinuousState (e.state j0 (e.segStart (j0 + 1)))) Theta rP (hinf j0).2.choose
    have heq0 : j0 + 1 + 0 = j0 + 1 := rfl
    rw [heq0, hPeq]
    have hz : e.segStart (j0 + 1) - e.segStart (j0 + 1) = 0 := sub_self _
    rw [hz, mul_zero, add_zero]

  | succ m ih =>
    show e.segStart (j0 + 1 + m + 1)
        < e.segStart (j0 + 1) + (1 - rP) * Theta / ((kappa1 + kappa2) * RT) →
      (stateVecToContinuousState (e.state (j0 + 1 + m + 1) (e.segStart (j0 + 1 + m + 1)))).P i
        ≤ rP * Theta
          + (kappa1 + kappa2) * RT * (e.segStart (j0 + 1 + m + 1) - e.segStart (j0 + 1))
    intro hwin
    have hle_mono : e.segStart (j0 + 1 + m) ≤ e.segStart (j0 + 1 + m + 1) :=
      e.segStart_mono (by omega)
    have hwin_m : e.segStart (j0 + 1 + m)
        < e.segStart (j0 + 1) + (1 - rP) * Theta / ((kappa1 + kappa2) * RT) :=
      lt_of_le_of_lt hle_mono hwin
    have hIH := ih hwin_m
    have hflow : IsFlowSegment e (j0 + 1 + m) := (hinf (j0 + 1 + m)).1
    have hle_end := P_le_affine_at_segment_end_of_le_at_start e hkappa1 hkappa2 hkappa3 RT
      (j0 + 1 + m) i (e.segStart (j0 + 1)) hflow (hPnonneg (j0 + 1 + m)) (hRT (j0 + 1 + m))
      hIH hwin
    have hstrict_end : (stateVecToContinuousState
        (e.state (j0 + 1 + m) (e.segStart (j0 + 1 + m + 1)))).P i < Theta := by
      have hBlt : rP * Theta
          + (kappa1 + kappa2) * RT
            * (e.segStart (j0 + 1 + m + 1) - e.segStart (j0 + 1)) < Theta := by
        have hlt : e.segStart (j0 + 1 + m + 1) - e.segStart (j0 + 1)
            < (1 - rP) * Theta / ((kappa1 + kappa2) * RT) := by linarith [hwin]
        have hmul := (lt_div_iff₀ hK).mp hlt
        nlinarith [hmul]
      exact lt_of_le_of_lt hle_end hBlt
    exact carry_P_bound_across_step e hinf (j0 + 1 + m) i
      (rP * Theta
        + (kappa1 + kappa2) * RT * (e.segStart (j0 + 1 + m + 1) - e.segStart (j0 + 1)))
      hstrict_end hle_end

/-- **Majoration stricte juste avant un ressaut potentiel.** Combine la majoration déjà établie au
DÉBUT du segment `j0+1+m` (`P_le_affine_on_delay_window_of_hybridExecution`) avec l'extension
`P_le_affine_at_segment_end_of_le_at_start` pour la prolonger jusqu'à la fin de CE segment — la
valeur PRÉ-saut testée par `nodeAt`. Le pont manquant entre « majoration aux débuts de segment »
et « `i` ne peut pas être à nouveau le nœud sélectionné dans la fenêtre ». -/
theorem P_lt_Theta_pre_jump_of_hybridExecution
    (hTheta : 0 < Theta) (hrP1 : rP < 1)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (RT : ℝ) (hK : 0 < (kappa1 + kappa2) * RT)
    (hinf : HasInfiniteJumps e) (j0 : ℕ) (i : Fin N) (hj0 : nodeAt e hinf j0 = i)
    (hPnonneg : ∀ (m : ℕ) (t : ℝ), 0 ≤ (stateVecToContinuousState (e.state m t)).P i)
    (hRT : ∀ (m : ℕ) (t : ℝ), ‖(stateVecToContinuousState (e.state m t)).H i‖ ≤ RT
      ∧ ‖(stateVecToContinuousState (e.state m t)).V i‖ ≤ RT)
    (m : ℕ) (hwin : e.segStart (j0 + 1 + m + 1)
      < e.segStart (j0 + 1) + (1 - rP) * Theta / ((kappa1 + kappa2) * RT)) :
    (stateVecToContinuousState (e.state (j0 + 1 + m) (e.segStart (j0 + 1 + m + 1)))).P i
      < Theta := by
  have hle_mono : e.segStart (j0 + 1 + m) ≤ e.segStart (j0 + 1 + m + 1) :=
    e.segStart_mono (by omega)
  have hwin_m : e.segStart (j0 + 1 + m)
      < e.segStart (j0 + 1) + (1 - rP) * Theta / ((kappa1 + kappa2) * RT) :=
    lt_of_le_of_lt hle_mono hwin
  have hle_start := P_le_affine_on_delay_window_of_hybridExecution e hTheta hrP1 hkappa1 hkappa2
    hkappa3 RT hK hinf j0 i hj0 hPnonneg hRT m hwin_m
  have hflow : IsFlowSegment e (j0 + 1 + m) := (hinf (j0 + 1 + m)).1
  have hle_end := P_le_affine_at_segment_end_of_le_at_start e hkappa1 hkappa2 hkappa3 RT
    (j0 + 1 + m) i (e.segStart (j0 + 1)) hflow (hPnonneg (j0 + 1 + m)) (hRT (j0 + 1 + m))
    hle_start hwin
  have hBlt : rP * Theta
      + (kappa1 + kappa2) * RT * (e.segStart (j0 + 1 + m + 1) - e.segStart (j0 + 1)) < Theta := by
    have hlt : e.segStart (j0 + 1 + m + 1) - e.segStart (j0 + 1)
        < (1 - rP) * Theta / ((kappa1 + kappa2) * RT) := by linarith [hwin]
    have hmul := (lt_div_iff₀ hK).mp hlt
    nlinarith [hmul]
  exact lt_of_le_of_lt hle_end hBlt

/-- **Séparation temporelle minimale entre deux sauts d'un même nœud.** Pour toute paire
d'indices `j0<j` sélectionnant le MÊME nœud (`nodeAt e hinf j0 = nodeAt e hinf j`), les instants
de saut `segStart(j0+1)` et `segStart(j+1)` sont séparés d'au moins `δ=(1-r_P)Θ/K`. Contraposée
directe de `P_lt_Theta_pre_jump_of_hybridExecution` : si la séparation était `<δ`, `i` ne
pourrait pas être de nouveau le nœud sélectionné à l'étape `j` (sa pression y serait strictement
sous `Θ`, alors que `nodeAt e hinf j=i` force `P_i=Θ` exactement, via `mem_thresholdSet_nodeAt`).
Vaut pour TOUTE paire, pas seulement deux sauts consécutifs de `i` — pas besoin de formaliser
« le prochain saut de `i` ». Le résultat public central de la couche « séparation temporelle » :
toute la dynamique IWS a disparu de l'énoncé, ne reste qu'une contrainte sur `segStart`. -/
theorem segStart_succ_add_delay_le_of_same_node
    (hTheta : 0 < Theta) (hrP1 : rP < 1)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (RT : ℝ) (hK : 0 < (kappa1 + kappa2) * RT)
    (hinf : HasInfiniteJumps e) (i : Fin N)
    (hPnonneg : ∀ (m : ℕ) (t : ℝ), 0 ≤ (stateVecToContinuousState (e.state m t)).P i)
    (hRT : ∀ (m : ℕ) (t : ℝ), ‖(stateVecToContinuousState (e.state m t)).H i‖ ≤ RT
      ∧ ‖(stateVecToContinuousState (e.state m t)).V i‖ ≤ RT)
    (j0 j : ℕ) (hlt : j0 < j)
    (hj0 : nodeAt e hinf j0 = i) (hj : nodeAt e hinf j = i) :
    e.segStart (j0 + 1) + (1 - rP) * Theta / ((kappa1 + kappa2) * RT) ≤ e.segStart (j + 1) := by
  obtain ⟨m, hm⟩ : ∃ m, j = j0 + 1 + m := ⟨j - (j0 + 1), by omega⟩
  subst hm
  by_contra hcon
  push Not at hcon
  have hstrict := P_lt_Theta_pre_jump_of_hybridExecution e hTheta hrP1 hkappa1 hkappa2 hkappa3 RT
    hK hinf j0 i hj0 hPnonneg hRT m hcon
  have heqTheta : (stateVecToContinuousState
      (e.state (j0 + 1 + m) (e.segStart (j0 + 1 + m + 1)))).P i = Theta := by
    have hmem := mem_thresholdSet_nodeAt e hinf (j0 + 1 + m)
    rw [hj] at hmem
    exact (mem_thresholdSet _ Theta i).mp hmem
  exact absurd heqTheta (ne_of_lt hstrict)

end AntiZenoGluing

/-! ## Assemblage final : absence de Zénon

Dernière pièce de `prop:A-absence-zenon` : combine la séparation temporelle minimale entre deux
sauts d'un même nœud (`segStart_succ_add_delay_le_of_same_node`) avec le comptage combinatoire
pur (`card_le_one_add_div_of_pairwise_sep`) et l'injectivité indices/temps sur une fibre de
`nodeAt` (`nodeAt_injOn_of_segStart_succ_eq`) : si `segStart` était majorée par un `T`, chacun des
`N` nœuds ne pourrait sauter qu'un nombre BORNÉ de fois avant `T` — mais `HasInfiniteJumps` donne
un nœud sauteur à CHAQUE indice, sans borne, contradiction par un argument de tiroirs élémentaire
(les deux ingrédients difficiles — séparation métrique et injectivité — sont déjà en main, pas
besoin d'un lemme Mathlib générique de pigeonhole). -/

section NonZenoAssembly

variable {G0 : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV : ℝ} {t0 : ℝ} {x0 : StateVec N d}
  (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
    t0 x0)

/-- **Absence de Zénon** (`prop:A-absence-zenon`) : sous `r_P<1` et une borne uniforme `R_T` sur
`H_i,V_i`, valable pour TOUS les nœuds et TOUT temps, une exécution à sauts infinis ne peut pas
accumuler ses temps de saut — `segStart` n'est majorée par aucun `T`. -/
theorem isNonZeno_of_hasInfiniteJumps
    (hTheta : 0 < Theta) (hrP1 : rP < 1)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (RT : ℝ) (hK : 0 < (kappa1 + kappa2) * RT)
    (hinf : HasInfiniteJumps e)
    (hPnonneg : ∀ (i : Fin N) (m : ℕ) (t : ℝ), 0 ≤ (stateVecToContinuousState (e.state m t)).P i)
    (hRT : ∀ (i : Fin N) (m : ℕ) (t : ℝ), ‖(stateVecToContinuousState (e.state m t)).H i‖ ≤ RT
      ∧ ‖(stateVecToContinuousState (e.state m t)).V i‖ ≤ RT) :
    IsNonZeno e := by
  by_contra hzeno
  unfold IsNonZeno at hzeno
  push Not at hzeno
  obtain ⟨T, hT⟩ := hzeno
  have hdelta_pos : 0 < (1 - rP) * Theta / ((kappa1 + kappa2) * RT) := deltaT_pos hTheta hrP1 hK
  obtain ⟨M, hM⟩ : ∃ M : ℕ,
      1 + (T - e.segStart 0) / ((1 - rP) * Theta / ((kappa1 + kappa2) * RT)) < (M : ℝ) :=
    exists_nat_gt _
  have hfiber_le : ∀ i : Fin N,
      ((Finset.range (N * M + 1)).filter (fun j => nodeAt e hinf j = i)).card ≤ M := by
    intro i
    have hinj : Set.InjOn (fun j => e.segStart (j + 1))
        ↑((Finset.range (N * M + 1)).filter (fun j => nodeAt e hinf j = i)) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      have hnode : nodeAt e hinf x = nodeAt e hinf y := hx.2.trans hy.2.symm
      exact nodeAt_injOn_of_segStart_succ_eq e x hTheta hrP1 hinf y hxy hnode
    have hcardeq : ((Finset.range (N * M + 1)).filter (fun j => nodeAt e hinf j = i)).card
        = (((Finset.range (N * M + 1)).filter (fun j => nodeAt e hinf j = i)).image
            (fun j => e.segStart (j + 1))).card :=
      (Finset.card_image_of_injOn hinj).symm
    have hsub : ∀ x ∈ (((Finset.range (N * M + 1)).filter
        (fun j => nodeAt e hinf j = i)).image (fun j => e.segStart (j + 1))),
        e.segStart 0 ≤ x ∧ x ≤ T := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨e.segStart_mono (Nat.zero_le _), hT (j + 1)⟩
    have hsep : ∀ x ∈ (((Finset.range (N * M + 1)).filter
        (fun j => nodeAt e hinf j = i)).image (fun j => e.segStart (j + 1))),
        ∀ y ∈ (((Finset.range (N * M + 1)).filter
          (fun j => nodeAt e hinf j = i)).image (fun j => e.segStart (j + 1))), x ≠ y →
        (1 - rP) * Theta / ((kappa1 + kappa2) * RT) ≤ |x - y| := by
      intro x hx y hy hxy
      obtain ⟨j, hjmem, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k, hkmem, rfl⟩ := Finset.mem_image.mp hy
      have hjnode : nodeAt e hinf j = i := (Finset.mem_filter.mp hjmem).2
      have hknode : nodeAt e hinf k = i := (Finset.mem_filter.mp hkmem).2
      rcases lt_trichotomy j k with hjk | hjk | hjk
      · have hgap := segStart_succ_add_delay_le_of_same_node e hTheta hrP1 hkappa1 hkappa2
          hkappa3 RT hK hinf i (hPnonneg i) (hRT i) j k hjk hjnode hknode
        rw [abs_of_nonpos (by linarith)]
        linarith
      · exact absurd (congrArg (fun j => e.segStart (j + 1)) hjk) hxy
      · have hgap := segStart_succ_add_delay_le_of_same_node e hTheta hrP1 hkappa1 hkappa2
          hkappa3 RT hK hinf i (hPnonneg i) (hRT i) k j hjk hknode hjnode
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hcardR := card_le_one_add_div_of_pairwise_sep hdelta_pos (hT 0) hsub hsep
    rw [← hcardeq] at hcardR
    have hcardR' : ((((Finset.range (N * M + 1)).filter
        (fun j => nodeAt e hinf j = i)).card : ℝ)) < (M : ℝ) := lt_of_le_of_lt hcardR hM
    exact_mod_cast hcardR'.le
  have hmaps : Set.MapsTo (nodeAt e hinf) ↑(Finset.range (N * M + 1))
      ↑(Finset.univ : Finset (Fin N)) := fun j _ => Finset.mem_univ _
  have hcard_eq : (Finset.range (N * M + 1)).card = ∑ i : Fin N,
      ((Finset.range (N * M + 1)).filter (fun j => nodeAt e hinf j = i)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_range] at hcard_eq
  have hle_total : (N * M + 1 : ℕ) ≤ N * M := by
    calc N * M + 1 = ∑ i : Fin N,
          ((Finset.range (N * M + 1)).filter (fun j => nodeAt e hinf j = i)).card := hcard_eq
      _ ≤ ∑ _i : Fin N, M := Finset.sum_le_sum (fun i _ => hfiber_le i)
      _ = N * M := by simp
  omega

end NonZenoAssembly

/-! ## Borne sur `P_i` par variation de la constante

`τ_i` a déjà sa borne globale (`norm_tau_le_max`, via le lemme générique
`norm_tau_le_max_of_variationOfConstants` de `Relational.lean`), explicitement étiquetée comme
composante de `prop:A-non-explosion-flot`. `P_i` n'a pour l'instant que sa représentation
explicite (`P_eq_variationOfConstants`) : il lui manque le même style de borne. Le schéma de
preuve est identique (facteur intégrant + majoration de l'intégrale), mais en arithmétique réelle
SCALAIRE (`P_i:ℝ`, pas `InternalVec d`) — d'où `abs_le_max_of_variationOfConstants` ci-dessous,
un analogue direct de `norm_tau_le_max_of_variationOfConstants` où le forçage vectoriel borné
`α•blockTanh(H_i)` (borné par `√d`) est remplacé par un forçage scalaire `g` borné par une
constante `C` quelconque — ce qui, pour `P_i`, sera `g(s)=κ₁‖H_i(s)‖+κ₂‖V_i(s)‖`, borné par
`C=(κ₁+κ₂)R` dès que `‖H_i‖,‖V_i‖≤R`. -/

section PressureBound

/-- **Variation de la constante, cas scalaire борné** : si `p(t)=e^{-κ(t-t0)}p(t0)
+∫_{t0}^t e^{-κ(t-s)}g(s)\,ds` avec `κ>0` et `|g|≤C` sur `[t0,t]` (et SEULEMENT là : `g` n'a besoin
d'être borné que sur l'intervalle d'intégration effectivement utilisé, cf.
`intervalIntegral.norm_integral_le_of_norm_le`, dont l'hypothèse est déjà de cette forme
conditionnelle), alors `p` reste dans `[-max(|p(t0)|,C/κ),\ max(|p(t0)|,C/κ)]`. Même schéma de
preuve que `norm_tau_le_max_of_variationOfConstants` (`Relational.lean`), simplifié : arithmétique
réelle (`*`,`abs`) au lieu de vectorielle (`•`,`‖·‖`). -/
theorem abs_le_max_of_variationOfConstants
    {t0 t κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) (ht : t0 ≤ t)
    (p g : ℝ → ℝ) (hg : ∀ s ∈ Set.Icc t0 t, |g s| ≤ C)
    (hrep : p t = Real.exp (-κ * (t - t0)) * p t0
        + ∫ s in t0..t, Real.exp (-κ * (t - s)) * g s) :
    |p t| ≤ max |p t0| (C / κ) := by
  have hderiv_phi : ∀ s : ℝ,
      HasDerivAt (fun s => Real.exp (-κ * (t - s)) / κ) (Real.exp (-κ * (t - s))) s := by
    intro s
    have h1 : HasDerivAt (fun x => t - x) (-1 : ℝ) s := (hasDerivAt_id s).const_sub t
    have h2 : HasDerivAt (fun x => -κ * (t - x)) (-κ * (-1)) s := h1.const_mul (-κ)
    have h2' : HasDerivAt (fun x => -κ * (t - x)) κ s := by
      have heq : (-κ * (-1) : ℝ) = κ := by ring
      rwa [heq] at h2
    have h3 : HasDerivAt (fun x => Real.exp (-κ * (t - x))) (Real.exp (-κ * (t - s)) * κ) s :=
      h2'.exp
    have h4 := h3.div_const κ
    have heq2 : Real.exp (-κ * (t - s)) * κ / κ = Real.exp (-κ * (t - s)) :=
      mul_div_cancel_right₀ _ hκ.ne'
    rwa [heq2] at h4
  have hcont_exp : Continuous (fun s : ℝ => Real.exp (-κ * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hcont_g : Continuous (fun s : ℝ => Real.exp (-κ * (t - s)) * C) :=
    hcont_exp.mul continuous_const
  have hint_exp : (∫ s in t0..t, Real.exp (-κ * (t - s)))
      = 1 / κ - Real.exp (-κ * (t - t0)) / κ := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => Real.exp (-κ * (t - s)) / κ)
      (f' := fun s => Real.exp (-κ * (t - s)))
      (a := t0) (b := t)
      (fun s _ => hderiv_phi s) (hcont_exp.intervalIntegrable t0 t)
    rw [hFTC, sub_self, mul_zero, Real.exp_zero]
  have hbound_pt : ∀ s ∈ Set.Ioc t0 t,
      ‖Real.exp (-κ * (t - s)) * g s‖ ≤ Real.exp (-κ * (t - s)) * C := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hg s ⟨hs.1.le, hs.2⟩) (Real.exp_pos _).le
  have hnorm_int : ‖∫ s in t0..t, Real.exp (-κ * (t - s)) * g s‖
      ≤ ∫ s in t0..t, Real.exp (-κ * (t - s)) * C :=
    intervalIntegral.norm_integral_le_of_norm_le ht
      (Filter.Eventually.of_forall hbound_pt) (hcont_g.intervalIntegrable t0 t)
  have hint_g : (∫ s in t0..t, Real.exp (-κ * (t - s)) * C)
      = (1 / κ - Real.exp (-κ * (t - t0)) / κ) * C := by
    rw [intervalIntegral.integral_mul_const, hint_exp]
  have hstep : |p t| ≤ Real.exp (-κ * (t - t0)) * |p t0|
      + (1 / κ - Real.exp (-κ * (t - t0)) / κ) * C := by
    have htri : |p t| ≤ |Real.exp (-κ * (t - t0)) * p t0|
        + |∫ s in t0..t, Real.exp (-κ * (t - s)) * g s| := by
      rw [hrep]; exact abs_add_le _ _
    have hterm1 : |Real.exp (-κ * (t - t0)) * p t0| = Real.exp (-κ * (t - t0)) * |p t0| := by
      rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have hterm2 : |∫ s in t0..t, Real.exp (-κ * (t - s)) * g s|
        ≤ (1 / κ - Real.exp (-κ * (t - t0)) / κ) * C := by
      have := hnorm_int.trans_eq hint_g
      rwa [Real.norm_eq_abs] at this
    linarith [htri, hterm1, hterm2]
  have hc0 : 0 ≤ Real.exp (-κ * (t - t0)) := (Real.exp_pos _).le
  have hc1 : Real.exp (-κ * (t - t0)) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr ht)]
  set c := Real.exp (-κ * (t - t0))
  have hrhs_eq : c * |p t0| + (1 / κ - c / κ) * C
      = c * |p t0| + (1 - c) * (C / κ) := by ring
  rw [hrhs_eq] at hstep
  have hle1 : |p t0| ≤ max |p t0| (C / κ) := le_max_left _ _
  have hle2 : C / κ ≤ max |p t0| (C / κ) := le_max_right _ _
  have e1 : c * |p t0| ≤ c * max |p t0| (C / κ) :=
    mul_le_mul_of_nonneg_left hle1 hc0
  have e2 : (1 - c) * (C / κ) ≤ (1 - c) * max |p t0| (C / κ) :=
    mul_le_mul_of_nonneg_left hle2 (by linarith)
  have hsum_eq : c * max |p t0| (C / κ) + (1 - c) * max |p t0| (C / κ) = max |p t0| (C / κ) := by
    ring
  linarith [hstep, e1, e2, hsum_eq]

/-- **Borne globale sur `P_i`** (composante `P` de `prop:A-non-explosion-flot`, même statut que
`norm_tau_le_max` pour `τ`) : le long d'une trajectoire de Carathéodory, si `‖H_i(s)‖,‖V_i(s)‖≤R`
sur `[t0,t]` (et SEULEMENT là, cf. `abs_le_max_of_variationOfConstants` : contrairement au forçage
de `τ`, inconditionnellement borné par `blockTanh`, celui de `P` ne l'est en général que via
Grönwall sur l'intervalle considéré), alors `|P_i(t)| ≤ max(|P_i(t0)|,(κ₁+κ₂)R/κ₃)` pour tout
`t≥t0`. Application directe de `abs_le_max_of_variationOfConstants` via
`P_eq_variationOfConstants`. -/
theorem abs_P_le_max (kappa1 kappa2 kappa3 : ℝ) (hkappa3 : 0 < kappa3) (hkappa1 : 0 ≤ kappa1)
    (hkappa2 : 0 ≤ kappa2) (z : ℝ → ContinuousState N d) (i : Fin N) (t0 t : ℝ) (ht : t0 ≤ t)
    (R : ℝ) (hR : ∀ s ∈ Set.Icc t0 t, ‖(z s).H i‖ ≤ R ∧ ‖(z s).V i‖ ≤ R)
    (hzH : Continuous (fun s => (z s).H i)) (hzV : Continuous (fun s => (z s).V i))
    (hzP : Continuous (fun s => (z s).P i))
    (hvolterra : ∀ s, (z s).P i
      = (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i) :
    |(z t).P i| ≤ max |(z t0).P i| ((kappa1 + kappa2) * R / kappa3) := by
  have hrep := P_eq_variationOfConstants kappa1 kappa2 kappa3 z i t0 t hzH hzV hzP hvolterra
  have ht0mem : t0 ∈ Set.Icc t0 t := ⟨le_refl t0, ht⟩
  have hC : 0 ≤ (kappa1 + kappa2) * R := by
    have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hR t0 ht0mem).1
    have hsum : 0 ≤ kappa1 + kappa2 := by linarith
    exact mul_nonneg hsum hR0
  have hg : ∀ s ∈ Set.Icc t0 t,
      |kappa1 * ‖(z s).H i‖ + kappa2 * ‖(z s).V i‖| ≤ (kappa1 + kappa2) * R := by
    intro s hs
    rw [abs_of_nonneg (by positivity)]
    have h1 : kappa1 * ‖(z s).H i‖ ≤ kappa1 * R :=
      mul_le_mul_of_nonneg_left (hR s hs).1 hkappa1
    have h2 : kappa2 * ‖(z s).V i‖ ≤ kappa2 * R :=
      mul_le_mul_of_nonneg_left (hR s hs).2 hkappa2
    nlinarith [h1, h2]
  exact abs_le_max_of_variationOfConstants hkappa3 hC ht
    (fun r => (z r).P i) (fun s => kappa1 * ‖(z s).H i‖ + kappa2 * ‖(z s).V i‖) hg hrep

end PressureBound

/-! ## Borne globale sur `StateVec N d` (début de l'étape 0.e)

Recombine les trois bornes par composante — `Y`/Grönwall (`H`,`V`, via `gronwall_Y_forall`),
`norm_tau_le_max` (`τ`) et `abs_P_le_max` (`P`) — en une seule borne sur la norme de
`continuousStateToStateVec (z t)` (la norme sup `Prod`/`Pi` brute de `StateVec N d`, cf. le
commentaire de `norm_stateVec_le` dans `VectorFieldBundle.lean`). `norm_stateVec_le_of_components`
ci-dessous est la RÉCIPROQUE de `norm_stateVec_le` : elle reconstruit une borne sur `‖w‖` à partir
de bornes par composante, avec la même recette que la fin de `norm_F_A_bundle_le`
(`Prod.norm_def` + `pi_norm_le_iff_of_nonneg`). C'est le premier maillon de l'assemblage final visé
par cette section : une borne UNIFORME sur `[t0,T]`, qui servira à itérer un nombre fini de fois
(étape 0.e proprement dite) l'existence locale (`exists_local_solution_F_A_bundle`) et le
recollement au saut (`exists_post_jump_solution_F_A_bundle`) sur un horizon `[0,T]` fixé. -/

section StateVecNormBound

private theorem norm_stateVec_le_of_components (w : StateVec N d) (R : ℝ) (hR : 0 ≤ R)
    (hH : ∀ i, ‖w.1 i‖ ≤ R) (hV : ∀ i, ‖w.2.1 i‖ ≤ R) (hτ : ∀ i, ‖w.2.2.1 i‖ ≤ R)
    (hP : ∀ i, |w.2.2.2 i| ≤ R) :
    ‖w‖ ≤ R := by
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hR).2 hH)
    (max_le ((pi_norm_le_iff_of_nonneg hR).2 hV)
      (max_le ((pi_norm_le_iff_of_nonneg hR).2 hτ)
        ((pi_norm_le_iff_of_nonneg hR).2 (fun i => by rw [Real.norm_eq_abs]; exact hP i))))

/-- **Assemblage final** (étape 0.e, premier maillon) : combine `gronwall_Y_forall` (`H`,`V`, via
`Y`), `norm_tau_le_max` (`τ`) et `abs_P_le_max` (`P`) en une borne UNIQUE `R`, valable pour TOUT
`t∈[t0,T]`, sur `‖continuousStateToStateVec (z t)‖`. Forme existentielle (plutôt qu'une formule
fermée explicite) : suffisant pour nourrir `exists_local_solution_F_A_bundle`/
`exists_post_jump_solution_F_A_bundle` dans l'itération finie à venir, et cohérent avec le texte,
qui autorise déjà une borne `m_K(t)` libre (cf. le commentaire de `norm_F_A_bundle_le`,
`VectorFieldBundle.lean`). Les hypothèses reprennent exactement celles des trois lemmes combinés
(plus `hB:0≤B`, nécessaire pour que la borne de Grönwall reste croissante en `T`, ce qui est
toujours le cas dans l'usage réel : `B=|ζ|√d+u_max`). -/
theorem exists_norm_stateVec_le_uniform [NeZero N] (G : Graph N)
    (alpha beta kappa1 kappa2 kappa3 : ℝ)
    (hbeta : 0 < beta) (halpha : 0 ≤ alpha) (hkappa3 : 0 < kappa3) (hkappa1 : 0 ≤ kappa1)
    (hkappa2 : 0 ≤ kappa2)
    (z : ℝ → ContinuousState N d) (t0 T B : ℝ) (hT : t0 ≤ T) (hB : 0 ≤ B)
    (hAC : AbsolutelyContinuousOnInterval (fun s => Y z s) t0 T)
    (hcontY : Continuous (fun s => Y z s))
    (hDini : ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), deriv (fun s => Y z s) t ≤ Y z t + B)
    (hzH : ∀ j, Continuous (fun s => (z s).H j))
    (hzV : ∀ i, Continuous (fun s => (z s).V i))
    (hztau : ∀ i, Continuous (fun s => (z s).tau i))
    (hvolterra_tau : ∀ i, ∀ s, (z s).tau i
      = (z t0).tau i + ∫ u in t0..s, F_A_tau G alpha beta (z u) i)
    (hzP : ∀ i, Continuous (fun s => (z s).P i))
    (hvolterra_P : ∀ i, ∀ s, (z s).P i
      = (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Set.Icc t0 T, ‖continuousStateToStateVec (z t)‖ ≤ R := by
  set RY : ℝ := (Y z t0 + B) * Real.exp (T - t0) - B with hRYdef
  have hYt0nn : 0 ≤ Y z t0 := Y_nonneg z t0
  have hcoef : 0 ≤ Y z t0 + B := by linarith
  have hRYbound : ∀ s ∈ Set.Icc t0 T, Y z s ≤ RY := by
    intro s hs
    have h1 := gronwall_Y_forall z t0 T B hT hAC hcontY hDini s hs
    have h2 : Real.exp (s - t0) ≤ Real.exp (T - t0) := Real.exp_le_exp.mpr (by linarith [hs.2])
    have h3 : (Y z t0 + B) * Real.exp (s - t0) ≤ (Y z t0 + B) * Real.exp (T - t0) :=
      mul_le_mul_of_nonneg_left h2 hcoef
    rw [hRYdef]; linarith [h1, h3]
  have hHVbound : ∀ i, ∀ s ∈ Set.Icc t0 T, ‖(z s).H i‖ ≤ RY ∧ ‖(z s).V i‖ ≤ RY := by
    intro i s hs
    have hle := le_Y z s i
    have hYs := hRYbound s hs
    have hHnn : (0 : ℝ) ≤ ‖(z s).H i‖ := norm_nonneg _
    have hVnn : (0 : ℝ) ≤ ‖(z s).V i‖ := norm_nonneg _
    exact ⟨by linarith, by linarith⟩
  have hRYnn : 0 ≤ RY := by
    have h0 : t0 ∈ Set.Icc t0 T := ⟨le_refl t0, hT⟩
    have hwit := (hHVbound (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N) t0 h0).1
    linarith [norm_nonneg ((z t0).H (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N))]
  set Rtau : ℝ := Finset.univ.sup' finUniv_nonempty
    (fun i => max ‖(z t0).tau i‖ (alpha * Real.sqrt d / beta)) with hRtaudef
  set RP : ℝ := Finset.univ.sup' finUniv_nonempty
    (fun i => max |(z t0).P i| ((kappa1 + kappa2) * RY / kappa3)) with hRPdef
  set RT : ℝ := max RY (max Rtau RP) with hRTdef
  have hRY_le_RT : RY ≤ RT := le_max_left RY (max Rtau RP)
  have hRtau_le_RT : Rtau ≤ RT := le_trans (le_max_left Rtau RP) (le_max_right RY (max Rtau RP))
  have hRP_le_RT : RP ≤ RT := le_trans (le_max_right Rtau RP) (le_max_right RY (max Rtau RP))
  have hRTnn : 0 ≤ RT := le_trans hRYnn hRY_le_RT
  refine ⟨RT, hRTnn, ?_⟩
  intro t ht
  apply norm_stateVec_le_of_components (continuousStateToStateVec (z t)) RT hRTnn
  · intro i
    show ‖(z t).H i‖ ≤ RT
    exact le_trans (hHVbound i t ht).1 hRY_le_RT
  · intro i
    show ‖(z t).V i‖ ≤ RT
    exact le_trans (hHVbound i t ht).2 hRY_le_RT
  · intro i
    show ‖(z t).tau i‖ ≤ RT
    have h1 := norm_tau_le_max G alpha beta hbeta halpha z i t0 t ht.1 hzH (hztau i)
      (hvolterra_tau i)
    have h2 : ‖(z t0).tau i‖ ⊔ alpha * Real.sqrt d / beta ≤ Rtau :=
      Finset.le_sup' (fun i => max ‖(z t0).tau i‖ (alpha * Real.sqrt d / beta))
        (Finset.mem_univ i)
    exact le_trans h1 (le_trans h2 hRtau_le_RT)
  · intro i
    show |(z t).P i| ≤ RT
    have hRsub : ∀ s ∈ Set.Icc t0 t, ‖(z s).H i‖ ≤ RY ∧ ‖(z s).V i‖ ≤ RY := by
      intro s hs
      exact hHVbound i s ⟨hs.1, le_trans hs.2 ht.2⟩
    have h1 := abs_P_le_max kappa1 kappa2 kappa3 hkappa3 hkappa1 hkappa2 z i t0 t ht.1 RY
      hRsub (hzH i) (hzV i) (hzP i) (hvolterra_P i)
    have h2 : |(z t0).P i| ⊔ (kappa1 + kappa2) * RY / kappa3 ≤ RP :=
      Finset.le_sup' (fun i => max |(z t0).P i| ((kappa1 + kappa2) * RY / kappa3))
        (Finset.mem_univ i)
    exact le_trans h1 (le_trans h2 hRP_le_RT)

end StateVecNormBound

/-! ## Projection du bundle vers les composantes de `ContinuousState`

`exists_ae_hasDerivWithinAt` (`CaratheodoryPicardLindelof.lean`) et
`IsCaratheodorySolutionOn.ae_hasDerivWithinAt`/`.isAEIntegralCurve` (`Vendor/Caratheodory.lean`)
fournissent la dérivée p.p. de la trajectoire `γ : ℝ → StateVec N d` VUE COMME UN TOUT (le bundle
`F_A_bundle`, `IWS/Core/VectorFieldBundle.lean`). Les lemmes de Dini ci-dessus
(`frequently_slope_H_lt`, `frequently_slope_V_lt`, `deriv_norm_V_le`) réclament la dérivée de
CHAQUE COMPOSANTE (`H_i`, `V_i`) séparément, le long de `z r := stateVecToContinuousState (γ r)`.
Ce morceau construit le pont : composer avec les projections linéaires continues `fst`/`snd`
(structure produit de `StateVec`) puis avec l'évaluation ponctuelle `Pi` (`hasDerivWithinAt_pi`,
mathlib). -/

/-- Composer une dérivée (dans un sous-ensemble) avec une application linéaire continue. Nommé
`hasDerivWithinAt_comp_clm` (et non `HasDerivWithinAt.clm_comp`, déjà pris dans mathlib pour un
tout autre énoncé — composition de DEUX applications linéaires continues VARIABLES en `t`,
`Analysis/Calculus/Deriv/Mul.lean` — collision qui faisait résoudre la mauvaise notation
pointée). -/
private theorem hasDerivWithinAt_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {f' : E} {s : Set ℝ} {x : ℝ}
    (L : E →L[ℝ] F) (hf : HasDerivWithinAt f f' s x) :
    HasDerivWithinAt (fun r => L (f r)) (L f') s x := by
  have hl : HasFDerivAt (⇑L) L (f x) := L.hasFDerivAt
  exact hl.comp_hasDerivWithinAt x hf

/-- Projection du bundle vers la composante `H` (avant évaluation ponctuelle en `i`). -/
theorem hasDerivWithinAt_H_block (γ : ℝ → StateVec N d) (s : Set ℝ) (t : ℝ) (w' : StateVec N d)
    (hγ : HasDerivWithinAt γ w' s t) :
    HasDerivWithinAt (fun r => (γ r).1) w'.1 s t :=
  hasDerivWithinAt_comp_clm (ContinuousLinearMap.fst ℝ _ _) hγ

/-- Projection du bundle vers le bloc `(V,τ,P)` (`snd`). -/
theorem hasDerivWithinAt_VTP_block (γ : ℝ → StateVec N d) (s : Set ℝ) (t : ℝ) (w' : StateVec N d)
    (hγ : HasDerivWithinAt γ w' s t) :
    HasDerivWithinAt (fun r => (γ r).2) w'.2 s t :=
  hasDerivWithinAt_comp_clm (ContinuousLinearMap.snd ℝ _ _) hγ

/-- Projection du bundle vers la composante `V` (avant évaluation ponctuelle en `i`). -/
theorem hasDerivWithinAt_V_block (γ : ℝ → StateVec N d) (s : Set ℝ) (t : ℝ) (w' : StateVec N d)
    (hγ : HasDerivWithinAt γ w' s t) :
    HasDerivWithinAt (fun r => (γ r).2.1) w'.2.1 s t :=
  hasDerivWithinAt_comp_clm (ContinuousLinearMap.fst ℝ _ _)
    (hasDerivWithinAt_VTP_block γ s t w' hγ)

/-- **Dérivée de `H_i` par projection du bundle**, le long de `z r := stateVecToContinuousState
(γ r)` : si `γ` satisfait l'équation différentielle du bundle complet en `t` (au sens
`HasDerivWithinAt`), alors `H_i` la satisfait aussi, de valeur `F_A_H (z t) i` — coïncidant
DÉFINITIONNELLEMENT (`F_A_H_fn`/`stateVecToContinuousState` étant définis directement l'un en
fonction de l'autre, `IWS/Core/VectorFieldBundle.lean`), d'où `exact` (sans `simp`) ci-dessous. -/
theorem hasDerivWithinAt_H_of_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (γ : ℝ → StateVec N d) (s : Set ℝ) (i : Fin N)
    (hγ : HasDerivWithinAt γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ t)) s t) :
    HasDerivWithinAt (fun r => (stateVecToContinuousState (γ r)).H i)
      (F_A_H (stateVecToContinuousState (γ t)) i) s t := by
  have h1 := hasDerivWithinAt_H_block γ s t _ hγ
  exact (hasDerivWithinAt_pi.mp h1) i

/-- **Dérivée de `V_i` par projection du bundle**, analogue à `hasDerivWithinAt_H_of_bundle`. -/
theorem hasDerivWithinAt_V_of_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (γ : ℝ → StateVec N d) (s : Set ℝ) (i : Fin N)
    (hγ : HasDerivWithinAt γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ t)) s t) :
    HasDerivWithinAt (fun r => (stateVecToContinuousState (γ r)).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (stateVecToContinuousState (γ t)) i) s t := by
  have h1 := hasDerivWithinAt_V_block γ s t _ hγ
  exact (hasDerivWithinAt_pi.mp h1) i

/-! ## Projection de l'équation de Volterra du bundle vers les composantes

Même esprit que la projection des dérivées ci-dessus, mais appliquée à l'ÉQUATION INTÉGRALE de
Carathéodory plutôt qu'à la dérivée : on utilise la linéarité de l'intégrale de Bochner sous une
application linéaire continue (`ContinuousLinearMap.intervalIntegral_comp_comm`, mathlib,
`MeasureTheory/Integral/IntervalIntegral/Basic.lean`), composée avec l'évaluation ponctuelle en
`i` (`ContinuousLinearMap.proj i`, `Topology/Algebra/Module/ContinuousLinearMap/PiProd.lean`).
Ceci permet de réutiliser tel quel `hasDerivAt_H_of_volterra`/`hasDerivAt_tau_of_volterra` (et en
amont `frequently_slope_H_lt`, etc.) en partant d'une hypothèse de Volterra sur le bundle COMPLET
plutôt que sur chaque composante séparément — cohérent avec le fait que
`IsCaratheodorySolutionOn`/`CaratheodoryPicardLindelof` (Vendor/Core) produisent une solution du
bundle, pas composante par composante. -/

/-- L'application linéaire continue `w ↦ w.1 i` (bloc `H`, puis évaluation ponctuelle en `i`),
utilisée pour transporter l'équation de Volterra du bundle vers celle de `H_i`. Coïncide
DÉFINITIONNELLEMENT avec `w.1 i` (`ContinuousLinearMap.proj_apply`/`.coe_fst'` sont tous deux
`rfl` dans mathlib), donc aucun lemme d'application séparé n'est nécessaire : `exact` suffit
plus bas, comme pour `hasDerivWithinAt_H_of_bundle`/`_V_of_bundle` ci-dessus. -/
private def evalH (i : Fin N) : StateVec N d →L[ℝ] InternalVec d :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

/-- L'application linéaire continue `w ↦ w.2.1 i` (bloc `V`, puis évaluation ponctuelle en
`i`). -/
private def evalV (i : Fin N) : StateVec N d →L[ℝ] InternalVec d :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

/-- **Équation de Volterra pour `H_i`, par projection de celle du bundle.** Si `γ` (à valeurs
`StateVec`) satisfait l'équation intégrale de Carathéodory associée à `F_A_bundle` sur un domaine
`dom` (`hbundle`, intégrabilité composante par composante `hint`), alors `H_i` le long de
`z r := stateVecToContinuousState (γ r)` satisfait sa propre équation de Volterra sur `dom` —
exactement l'hypothèse qu'exigent `hasDerivAt_H_of_volterra`, `frequently_slope_H_lt`, etc.
Restreint à un `dom : Set ℝ` explicite (plutôt que `∀ s : ℝ`) : seule une construction GLOBALE (au
sens de `IsCaratheodorySolutionOn ... Set.univ`) fournirait l'équation partout, alors qu'une
solution locale de Carathéodory (`exists_local_flowSegment_solution_F_A_bundle` ci-dessous) ne la
garantit que sur l'intervalle de validité. -/
theorem volterra_H_of_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (γ : ℝ → StateVec N d) (t0 : ℝ) (i : Fin N) (dom : Set ℝ)
    (hbundle : ∀ s ∈ dom, γ s = γ t0 + ∫ r in t0..s,
      F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r))
    (hint : ∀ s ∈ dom, IntervalIntegrable
      (fun r => F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r))
      volume t0 s)
    (s : ℝ) (hs : s ∈ dom) :
    (stateVecToContinuousState (γ s)).H i
      = (stateVecToContinuousState (γ t0)).H i
        + ∫ r in t0..s, F_A_H (stateVecToContinuousState (γ r)) i := by
  have key := congrArg (evalH i) (hbundle s hs)
  rw [map_add, ← (evalH i).intervalIntegral_comp_comm (hint s hs)] at key
  exact key

/-- **Équation de Volterra pour `V_i`, par projection de celle du bundle.** Analogue à
`volterra_H_of_bundle`, même restriction à un domaine `dom` explicite. -/
theorem volterra_V_of_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (γ : ℝ → StateVec N d) (t0 : ℝ) (i : Fin N) (dom : Set ℝ)
    (hbundle : ∀ s ∈ dom, γ s = γ t0 + ∫ r in t0..s,
      F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r))
    (hint : ∀ s ∈ dom, IntervalIntegrable
      (fun r => F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r))
      volume t0 s)
    (s : ℝ) (hs : s ∈ dom) :
    (stateVecToContinuousState (γ s)).V i
      = (stateVecToContinuousState (γ t0)).V i
        + ∫ r in t0..s,
            F_A_V G lam gamma0 gamma1 zeta u r (stateVecToContinuousState (γ r)) i := by
  have key := congrArg (evalV i) (hbundle s hs)
  rw [map_add, ← (evalV i).intervalIntegral_comp_comm (hint s hs)] at key
  exact key

/-- L'application linéaire continue `w ↦ w.2.2.2 i` (bloc `P`, puis évaluation ponctuelle en
`i`) : trois projections `snd` successives (`w.2.2.2 = snd(snd(snd w))`, cf.
`continuous_stateVec_proj4` dans `VectorFieldBundle.lean`), puis `proj i`. -/
private def evalP (i : Fin N) : StateVec N d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- **Équation de Volterra pour `P_i`, par projection de celle du bundle.** Même schéma que
`volterra_H_of_bundle`/`volterra_V_of_bundle` — dernier des trois manques identifiés pour
renforcer l'existence locale (`exists_local_flowSegment_solution_F_A_bundle` ci-dessous) jusqu'à
ce qu'exige `IsFlowSegment`. -/
theorem volterra_P_of_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (γ : ℝ → StateVec N d) (t0 : ℝ) (i : Fin N) (dom : Set ℝ)
    (hbundle : ∀ s ∈ dom, γ s = γ t0 + ∫ r in t0..s,
      F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r))
    (hint : ∀ s ∈ dom, IntervalIntegrable
      (fun r => F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r))
      volume t0 s)
    (s : ℝ) (hs : s ∈ dom) :
    (stateVecToContinuousState (γ s)).P i
      = (stateVecToContinuousState (γ t0)).P i
        + ∫ r in t0..s, F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (γ r)) i := by
  have key := congrArg (evalP i) (hbundle s hs)
  rw [map_add, ← (evalP i).intervalIntegral_comp_comm (hint s hs)] at key
  exact key

/-! ## Continuité des composantes par projection du bundle

Même principe que la projection de la dérivée et de Volterra ci-dessus, appliqué cette fois à la
CONTINUITÉ : si `γ` (à valeurs `StateVec`) est continue sur un ensemble `s`, chacune de ses
composantes `H_i`,`V_i`,`P_i` l'est aussi, par composition avec l'application linéaire continue
correspondante (`evalH`/`evalV`/`evalP`, `Continuous.comp_continuousOn`). Dernier ingrédient
manquant (avec `volterra_P_of_bundle` ci-dessus) pour que
`exists_local_flowSegment_solution_F_A_bundle` fournisse exactement ce qu'exige `IsFlowSegment`. -/

theorem continuousOn_H_of_bundle (γ : ℝ → StateVec N d) (s : Set ℝ) (i : Fin N)
    (hγ : ContinuousOn γ s) :
    ContinuousOn (fun r => (stateVecToContinuousState (γ r)).H i) s :=
  (evalH i).continuous.comp_continuousOn hγ

theorem continuousOn_V_of_bundle (γ : ℝ → StateVec N d) (s : Set ℝ) (i : Fin N)
    (hγ : ContinuousOn γ s) :
    ContinuousOn (fun r => (stateVecToContinuousState (γ r)).V i) s :=
  (evalV i).continuous.comp_continuousOn hγ

theorem continuousOn_P_of_bundle (γ : ℝ → StateVec N d) (s : Set ℝ) (i : Fin N)
    (hγ : ContinuousOn γ s) :
    ContinuousOn (fun r => (stateVecToContinuousState (γ r)).P i) s :=
  (evalP i).continuous.comp_continuousOn hγ

/-! ## Existence locale renforcée : exactement ce qu'exige `IsFlowSegment`

Assemble `exists_continuous_ae_hasDerivWithinAt` (`CaratheodoryPicardLindelof.lean`, qui expose
CONTINUITÉ + équation intégrale EN TOUT POINT + dérivée p.p. à partir d'UN SEUL témoin) avec la
même instanciation de `IsCaratheodoryPicardLindelof` pour `F_A_bundle` que
`exists_local_solution_F_A_bundle` (`HybridContinuation.lean`), puis projette le résultat
composante par composante via `volterra_P_of_bundle` (et `continuousOn_*_of_bundle`) — ce que
`exists_local_solution_F_A_bundle` ne pouvait pas fournir, faute d'exposer autre chose que la
dérivée p.p. du bundle complet. Reprend la construction du quadruplet `(a,r,L,K)` de
`exists_local_solution_F_A_bundle` à l'identique (mêmes hypothèses, même conclusion sur le pas de
temps) : seule la conclusion finale diffère. -/

theorem exists_local_flowSegment_solution_F_A_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ)
    (u : ℝ → Fin N → InternalVec d) (hu : ∀ i, Measurable (fun t => u t i))
    (hu_umax : ∀ t i, ‖u t i‖ ≤ umax)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) (humax : 0 ≤ umax)
    (t0 : ℝ) (x : StateVec N d) (R : ℝ) (hR : 0 ≤ R) (hxR : ‖x‖ ≤ R)
    (Δt : ℝ) (hΔt0 : 0 ≤ Δt)
    (hΔt : Δt ≤ stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R) :
    ∃ γ : ℝ → StateVec N d, γ t0 = x ∧
      (∀ᵐ t ∂volume.restrict (Icc t0 (t0 + Δt)),
        HasDerivWithinAt γ
          (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ t))
          (Icc t0 (t0 + Δt)) t) ∧
      ∀ i : Fin N,
        ContinuousOn (fun s => (stateVecToContinuousState (γ s)).H i) (Icc t0 (t0 + Δt))
      ∧ ContinuousOn (fun s => (stateVecToContinuousState (γ s)).V i) (Icc t0 (t0 + Δt))
      ∧ ContinuousOn (fun s => (stateVecToContinuousState (γ s)).P i) (Icc t0 (t0 + Δt))
      ∧ ∀ t ∈ Icc t0 (t0 + Δt),
          (stateVecToContinuousState (γ t)).P i
            = (stateVecToContinuousState (γ t0)).P i
              + ∫ s in t0..t, F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (γ s)) i := by
  have hxnn : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
  have hLpos := boundL_pos gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R hR
    hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
  have hKpos := boundK_pos lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R hR hlam
    hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
  have hLxle := boundL_le_boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d hxnn
    hxR hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
  have hKxle := boundK_le_boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d hxnn hxR
    hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
  set L : ℝ≥0 :=
    Real.toNNReal (boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R)
    with hLdef
  set K : ℝ≥0 :=
    Real.toNNReal (boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R)
    with hKdef
  have hLcoe : (L : ℝ) = boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
    rw [hLdef]; exact Real.coe_toNNReal _ hLpos.le
  have hKcoe : (K : ℝ) = boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R := by
    rw [hKdef]; exact Real.coe_toNNReal _ hKpos.le
  have ha1 : ((1 : ℝ≥0) : ℝ) = 1 := NNReal.coe_one
  have har : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  set t0sub : Set.Icc t0 (t0 + Δt) := ⟨t0, le_refl t0, by linarith⟩ with ht0subdef
  have ht0val : (t0sub : ℝ) = t0 := rfl
  have hcpl : IsCaratheodoryPicardLindelof
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u)
      t0sub x (1 : ℝ≥0) (1 / 2 : ℝ≥0) L K := by
    refine isCaratheodoryPicardLindelof_F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1
      kappa2 kappa3 u hu umax hu_umax t0sub x (1 : ℝ≥0) (1 / 2 : ℝ≥0) L K hlam hgamma0 hgamma1
      halpha hbeta hkappa1 hkappa2 hkappa3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [ha1, hLcoe]
      have h := boundL_ge_termH gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d ‖x‖
        hxnn hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
      linarith
    · rw [ha1, hLcoe]
      have h := boundL_ge_termV gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d ‖x‖
        hxnn hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
      linarith
    · rw [ha1, hLcoe]
      have h := boundL_ge_termTau gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d ‖x‖
        hxnn hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
      linarith
    · rw [ha1, hLcoe]
      have h := boundL_ge_termP gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d ‖x‖
        hxnn hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
      linarith
    · rw [hKcoe]
      have h := boundK_ge_termH lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d ‖x‖
        hxnn hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
      linarith
    · rw [ha1, hKcoe]
      have h := boundK_ge_termV lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d ‖x‖
        hxnn hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
      linarith
    · rw [hKcoe]
      have h := boundK_ge_termTau lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d ‖x‖
        hxnn hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
      linarith
    · rw [hKcoe]
      have h := boundK_ge_termP lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d ‖x‖
        hxnn hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
      linarith
    · rw [ht0val, ha1, har]
      have hrw : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hrw, hLcoe]
      have hmax : max (t0 + Δt - t0) (t0 - t0) = Δt := by
        have h1 : t0 + Δt - t0 = Δt := by ring
        rw [h1, sub_self]
        exact max_eq_left hΔt0
      rw [hmax]
      have hval : boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R
          * stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R = 1 / 2 := by
        unfold stepSize
        have hne : boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R ≠ 0 :=
          ne_of_gt hLpos
        field_simp
      calc boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R * Δt
          ≤ boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R
              * stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R :=
            mul_le_mul_of_nonneg_left hΔt hLpos.le
        _ = 1 / 2 := hval
  obtain ⟨γ, hγcont, hγt0, hγeq, hγball, hγderiv⟩ :=
    exists_continuous_ae_hasDerivWithinAt hcpl (Metric.mem_closedBall_self (NNReal.coe_nonneg _))
  have hγcontOn : ContinuousOn γ (Icc t0 (t0 + Δt)) := hγcont.continuousOn
  have hγt0eq : γ t0 = x := by rw [← ht0val]; exact hγt0
  have hbundle : ∀ s ∈ Icc t0 (t0 + Δt), γ s = γ t0 + ∫ r in t0..s,
      F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r) := by
    intro s hs
    rw [hγeq s hs, caratheodoryPicard_apply, ht0val, hγt0eq]
  -- Intégrabilité : `γ` reste dans `closedBall x 1` PARTOUT (`hγball`, valable pour tout `t : ℝ`,
  -- pas seulement sur `[t0,t0+Δt]` — `compProj` projette d'abord dans l'intervalle), donc
  -- `F_A_bundle` y est borné par `L` PARTOUT (`norm_F_A_bundle_le`, avec la marge `R+1` plutôt que
  -- `‖x‖+1`, pour réutiliser directement `boundL_ge_term*` en `R` sans repasser par `hLxle`).
  have hLH' : R + 1 ≤ (L : ℝ) := by
    rw [← hLcoe]
    exact boundL_ge_termH gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R hR
      hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
  have hLV' : (gamma0 + gamma1 * (R + 1)) * (R + 1) + (R + 1) + |zeta| * Real.sqrt d + umax
      ≤ (L : ℝ) := by
    rw [← hLcoe]
    exact boundL_ge_termV gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R hR
      hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
  have hLtau' : alpha * Real.sqrt d + beta * (R + 1) ≤ (L : ℝ) := by
    rw [← hLcoe]
    exact boundL_ge_termTau gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R hR
      hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
  have hLP' : kappa1 * (R + 1) + kappa2 * (R + 1) + kappa3 * (R + 1) ≤ (L : ℝ) := by
    rw [← hLcoe]
    exact boundL_ge_termP gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R hR
      hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
  have hFbound : ∀ t : ℝ, ‖F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t
      (γ t)‖ ≤ (L : ℝ) := by
    intro t
    have h1 : ‖γ t‖ ≤ ‖x‖ + ((1 : ℝ≥0) : ℝ) := norm_le_of_mem_closedBall (hγball t)
    have hw : ‖γ t‖ ≤ R + 1 := by rw [ha1] at h1; linarith [hxR]
    exact norm_F_A_bundle_le G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ t)
      (R + 1) umax (L : ℝ) hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
      hLH' hLV' hLtau' hLP' hw (hu_umax t)
  have hCarath := isCaratheodory_F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
    kappa3 hlam u hu
  have hint : ∀ s ∈ Icc t0 (t0 + Δt), IntervalIntegrable
      (fun r => F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r))
      volume t0 s := by
    intro s _
    exact hCarath.comp_intervalIntegrable hγcont (m := fun _ => (L : ℝ)) intervalIntegrable_const
      (Filter.Eventually.of_forall fun t => hFbound t)
  refine ⟨γ, hγt0eq, hγderiv, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact continuousOn_H_of_bundle γ (Icc t0 (t0 + Δt)) i hγcontOn
  · exact continuousOn_V_of_bundle γ (Icc t0 (t0 + Δt)) i hγcontOn
  · exact continuousOn_P_of_bundle γ (Icc t0 (t0 + Δt)) i hγcontOn
  · intro t ht
    exact volterra_P_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u γ t0 i
      (Icc t0 (t0 + Δt)) hbundle hint t ht

end IWS
