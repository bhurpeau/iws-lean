import IWS.Core.Hybrid.WellPosedness
import IWS.AnnexC.Homogeneous

/-!
# Annexe C, C1b : rétablissement de `Δ` après une cascade

Soit un état homogène dont tous les nœuds atteignent simultanément le seuil `Θ`. La règle de
priorité de l'Annexe A traite alors la cascade **nœud par nœud**. Chaque saut élémentaire
(`fullJumpStep`) n'agit que sur le nœud de plus petit indice au seuil (`jumpNode`) : il remplace
`V` par `r_V V` et `P` par `r_P Θ`, et recâble le graphe. Après un saut élémentaire, l'état
n'est donc **plus homogène** en général. Il le redevient à la fin de la cascade complète
(Annexe C, § « Effet d'une cascade Kairos ») :

  `Δ  →(saut élémentaire)→  état non homogène  →(fin de cascade)→  Δ`.

Dans l'Annexe A, une cascade n'est pas un objet séparé. C'est une suite de pas hybrides dont les
segments de flot ont une **durée nulle**, et c'est la garde qui l'impose : un segment de flot
ne peut pas avoir une durée positive tant qu'un nœud reste au seuil.

## L'invariant de cascade

`cascadePartial h v θ Θ r_P r_V k` est l'état après `k` sauts élémentaires :

  `Hᵢ = h`, `τᵢ = θ`,
  `Vᵢ = r_V v` si `i < k`, et `v` sinon,
  `Pᵢ = r_P Θ` si `i < k`, et `Θ` sinon.

Comme `r_P Θ < Θ`, un nœud déjà traité n'est plus sélectionné. Le saut suivant porte donc sur
le nœud `k` (`jumpNode_cascadePartial`), et l'invariant passe de `k` à `k + 1`
(`fullJumpStep_cascadePartial`).

## Résultat principal

`cascade_of_homogeneous_threshold` : dans une exécution de Carathéodory, si l'état avant le saut
d'indice `j` est homogène au seuil, alors les `N` pas `j, …, j + N - 1` sont des sauts
élémentaires, la cascade est instantanée (tous ses segments sont de durée nulle), et l'état
après le `(k+1)`-ième saut est `cascadePartial … (k + 1)`.

`inDelta_after_cascade` : après exactement `N` sauts, l'état est de nouveau dans `Δ`, avec
`h⁺ = h`, `θ⁺ = θ`, `v⁺ = r_V v` et `p⁺ = r_P Θ`. La garde n'y est plus active.

Ces deux énoncés ne portent que sur l'état. Le graphe est recâblé à chaque saut, ce qui ne
gêne pas la suite, puisque l'invariance de `Δ` le long du flot (C1a) vaut pour tout graphe.
-/

open Set

namespace IWS.AnnexC

variable {N d : ℕ}

/-! ## L'invariant de cascade -/

/-- L'état homogène au seuil après `k` sauts élémentaires. -/
noncomputable def cascadePartial (N : ℕ) (h v θ : InternalVec d) (Θ rP rV : ℝ) (k : ℕ) :
    ContinuousState N d where
  H := fun _ => h
  V := fun i => if (i : ℕ) < k then rV • v else v
  tau := fun _ => θ
  P := fun i => if (i : ℕ) < k then rP * Θ else Θ

variable {h v θ : InternalVec d} {Θ rP rV : ℝ}

private lemma rP_mul_ne (hΘ : 0 < Θ) (hrP : rP < 1) : rP * Θ ≠ Θ := by
  intro heq
  nlinarith

/-- Tant que `k < N`, la garde est active : le nœud `k` est au seuil. -/
lemma guard_cascadePartial {k : ℕ} (hk : k < N) :
    ∃ i, (cascadePartial N h v θ Θ rP rV k).P i = Θ :=
  ⟨⟨k, hk⟩, by simp [cascadePartial]⟩

/-- Après `N` sauts, aucun nœud n'est plus au seuil. -/
lemma not_guard_cascadePartial_N (hΘ : 0 < Θ) (hrP : rP < 1) :
    ¬ ∃ i, (cascadePartial N h v θ Θ rP rV N).P i = Θ := by
  rintro ⟨i, hi⟩
  simp [cascadePartial] at hi
  exact rP_mul_ne hΘ hrP hi

/-- **Règle de priorité.** Après `k` sauts, le nœud sélectionné est le nœud `k`. -/
lemma jumpNode_cascadePartial (hΘ : 0 < Θ) (hrP : rP < 1) {k : ℕ} (hk : k < N)
    (hne : ∃ i, (cascadePartial N h v θ Θ rP rV k).P i = Θ) :
    jumpNode (cascadePartial N h v θ Θ rP rV k) Θ hne = ⟨k, hk⟩ := by
  apply le_antisymm
  · exact jumpNode_le _ _ hne ⟨k, hk⟩ (by simp [cascadePartial])
  · by_contra hlt
    push Not at hlt
    have key : ∀ i : Fin N, (i : ℕ) < k → (cascadePartial N h v θ Θ rP rV k).P i ≠ Θ := by
      intro i hi
      simp only [cascadePartial, hi, ite_true]
      exact rP_mul_ne hΘ hrP
    exact key _ hlt (jumpNode_eq_Theta _ Θ hne)

/-- **Un saut élémentaire fait passer l'invariant de `k` à `k + 1`.** -/
lemma fullJumpStep_cascadePartial (hΘ : 0 < Θ) (hrP : rP < 1) {k : ℕ} (hk : k < N) :
    fullJumpStep (cascadePartial N h v θ Θ rP rV k) Θ rP rV =
      cascadePartial N h v θ Θ rP rV (k + 1) := by
  have hne := guard_cascadePartial (h := h) (v := v) (θ := θ) (rP := rP) (rV := rV) (Θ := Θ) hk
  unfold fullJumpStep
  simp only [hne, ↓reduceDIte]
  rw [jumpNode_cascadePartial hΘ hrP hk hne]
  simp only [cascadePartial, ContinuousState.mk.injEq, true_and]
  constructor <;> funext i <;> by_cases hik : (i : ℕ) = k
  · have : i = ⟨k, hk⟩ := Fin.ext hik
    simp [this]
  · have hne' : i ≠ ⟨k, hk⟩ := fun h => hik (by rw [h])
    simp only [hne', ↓reduceIte]
    by_cases hlt : (i : ℕ) < k
    · simp [hlt, show (i : ℕ) < k + 1 by omega]
    · simp [hlt, show ¬ (i : ℕ) < k + 1 by omega]
  · have : i = ⟨k, hk⟩ := Fin.ext hik
    simp [this]
  · have hne' : i ≠ ⟨k, hk⟩ := fun h => hik (by rw [h])
    simp only [hne', ↓reduceIte]
    by_cases hlt : (i : ℕ) < k
    · simp [hlt, show (i : ℕ) < k + 1 by omega]
    · simp [hlt, show ¬ (i : ℕ) < k + 1 by omega]

/-- Au départ (`k = 0`), l'état est homogène au seuil. -/
lemma cascadePartial_zero :
    cascadePartial N h v θ Θ rP rV 0 =
      ⟨fun _ => h, fun _ => v, fun _ => θ, fun _ => Θ⟩ := by
  simp [cascadePartial]

/-- À la fin (`k = N`), l'état est de nouveau homogène : `v⁺ = r_V v` et `p⁺ = r_P Θ`. -/
lemma cascadePartial_N :
    cascadePartial N h v θ Θ rP rV N =
      ⟨fun _ => h, fun _ => rV • v, fun _ => θ, fun _ => rP * Θ⟩ := by
  simp [cascadePartial]

/-! ## La cascade dans une exécution hybride -/

variable {G0 : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ}
  {u : ℝ → Fin N → InternalVec d} {t0 : ℝ} {x0 : StateVec N d}

private lemma guardActive_c2s (z : ContinuousState N d) :
    GuardActive (continuousStateToStateVec z) Θ ↔ ∃ i, z.P i = Θ := by
  simp [GuardActive, stateVecToContinuousState_continuousStateToStateVec]

/-- **La cascade issue d'un état homogène au seuil** (Annexe C, § « Effet d'une cascade
Kairos »). Soit une exécution de Carathéodory dont le pas `j` est actif, et dont l'état avant
le saut `j` est homogène au seuil. Alors, pour tout `k < N` :
* les pas `j, …, j + k` sont des pas de Carathéodory ;
* la cascade est instantanée : `segStart (j + k + 1) = segStart (j + 1)` ;
* l'état après le saut `j + k` est `cascadePartial … (k + 1)`. -/
theorem cascade_of_homogeneous_threshold
    {e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Θ rP rV t0 x0}
    (he : IsCaratheodoryExecution e) (hΘ : 0 < Θ) (hrP : rP < 1) {j : ℕ}
    (hact : ∀ k < j, IsCaratheodoryStep e k) (hj : IsCaratheodoryStep e j)
    (hpre : e.state j (e.segStart (j + 1)) =
      continuousStateToStateVec (cascadePartial N h v θ Θ rP rV 0)) :
    ∀ k < N, (∀ m ≤ k, IsCaratheodoryStep e (j + m)) ∧
      e.segStart (j + k + 1) = e.segStart (j + 1) ∧
      e.state (j + k + 1) (e.segStart (j + k + 1)) =
        continuousStateToStateVec (cascadePartial N h v θ Θ rP rV (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨fun m hm => by rw [Nat.le_zero.mp hm]; exact hj, rfl, ?_⟩
    obtain ⟨-, -, hpost⟩ := hj.2
    rw [hpost, hpre, stateVecToContinuousState_continuousStateToStateVec,
      fullJumpStep_cascadePartial hΘ hrP hk]
  | succ k ih =>
    intro hk
    obtain ⟨hsteps, hseg, hpost⟩ := ih (by omega)
    -- l'indice `j + k + 1` est actif
    have hact' : ∀ m < j + k + 1, IsCaratheodoryStep e m := by
      intro m hm
      by_cases hmj : m < j
      · exact hact m hmj
      · obtain ⟨r, rfl⟩ : ∃ r, m = j + r := ⟨m - j, by omega⟩
        exact hsteps r (by omega)
    -- la garde est active au début du segment `j + k + 1`
    have hguard : GuardActive (e.state (j + k + 1) (e.segStart (j + k + 1))) Θ := by
      rw [hpost, guardActive_c2s]
      exact guard_cascadePartial (by omega)
    -- ce segment n'est donc pas un flot final : c'est un pas
    have hstep : IsCaratheodoryStep e (j + k + 1) := by
      rcases IsCaratheodoryExecution.step_or_final e he hact' with hs | hf
      · exact hs
      · exact absurd hguard (hf.2.2 _ le_rfl)
    -- et il est de durée nulle
    have hzero : e.segStart (j + k + 1 + 1) = e.segStart (j + k + 1) := by
      refine le_antisymm ?_ (e.segStart_mono (Nat.le_succ _))
      by_contra hlt
      push Not at hlt
      exact hstep.1.2.2 _ ⟨le_rfl, hlt⟩ hguard
    refine ⟨fun m hm => ?_, ?_, ?_⟩
    · rcases Nat.lt_or_ge m (k + 1) with hm' | hm'
      · exact hsteps m (by omega)
      · rw [show m = k + 1 by omega, show j + (k + 1) = j + k + 1 by omega]
        exact hstep
    · rw [show j + (k + 1) + 1 = j + k + 1 + 1 by omega, hzero, hseg]
    · obtain ⟨-, -, hpost'⟩ := hstep.2
      rw [show j + (k + 1) + 1 = j + k + 1 + 1 by omega, hpost', hzero, hpost,
        stateVecToContinuousState_continuousStateToStateVec,
        fullJumpStep_cascadePartial hΘ hrP (by omega)]

/-- **Rétablissement de `Δ` après une cascade complète.** Avec les hypothèses de
`cascade_of_homogeneous_threshold`, et si `N ≥ 1`, l'état après exactement `N` sauts
élémentaires, à l'instant `segStart (j + 1)` (la cascade est instantanée), est l'état homogène
`ι_Δ(h, r_V v, θ, r_P Θ)`. La garde n'y est plus active. -/
theorem inDelta_after_cascade [NeZero N]
    {e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Θ rP rV t0 x0}
    (he : IsCaratheodoryExecution e) (hΘ : 0 < Θ) (hrP : rP < 1) {j : ℕ}
    (hact : ∀ k < j, IsCaratheodoryStep e k) (hj : IsCaratheodoryStep e j)
    (hpre : e.state j (e.segStart (j + 1)) =
      continuousStateToStateVec (cascadePartial N h v θ Θ rP rV 0)) :
    e.segStart (j + N) = e.segStart (j + 1) ∧
      e.state (j + N) (e.segStart (j + N)) =
        liftΔ N ((fun _ => h), (fun _ => rV • v), (fun _ => θ), (fun _ => rP * Θ)) ∧
      ¬ GuardActive (e.state (j + N) (e.segStart (j + N))) Θ := by
  have hN : N - 1 < N := Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N)) one_pos
  obtain ⟨-, hseg, hpost⟩ := cascade_of_homogeneous_threshold he hΘ hrP hact hj hpre (N - 1) hN
  have hidx : j + (N - 1) + 1 = j + N := by
    have := Nat.pos_of_ne_zero (NeZero.ne N); omega
  have hk : N - 1 + 1 = N := by
    have := Nat.pos_of_ne_zero (NeZero.ne N); omega
  rw [hidx, hk] at hpost
  rw [hidx] at hseg
  refine ⟨hseg, ?_, ?_⟩
  · rw [hpost, cascadePartial_N]
    rfl
  · rw [hpost, guardActive_c2s]
    exact not_guard_cascadePartial_N hΘ hrP

end IWS.AnnexC
