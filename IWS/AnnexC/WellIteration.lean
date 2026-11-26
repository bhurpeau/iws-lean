import IWS.AnnexC.PressureWell

/-!
# Annexe C, C-F7 : itération du régime périodique du puits

`well_periodic` (C6) décrit **une** période : partant de `ι_Δ(h*, 0, θ*, r_P Θ)` à l'indice `j`,
l'exécution y revient à l'indice `j + N`, au temps `segStart j + Δ_p`. On itère ici ce résultat.

* `well_iterate` : pour tout `m`, les indices `< j + mN` sont des pas, `segStart (j + mN) =
  segStart j + m Δ_p` et l'état à l'indice `j + mN` est l'état de départ ;
* `isCaratheodoryStep_of_well` : tous les indices sont des pas, donc l'exécution a une
  infinité de sauts ;
* `tendsto_segStart_well` : les temps de saut tendent vers `+∞` (`Δ_p > 0`). Ce régime n'est
  donc pas zénonien.

**Ce qui est périodique.** C'est l'**état** `(h, v, θ, P)` aux indices `j + mN` : il revient
exactement à sa valeur initiale. Le **graphe** n'est pas concerné : il est recâblé à chaque saut
élémentaire, et aucun énoncé ne dit que `graph (j + mN) = graph j`. Le régime est donc
périodique en état, et pas nécessairement périodique comme système hybride complet.
-/

open Set Filter Topology

namespace IWS.AnnexC

variable {N d : ℕ}
variable {G0 : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ}
  {Θ rP rV t0 : ℝ} {x0 : StateVec N d}

/-- **Itération du puits.** -/
theorem well_iterate [NeZero N]
    {e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      (uniformInput N (fun _ _ => (0 : InternalVec d))) Θ rP rV t0 x0}
    (hexec : IsCaratheodoryExecution e)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3)
    (hΘ : 0 < Θ) (hrP : rP < 1) {h θ : InternalVec d}
    (he : IsStructuralEquilibrium lam gamma0 gamma1 alpha beta zeta h 0 θ)
    (hpinf : Θ < kappa1 * ‖h‖ / kappa3) {j : ℕ} (hact : ∀ k < j, IsCaratheodoryStep e k)
    (hstart : e.state j (e.segStart j) =
      liftΔ N (fun _ => h, fun _ => 0, fun _ => θ, fun _ => rP * Θ)) (m : ℕ) :
    (∀ k < j + m * N, IsCaratheodoryStep e k) ∧
      e.segStart (j + m * N) =
        e.segStart j + m * returnTime (kappa1 * ‖h‖ / kappa3) (rP * Θ) Θ kappa3 ∧
      e.state (j + m * N) (e.segStart (j + m * N)) =
        liftΔ N (fun _ => h, fun _ => 0, fun _ => θ, fun _ => rP * Θ) := by
  induction m with
  | zero => simpa using ⟨hact, hstart⟩
  | succ m ih =>
    obtain ⟨hactm, hsegm, hstartm⟩ := ih
    set j' := j + m * N
    have hidx : j + (m + 1) * N = j' + N := by simp only [j']; ring
    rw [hidx]
    obtain ⟨hstep, -, hpre⟩ := wellStep hexec hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2
      hkappa3 hΘ hrP he hpinf hactm hstartm
    obtain ⟨hper, hback⟩ := well_periodic hexec hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2
      hkappa3 hΘ hrP he hpinf hactm hstartm
    have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    obtain ⟨hsteps, -, -⟩ := cascade_of_homogeneous_threshold hexec hΘ hrP hactm hstep hpre
      (N - 1) (by omega)
    refine ⟨fun k hk => ?_, ?_, hback⟩
    · by_cases hkj : k < j'
      · exact hactm k hkj
      · obtain ⟨r, rfl⟩ : ∃ r, k = j' + r := ⟨k - j', by omega⟩
        exact hsteps r (by omega)
    · rw [hper, hsegm]; push_cast; ring

/-- **Infinité de sauts.** Dans le régime du puits, tout indice est un pas. -/
theorem isCaratheodoryStep_of_well [NeZero N]
    {e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      (uniformInput N (fun _ _ => (0 : InternalVec d))) Θ rP rV t0 x0}
    (hexec : IsCaratheodoryExecution e)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3)
    (hΘ : 0 < Θ) (hrP : rP < 1) {h θ : InternalVec d}
    (he : IsStructuralEquilibrium lam gamma0 gamma1 alpha beta zeta h 0 θ)
    (hpinf : Θ < kappa1 * ‖h‖ / kappa3) {j : ℕ} (hact : ∀ k < j, IsCaratheodoryStep e k)
    (hstart : e.state j (e.segStart j) =
      liftΔ N (fun _ => h, fun _ => 0, fun _ => θ, fun _ => rP * Θ)) (k : ℕ) :
    IsCaratheodoryStep e k := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  refine (well_iterate hexec hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 hΘ hrP he
    hpinf hact hstart (k + 1)).1 k ?_
  nlinarith

/-- **Pas d'accumulation des sauts.** Les débuts de période `segStart (j + mN)` tendent vers
`+∞`. -/
theorem tendsto_segStart_well [NeZero N]
    {e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      (uniformInput N (fun _ _ => (0 : InternalVec d))) Θ rP rV t0 x0}
    (hexec : IsCaratheodoryExecution e)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3)
    (hΘ : 0 < Θ) (hrP : rP < 1) {h θ : InternalVec d}
    (he : IsStructuralEquilibrium lam gamma0 gamma1 alpha beta zeta h 0 θ)
    (hpinf : Θ < kappa1 * ‖h‖ / kappa3) {j : ℕ} (hact : ∀ k < j, IsCaratheodoryStep e k)
    (hstart : e.state j (e.segStart j) =
      liftΔ N (fun _ => h, fun _ => 0, fun _ => θ, fun _ => rP * Θ)) :
    Tendsto (fun m : ℕ => e.segStart (j + m * N)) atTop atTop := by
  have hp0 : rP * Θ < Θ := by nlinarith
  obtain ⟨hΔ, -, -⟩ := wellReturn (t0 := 0) hkappa3 hp0 hpinf
  have heq : (fun m : ℕ => e.segStart (j + m * N)) = fun m : ℕ =>
      e.segStart j + m * returnTime (kappa1 * ‖h‖ / kappa3) (rP * Θ) Θ kappa3 := by
    funext m
    exact (well_iterate hexec hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 hΘ hrP he
      hpinf hact hstart m).2.1
  rw [heq]
  exact tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const hΔ)

end IWS.AnnexC
