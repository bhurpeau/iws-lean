import IWS.Core.NonExplosion.NonZenoAndBounds
import IWS.Core.CaratheodoryContinuation

/-! # Existence-unicité sur un horizon fini `[t0,T]` (B1b, `annexe-existence-hybride`)

Construit, à graphe `G` fixé, l'unique trajectoire de `F_A_bundle` sur `[t0,T]` par récurrence
finie à pas UNIFORME (dérivé d'une borne a priori de Grönwall sur le préfixe déjà construit à
chaque étape, cf. le message de recherche envoyé à Benoît : stratégie non circulaire, `R_max`
calculable à l'avance à partir de `x0` et `T` seuls, par monotonie de `exp`). Découpage :

* **B1b-i** (cette section) : variante de `exists_local_flowSegment_solution_F_A_bundle`
  (`NonZenoAndBounds.lean`) exposant l'équation de Carathéodory BRUTE au niveau du bundle
  (`IsCaratheodorySolutionOn`, pas seulement projetée composante par composante) et la continuité
  GLOBALE de la trajectoire locale — exactement ce dont `IsCaratheodorySolutionOn.glue`
  (`CaratheodoryContinuation.lean`, B1a) a besoin pour recoller. Duplique délibérément la portion
  de preuve commune (~une centaine de lignes) plutôt que de toucher au fichier déjà confirmé.
* B1b-ii : versions à domaine restreint de `absolutelyContinuousOnInterval_Y_of_volterra` et ses
  deux fondations (`lipschitzOnWith_Y_of_volterra`, `lipschitzOnWith_sum_of_volterra`).
* B1b-iii : assemblage explicite de la borne a priori `R_max`.
* B1b-iv : la récurrence finie elle-même.
* B1b-v (séparé) : unicité sur `[t0,T]`.
-/

namespace IWS

open MeasureTheory Filter Topology Set intervalIntegral
open scoped Matrix NNReal RealInnerProductSpace

variable {N d : ℕ}

/-! ## B1b-i : existence locale, forme brute pour `glue` -/

/-- **Existence locale, forme brute pour `glue`** (B1b-i) : même construction que
`exists_local_flowSegment_solution_F_A_bundle` (`NonZenoAndBounds.lean` — mêmes hypothèses, même
pas de temps admissible), mais expose ce dont `IsCaratheodorySolutionOn.glue` (B1a) a besoin pour
recoller : l'équation de Carathéodory BRUTE au niveau du bundle (`IsCaratheodorySolutionOn`, pas
seulement projetée composante par composante) et la continuité de `γ` GLOBALEMENT (pas seulement
sur `[t0,t0+Δt]`) — les deux offertes gratuitement par le témoin sous-jacent
(`exists_continuous_ae_hasDerivWithinAt`, qui étend `γ` à `ℝ` tout entier via `compProj`), mais que
`exists_local_flowSegment_solution_F_A_bundle` ne renvoyait pas, faute d'en avoir besoin pour
`IsFlowSegment`. Renvoie aussi la borne sur le CHAMP DE VECTEURS le long de `γ`
(`‖F_A_bundle ... t (γ t)‖ ≤ boundL(...) R`, valable pour TOUT `t:ℝ`) plutôt que sur `γ` elle-même
: c'est exactement la forme `hbound1`/`hbound2` qu'exige `glue`, avec un `M` CONSTANT (`boundL(...)
R`) qui restera le même à chaque pas de la récurrence de B1b-iv tant que `R` (la borne a priori de
Grönwall, B1b-iii) l'est aussi. Ne duplique délibérément QUE la portion de preuve commune avec
`exists_local_flowSegment_solution_F_A_bundle` (construction de `L`,`K`,`hcpl`, appel à
`exists_continuous_ae_hasDerivWithinAt`, borne `hFbound`) : le fichier confirmé n'est pas modifié,
au prix d'une redite d'une centaine de lignes.

Expose aussi (depuis le 26/09/2026, pour B1b-iv) la dérivée p.p. du BUNDLE le long de `γ`
(`hγderiv`, elle aussi offerte gratuitement par `exists_continuous_ae_hasDerivWithinAt` mais
auparavant jetée après extraction) : c'est exactement l'ingrédient dont la reconstruction de
`hdV` (p.p., cf. `gronwall_Y_on_finite_horizon`) a besoin à chaque pas de la récurrence, via
`hasDerivWithinAt_V_of_bundle` (`NonExplosion.lean`). Zéro ligne de preuve supplémentaire :
`hγderiv` existait déjà dans l'`obtain`, seule sa destination change. B1b-i n'ayant encore aucun
appelant, cet ajout ne casse rien. -/
theorem exists_local_caratheodorySolutionOn_F_A_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ)
    (u : ℝ → Fin N → InternalVec d) (hu : ∀ i, Measurable (fun t => u t i))
    (hu_umax : ∀ t i, ‖u t i‖ ≤ umax)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) (humax : 0 ≤ umax)
    (t0 : ℝ) (x : StateVec N d) (R : ℝ) (hR : 0 ≤ R) (hxR : ‖x‖ ≤ R)
    (Δt : ℝ) (hΔt0 : 0 ≤ Δt)
    (hΔt : Δt ≤ stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R) :
    ∃ γ : ℝ → StateVec N d, Continuous γ ∧ γ t0 = x ∧
      IsCaratheodorySolutionOn γ
        (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) t0 x
        (Icc t0 (t0 + Δt)) ∧
      (∀ t : ℝ, ‖F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ t)‖
        ≤ boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R) ∧
      ∀ᵐ t ∂volume.restrict (Icc t0 (t0 + Δt)),
        HasDerivWithinAt γ
          (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ t))
          (Icc t0 (t0 + Δt)) t := by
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
  have hγt0eq : γ t0 = x := by rw [← ht0val]; exact hγt0
  have hsol : IsCaratheodorySolutionOn γ
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) t0 x
      (Icc t0 (t0 + Δt)) := by
    intro s hs
    rw [hγeq s hs, caratheodoryPicard_apply, ht0val]
  have hLH' : R + 1 ≤ (L : ℝ) := by
    rw [hLcoe]
    exact boundL_ge_termH gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R hR
      hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
  have hLV' : (gamma0 + gamma1 * (R + 1)) * (R + 1) + (R + 1) + |zeta| * Real.sqrt d + umax
      ≤ (L : ℝ) := by
    rw [hLcoe]
    exact boundL_ge_termV gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R hR
      hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
  have hLtau' : alpha * Real.sqrt d + beta * (R + 1) ≤ (L : ℝ) := by
    rw [hLcoe]
    exact boundL_ge_termTau gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R hR
      hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
  have hLP' : kappa1 * (R + 1) + kappa2 * (R + 1) + kappa3 * (R + 1) ≤ (L : ℝ) := by
    rw [hLcoe]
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
  refine ⟨γ, hγcont, hγt0eq, hsol, fun t => ?_, hγderiv⟩
  rw [← hLcoe]
  exact hFbound t

/-! ## B1b-ii : versions à domaine restreint des lemmes AC/Lipschitz pour `Y`

`absolutelyContinuousOnInterval_Y_of_volterra` (`MaxEnergyAndPressure.lean`) et ses deux fondations
(`lipschitzOnWith_Y_of_volterra`, `lipschitzOnWith_sum_of_volterra`, et leurs briques `_H_`/`_V_`)
exigent l'équation de Volterra pour `H`/`V` GLOBALEMENT (`∀s:ℝ`) — hypothèse qu'une trajectoire
recollée pas à pas (via `IsCaratheodorySolutionOn.glue`, B1a) ne vérifie QUE sur `[t0,t_k]` déjà
construit. En inspectant chaque preuve : l'hypothèse globale n'y est jamais évaluée hors de
`x,y∈[a,b]` (le raisonnement transite uniquement par `intervalIntegral.integral_interval_sub_left`
appliqué aux deux BORNES `x,y`, jamais à un point extérieur) — les versions ci-dessous ne
restreignent donc QUE l'équation de Volterra (`∀s∈Icc a b,...` au lieu de `∀s,...`), preuves
inchangées à ceci près. La continuité (`hzV`) et l'intégrabilité de `F_A_V` (`hintV`) restent
GLOBALES : `glue` fournit `Continuous γ` véritablement partout (le `if...then...else` est continu
sur tout `ℝ`), et l'intégrabilité de `F_A_V` le long de `γ` se réétablit globalement de la même
manière qu'à chaque étape locale (borne + mesurabilité), donc aucune restriction n'y est nécessaire
ni même utile. -/

/-- Version à domaine restreint de `lipschitzOnWith_H_of_volterra` : `hvolterra` n'est exigée que
sur `Icc a b` (jamais évaluée ailleurs dans la preuve d'origine). -/
theorem lipschitzOnWith_H_of_volterraOn (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzV : Continuous (fun s => (z s).V i))
    (a b : ℝ)
    (hvolterra : ∀ s ∈ Set.Icc a b, (z s).H i = (z t0).H i + ∫ u in t0..s, F_A_H (z u) i)
    (M : ℝ≥0) (hM : ∀ s ∈ Set.Icc a b, ‖(z s).V i‖ ≤ (M : ℝ)) :
    LipschitzOnWith M (fun s => (z s).H i) (Set.Icc a b) := by
  have hcont : Continuous (fun u => F_A_H (z u) i) := by
    show Continuous (fun u => (z u).V i); exact hzV
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hdiff : (z x).H i - (z y).H i = ∫ u in y..x, F_A_H (z u) i := by
    have hsub : (∫ u in t0..x, F_A_H (z u) i) - ∫ u in t0..y, F_A_H (z u) i
        = ∫ u in y..x, F_A_H (z u) i :=
      intervalIntegral.integral_interval_sub_left
        (hcont.intervalIntegrable t0 x) (hcont.intervalIntegrable t0 y)
    rw [hvolterra x hx, hvolterra y hy, ← hsub]
    abel
  rw [dist_eq_norm, hdiff]
  have hincl : Set.uIoc y x ⊆ Set.Icc a b :=
    Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hy hx)
  have hbound : ∀ u ∈ Set.uIoc y x, ‖F_A_H (z u) i‖ ≤ (M : ℝ) := by
    intro u hu
    show ‖(z u).V i‖ ≤ (M : ℝ)
    exact hM u (hincl hu)
  calc ‖∫ u in y..x, F_A_H (z u) i‖ ≤ (M : ℝ) * |x - y| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (M : ℝ) * dist x y := by rw [Real.dist_eq]

/-- Version à domaine restreint de `lipschitzOnWith_norm_H_of_volterra`. -/
theorem lipschitzOnWith_norm_H_of_volterraOn (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzV : Continuous (fun s => (z s).V i))
    (a b : ℝ)
    (hvolterra : ∀ s ∈ Set.Icc a b, (z s).H i = (z t0).H i + ∫ u in t0..s, F_A_H (z u) i)
    (M : ℝ≥0) (hM : ∀ s ∈ Set.Icc a b, ‖(z s).V i‖ ≤ (M : ℝ)) :
    LipschitzOnWith M (fun s => ‖(z s).H i‖) (Set.Icc a b) := by
  have hH := lipschitzOnWith_H_of_volterraOn z i t0 hzV a b hvolterra M hM
  have hnorm : LipschitzOnWith 1 (norm : InternalVec d → ℝ) Set.univ :=
    lipschitzWith_one_norm.lipschitzOnWith
  have hcomp := hnorm.comp hH (Set.mapsTo_univ _ _)
  rw [one_mul] at hcomp
  exact hcomp

/-- Version à domaine restreint de `lipschitzOnWith_V_of_volterra` : `hvolterra` n'est exigée que
sur `Icc a b` ; `hintV` reste globale (cf. commentaire de section). -/
theorem lipschitzOnWith_V_of_volterraOn (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (a b : ℝ)
    (hvolterra : ∀ s ∈ Set.Icc a b, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (M : ℝ≥0)
    (hM : ∀ s ∈ Set.Icc a b, ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ)) :
    LipschitzOnWith M (fun s => (z s).V i) (Set.Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hdiff : (z x).V i - (z y).V i
      = ∫ w in y..x, F_A_V G lam gamma0 gamma1 zeta u w (z w) i := by
    have hsub : (∫ w in t0..x, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
        - ∫ w in t0..y, F_A_V G lam gamma0 gamma1 zeta u w (z w) i
        = ∫ w in y..x, F_A_V G lam gamma0 gamma1 zeta u w (z w) i :=
      intervalIntegral.integral_interval_sub_left (hintV t0 x) (hintV t0 y)
    rw [hvolterra x hx, hvolterra y hy, ← hsub]
    abel
  rw [dist_eq_norm, hdiff]
  have hincl : Set.uIoc y x ⊆ Set.Icc a b :=
    Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hy hx)
  have hbound : ∀ w ∈ Set.uIoc y x, ‖F_A_V G lam gamma0 gamma1 zeta u w (z w) i‖ ≤ (M : ℝ) :=
    fun w hw => hM w (hincl hw)
  calc ‖∫ w in y..x, F_A_V G lam gamma0 gamma1 zeta u w (z w) i‖ ≤ (M : ℝ) * |x - y| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (M : ℝ) * dist x y := by rw [Real.dist_eq]

/-- Version à domaine restreint de `lipschitzOnWith_norm_V_of_volterra`. -/
theorem lipschitzOnWith_norm_V_of_volterraOn (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (a b : ℝ)
    (hvolterra : ∀ s ∈ Set.Icc a b, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (M : ℝ≥0)
    (hM : ∀ s ∈ Set.Icc a b, ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ)) :
    LipschitzOnWith M (fun s => ‖(z s).V i‖) (Set.Icc a b) := by
  have hV := lipschitzOnWith_V_of_volterraOn G lam gamma0 gamma1 zeta u z i t0 a b hvolterra hintV
    M hM
  have hnorm : LipschitzOnWith 1 (norm : InternalVec d → ℝ) Set.univ :=
    lipschitzWith_one_norm.lipschitzOnWith
  have hcomp := hnorm.comp hV (Set.mapsTo_univ _ _)
  rw [one_mul] at hcomp
  exact hcomp

/-- Version à domaine restreint de `lipschitzOnWith_sum_of_volterra`. -/
theorem lipschitzOnWith_sum_of_volterraOn (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzV : Continuous (fun s => (z s).V i))
    (a b : ℝ)
    (hvolterraH : ∀ s ∈ Set.Icc a b, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hvolterraV : ∀ s ∈ Set.Icc a b, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (M : ℝ≥0)
    (hMH : ∀ s ∈ Set.Icc a b, ‖(z s).V i‖ ≤ (M : ℝ))
    (hMV : ∀ s ∈ Set.Icc a b, ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ)) :
    LipschitzOnWith (M + M) (fun s => ‖(z s).H i‖ + ‖(z s).V i‖) (Set.Icc a b) := by
  have hH := lipschitzOnWith_norm_H_of_volterraOn z i t0 hzV a b hvolterraH M hMH
  have hV := lipschitzOnWith_norm_V_of_volterraOn G lam gamma0 gamma1 zeta u z i t0 a b hvolterraV
    hintV M hMV
  rw [lipschitzOnWith_iff_dist_le_mul] at hH hV ⊢
  intro x hx y hy
  have h1 := hH x hx y hy
  have h2 := hV x hx y hy
  have htri : dist (‖(z x).H i‖ + ‖(z x).V i‖) (‖(z y).H i‖ + ‖(z y).V i‖)
      ≤ dist (‖(z x).H i‖) (‖(z y).H i‖) + dist (‖(z x).V i‖) (‖(z y).V i‖) := by
    simp only [Real.dist_eq]
    have heq : ‖(z x).H i‖ + ‖(z x).V i‖ - (‖(z y).H i‖ + ‖(z y).V i‖)
        = (‖(z x).H i‖ - ‖(z y).H i‖) + (‖(z x).V i‖ - ‖(z y).V i‖) := by ring
    rw [heq]
    exact abs_add_le _ _
  calc dist (‖(z x).H i‖ + ‖(z x).V i‖) (‖(z y).H i‖ + ‖(z y).V i‖)
      ≤ dist (‖(z x).H i‖) (‖(z y).H i‖) + dist (‖(z x).V i‖) (‖(z y).V i‖) := htri
    _ ≤ (M : ℝ) * dist x y + (M : ℝ) * dist x y := add_le_add h1 h2
    _ = ((M + M : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

/-- Version à domaine restreint de `lipschitzOnWith_Y_of_volterra`. Nécessite `[NeZero N]` (comme
l'original, non `omit`), pour `Y`/`finUniv_nonempty`. -/
theorem lipschitzOnWith_Y_of_volterraOn [NeZero N] (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (z : ℝ → ContinuousState N d) (t0 : ℝ)
    (hzV : ∀ i, Continuous (fun s => (z s).V i))
    (a b : ℝ)
    (hvolterraH : ∀ i, ∀ s ∈ Set.Icc a b, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hvolterraV : ∀ i, ∀ s ∈ Set.Icc a b, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ i, ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (M : ℝ≥0)
    (hMH : ∀ i, ∀ s ∈ Set.Icc a b, ‖(z s).V i‖ ≤ (M : ℝ))
    (hMV : ∀ i, ∀ s ∈ Set.Icc a b, ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ)) :
    LipschitzOnWith (M + M) (fun s => Y z s) (Set.Icc a b) := by
  have hall : ∀ i, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      dist (‖(z x).H i‖ + ‖(z x).V i‖) (‖(z y).H i‖ + ‖(z y).V i‖) ≤ ↑(M + M) * dist x y :=
    fun i => lipschitzOnWith_iff_dist_le_mul.mp
      (lipschitzOnWith_sum_of_volterraOn G lam gamma0 gamma1 zeta u z i t0 (hzV i) a b
        (hvolterraH i) (hvolterraV i) (hintV i) M (hMH i) (hMV i))
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hxy : ∀ i, ‖(z x).H i‖ + ‖(z x).V i‖ ≤ Y z y + ↑(M + M) * dist x y := by
    intro i
    have h1 := hall i x hx y hy
    rw [Real.dist_eq, abs_le] at h1
    have h2 := le_Y z y i
    linarith [h1.2]
  have hyx : ∀ i, ‖(z y).H i‖ + ‖(z y).V i‖ ≤ Y z x + ↑(M + M) * dist x y := by
    intro i
    have h1 := hall i x hx y hy
    rw [Real.dist_eq, abs_le] at h1
    have h2 := le_Y z x i
    linarith [h1.1]
  have hXY : Y z x ≤ Y z y + ↑(M + M) * dist x y := by
    show Finset.univ.sup' finUniv_nonempty (fun i => ‖(z x).H i‖ + ‖(z x).V i‖)
      ≤ Y z y + ↑(M + M) * dist x y
    exact Finset.sup'_le finUniv_nonempty _ fun i _ => hxy i
  have hYX : Y z y ≤ Y z x + ↑(M + M) * dist x y := by
    show Finset.univ.sup' finUniv_nonempty (fun i => ‖(z y).H i‖ + ‖(z y).V i‖)
      ≤ Y z x + ↑(M + M) * dist x y
    exact Finset.sup'_le finUniv_nonempty _ fun i _ => hyx i
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, ?_⟩
  · linarith [hYX]
  · linarith [hXY]

/-- Version à domaine restreint de `absolutelyContinuousOnInterval_Y_of_volterra` : les équations
de Volterra ne sont exigées que sur `uIcc a b` (au lieu de `∀s:ℝ`), exactement comme `hMH`/`hMV`
le sont déjà dans l'original. -/
theorem absolutelyContinuousOnInterval_Y_of_volterraOn [NeZero N] (G : Graph N)
    (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (z : ℝ → ContinuousState N d) (t0 : ℝ)
    (hzV : ∀ i, Continuous (fun s => (z s).V i))
    (a b : ℝ)
    (hvolterraH : ∀ i, ∀ s ∈ Set.uIcc a b, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hvolterraV : ∀ i, ∀ s ∈ Set.uIcc a b, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ i, ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (M : ℝ≥0)
    (hMH : ∀ i, ∀ s ∈ Set.uIcc a b, ‖(z s).V i‖ ≤ (M : ℝ))
    (hMV : ∀ i, ∀ s ∈ Set.uIcc a b, ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ)) :
    AbsolutelyContinuousOnInterval (fun s => Y z s) a b :=
  (lipschitzOnWith_Y_of_volterraOn G lam gamma0 gamma1 zeta u z t0 hzV (a ⊓ b) (a ⊔ b)
    hvolterraH hvolterraV hintV M hMH hMV).absolutelyContinuousOnInterval

/-! ## B1b-iii (étape 1) : dérivées à domaine restreint pour `H_i` et `τ_i`

Le problème du « funext global » (cf. message de recherche envoyé à Benoît) :
`hasDerivAt_H_of_volterra` et `hasDerivAt_tau_of_volterra` (`DiniBounds.lean`) obtiennent
`HasDerivAt` en TOUT point `s : ℝ` via `have hfun_eq := funext hvolterra; rw [hfun_eq]`, ce qui
exige l'équation de Volterra GLOBALEMENT (`∀s:ℝ`) — hypothèse qu'une trajectoire recollée pas à
pas (`IsCaratheodorySolutionOn.glue`, B1a) ne vérifie que sur `[t0,t_k]` déjà construit, jamais sur
`ℝ` tout entier.

`hasDerivWithinAt_P_of_volterra_on` (`MaxEnergyAndPressure.lean`, précédent DÉJÀ dans le dépôt,
construit pour un autre besoin : recollement de `P` le long d'une `HybridExecution`) résout
exactement ce problème pour `P_i`, en travaillant nativement avec `HasDerivWithinAt` sur
`Icc t0 t1` : le théorème fondamental du calcul y est obtenu via la variante « within »
`intervalIntegral.integral_hasDerivWithinAt_right` (au lieu de la variante globale
`integral_hasDerivAt_right`), puis `HasDerivWithinAt.congr` ne demande qu'une égalité POINTUELLE
sur le domaine (pas un `funext` global). On mire ci-dessous cette même construction pour `H_i` et
`τ_i`, aussi fidèlement que possible au gabarit `P`. -/

/-- Variante LOCALE de `hasDerivAt_H_of_volterra` (`DiniBounds.lean`), sur le modèle de
`hasDerivWithinAt_P_of_volterra_on` : `hzV` en `ContinuousOn (Icc t0 t1)`, `hvolterra` restreinte
à `Icc t0 t1`, conclusion en `HasDerivWithinAt` sur `Icc t0 t1`. Comme `F_A_H (z s) i = (z s).V i`
(par définition), le « champ le long de `z` » est ici littéralement `(z ·).V i` : pas besoin d'un
analogue `ContinuousOn` de `continuous_F_A_H_apply`, `hzV` suffit directement. -/
theorem hasDerivWithinAt_H_of_volterra_on (z : ℝ → ContinuousState N d) (i : Fin N) (t0 t1 : ℝ)
    (hzV : ContinuousOn (fun s => (z s).V i) (Icc t0 t1))
    (hvolterra : ∀ s ∈ Icc t0 t1, (z s).H i
      = (z t0).H i + ∫ u in t0..s, F_A_H (z u) i)
    (s : ℝ) (hs : s ∈ Icc t0 t1) :
    HasDerivWithinAt (fun s => (z s).H i) (F_A_H (z s) i) (Icc t0 t1) s := by
  have hcont : ContinuousOn (fun u => F_A_H (z u) i) (Icc t0 t1) := by
    show ContinuousOn (fun u => (z u).V i) (Icc t0 t1); exact hzV
  have hsub : Set.uIcc t0 s ⊆ Icc t0 t1 := by
    rw [Set.uIcc_of_le hs.1]
    exact Set.Icc_subset_Icc (le_refl t0) hs.2
  have hint : IntervalIntegrable (fun u => F_A_H (z u) i) volume t0 s :=
    (hcont.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun u => F_A_H (z u) i)
      (𝓝[Icc t0 t1] s) volume :=
    ⟨Icc t0 t1, self_mem_nhdsWithin, hcont.aestronglyMeasurable measurableSet_Icc⟩
  have hcontWithin : ContinuousWithinAt (fun u => F_A_H (z u) i) (Icc t0 t1) s := hcont s hs
  have : Fact (s ∈ Icc t0 t1) := ⟨hs⟩
  have hfd := intervalIntegral.integral_hasDerivWithinAt_right hint (t := Icc t0 t1)
    (s := Icc t0 t1) hmeas hcontWithin
  have hfd2 := hfd.const_add ((z t0).H i)
  exact hfd2.congr hvolterra (hvolterra s hs)

/-- Analogue `ContinuousOn` de `continuous_F_A_tau_apply` (`DiniBounds.lean`), sur `Icc t0 t1` :
même combinaison de continuité (`blockTanh`, `matMul`, terme linéaire en `tau`), restreinte au
domaine. La continuité de `w ↦ (matMul (normalizedAdjacencyMatrix G) w) i` (combinaison linéaire
FINIE, indépendante de toute restriction) reste établie GLOBALEMENT sur `Fin N → InternalVec d`
(exactement comme dans l'original — cf. `continuous_matMul_apply`, `VectorFieldBundle.lean`), puis
composée avec la restriction `ContinuousOn` de `(z ·).H` (vue comme fonction à valeurs dans le type
Pi `Fin N → InternalVec d`, via `continuousOn_pi`). -/
theorem continuousOn_F_A_tau_apply (G : Graph N) (alpha beta : ℝ)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 t1 : ℝ)
    (hzH : ∀ j, ContinuousOn (fun s => (z s).H j) (Icc t0 t1))
    (hztau : ContinuousOn (fun s => (z s).tau i) (Icc t0 t1)) :
    ContinuousOn (fun s => F_A_tau G alpha beta (z s) i) (Icc t0 t1) := by
  show ContinuousOn
    (fun s => alpha • blockTanh ((matMul (normalizedAdjacencyMatrix G) (z s).H) i)
      - beta • (z s).tau i) (Icc t0 t1)
  have hmatGlobal : Continuous (fun w : Fin N → InternalVec d =>
      (matMul (normalizedAdjacencyMatrix G) w) i) := by
    show Continuous
      (fun w : Fin N → InternalVec d => ∑ j : Fin N, (normalizedAdjacencyMatrix G) i j • w j)
    exact continuous_finsetSum Finset.univ
      (fun j _ => (continuous_apply j).const_smul (normalizedAdjacencyMatrix G i j))
  have hzHpi : ContinuousOn (fun s => (z s).H) (Icc t0 t1) := continuousOn_pi.mpr hzH
  have hmat : ContinuousOn (fun s => (matMul (normalizedAdjacencyMatrix G) (z s).H) i)
      (Icc t0 t1) := hmatGlobal.comp_continuousOn hzHpi
  exact ((continuous_blockTanh.comp_continuousOn hmat).const_smul alpha).sub
    (hztau.const_smul beta)

/-- Variante LOCALE de `hasDerivAt_tau_of_volterra` (`DiniBounds.lean`), sur le modèle de
`hasDerivWithinAt_P_of_volterra_on` : `hzH`/`hztau` en `ContinuousOn (Icc t0 t1)`, `hvolterra`
restreinte à `Icc t0 t1`, conclusion en `HasDerivWithinAt` sur `Icc t0 t1`. -/
theorem hasDerivWithinAt_tau_of_volterra_on (G : Graph N) (alpha beta : ℝ)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 t1 : ℝ)
    (hzH : ∀ j, ContinuousOn (fun s => (z s).H j) (Icc t0 t1))
    (hztau : ContinuousOn (fun s => (z s).tau i) (Icc t0 t1))
    (hvolterra : ∀ s ∈ Icc t0 t1, (z s).tau i
      = (z t0).tau i + ∫ u in t0..s, F_A_tau G alpha beta (z u) i)
    (s : ℝ) (hs : s ∈ Icc t0 t1) :
    HasDerivWithinAt (fun s => (z s).tau i) (F_A_tau G alpha beta (z s) i) (Icc t0 t1) s := by
  have hcont : ContinuousOn (fun u => F_A_tau G alpha beta (z u) i) (Icc t0 t1) :=
    continuousOn_F_A_tau_apply G alpha beta z i t0 t1 hzH hztau
  have hsub : Set.uIcc t0 s ⊆ Icc t0 t1 := by
    rw [Set.uIcc_of_le hs.1]
    exact Set.Icc_subset_Icc (le_refl t0) hs.2
  have hint : IntervalIntegrable (fun u => F_A_tau G alpha beta (z u) i) volume t0 s :=
    (hcont.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun u => F_A_tau G alpha beta (z u) i)
      (𝓝[Icc t0 t1] s) volume :=
    ⟨Icc t0 t1, self_mem_nhdsWithin, hcont.aestronglyMeasurable measurableSet_Icc⟩
  have hcontWithin : ContinuousWithinAt (fun u => F_A_tau G alpha beta (z u) i)
      (Icc t0 t1) s := hcont s hs
  have : Fact (s ∈ Icc t0 t1) := ⟨hs⟩
  have hfd := intervalIntegral.integral_hasDerivWithinAt_right hint (t := Icc t0 t1)
    (s := Icc t0 t1) hmeas hcontWithin
  have hfd2 := hfd.const_add ((z t0).tau i)
  exact hfd2.congr hvolterra (hvolterra s hs)

/-! ## B1b-iii (étape 2, sondage τ) : `tau_eq_variationOfConstants_on` et `norm_tau_le_max_on`

**Frontière architecturale voulue** : `tau_eq_variationOfConstants_on` fait tout le travail
analytique dépendant de l'horizon `[t0,t]` ; `norm_tau_le_max_of_variationOfConstants`
(`Relational.lean`) reste un résultat purement algébrique/intégral sur une représentation
PONCTUELLE (au point `t` seul, aucune quantification `∀s`) — il se rebranche donc SANS AUCUNE
MODIFICATION, et `norm_tau_le_max_on` n'est qu'un pont très mince entre les deux. Aucune notion
d'horizon fini ne contamine `Relational.lean`.

La borne obtenue, `‖τ_i(t)‖ ≤ max(‖τ_i(t0)‖, α√d/β)` pour tout `t∈[t0,T]`, est INDÉPENDANTE de
tout rayon `R` de continuation : c'est elle qui remplace le faux contrôle
`Γ(τ)≲γ₀+γ₁R` (utilisé dans `boundL`, source du terme `gamma1·(R+1)²`) par le vrai contrôle
`Γ(τ_i(t))≤γ₀+γ₁·max(‖τ_i(t0)‖,α√d/β)`, une constante fixée dès `t0,x0,α,β`. -/

-- PERF (migration Lean 4.36.0, 26/11/2026) : dépassement de `whnf` à 200000 heartbeats
-- sous mathlib v4.36.0 ; cause commune non encore identifiée (cf. README, dette de performance).
set_option maxHeartbeats 800000 in
/-- Variante LOCALE de `tau_eq_variationOfConstants` (`DiniBounds.lean`) : `hzH`/`hztau` en
`ContinuousOn (Icc t0 t)`, `hvolterra` restreinte à `Icc t0 t` (avec `t0 ≤ t`) ; conclusion
identique, PONCTUELLE au point `t` seul (aucune restriction n'apparaît dans l'énoncé de sortie).
Seul changement de preuve par rapport à l'original : `hasDerivAt_tau_of_volterra` (global) →
`hasDerivWithinAt_tau_of_volterra_on` (local), et le théorème fondamental du calcul classique →
sa variante `integral_eq_sub_of_hasDerivAt_of_le` (continuité sur `Icc t0 t`, dérivée classique
seulement exigée sur l'intérieur ouvert `Ioo t0 t` — obtenue en promouvant
`HasDerivWithinAt ... (Icc t0 t) x` en `HasDerivAt` plein via `HasDerivWithinAt.hasDerivAt`,
`Icc t0 t` étant un voisinage de tout point de son intérieur ouvert). -/
theorem tau_eq_variationOfConstants_on (G : Graph N) (alpha beta : ℝ)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 t : ℝ) (ht : t0 ≤ t)
    (hzH : ∀ j, ContinuousOn (fun s => (z s).H j) (Icc t0 t))
    (hztau : ContinuousOn (fun s => (z s).tau i) (Icc t0 t))
    (hvolterra : ∀ s ∈ Icc t0 t, (z s).tau i
      = (z t0).tau i + ∫ u in t0..s, F_A_tau G alpha beta (z u) i) :
    (z t).tau i
      = Real.exp (-beta * (t - t0)) • (z t0).tau i
        + alpha • ∫ s in t0..t,
            Real.exp (-beta * (t - s))
              • blockTanh ((matMul (normalizedAdjacencyMatrix G) (z s).H) i) := by
  set τ : ℝ → InternalVec d := fun r => (z r).tau i with hτdef
  set g : ℝ → InternalVec d :=
    fun r => alpha • blockTanh ((matMul (normalizedAdjacencyMatrix G) (z r).H) i) with hgdef
  have hτderiv : ∀ r ∈ Icc t0 t, HasDerivWithinAt τ (g r - beta • τ r) (Icc t0 t) r := by
    intro r hr
    have hd := hasDerivWithinAt_tau_of_volterra_on G alpha beta z i t0 t hzH hztau hvolterra r hr
    have heq : F_A_tau G alpha beta (z r) i = g r - beta • τ r := rfl
    rwa [heq] at hd
  have hτcont : ContinuousOn τ (Icc t0 t) := hztau
  have hFcont : ContinuousOn (fun r => F_A_tau G alpha beta (z r) i) (Icc t0 t) :=
    continuousOn_F_A_tau_apply G alpha beta z i t0 t hzH hztau
  have hgeq : ∀ r, g r = F_A_tau G alpha beta (z r) i + beta • τ r := by
    intro r
    have h : F_A_tau G alpha beta (z r) i = g r - beta • τ r := rfl
    rw [h]; abel
  have hgcont : ContinuousOn g (Icc t0 t) :=
    (hFcont.add (hτcont.const_smul beta)).congr (fun r _ => hgeq r)
  set w : ℝ → InternalVec d := fun r => Real.exp (beta * r) • τ r with hwdef
  have hwderivOn : ∀ r ∈ Icc t0 t,
      HasDerivWithinAt w (Real.exp (beta * r) • g r) (Icc t0 t) r := by
    intro r hr
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (beta * r)) (beta * Real.exp (beta * r)) r := by
      have h1 : HasDerivAt (fun r : ℝ => beta * r) beta r := by
        simpa using (hasDerivAt_id r).const_mul beta
      have h2 := h1.exp
      have heq2 : Real.exp (beta * r) * beta = beta * Real.exp (beta * r) := by ring
      rwa [heq2] at h2
    have hprod := hexp.hasDerivWithinAt.smul (hτderiv r hr)
    have hval : Real.exp (beta * r) • (g r - beta • τ r) + (beta * Real.exp (beta * r)) • τ r
        = Real.exp (beta * r) • g r := by
      have hstep : Real.exp (beta * r) • (beta • τ r) = (beta * Real.exp (beta * r)) • τ r := by
        rw [smul_smul]; congr 1; ring
      rw [smul_sub, hstep]
      abel
    rwa [hval] at hprod
  have hexpcont : Continuous (fun r : ℝ => Real.exp (beta * r)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hwcont : ContinuousOn w (Icc t0 t) := hexpcont.continuousOn.smul hτcont
  have hgintCont : ContinuousOn (fun r => Real.exp (beta * r) • g r) (Icc t0 t) :=
    hexpcont.continuousOn.smul hgcont
  have hgint : IntervalIntegrable (fun r => Real.exp (beta * r) • g r) volume t0 t := by
    have h : ContinuousOn (fun r => Real.exp (beta * r) • g r) (Set.uIcc t0 t) := by
      rw [Set.uIcc_of_le ht]; exact hgintCont
    exact h.intervalIntegrable
  have hderivOpen : ∀ x ∈ Ioo t0 t, HasDerivAt w (Real.exp (beta * x) • g x) x := by
    intro x hx
    have hxIcc : x ∈ Icc t0 t := Ioo_subset_Icc_self hx
    have hnhds : Icc t0 t ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self
    exact (hwderivOn x hxIcc).hasDerivAt hnhds
  have hFTC : (∫ r in t0..t, Real.exp (beta * r) • g r) = w t - w t0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hwcont hderivOpen hgint
  have hwt : w t = Real.exp (beta * t) • τ t := rfl
  have hwt0 : w t0 = Real.exp (beta * t0) • τ t0 := rfl
  rw [hwt, hwt0] at hFTC
  have hkey : Real.exp (beta * t) • τ t
      = Real.exp (beta * t0) • τ t0 + ∫ r in t0..t, Real.exp (beta * r) • g r := by
    rw [hFTC]; abel
  have hsmul_eq : τ t
      = Real.exp (-(beta * t)) • (Real.exp (beta * t0) • τ t0
          + ∫ r in t0..t, Real.exp (beta * r) • g r) := by
    have hcancel : Real.exp (-(beta * t)) • (Real.exp (beta * t) • τ t) = τ t := by
      rw [smul_smul, ← Real.exp_add]
      simp
    rw [← hcancel, hkey]
  show τ t = Real.exp (-beta * (t - t0)) • τ t0
      + alpha • ∫ s in t0..t,
          Real.exp (-beta * (t - s))
            • blockTanh ((matMul (normalizedAdjacencyMatrix G) (z s).H) i)
  rw [hsmul_eq, smul_add, smul_smul, ← Real.exp_add]
  have he1 : -(beta * t) + beta * t0 = -beta * (t - t0) := by ring
  rw [he1]
  congr 1
  conv_lhs => rw [← intervalIntegral.integral_smul]
  conv_rhs => rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro r _
  show Real.exp (-(beta * t)) • (Real.exp (beta * r) • g r)
      = alpha • (Real.exp (-beta * (t - r))
          • blockTanh ((matMul (normalizedAdjacencyMatrix G) (z r).H) i))
  have hgr : g r = alpha • blockTanh ((matMul (normalizedAdjacencyMatrix G) (z r).H) i) := rfl
  have he2 : Real.exp (-(beta * t)) * Real.exp (beta * r) = Real.exp (-beta * (t - r)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hgr, ← he2]
  module

/-- Version à domaine restreint de `norm_tau_le_max` (`DiniBounds.lean`) : `hvolterra` restreinte
à `Icc t0 t`. Pont très mince vers `norm_tau_le_max_of_variationOfConstants` (`Relational.lean`,
inchangée), qui ne prend qu'une égalité PONCTUELLE en hypothèse (`hrep`, au point `t` seul). -/
theorem norm_tau_le_max_on (G : Graph N) (alpha beta : ℝ) (hbeta : 0 < beta) (halpha : 0 ≤ alpha)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 t : ℝ) (ht : t0 ≤ t)
    (hzH : ∀ j, ContinuousOn (fun s => (z s).H j) (Icc t0 t))
    (hztau : ContinuousOn (fun s => (z s).tau i) (Icc t0 t))
    (hvolterra : ∀ s ∈ Icc t0 t, (z s).tau i
      = (z t0).tau i + ∫ u in t0..s, F_A_tau G alpha beta (z u) i) :
    ‖(z t).tau i‖ ≤ max ‖(z t0).tau i‖ (alpha * Real.sqrt d / beta) :=
  norm_tau_le_max_of_variationOfConstants hbeta halpha ht (fun s => (z s).tau i)
    (fun s => (matMul (normalizedAdjacencyMatrix G) (z s).H) i)
    (tau_eq_variationOfConstants_on G alpha beta z i t0 t ht hzH hztau hvolterra)

/-! ## B1b-iii (étape 3) : chaîne de Dini à domaine restreint pour `‖H_i‖`, `‖H_i‖+‖V_i‖`, `Y`

Le pont topologique dont a besoin `frequently_slope_H_lt_on`/`eventually_slope_H_lt_on`
(`HasDerivWithinAt ... (Icc t0 T) t → HasDerivWithinAt ... (Ici t) t`, pour `t0≤t<T`) existe déjà,
mot pour mot, dans `MaxEnergyAndPressure.lean` (`hasDerivWithinAt_Ici_of_Icc`, l.594, confirmé
buildant) — mais restreint à `f:ℝ→ℝ` (construit pour `P_i`, à valeurs réelles). Sa preuve est
purement topologique (`Iio_mem_nhds`, `mem_nhdsWithin_of_mem_nhds`, `Filter.inter_mem`,
`HasDerivWithinAt.mono_of_mem_nhdsWithin`), sans aucune dépendance au type d'arrivée : on en
redonne ci-dessous une version générale à valeurs dans un espace normé quelconque (nécessaire ici
car `H_i:ℝ→InternalVec d`), copie verbatim de la preuve déjà confirmée, seule la signature étant
généralisée — de même pour `eventually_slope_norm_le` (`DiniBounds.lean`), `private` donc
inaccessible depuis ce fichier, recopiée à l'identique sous un autre nom. -/

/-- Généralisation de `hasDerivWithinAt_Ici_of_Icc` (`MaxEnergyAndPressure.lean`) à un espace
d'arrivée normé quelconque (au lieu de `ℝ` seul) : même énoncé, même preuve verbatim (purement
topologique, indépendante du type d'arrivée). -/
theorem hasDerivWithinAt_Ici_of_Icc_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {a x b : ℝ} (ha : a ≤ x) (hb : x < b)
    (h : HasDerivWithinAt f f' (Icc a b) x) : HasDerivWithinAt f f' (Ici x) x := by
  have hIio : Iio b ∈ 𝓝 x := Iio_mem_nhds hb
  have hIioWithin : Iio b ∈ 𝓝[Ici x] x := mem_nhdsWithin_of_mem_nhds hIio
  have hInter : Ici x ∩ Iio b ∈ 𝓝[Ici x] x := Filter.inter_mem self_mem_nhdsWithin hIioWithin
  have hsubset : Ici x ∩ Iio b ⊆ Icc a b := fun y hy => ⟨le_trans ha hy.1, hy.2.le⟩
  have hmem : Icc a b ∈ 𝓝[Ici x] x := Filter.mem_of_superset hInter hsubset
  exact HasDerivWithinAt.mono_of_mem_nhdsWithin h hmem

/-- Copie de `eventually_slope_norm_le` (`DiniBounds.lean`, `private`, inaccessible depuis ce
fichier) : même énoncé, même preuve verbatim. -/
private theorem eventually_slope_norm_le_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {t r : ℝ} (hf : HasDerivWithinAt f f' (Ici t) t) (hr : ‖f'‖ < r) :
    ∀ᶠ zz in 𝓝[>] t, (zz - t)⁻¹ * (‖f zz‖ - ‖f t‖) < r := by
  have h1 := hf.Ioi_of_Ici.limsup_slope_norm_le hr
  refine h1.mp (Eventually.mono self_mem_nhdsWithin fun zz hzzt hzz => ?_)
  rwa [Real.norm_eq_abs, abs_of_pos (sub_pos_of_lt hzzt)] at hzz

/-- Version à domaine restreint de `frequently_slope_H_lt` (`DiniBounds.lean`) : `hzV` en
`ContinuousOn (Icc t0 T)`, `hvolterra` restreinte à `Icc t0 T`, `t∈Ico t0 T` (pas `Icc` : il faut
un voisinage à droite non trivial DANS `[t0,T]` — la borne de Grönwall finale n'a de toute façon
besoin que d'une propriété presque-partout sur `[t0,T]`, `{T}` étant négligeable, cf. discussion
avec Benoît). -/
theorem frequently_slope_H_lt_on (z : ℝ → ContinuousState N d) (i : Fin N) (t0 T : ℝ)
    (hzV : ContinuousOn (fun s => (z s).V i) (Icc t0 T))
    (hvolterra : ∀ s ∈ Icc t0 T, (z s).H i = (z t0).H i + ∫ u in t0..s, F_A_H (z u) i)
    (t : ℝ) (ht : t ∈ Ico t0 T) (r : ℝ) (hr : ‖(z t).V i‖ < r) :
    ∃ᶠ zz in 𝓝[>] t, (zz - t)⁻¹ * (‖(z zz).H i‖ - ‖(z t).H i‖) < r := by
  have hd := hasDerivWithinAt_H_of_volterra_on z i t0 T hzV hvolterra t ⟨ht.1, ht.2.le⟩
  have hd'' : HasDerivWithinAt (fun s => (z s).H i) (F_A_H (z t) i) (Ici t) t :=
    hasDerivWithinAt_Ici_of_Icc_normed ht.1 ht.2 hd
  have heq : F_A_H (z t) i = (z t).V i := rfl
  rw [heq] at hd''
  exact hd''.liminf_right_slope_norm_le hr

/-- Version à domaine restreint de `eventually_slope_H_lt` (`DiniBounds.lean`) : mêmes hypothèses
que `frequently_slope_H_lt_on`, conclusion renforcée en `∀ᶠ` (au lieu de `∃ᶠ`), nécessaire pour
combiner ensuite avec `V` via `Filter.Eventually.and`. -/
theorem eventually_slope_H_lt_on (z : ℝ → ContinuousState N d) (i : Fin N) (t0 T : ℝ)
    (hzV : ContinuousOn (fun s => (z s).V i) (Icc t0 T))
    (hvolterra : ∀ s ∈ Icc t0 T, (z s).H i = (z t0).H i + ∫ u in t0..s, F_A_H (z u) i)
    (t : ℝ) (ht : t ∈ Ico t0 T) (r : ℝ) (hr : ‖(z t).V i‖ < r) :
    ∀ᶠ zz in 𝓝[>] t, (zz - t)⁻¹ * (‖(z zz).H i‖ - ‖(z t).H i‖) < r := by
  have hd := hasDerivWithinAt_H_of_volterra_on z i t0 T hzV hvolterra t ⟨ht.1, ht.2.le⟩
  have hd'' : HasDerivWithinAt (fun s => (z s).H i) (F_A_H (z t) i) (Ici t) t :=
    hasDerivWithinAt_Ici_of_Icc_normed ht.1 ht.2 hd
  have heq : F_A_H (z t) i = (z t).V i := rfl
  rw [heq] at hd''
  exact eventually_slope_norm_le_aux hd'' hr

/-- Version à domaine restreint de `eventually_slope_sum_lt` (`DiniBounds.lean`) : seul le côté
`H` (`hzV`,`hvolterra`,`t`) est restreint à `Icc t0 T`/`Ico t0 T` ; le côté `V` (`hd`, dérivée
p.p. externe) est inchangé — il ne dépend d'aucune équation de Volterra globale. -/
theorem eventually_slope_sum_lt_on (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t0 T : ℝ) (z : ℝ → ContinuousState N d) (i : Fin N)
    (umax : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (t : ℝ) (ht : t ∈ Ico t0 T) (hu : ‖u t i‖ ≤ umax)
    (hzV : ContinuousOn (fun s => (z s).V i) (Icc t0 T))
    (hvolterra : ∀ s ∈ Icc t0 T, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hd : HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t)
    (r : ℝ)
    (hr : ‖(z t).H i‖ + ‖(z t).V i‖ + (|zeta| * Real.sqrt d + umax) < r) :
    ∀ᶠ zz in 𝓝[>] t,
      (zz - t)⁻¹ * ((‖(z zz).H i‖ + ‖(z zz).V i‖) - (‖(z t).H i‖ + ‖(z t).V i‖)) < r := by
  have h1 := eventually_slope_H_lt_on z i t0 T hzV hvolterra t ht
    (‖(z t).V i‖ + (r - (‖(z t).H i‖ + ‖(z t).V i‖ + (|zeta| * Real.sqrt d + umax))) / 2)
    (by linarith)
  have h2 := eventually_slope_V_lt G lam gamma0 gamma1 zeta u t z i umax hlam hgamma0 hgamma1 hu hd
    (‖(z t).H i‖ + |zeta| * Real.sqrt d + umax
      + (r - (‖(z t).H i‖ + ‖(z t).V i‖ + (|zeta| * Real.sqrt d + umax))) / 2)
    (by linarith)
  filter_upwards [h1, h2] with zz hzz1 hzz2
  have hslope : (zz - t)⁻¹ * ((‖(z zz).H i‖ + ‖(z zz).V i‖) - (‖(z t).H i‖ + ‖(z t).V i‖))
      = (zz - t)⁻¹ * (‖(z zz).H i‖ - ‖(z t).H i‖)
        + (zz - t)⁻¹ * (‖(z zz).V i‖ - ‖(z t).V i‖) := by ring
  rw [hslope]
  linarith

/-- Version à domaine restreint de `eventually_slope_Y_lt` (`MaxEnergyAndPressure.lean`) : combine
`eventually_slope_sum_lt_on` sur tous les `i` (`Filter.eventually_all`) exactement comme
l'original, seul le côté `H` étant restreint à `Icc t0 T`/`Ico t0 T`. -/
theorem eventually_slope_Y_lt_on [NeZero N] (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t0 T : ℝ) (z : ℝ → ContinuousState N d)
    (umax : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (t : ℝ) (ht : t ∈ Ico t0 T) (hu : ∀ i, ‖u t i‖ ≤ umax)
    (hzV : ∀ i, ContinuousOn (fun s => (z s).V i) (Icc t0 T))
    (hvolterra : ∀ i, ∀ s ∈ Icc t0 T, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hd : ∀ i, HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t)
    (r : ℝ) (hr : Y z t + (|zeta| * Real.sqrt d + umax) < r) :
    ∀ᶠ zz in 𝓝[>] t, (zz - t)⁻¹ * (Y z zz - Y z t) < r := by
  have hall : ∀ i, ∀ᶠ zz in 𝓝[>] t,
      (zz - t)⁻¹ * ((‖(z zz).H i‖ + ‖(z zz).V i‖) - (‖(z t).H i‖ + ‖(z t).V i‖)) < r := by
    intro i
    exact eventually_slope_sum_lt_on G lam gamma0 gamma1 zeta u t0 T z i umax hlam hgamma0 hgamma1
      t ht (hu i) (hzV i) (hvolterra i) (hd i) r (lt_of_le_of_lt (by linarith [le_Y z t i]) hr)
  have hcomb : ∀ᶠ zz in 𝓝[>] t, ∀ i, (zz - t)⁻¹ *
      ((‖(z zz).H i‖ + ‖(z zz).V i‖) - (‖(z t).H i‖ + ‖(z t).V i‖)) < r :=
    Filter.eventually_all.mpr hall
  have hpos : ∀ᶠ zz in 𝓝[>] t, t < zz := eventually_mem_nhdsWithin
  filter_upwards [hcomb, hpos] with zz hzzall hzzt
  have hzzt' : (0 : ℝ) < zz - t := sub_pos.mpr hzzt
  have hbound : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      ‖(z zz).H i‖ + ‖(z zz).V i‖ < Y z t + r * (zz - t) := by
    intro i _
    have h1 := hzzall i
    rw [inv_mul_eq_div, div_lt_iff₀ hzzt'] at h1
    linarith [le_Y z t i]
  have hYzz : Y z zz < Y z t + r * (zz - t) := by
    show Finset.univ.sup' finUniv_nonempty (fun i => ‖(z zz).H i‖ + ‖(z zz).V i‖)
      < Y z t + r * (zz - t)
    exact (Finset.sup'_lt_iff finUniv_nonempty).2 hbound
  rw [inv_mul_eq_div, div_lt_iff₀ hzzt']
  linarith [hYzz]

/-! ## B1b-iii (étape 4) : `deriv_Y_le` adapté à l'horizon fini -/

/-- Version à domaine restreint de `deriv_Y_le` (`MaxEnergyAndPressure.lean`) : même schéma de
preuve (cas `DifferentiableAt`/pas, puis passage à la limite via `le_of_tendsto_frequently_le`),
seule `eventually_slope_Y_lt` étant remplacée par `eventually_slope_Y_lt_on` (`t∈Ico t0 T`). Le
reste de la preuve — `tendsto_slope_of_hasDerivWithinAt`, `deriv_zero_of_not_differentiableAt`,
`Y_nonneg` — ne dépend d'aucune équation de Volterra et reste inchangé. -/
theorem deriv_Y_le_on [NeZero N] (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t0 T : ℝ) (z : ℝ → ContinuousState N d)
    (umax : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (t : ℝ) (ht : t ∈ Ico t0 T) (hu : ∀ i, ‖u t i‖ ≤ umax)
    (hzV : ∀ i, ContinuousOn (fun s => (z s).V i) (Icc t0 T))
    (hvolterra : ∀ i, ∀ s ∈ Icc t0 T, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hd : ∀ i, HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t) :
    deriv (fun s => Y z s) t ≤ Y z t + (|zeta| * Real.sqrt d + umax) := by
  by_cases hdiff : DifferentiableAt ℝ (fun s => Y z s) t
  · set D := deriv (fun s => Y z s) t with hDdef
    have hDwithin : HasDerivWithinAt (fun s => Y z s) D (Ici t) t :=
      hdiff.hasDerivAt.hasDerivWithinAt
    have htendsto := tendsto_slope_of_hasDerivWithinAt hDwithin
    apply le_of_forall_sub_le
    intro eps heps
    have hev := eventually_slope_Y_lt_on G lam gamma0 gamma1 zeta u t0 T z umax hlam hgamma0
      hgamma1 t ht hu hzV hvolterra hd (Y z t + (|zeta| * Real.sqrt d + umax) + eps) (by linarith)
    have hDle := le_of_tendsto_frequently_le htendsto (hev.frequently.mono fun x hx => hx.le)
    linarith
  · rw [deriv_zero_of_not_differentiableAt hdiff]
    have h1 := Y_nonneg z t
    have h2 : (0 : ℝ) ≤ |zeta| * Real.sqrt d := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have h3 : (0 : ℝ) ≤ umax :=
      le_trans (norm_nonneg _) (hu (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N))
    linarith

/-! ## B1b-iii (étape 5, dernière) : `gronwall_Y_on_finite_horizon`

Assemble `absolutelyContinuousOnInterval_Y_of_volterraOn` (B1b-ii) et `deriv_Y_le_on` (étape 4,
INCHANGÉE, toujours ponctuelle) pour rebrancher `gronwall_Y_forall` (`MaxEnergyAndPressure.lean`,
INCHANGÉE) sur un horizon fini `[t0,T]`.

`hdV` est pris PRESQUE PARTOUT sur `Ico t0 T`, et non partout : dans le cadre de Carathéodory
(`u` seulement mesurable), rien ne garantit que `t ↦ F_A_V(...,t,z t,i)` soit continue en un `t`
particulier, donc rien ne garantit de dérivée à droite ponctuelle en TOUT `t` — seulement p.p.
(c'est exactement ce que fournit `exists_local_flowSegment_solution_F_A_bundle`). Exiger `hdV`
partout aurait été une sur-spécification : `gronwall_Y_forall` ne consomme de toute façon `hDini`
que sous forme p.p., donc rien n'est perdu à affaiblir `hdV` à sa source la plus basse (constat de
Benoît). Deux étapes de filtres `ae` (suggestion de Benoît, pour rester au plus près de ce que
mathlib sait faire directement) : `{T}` est négligeable donc `t≠T` p.p.
(`MeasureTheory.ae_iff`+`measure_singleton`) ; `hdV` (p.p. sur `Ico t0 T`) est transporté en
`t∈Ico t0 T → ...` p.p. sur `volume` via `ae_restrict_iff'` ; les deux faits p.p. sont combinés en
un seul `filter_upwards`, d'où `t∈Icc t0 T → borne` p.p., puis transfert à
`volume.restrict (Icc t0 T)` via `ae_restrict_iff'`. La continuité globale de `Y` (`hzY`) est
prise en hypothèse externe plutôt que reconstruite via Volterra : elle découle gratuitement de
`Continuous γ` (fourni par `glue`, B1a) composé avec les projections `H_i`/`V_i`, sans passer par
`continuous_Y`/`continuous_H_of_volterra` (globales). -/
theorem gronwall_Y_on_finite_horizon [NeZero N] (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t0 T : ℝ) (z : ℝ → ContinuousState N d) (hT : t0 ≤ T)
    (umax : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (hu : ∀ t i, ‖u t i‖ ≤ umax)
    (hzY : Continuous (fun s => Y z s))
    (hzV : ∀ i, Continuous (fun s => (z s).V i))
    (hvolterraH : ∀ i, ∀ s ∈ Icc t0 T, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hvolterraV : ∀ i, ∀ s ∈ Icc t0 T, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ i, ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (M : ℝ≥0)
    (hMH : ∀ i, ∀ s ∈ Icc t0 T, ‖(z s).V i‖ ≤ (M : ℝ))
    (hMV : ∀ i, ∀ s ∈ Icc t0 T, ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ))
    (hdV : ∀ᵐ t ∂volume.restrict (Ico t0 T), ∀ i, HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t) :
    ∀ t ∈ Icc t0 T, Y z t
      ≤ (Y z t0 + (|zeta| * Real.sqrt d + umax)) * Real.exp (t - t0)
        - (|zeta| * Real.sqrt d + umax) := by
  set B : ℝ := |zeta| * Real.sqrt d + umax with hBdef
  have hAC : AbsolutelyContinuousOnInterval (fun s => Y z s) t0 T := by
    have hvH : ∀ i, ∀ s ∈ Set.uIcc t0 T, (z s).H i
        = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i := by
      rw [Set.uIcc_of_le hT]; exact hvolterraH
    have hvV : ∀ i, ∀ s ∈ Set.uIcc t0 T, (z s).V i
        = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i := by
      rw [Set.uIcc_of_le hT]; exact hvolterraV
    have hMH' : ∀ i, ∀ s ∈ Set.uIcc t0 T, ‖(z s).V i‖ ≤ (M : ℝ) := by
      rw [Set.uIcc_of_le hT]; exact hMH
    have hMV' : ∀ i, ∀ s ∈ Set.uIcc t0 T,
        ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ) := by
      rw [Set.uIcc_of_le hT]; exact hMV
    exact absolutelyContinuousOnInterval_Y_of_volterraOn G lam gamma0 gamma1 zeta u z t0 hzV t0 T
      hvH hvV hintV M hMH' hMV'
  have hDini : ∀ᵐ t ∂volume.restrict (Icc t0 T), deriv (fun s => Y z s) t ≤ Y z t + B := by
    have hTnull : (volume : Measure ℝ) {T} = 0 := measure_singleton T
    have haeT : ∀ᵐ t ∂volume, t ≠ T := by
      rw [MeasureTheory.ae_iff]
      simpa using hTnull
    have hdV' : ∀ᵐ t ∂volume, t ∈ Ico t0 T → ∀ i, HasDerivWithinAt (fun s => (z s).V i)
        (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t := by
      rwa [MeasureTheory.ae_restrict_iff' measurableSet_Ico] at hdV
    have hall : ∀ᵐ t ∂volume, t ∈ Icc t0 T → deriv (fun s => Y z s) t ≤ Y z t + B := by
      filter_upwards [haeT, hdV'] with t htne hdVt hmem
      exact deriv_Y_le_on G lam gamma0 gamma1 zeta u t0 T z umax hlam hgamma0 hgamma1 t
        ⟨hmem.1, lt_of_le_of_ne hmem.2 htne⟩ (fun i => hu t i) (fun i => (hzV i).continuousOn)
        hvolterraH (fun i => hdVt ⟨hmem.1, lt_of_le_of_ne hmem.2 htne⟩ i)
    rwa [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  exact gronwall_Y_forall z t0 T B hT hAC hzY hDini

/-! ## B1b-iii (fin) : `P_eq_variationOfConstants_on`, `abs_P_le_max_on`,
`exists_norm_stateVec_le_uniform_on`

`exists_norm_stateVec_le_uniform` (`NonZenoAndBounds.lean`, l.789) est DÉJÀ exactement
l'assemblage de `R_max` visé : sous forme existentielle `∃R, ∀t∈[t0,T], ‖z(t)‖≤R` — `R` fixé UNE
FOIS, indépendant de `t`, dépendant seulement de `t0,T,x0` et des paramètres du modèle — il combine
la borne de Grönwall sur `Y` (`H`,`V`), `norm_tau_le_max` (`τ`) et `abs_P_le_max` (`P`). Il ne
manque que sa version à domaine restreint. Contrairement à `τ`, `P` n'a besoin d'AUCUNE nouvelle
dérivée-within : `hasDerivWithinAt_P_of_volterra_on` (`MaxEnergyAndPressure.lean`, le gabarit
d'origine de toute cette section) existe déjà. -/

/-- Variante LOCALE de `P_eq_variationOfConstants` (`MaxEnergyAndPressure.lean`) : même
construction que `tau_eq_variationOfConstants_on`, en arithmétique réelle scalaire, utilisant
`hasDerivWithinAt_P_of_volterra_on` (déjà existante) au lieu de `hasDerivAt_P_of_volterra`. -/
theorem P_eq_variationOfConstants_on (kappa1 kappa2 kappa3 : ℝ)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 t : ℝ) (ht : t0 ≤ t)
    (hzH : ContinuousOn (fun s => (z s).H i) (Icc t0 t))
    (hzV : ContinuousOn (fun s => (z s).V i) (Icc t0 t))
    (hzP : ContinuousOn (fun s => (z s).P i) (Icc t0 t))
    (hvolterra : ∀ s ∈ Icc t0 t, (z s).P i
      = (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i) :
    (z t).P i
      = Real.exp (-kappa3 * (t - t0)) * (z t0).P i
        + ∫ s in t0..t,
            Real.exp (-kappa3 * (t - s)) * (kappa1 * ‖(z s).H i‖ + kappa2 * ‖(z s).V i‖) := by
  set p : ℝ → ℝ := fun r => (z r).P i with hpdef
  set g : ℝ → ℝ := fun r => kappa1 * ‖(z r).H i‖ + kappa2 * ‖(z r).V i‖ with hgdef
  have hpderiv : ∀ r ∈ Icc t0 t, HasDerivWithinAt p (g r - kappa3 * p r) (Icc t0 t) r := by
    intro r hr
    have hd := hasDerivWithinAt_P_of_volterra_on kappa1 kappa2 kappa3 z i t0 t hzH hzV hzP
      hvolterra r hr
    have heq : F_A_P kappa1 kappa2 kappa3 (z r) i = g r - kappa3 * p r := rfl
    rwa [heq] at hd
  have hpcont : ContinuousOn p (Icc t0 t) := hzP
  have hgcont : ContinuousOn g (Icc t0 t) := by
    show ContinuousOn (fun r => kappa1 * ‖(z r).H i‖ + kappa2 * ‖(z r).V i‖) (Icc t0 t)
    exact (hzH.norm.const_mul kappa1).add (hzV.norm.const_mul kappa2)
  set w : ℝ → ℝ := fun r => Real.exp (kappa3 * r) * p r with hwdef
  have hwderivOn : ∀ r ∈ Icc t0 t,
      HasDerivWithinAt w (Real.exp (kappa3 * r) * g r) (Icc t0 t) r := by
    intro r hr
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (kappa3 * r))
        (Real.exp (kappa3 * r) * kappa3) r := by
      have h1 : HasDerivAt (fun r : ℝ => kappa3 * r) kappa3 r := by
        simpa using (hasDerivAt_id r).const_mul kappa3
      exact h1.exp
    have hprod := hexp.hasDerivWithinAt.mul (hpderiv r hr)
    have hval : Real.exp (kappa3 * r) * kappa3 * p r + Real.exp (kappa3 * r) * (g r - kappa3 * p r)
        = Real.exp (kappa3 * r) * g r := by ring
    rwa [hval] at hprod
  have hexpcont : Continuous (fun r : ℝ => Real.exp (kappa3 * r)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hwcont : ContinuousOn w (Icc t0 t) := hexpcont.continuousOn.mul hpcont
  have hgintCont : ContinuousOn (fun r => Real.exp (kappa3 * r) * g r) (Icc t0 t) :=
    hexpcont.continuousOn.mul hgcont
  have hgint : IntervalIntegrable (fun r => Real.exp (kappa3 * r) * g r) volume t0 t := by
    have h : ContinuousOn (fun r => Real.exp (kappa3 * r) * g r) (Set.uIcc t0 t) := by
      rw [Set.uIcc_of_le ht]; exact hgintCont
    exact h.intervalIntegrable
  have hderivOpen : ∀ x ∈ Ioo t0 t, HasDerivAt w (Real.exp (kappa3 * x) * g x) x := by
    intro x hx
    have hxIcc : x ∈ Icc t0 t := Ioo_subset_Icc_self hx
    have hnhds : Icc t0 t ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self
    exact (hwderivOn x hxIcc).hasDerivAt hnhds
  have hFTC : (∫ r in t0..t, Real.exp (kappa3 * r) * g r) = w t - w t0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hwcont hderivOpen hgint
  have hwt : w t = Real.exp (kappa3 * t) * p t := rfl
  have hwt0 : w t0 = Real.exp (kappa3 * t0) * p t0 := rfl
  rw [hwt, hwt0] at hFTC
  have hkey : Real.exp (kappa3 * t) * p t
      = Real.exp (kappa3 * t0) * p t0 + ∫ r in t0..t, Real.exp (kappa3 * r) * g r := by
    rw [hFTC]; ring
  have heq_pt : p t
      = Real.exp (-(kappa3 * t)) * (Real.exp (kappa3 * t0) * p t0
          + ∫ r in t0..t, Real.exp (kappa3 * r) * g r) := by
    have hcancel : Real.exp (-(kappa3 * t)) * (Real.exp (kappa3 * t) * p t) = p t := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    rw [← hcancel, hkey]
  show p t = Real.exp (-kappa3 * (t - t0)) * p t0
      + ∫ s in t0..t, Real.exp (-kappa3 * (t - s)) * g s
  rw [heq_pt, mul_add, ← mul_assoc, ← Real.exp_add]
  have he1 : -(kappa3 * t) + kappa3 * t0 = -kappa3 * (t - t0) := by ring
  rw [he1]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  show Real.exp (-(kappa3 * t)) * (Real.exp (kappa3 * r) * g r)
      = Real.exp (-kappa3 * (t - r)) * g r
  have he2 : Real.exp (-(kappa3 * t)) * Real.exp (kappa3 * r) = Real.exp (-kappa3 * (t - r)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← mul_assoc, he2]

/-- Version à domaine restreint de `abs_P_le_max` (`NonZenoAndBounds.lean`) : pont mince vers
`abs_le_max_of_variationOfConstants` (`NonZenoAndBounds.lean`, inchangée), qui ne prend elle aussi
qu'une égalité PONCTUELLE en hypothèse. -/
theorem abs_P_le_max_on (kappa1 kappa2 kappa3 : ℝ) (hkappa3 : 0 < kappa3) (hkappa1 : 0 ≤ kappa1)
    (hkappa2 : 0 ≤ kappa2) (z : ℝ → ContinuousState N d) (i : Fin N) (t0 t : ℝ) (ht : t0 ≤ t)
    (R : ℝ) (hR : ∀ s ∈ Icc t0 t, ‖(z s).H i‖ ≤ R ∧ ‖(z s).V i‖ ≤ R)
    (hzH : ContinuousOn (fun s => (z s).H i) (Icc t0 t))
    (hzV : ContinuousOn (fun s => (z s).V i) (Icc t0 t))
    (hzP : ContinuousOn (fun s => (z s).P i) (Icc t0 t))
    (hvolterra : ∀ s ∈ Icc t0 t, (z s).P i
      = (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i) :
    |(z t).P i| ≤ max |(z t0).P i| ((kappa1 + kappa2) * R / kappa3) := by
  have hrep := P_eq_variationOfConstants_on kappa1 kappa2 kappa3 z i t0 t ht hzH hzV hzP hvolterra
  have ht0mem : t0 ∈ Icc t0 t := ⟨le_refl t0, ht⟩
  have hC : 0 ≤ (kappa1 + kappa2) * R := by
    have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hR t0 ht0mem).1
    have hsum : 0 ≤ kappa1 + kappa2 := by linarith
    exact mul_nonneg hsum hR0
  have hg : ∀ s ∈ Icc t0 t,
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

/-- Copie privée de `norm_stateVec_le_of_components` (`NonZenoAndBounds.lean`, `private` — donc
inaccessible ici), verbatim : reconstruit une borne sur `‖w‖` à partir de bornes par composante
(`Prod.norm_def` + `pi_norm_le_iff_of_nonneg`, la même recette que `norm_F_A_bundle_le`). -/
private theorem norm_stateVec_le_of_components_aux (w : StateVec N d) (R : ℝ) (hR : 0 ≤ R)
    (hH : ∀ i, ‖w.1 i‖ ≤ R) (hV : ∀ i, ‖w.2.1 i‖ ≤ R) (hτ : ∀ i, ‖w.2.2.1 i‖ ≤ R)
    (hP : ∀ i, |w.2.2.2 i| ≤ R) :
    ‖w‖ ≤ R := by
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hR).2 hH)
    (max_le ((pi_norm_le_iff_of_nonneg hR).2 hV)
      (max_le ((pi_norm_le_iff_of_nonneg hR).2 hτ)
        ((pi_norm_le_iff_of_nonneg hR).2 (fun i => by rw [Real.norm_eq_abs]; exact hP i))))

/-! ## B1b-iii (statut final) : `R_max_on` comme certificat quantitatif de non-explosion

Suite à la remarque de Benoît : le rayon `RT`, jusqu'ici caché dans l'existentiel de
`exists_norm_stateVec_le_uniform_on`, est en réalité un objet intermédiaire nécessaire à B1b-iv —
il faut pouvoir comparer le rayon associé à deux horizons différents (`t_k` pour le préfixe déjà
construit à l'étape `k` de la récurrence, `T` pour l'horizon final visé). On le sort donc en
définition publique `R_max_on` (et ses trois morceaux `R_Y_on`,`R_tau_on`,`R_P_on`), avec EXACTEMENT
les mêmes formules que celles jusqu'ici internes à la preuve de `exists_norm_stateVec_le_uniform_on`
— ce dernier devient un corollaire trivial de `norm_stateVec_le_R_max_on`, qui reprend son ancien
corps de preuve. Rien n'est jeté de ce qui est déjà confirmé : seule la forme d'exposition
change. -/

/-- Morceau `Y`/Grönwall de `R_max_on` : reprend exactement la formule jusqu'ici interne à
`exists_norm_stateVec_le_uniform_on` (`RY := (Y z t0 + B) * exp(T-t0) - B`), mais purement comme
fonction de l'état initial `x0` (via `Y (fun _ => x0) t0`, qui coïncide par `rfl` — pure
bêta-réduction — avec `Y z t0` lorsque `z t0 = x0`) : aucune trajectoire `z` n'est nécessaire pour
ÉNONCER la borne, seulement pour la JUSTIFIER (`norm_stateVec_le_R_max_on` ci-dessous). Croissant en
`T` (`R_Y_on_mono`). -/
noncomputable def R_Y_on [NeZero N] (zeta umax : ℝ) (t0 T : ℝ) (x0 : ContinuousState N d) : ℝ :=
  (Y (fun _ => x0) t0 + (|zeta| * Real.sqrt d + umax)) * Real.exp (T - t0)
    - (|zeta| * Real.sqrt d + umax)

/-- Morceau `τ` de `R_max_on` : reprend `Rtau`. INDÉPENDANT de l'horizon `T` (l'observation
initiale de Benoît sur `C_τ`) — d'où l'absence de paramètre `T` dans sa signature. -/
noncomputable def R_tau_on [NeZero N] (alpha beta : ℝ) (x0 : ContinuousState N d) : ℝ :=
  Finset.univ.sup' finUniv_nonempty (fun i => max ‖x0.tau i‖ (alpha * Real.sqrt d / beta))

/-- Morceau `P` de `R_max_on` : reprend `RP`, construit sur `R_Y_on`. Croissant en `T` via
`R_Y_on_mono` (`R_P_on_mono`). -/
noncomputable def R_P_on [NeZero N] (kappa1 kappa2 kappa3 zeta umax : ℝ) (t0 T : ℝ)
    (x0 : ContinuousState N d) : ℝ :=
  Finset.univ.sup' finUniv_nonempty
    (fun i => max |x0.P i| ((kappa1 + kappa2) * R_Y_on zeta umax t0 T x0 / kappa3))

/-- **`R_max` comme définition publique** (B1b-iii, forme finale) : certificat quantitatif de
non-explosion sur `[t0,T]`, dépendant uniquement de `t0`,`T`, de l'état initial `x0` et des
paramètres du modèle — jamais d'une trajectoire. C'est la pièce dont B1b-iv a besoin : fixer une
fois pour toutes `R := R_max_on t0 T x0 params`, puis `Δ_T := stepSize(R) > 0`, valable pour tout
préfixe `t_k ≤ T` grâce à `R_max_on_mono`. -/
noncomputable def R_max_on [NeZero N] (alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (t0 T : ℝ)
    (x0 : ContinuousState N d) : ℝ :=
  max (R_Y_on zeta umax t0 T x0)
    (max (R_tau_on alpha beta x0) (R_P_on kappa1 kappa2 kappa3 zeta umax t0 T x0))

/-- `R_Y_on` est croissant en l'horizon `T` (`Y0+B≥0` et `exp` croissante). -/
theorem R_Y_on_mono [NeZero N] (zeta umax t0 T1 T2 : ℝ) (humax : 0 ≤ umax) (hT12 : T1 ≤ T2)
    (x0 : ContinuousState N d) :
    R_Y_on zeta umax t0 T1 x0 ≤ R_Y_on zeta umax t0 T2 x0 := by
  show (Y (fun _ => x0) t0 + (|zeta| * Real.sqrt d + umax)) * Real.exp (T1 - t0)
        - (|zeta| * Real.sqrt d + umax)
      ≤ (Y (fun _ => x0) t0 + (|zeta| * Real.sqrt d + umax)) * Real.exp (T2 - t0)
        - (|zeta| * Real.sqrt d + umax)
  have hY0nn : 0 ≤ Y (fun _ => x0) t0 := Y_nonneg (fun _ => x0) t0
  have hBnn : 0 ≤ |zeta| * Real.sqrt d + umax :=
    add_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) humax
  have hcoef : 0 ≤ Y (fun _ => x0) t0 + (|zeta| * Real.sqrt d + umax) := by linarith
  have hexp : Real.exp (T1 - t0) ≤ Real.exp (T2 - t0) := Real.exp_le_exp.mpr (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hexp hcoef
  linarith [h1]

/-- `R_P_on` est croissant en l'horizon `T`, via `R_Y_on_mono`. -/
theorem R_P_on_mono [NeZero N] (kappa1 kappa2 kappa3 zeta umax t0 T1 T2 : ℝ)
    (humax : 0 ≤ umax) (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3)
    (hT12 : T1 ≤ T2) (x0 : ContinuousState N d) :
    R_P_on kappa1 kappa2 kappa3 zeta umax t0 T1 x0
      ≤ R_P_on kappa1 kappa2 kappa3 zeta umax t0 T2 x0 := by
  show Finset.univ.sup' finUniv_nonempty
      (fun i => max |x0.P i| ((kappa1 + kappa2) * R_Y_on zeta umax t0 T1 x0 / kappa3))
    ≤ Finset.univ.sup' finUniv_nonempty
      (fun i => max |x0.P i| ((kappa1 + kappa2) * R_Y_on zeta umax t0 T2 x0 / kappa3))
  refine Finset.sup'_le finUniv_nonempty _ (fun i _ => ?_)
  have hRYmono := R_Y_on_mono zeta umax t0 T1 T2 humax hT12 x0
  have hnum : (kappa1 + kappa2) * R_Y_on zeta umax t0 T1 x0
      ≤ (kappa1 + kappa2) * R_Y_on zeta umax t0 T2 x0 :=
    mul_le_mul_of_nonneg_left hRYmono (by linarith)
  have hinv : (0 : ℝ) ≤ kappa3⁻¹ := le_of_lt (inv_pos.mpr hkappa3)
  have hdiv : (kappa1 + kappa2) * R_Y_on zeta umax t0 T1 x0 / kappa3
      ≤ (kappa1 + kappa2) * R_Y_on zeta umax t0 T2 x0 / kappa3 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hnum hinv
  exact le_trans (max_le_max (le_refl |x0.P i|) hdiv)
    (Finset.le_sup' (fun j => max |x0.P j| ((kappa1 + kappa2) * R_Y_on zeta umax t0 T2 x0 / kappa3))
      (Finset.mem_univ i))

/-- **Monotonie de `R_max_on` en l'horizon** (le chaînon manquant identifié par Benoît) : le
certificat de non-explosion calculé sur un préfixe `t0≤T1` reste valable pour l'horizon final
`T2≥T1`. C'est exactement ce qui permet de fixer `R := R_max_on t0 T x0 params` UNE SEULE FOIS
(avec le `T` final) et de l'utiliser à chaque étape `t_k≤T` de la récurrence B1b-iv, via
`R_max_on t0 t_k x0 params ≤ R_max_on t0 T x0 params = R`. -/
theorem R_max_on_mono [NeZero N] (alpha beta zeta kappa1 kappa2 kappa3 umax t0 T1 T2 : ℝ)
    (humax : 0 ≤ umax) (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3)
    (hT12 : T1 ≤ T2) (x0 : ContinuousState N d) :
    R_max_on alpha beta zeta kappa1 kappa2 kappa3 umax t0 T1 x0
      ≤ R_max_on alpha beta zeta kappa1 kappa2 kappa3 umax t0 T2 x0 := by
  show max (R_Y_on zeta umax t0 T1 x0)
      (max (R_tau_on alpha beta x0) (R_P_on kappa1 kappa2 kappa3 zeta umax t0 T1 x0))
    ≤ max (R_Y_on zeta umax t0 T2 x0)
      (max (R_tau_on alpha beta x0) (R_P_on kappa1 kappa2 kappa3 zeta umax t0 T2 x0))
  exact max_le_max (R_Y_on_mono zeta umax t0 T1 T2 humax hT12 x0)
    (max_le_max (le_refl (R_tau_on alpha beta x0))
      (R_P_on_mono kappa1 kappa2 kappa3 zeta umax t0 T1 T2 humax hkappa1 hkappa2 hkappa3 hT12 x0))

/-- `R_max_on` est toujours `≥0`, sans hypothèse sur les paramètres (immédiat : `R_tau_on≥0` déjà,
via `max‖τ_i‖(⋯)≥‖τ_i‖≥0`). -/
theorem R_max_on_nonneg [NeZero N] (alpha beta zeta kappa1 kappa2 kappa3 umax t0 T : ℝ)
    (x0 : ContinuousState N d) :
    0 ≤ R_max_on alpha beta zeta kappa1 kappa2 kappa3 umax t0 T x0 := by
  show (0 : ℝ) ≤ max (R_Y_on zeta umax t0 T x0)
      (max (R_tau_on alpha beta x0) (R_P_on kappa1 kappa2 kappa3 zeta umax t0 T x0))
  have h0 : (0 : ℝ) ≤ R_tau_on alpha beta x0 := by
    show (0 : ℝ) ≤ Finset.univ.sup' finUniv_nonempty
      (fun i => max ‖x0.tau i‖ (alpha * Real.sqrt d / beta))
    have hle : ‖x0.tau (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N)‖
        ≤ Finset.univ.sup' finUniv_nonempty
          (fun i => max ‖x0.tau i‖ (alpha * Real.sqrt d / beta)) :=
      le_trans (le_max_left _ _)
        (Finset.le_sup' (fun i => max ‖x0.tau i‖ (alpha * Real.sqrt d / beta))
          (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N)))
    linarith [norm_nonneg (x0.tau (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N)), hle]
  exact le_trans h0 (le_trans (le_max_left _ _) (le_max_right _ _))

/-- **Assemblage final, version à domaine restreint** (B1b-iii) : reprend EXACTEMENT le corps de
preuve de l'ancienne `exists_norm_stateVec_le_uniform_on`, avec les mêmes quantités locales
`RY`,`Rtau`,`RP` (toujours introduites via `set`), mais conclut désormais en les identifiant à
`R_Y_on`,`R_tau_on`,`R_P_on`,`R_max_on` (chaque identification est un `rfl` — bêta/delta-réduction
pure, aucun contenu mathématique nouveau). -/
theorem norm_stateVec_le_R_max_on [NeZero N] (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ)
    (u : ℝ → Fin N → InternalVec d)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (hbeta : 0 < beta) (halpha : 0 ≤ alpha) (hkappa3 : 0 < kappa3) (hkappa1 : 0 ≤ kappa1)
    (hkappa2 : 0 ≤ kappa2)
    (z : ℝ → ContinuousState N d) (t0 T : ℝ) (hT : t0 ≤ T)
    (hu : ∀ t i, ‖u t i‖ ≤ umax)
    (hzY : Continuous (fun s => Y z s))
    (hzH : ∀ j, Continuous (fun s => (z s).H j))
    (hzV : ∀ i, Continuous (fun s => (z s).V i))
    (hztau : ∀ i, Continuous (fun s => (z s).tau i))
    (hzP : ∀ i, Continuous (fun s => (z s).P i))
    (hvolterraH : ∀ i, ∀ s ∈ Icc t0 T, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hvolterraV : ∀ i, ∀ s ∈ Icc t0 T, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ i, ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (hvolterra_tau : ∀ i, ∀ s ∈ Icc t0 T, (z s).tau i
      = (z t0).tau i + ∫ w in t0..s, F_A_tau G alpha beta (z w) i)
    (hvolterra_P : ∀ i, ∀ s ∈ Icc t0 T, (z s).P i
      = (z t0).P i + ∫ w in t0..s, F_A_P kappa1 kappa2 kappa3 (z w) i)
    (M : ℝ≥0)
    (hMH : ∀ i, ∀ s ∈ Icc t0 T, ‖(z s).V i‖ ≤ (M : ℝ))
    (hMV : ∀ i, ∀ s ∈ Icc t0 T, ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ))
    (hdV : ∀ᵐ t ∂volume.restrict (Ico t0 T), ∀ i, HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t) :
    ∀ t ∈ Icc t0 T, ‖continuousStateToStateVec (z t)‖
      ≤ R_max_on alpha beta zeta kappa1 kappa2 kappa3 umax t0 T (z t0) := by
  have hRYbound_full := gronwall_Y_on_finite_horizon G lam gamma0 gamma1 zeta u t0 T z hT umax
    hlam hgamma0 hgamma1 hu hzY hzV hvolterraH hvolterraV hintV M hMH hMV hdV
  set B : ℝ := |zeta| * Real.sqrt d + umax with hBdef
  have hYt0nn : 0 ≤ Y z t0 := Y_nonneg z t0
  have hB : 0 ≤ B := by
    have h1 : (0 : ℝ) ≤ |zeta| * Real.sqrt d := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have h2 : (0 : ℝ) ≤ umax :=
      le_trans (norm_nonneg _) (hu t0 (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N))
    rw [hBdef]; linarith
  have hcoef : 0 ≤ Y z t0 + B := by linarith
  set RY : ℝ := (Y z t0 + B) * Real.exp (T - t0) - B with hRYdef
  have hRYeq : RY = R_Y_on zeta umax t0 T (z t0) := by rw [hRYdef, hBdef]; rfl
  have hRYbound : ∀ s ∈ Icc t0 T, Y z s ≤ RY := by
    intro s hs
    have h1 := hRYbound_full s hs
    have h2 : Real.exp (s - t0) ≤ Real.exp (T - t0) := Real.exp_le_exp.mpr (by linarith [hs.2])
    have h3 : (Y z t0 + B) * Real.exp (s - t0) ≤ (Y z t0 + B) * Real.exp (T - t0) :=
      mul_le_mul_of_nonneg_left h2 hcoef
    rw [hRYdef]; linarith [h1, h3]
  have hHVbound : ∀ i, ∀ s ∈ Icc t0 T, ‖(z s).H i‖ ≤ RY ∧ ‖(z s).V i‖ ≤ RY := by
    intro i s hs
    have hle := le_Y z s i
    have hYs := hRYbound s hs
    have hHnn : (0 : ℝ) ≤ ‖(z s).H i‖ := norm_nonneg _
    have hVnn : (0 : ℝ) ≤ ‖(z s).V i‖ := norm_nonneg _
    exact ⟨by linarith, by linarith⟩
  set Rtau : ℝ := Finset.univ.sup' finUniv_nonempty
    (fun i => max ‖(z t0).tau i‖ (alpha * Real.sqrt d / beta)) with hRtaudef
  have hRtaueq : Rtau = R_tau_on alpha beta (z t0) := by rw [hRtaudef]; rfl
  set RP : ℝ := Finset.univ.sup' finUniv_nonempty
    (fun i => max |(z t0).P i| ((kappa1 + kappa2) * RY / kappa3)) with hRPdef
  have hRPeq : RP = R_P_on kappa1 kappa2 kappa3 zeta umax t0 T (z t0) := by
    rw [hRPdef, hRYeq]; rfl
  have hRmaxeq : max RY (max Rtau RP)
      = R_max_on alpha beta zeta kappa1 kappa2 kappa3 umax t0 T (z t0) := by
    rw [hRYeq, hRtaueq, hRPeq]; rfl
  have hRY_le : RY ≤ max RY (max Rtau RP) := le_max_left RY (max Rtau RP)
  have hRtau_le : Rtau ≤ max RY (max Rtau RP) :=
    le_trans (le_max_left Rtau RP) (le_max_right RY (max Rtau RP))
  have hRP_le : RP ≤ max RY (max Rtau RP) :=
    le_trans (le_max_right Rtau RP) (le_max_right RY (max Rtau RP))
  intro t ht
  rw [← hRmaxeq]
  apply norm_stateVec_le_of_components_aux (continuousStateToStateVec (z t)) (max RY (max Rtau RP))
    (by rw [hRmaxeq]; exact R_max_on_nonneg alpha beta zeta kappa1 kappa2 kappa3 umax t0 T (z t0))
  · intro i
    show ‖(z t).H i‖ ≤ max RY (max Rtau RP)
    exact le_trans (hHVbound i t ht).1 hRY_le
  · intro i
    show ‖(z t).V i‖ ≤ max RY (max Rtau RP)
    exact le_trans (hHVbound i t ht).2 hRY_le
  · intro i
    show ‖(z t).tau i‖ ≤ max RY (max Rtau RP)
    have hsub : Icc t0 t ⊆ Icc t0 T := Set.Icc_subset_Icc_right ht.2
    have h1 := norm_tau_le_max_on G alpha beta hbeta halpha z i t0 t ht.1
      (fun j => (hzH j).continuousOn) (hztau i).continuousOn
      (fun s hs => hvolterra_tau i s (hsub hs))
    have h2 : ‖(z t0).tau i‖ ⊔ alpha * Real.sqrt d / beta ≤ Rtau :=
      Finset.le_sup' (fun i => max ‖(z t0).tau i‖ (alpha * Real.sqrt d / beta))
        (Finset.mem_univ i)
    exact le_trans h1 (le_trans h2 hRtau_le)
  · intro i
    show |(z t).P i| ≤ max RY (max Rtau RP)
    have hsub : Icc t0 t ⊆ Icc t0 T := Set.Icc_subset_Icc_right ht.2
    have hRsub : ∀ s ∈ Icc t0 t, ‖(z s).H i‖ ≤ RY ∧ ‖(z s).V i‖ ≤ RY := by
      intro s hs
      exact hHVbound i s (hsub hs)
    have h1 := abs_P_le_max_on kappa1 kappa2 kappa3 hkappa3 hkappa1 hkappa2 z i t0 t ht.1 RY
      hRsub (hzH i).continuousOn (hzV i).continuousOn (hzP i).continuousOn
      (fun s hs => hvolterra_P i s (hsub hs))
    have h2 : |(z t0).P i| ⊔ (kappa1 + kappa2) * RY / kappa3 ≤ RP :=
      Finset.le_sup' (fun i => max |(z t0).P i| ((kappa1 + kappa2) * RY / kappa3))
        (Finset.mem_univ i)
    exact le_trans h1 (le_trans h2 hRP_le)

/-- Enveloppe existentielle de compatibilité (ancienne forme de `norm_stateVec_le_R_max_on`) :
conservée pour ne rien casser en aval, mais `R_max_on`/`norm_stateVec_le_R_max_on` sont désormais
la forme de référence pour B1b-iv. -/
theorem exists_norm_stateVec_le_uniform_on [NeZero N] (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ)
    (u : ℝ → Fin N → InternalVec d)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (hbeta : 0 < beta) (halpha : 0 ≤ alpha) (hkappa3 : 0 < kappa3) (hkappa1 : 0 ≤ kappa1)
    (hkappa2 : 0 ≤ kappa2)
    (z : ℝ → ContinuousState N d) (t0 T : ℝ) (hT : t0 ≤ T)
    (hu : ∀ t i, ‖u t i‖ ≤ umax)
    (hzY : Continuous (fun s => Y z s))
    (hzH : ∀ j, Continuous (fun s => (z s).H j))
    (hzV : ∀ i, Continuous (fun s => (z s).V i))
    (hztau : ∀ i, Continuous (fun s => (z s).tau i))
    (hzP : ∀ i, Continuous (fun s => (z s).P i))
    (hvolterraH : ∀ i, ∀ s ∈ Icc t0 T, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hvolterraV : ∀ i, ∀ s ∈ Icc t0 T, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ i, ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (hvolterra_tau : ∀ i, ∀ s ∈ Icc t0 T, (z s).tau i
      = (z t0).tau i + ∫ w in t0..s, F_A_tau G alpha beta (z w) i)
    (hvolterra_P : ∀ i, ∀ s ∈ Icc t0 T, (z s).P i
      = (z t0).P i + ∫ w in t0..s, F_A_P kappa1 kappa2 kappa3 (z w) i)
    (M : ℝ≥0)
    (hMH : ∀ i, ∀ s ∈ Icc t0 T, ‖(z s).V i‖ ≤ (M : ℝ))
    (hMV : ∀ i, ∀ s ∈ Icc t0 T, ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ))
    (hdV : ∀ᵐ t ∂volume.restrict (Ico t0 T), ∀ i, HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc t0 T, ‖continuousStateToStateVec (z t)‖ ≤ R :=
  ⟨R_max_on alpha beta zeta kappa1 kappa2 kappa3 umax t0 T (z t0),
    R_max_on_nonneg alpha beta zeta kappa1 kappa2 kappa3 umax t0 T (z t0),
    norm_stateVec_le_R_max_on G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u
      hlam hgamma0 hgamma1 hbeta halpha hkappa3 hkappa1 hkappa2 z t0 T hT hu hzY hzH hzV hztau hzP
      hvolterraH hvolterraV hintV hvolterra_tau hvolterra_P M hMH hMV hdV⟩

/-! ## B1b-iv, étape 0 : le pont bundle → composantes

`exists_local_caratheodorySolutionOn_F_A_bundle` (B1b-i) et `IsCaratheodorySolutionOn.glue` (B1a)
travaillent au niveau du BUNDLE (`γ:ℝ→StateVec N d`) ; `norm_stateVec_le_R_max_on`,
`norm_tau_le_max_on`, `abs_P_le_max_on` etc. exigent les équations de Volterra et bornes composante
par composante (`H`,`V`,`τ`,`P` séparés, au niveau `ContinuousState`). Le pont existe déjà pour
`H`,`V`,`P` (`volterra_H_of_bundle`, `volterra_V_of_bundle`, `volterra_P_of_bundle`,
`continuousOn_H_of_bundle`, `continuousOn_V_of_bundle`, `continuousOn_P_of_bundle`,
`NonZenoAndBounds.lean`, construits pour l'ancien `exists_local_flowSegment_solution_F_A_bundle`) ;
il ne manque que l'analogue pour `τ`, construit ci-dessous à l'identique. -/

/-- L'application linéaire continue `w ↦ w.2.2.1 i` (bloc `τ`, puis évaluation ponctuelle en `i`) :
copie exacte du schéma `evalV`/`evalP` (`NonZenoAndBounds.lean`, `private` donc inaccessibles ici),
un `snd` de plus que `evalV` car `τ` est niché un cran plus profond. -/
private def evalTau (i : Fin N) : StateVec N d →L[ℝ] InternalVec d :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- **Équation de Volterra pour `τ_i`, par projection de celle du bundle.** Analogue à
`volterra_V_of_bundle`/`volterra_P_of_bundle` (`NonZenoAndBounds.lean`), même restriction à un
domaine `dom` explicite. -/
theorem volterra_tau_of_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (γ : ℝ → StateVec N d) (t0 : ℝ) (i : Fin N) (dom : Set ℝ)
    (hbundle : ∀ s ∈ dom, γ s = γ t0 + ∫ r in t0..s,
      F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r))
    (hint : ∀ s ∈ dom, IntervalIntegrable
      (fun r => F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r))
      volume t0 s)
    (s : ℝ) (hs : s ∈ dom) :
    (stateVecToContinuousState (γ s)).tau i
      = (stateVecToContinuousState (γ t0)).tau i
        + ∫ r in t0..s, F_A_tau G alpha beta (stateVecToContinuousState (γ r)) i := by
  have key := congrArg (evalTau i) (hbundle s hs)
  rw [map_add, ← (evalTau i).intervalIntegral_comp_comm (hint s hs)] at key
  exact key

/-- Continuité de `τ_i` le long de `γ`, par projection : analogue à `continuousOn_V_of_bundle`. -/
theorem continuousOn_tau_of_bundle (γ : ℝ → StateVec N d) (s : Set ℝ) (i : Fin N)
    (hγ : ContinuousOn γ s) :
    ContinuousOn (fun r => (stateVecToContinuousState (γ r)).tau i) s :=
  (evalTau i).continuous.comp_continuousOn hγ

/-- Copie privée de `norm_stateVec_le` (`VectorFieldBundle.lean`, `private` — donc inaccessible
ici), verbatim : borne chaque composante d'un `StateVec` par sa norme sup globale
(`norm_le_pi_norm` + `norm_fst_le`/`norm_snd_le`, itérés selon la profondeur d'imbrication). -/
private theorem norm_stateVec_le_aux (w : StateVec N d) (i : Fin N) :
    ‖w.1 i‖ ≤ ‖w‖ ∧ ‖w.2.1 i‖ ≤ ‖w‖ ∧ ‖w.2.2.1 i‖ ≤ ‖w‖ ∧ |w.2.2.2 i| ≤ ‖w‖ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (norm_le_pi_norm w.1 i).trans (norm_fst_le w)
  · exact (norm_le_pi_norm w.2.1 i).trans ((norm_fst_le w.2).trans (norm_snd_le w))
  · exact (norm_le_pi_norm w.2.2.1 i).trans
      ((norm_fst_le w.2.2).trans ((norm_snd_le w.2).trans (norm_snd_le w)))
  · rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm w.2.2.2 i).trans
      ((norm_snd_le w.2.2).trans ((norm_snd_le w.2).trans (norm_snd_le w)))

/-- **Micro-lemme de sondage** (Benoît) : dérive l'intégrabilité par intervalle de la composante
`V` le long de `γ` — jusqu'ici toujours prise en hypothèse externe dans ce projet — à partir du
caractère de Carathéodory du bundle complet et d'une borne globale sur celui-ci le long de `γ`.
Schéma : mesurabilité p.p. du bundle le long de `γ` (`IsCaratheodory.comp_continuous`, déjà
utilisée en B1b-i) composée avec la projection CONTINUE `w↦w.2.1 i`
(`Continuous.comp_aestronglyMeasurable`), puis domination par la borne constante `M` (même recette
que `IsCaratheodory.comp_intervalIntegrable`, dont la preuve est reproduite ici littéralement — le
type de `F_A_bundle` ne permettant pas de l'appeler directement sur la version projetée, `domaine
≠ codomaine`). Teste toute la plomberie de projection (`evalV`, coïncidence définitionnelle avec
`F_A_V`) avant l'écriture de la récurrence B1b-iv elle-même. -/
theorem intervalIntegrable_V_of_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (γ : ℝ → StateVec N d)
    (hcar : IsCaratheodory (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u))
    (hγ : Continuous γ) (M : ℝ)
    (hbound : ∀ t : ℝ,
      ‖F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ t)‖ ≤ M) :
    ∀ i : Fin N, ∀ p q : ℝ,
      IntervalIntegrable
        (fun t => F_A_V G lam gamma0 gamma1 zeta u t (stateVecToContinuousState (γ t)) i)
        volume p q := by
  intro i p q
  have hcontProj : Continuous (fun w : StateVec N d => w.2.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hmeas : AEStronglyMeasurable
      (fun t => F_A_V G lam gamma0 gamma1 zeta u t (stateVecToContinuousState (γ t)) i) volume :=
    hcontProj.comp_aestronglyMeasurable (hcar.comp_continuous hγ)
  have hboundV : ∀ t : ℝ,
      ‖F_A_V G lam gamma0 gamma1 zeta u t (stateVecToContinuousState (γ t)) i‖ ≤ M := fun t =>
    le_trans (norm_stateVec_le_aux
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ t)) i).2.1
      (hbound t)
  have hm : IntervalIntegrable (fun _ : ℝ => M) volume p q := intervalIntegrable_const
  rw [intervalIntegrable_iff] at hm ⊢
  exact Integrable.mono' hm hmeas.restrict (Filter.Eventually.of_forall hboundV)

/-! ## B1b-iv, étape 0 (fin) : recollement d'une dérivée-within à travers un `if...then...else`

Dernière brique avant la récurrence : `hdV` (p.p., `gronwall_Y_on_finite_horizon`) exige la forme
`Ici t`, alors que `hγderiv` (B1b-i, sur chaque morceau local) ne fournit que la forme `Icc t0
(t0+Δt)`. Pour `t` strictement à l'intérieur de l'intervalle du morceau (`t < b`, ce qui exclut un
seul point, de mesure nulle), un voisinage à droite de `t` assez petit reste entièrement dans
`Icc a b` : `.mono` y restreint la dérivée, `.congr` y échange la fonction locale contre la
fonction recollée (elles coïncident EXACTEMENT sur ce sous-ensemble, par construction du
`if...then...else`), puis `hasDerivWithinAt_inter` (confirmé par Benoît,
`Mathlib.Analysis.Calculus.Deriv.Basic` : pour `u ∈ 𝓝 x`, `HasDerivWithinAt f f' (s∩u) x ↔
HasDerivWithinAt f f' s x`) remonte de `Ici t ∩ Iio b` à `Ici t` tout entier. Un seul énoncé sert
aux DEUX bords du recollement (`t < tk` côté `γk`, et `t ∈ [tk,tk1)` côté `γ'` — au point `t = tk`
précis, `hcongr`/`hgt` sont satisfaits via `γ' tk = γk tk`, pas via l'appartenance au même
intervalle). -/
theorem hasDerivWithinAt_Ici_of_Icc_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {f' : F} {a b t : ℝ} (ht : t ∈ Ico a b)
    (h : HasDerivWithinAt f f' (Icc a b) t)
    (hcongr : ∀ s ∈ Ici t ∩ Iio b, g s = f s) (hgt : g t = f t) :
    HasDerivWithinAt g f' (Ici t) t := by
  have hnhds : Iio b ∈ 𝓝 t := isOpen_Iio.mem_nhds ht.2
  have hsub : Ici t ∩ Iio b ⊆ Icc a b := fun x hx => ⟨le_trans ht.1 hx.1, le_of_lt hx.2⟩
  have h1 : HasDerivWithinAt f f' (Ici t ∩ Iio b) t := h.mono hsub
  have h2 : HasDerivWithinAt g f' (Ici t ∩ Iio b) t := h1.congr hcongr hgt
  exact (hasDerivWithinAt_inter hnhds).mp h2

/-- **Variante à entrée `Ici` déjà établie** de `hasDerivWithinAt_Ici_of_Icc_congr` : même
technique (`.mono` puis `.congr` sur `Ici t ∩ Iio b`, puis `hasDerivWithinAt_inter` pour remonter à
`Ici t`), mais en partant d'une dérivée-within DÉJÀ sous forme `Ici t` plutôt que `Icc a b` — cas
nécessaire pour B1b-iv : l'invariant de la récurrence transporte `hdV` déjà sous forme `Ici`
(précisément parce que c'est une notion locale, valable indépendamment de l'agrandissement futur de
l'horizon), donc recoller le préfixe déjà construit contre la trajectoire recollée ne repart jamais
d'un `Icc`. Le premier `.mono` n'a ici besoin que de `Set.inter_subset_left` (`Ici t ∩ Iio b ⊆
Ici t`), au lieu de l'inclusion dans `Icc a b`. -/
theorem hasDerivWithinAt_Ici_congr_of_lt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {f' : F} {b t : ℝ} (hb : t < b)
    (h : HasDerivWithinAt f f' (Ici t) t)
    (hcongr : ∀ s ∈ Ici t ∩ Iio b, g s = f s) (hgt : g t = f t) :
    HasDerivWithinAt g f' (Ici t) t := by
  have hnhds : Iio b ∈ 𝓝 t := isOpen_Iio.mem_nhds hb
  have h1 : HasDerivWithinAt f f' (Ici t ∩ Iio b) t := h.mono Set.inter_subset_left
  have h2 : HasDerivWithinAt g f' (Ici t ∩ Iio b) t := h1.congr hcongr hgt
  exact (hasDerivWithinAt_inter hnhds).mp h2

/-! ## B1b-iv : la récurrence finie elle-même

Construit, pour `t0<T`, une trajectoire de `F_A_bundle` sur `[t0,T]` par récurrence finie à pas
`Δt := stepSize(...,R) > 0` UNIFORME, `R := R_max_on(...) t0 T x0` étant fixé UNE FOIS via
l'horizon FINAL `T` (`R_max_on_mono` permet de comparer le rayon obtenu à chaque préfixe `tₙ ≤ T`
à ce `R` fixe). L'invariant de la récurrence transporte, en plus de la trajectoire et de sa borne
de champ globale, la dérivée p.p. DÉJÀ SOUS FORME `Ici t` (et non `Icc`) : c'est une notion locale
(un germe en `t`), qui reste valable telle quelle quand l'horizon s'agrandit, contrairement à une
forme `Icc` qu'il faudrait sans cesse « élargir ». Le cas `t0=T` est traité séparément
(trajectoire constante). -/

/-- **Amorçage de la récurrence B1b-iv** : `‖x0‖ ≤ R_max_on(...)`, un fait purement algébrique
(aucune trajectoire nécessaire), utilisé pour la première application de B1b-i (cas `n=0`). Même
recette que `norm_stateVec_le_R_max_on` restreinte au point `t0` lui-même : `‖x0.H i‖` et
`‖x0.V i‖` sont chacun majorés par `Y (fun _=>x0) t0` (`le_Y`), lui-même majoré par `R_Y_on`
(`exp(T-t0)≥1` puisque `T≥t0`) ; `‖x0.tau i‖`/`|x0.P i|` sont majorés directement par
`R_tau_on`/`R_P_on` (`Finset.le_sup'` + `le_max_left`). -/
theorem norm_le_R_max_on_self [NeZero N] (alpha beta zeta kappa1 kappa2 kappa3 umax t0 T : ℝ)
    (hT : t0 ≤ T) (humax : 0 ≤ umax) (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2)
    (hkappa3 : 0 < kappa3) (x0 : ContinuousState N d) :
    ‖continuousStateToStateVec x0‖
      ≤ R_max_on alpha beta zeta kappa1 kappa2 kappa3 umax t0 T x0 := by
  have hYR : Y (fun _ => x0) t0 ≤ R_Y_on zeta umax t0 T x0 := by
    show Y (fun _ => x0) t0
      ≤ (Y (fun _ => x0) t0 + (|zeta| * Real.sqrt d + umax)) * Real.exp (T - t0)
        - (|zeta| * Real.sqrt d + umax)
    have hY0nn : 0 ≤ Y (fun _ => x0) t0 := Y_nonneg (fun _ => x0) t0
    have hBnn : 0 ≤ |zeta| * Real.sqrt d + umax :=
      add_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) humax
    have hcoef : 0 ≤ Y (fun _ => x0) t0 + (|zeta| * Real.sqrt d + umax) := by linarith
    have hexp : (1 : ℝ) ≤ Real.exp (T - t0) := by
      have hnn : (0 : ℝ) ≤ T - t0 := by linarith
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (T - t0) := Real.exp_le_exp.mpr hnn
    have h1 := mul_le_mul_of_nonneg_left hexp hcoef
    linarith [h1]
  have hRmax_ge_RY : R_Y_on zeta umax t0 T x0
      ≤ R_max_on alpha beta zeta kappa1 kappa2 kappa3 umax t0 T x0 := le_max_left _ _
  have hRmax_ge_Rtau : R_tau_on alpha beta x0
      ≤ R_max_on alpha beta zeta kappa1 kappa2 kappa3 umax t0 T x0 :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hRmax_ge_RP : R_P_on kappa1 kappa2 kappa3 zeta umax t0 T x0
      ≤ R_max_on alpha beta zeta kappa1 kappa2 kappa3 umax t0 T x0 :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine norm_stateVec_le_of_components_aux (continuousStateToStateVec x0)
    (R_max_on alpha beta zeta kappa1 kappa2 kappa3 umax t0 T x0)
    (R_max_on_nonneg alpha beta zeta kappa1 kappa2 kappa3 umax t0 T x0) ?_ ?_ ?_ ?_
  · intro i
    have h1 : ‖x0.H i‖ ≤ Y (fun _ => x0) t0 :=
      le_trans (le_add_of_nonneg_right (norm_nonneg _)) (le_Y (fun _ => x0) t0 i)
    exact le_trans h1 (le_trans hYR hRmax_ge_RY)
  · intro i
    have h1 : ‖x0.V i‖ ≤ Y (fun _ => x0) t0 :=
      le_trans (le_add_of_nonneg_left (norm_nonneg _)) (le_Y (fun _ => x0) t0 i)
    exact le_trans h1 (le_trans hYR hRmax_ge_RY)
  · intro i
    have h1 : ‖x0.tau i‖ ≤ R_tau_on alpha beta x0 := by
      show ‖x0.tau i‖ ≤ Finset.univ.sup' finUniv_nonempty
        (fun j => max ‖x0.tau j‖ (alpha * Real.sqrt d / beta))
      exact le_trans (le_max_left _ _)
        (Finset.le_sup' (fun j => max ‖x0.tau j‖ (alpha * Real.sqrt d / beta))
          (Finset.mem_univ i))
    exact le_trans h1 hRmax_ge_Rtau
  · intro i
    have h1 : |x0.P i| ≤ R_P_on kappa1 kappa2 kappa3 zeta umax t0 T x0 := by
      show |x0.P i| ≤ Finset.univ.sup' finUniv_nonempty
        (fun j => max |x0.P j| ((kappa1 + kappa2) * R_Y_on zeta umax t0 T x0 / kappa3))
      exact le_trans (le_max_left _ _)
        (Finset.le_sup' (fun j =>
            max |x0.P j| ((kappa1 + kappa2) * R_Y_on zeta umax t0 T x0 / kappa3))
          (Finset.mem_univ i))
    exact le_trans h1 hRmax_ge_RP

/-- **Pas d'une étape de la récurrence** : arithmétique pure sur les `min`, indépendante de toute
trajectoire. `min(t0+kΔt) T` avance d'au plus `Δt` (et jamais en arrière) quand `k→k+1` : c'est ce
qui autorise, à chaque étape, un pas local `tₖ₊₁-tₖ ∈ [0,Δt]` valide pour B1b-i (`hΔt : ... ≤
stepSize(...)`). -/
private theorem step_time_bounds (t0 T Δt : ℝ) (hΔt0 : 0 ≤ Δt) (k : ℕ) :
    0 ≤ min (t0 + ((k : ℝ) + 1) * Δt) T - min (t0 + (k : ℝ) * Δt) T
      ∧ min (t0 + ((k : ℝ) + 1) * Δt) T - min (t0 + (k : ℝ) * Δt) T ≤ Δt := by
  have hle : t0 + (k : ℝ) * Δt ≤ t0 + ((k : ℝ) + 1) * Δt := by nlinarith
  have hlb : min (t0 + (k : ℝ) * Δt) T ≤ min (t0 + ((k : ℝ) + 1) * Δt) T :=
    min_le_min hle (le_refl T)
  have heq : t0 + ((k : ℝ) + 1) * Δt = (t0 + (k : ℝ) * Δt) + Δt := by ring
  have hub : min (t0 + ((k : ℝ) + 1) * Δt) T ≤ min (t0 + (k : ℝ) * Δt) T + Δt := by
    rw [heq]
    rcases le_total (t0 + (k : ℝ) * Δt) T with h | h
    · rw [min_eq_left h]
      exact min_le_left _ _
    · rw [min_eq_right h]
      calc min ((t0 + (k : ℝ) * Δt) + Δt) T ≤ T := min_le_right _ _
        _ ≤ T + Δt := by linarith
  exact ⟨by linarith, by linarith⟩

/-- **B1b-iv** : existence d'une trajectoire de Carathéodory de `F_A_bundle` sur `[t0,T]` tout
entier, sans hypothèse supplémentaire sur `t0≤T` autre que celle déjà présente partout ailleurs
dans ce fichier. Assemble B1a (`glue`), B1b-i, B1b-iii (`R_max_on`) et le pont bundle→composantes
(étape 0) par récurrence finie à pas uniforme. -/
theorem exists_caratheodorySolutionOn_finite_horizon [NeZero N] (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ)
    (u : ℝ → Fin N → InternalVec d) (hu : ∀ i, Measurable (fun t => u t i))
    (hu_umax : ∀ t i, ‖u t i‖ ≤ umax)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3) (humax : 0 ≤ umax)
    (t0 T : ℝ) (hT : t0 ≤ T) (x0 : ContinuousState N d) :
    ∃ γ : ℝ → StateVec N d, Continuous γ ∧ γ t0 = continuousStateToStateVec x0 ∧
      IsCaratheodorySolutionOn γ
        (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) t0
        (continuousStateToStateVec x0) (Icc t0 T) := by
  rcases eq_or_lt_of_le hT with heq | hTlt
  · refine ⟨fun _ => continuousStateToStateVec x0, continuous_const, rfl, ?_⟩
    intro t ht
    have ht0 : t = t0 := by
      have h2 : t ≤ t0 := by rw [heq]; exact ht.2
      exact le_antisymm h2 ht.1
    show continuousStateToStateVec x0
        = continuousStateToStateVec x0 + ∫ τ in t0..t,
            F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u τ
              (continuousStateToStateVec x0)
    rw [ht0, intervalIntegral.integral_same, add_zero]
  · set R : ℝ := R_max_on alpha beta zeta kappa1 kappa2 kappa3 umax t0 T x0 with hRdef
    have hR : 0 ≤ R := R_max_on_nonneg alpha beta zeta kappa1 kappa2 kappa3 umax t0 T x0
    set Δt : ℝ := stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R
      with hΔtdef
    have hΔtpos : 0 < Δt := stepSize_pos gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d
      R hR hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le humax
    set M : ℝ := boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R with hMdef
    have hMpos : 0 < M := boundL_pos gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R hR
      hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le humax
    set Mnn : ℝ≥0 := Real.toNNReal M with hMnndef
    have hMnncoe : (Mnn : ℝ) = M := Real.coe_toNNReal M hMpos.le
    have hx0R : ‖continuousStateToStateVec x0‖ ≤ R :=
      norm_le_R_max_on_self alpha beta zeta kappa1 kappa2 kappa3 umax t0 T hTlt.le humax hkappa1
        hkappa2 hkappa3 x0
    have hCarath : IsCaratheodory
        (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) :=
      isCaratheodory_F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 hlam u hu
    have key : ∀ n : ℕ, ∃ γ : ℝ → StateVec N d, Continuous γ
        ∧ γ t0 = continuousStateToStateVec x0
        ∧ IsCaratheodorySolutionOn γ
            (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) t0
            (continuousStateToStateVec x0) (Icc t0 (min (t0 + (n : ℝ) * Δt) T))
        ∧ (∀ τ : ℝ, ‖F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u τ
            (γ τ)‖ ≤ M)
        ∧ ‖γ (min (t0 + (n : ℝ) * Δt) T)‖ ≤ R
        ∧ ∀ᵐ t ∂volume.restrict (Ico t0 (min (t0 + (n : ℝ) * Δt) T)),
            HasDerivWithinAt γ
              (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ t))
              (Ici t) t := by
      intro n
      induction n with
      | zero =>
        obtain ⟨γ, hγcont, hγt0, hγsol, hγbound, -⟩ :=
          exists_local_caratheodorySolutionOn_F_A_bundle G lam gamma0 gamma1 alpha beta zeta
            kappa1 kappa2 kappa3 umax u hu hu_umax hlam hgamma0 hgamma1 halpha hbeta.le hkappa1
            hkappa2 hkappa3.le humax t0 (continuousStateToStateVec x0) R hR hx0R 0 (le_refl 0)
            (by linarith [hΔtpos.le])
        have h0 : min (t0 + ((0 : ℕ) : ℝ) * Δt) T = t0 := by
          have hz : ((0 : ℕ) : ℝ) * Δt = 0 := by norm_num
          rw [hz, add_zero]
          exact min_eq_left hTlt.le
        refine ⟨γ, hγcont, hγt0, ?_, hγbound, ?_, ?_⟩
        · rw [h0]
          have heq0 : t0 + (0 : ℝ) = t0 := by ring
          rwa [heq0] at hγsol
        · rw [h0, hγt0]
          exact hx0R
        · rw [h0, Ico_self]
          simp
      | succ n ih =>
        obtain ⟨γn, hγncont, hγnt0, hγnsol, hγnbound, hγnnorm, hderivn⟩ := ih
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast rfl
        rw [hcast]
        set tn : ℝ := min (t0 + (n : ℝ) * Δt) T with htndef
        set tn1 : ℝ := min (t0 + ((n : ℝ) + 1) * Δt) T with htn1def
        have hstep : 0 ≤ tn1 - tn ∧ tn1 - tn ≤ Δt := by
          have h := step_time_bounds t0 T Δt hΔtpos.le n
          rwa [← htndef, ← htn1def] at h
        have ht0tn : t0 ≤ tn := le_min (by nlinarith [hΔtpos.le]) hTlt.le
        have htntn1 : tn ≤ tn1 := by linarith [hstep.1]
        have htn1_le_T : tn1 ≤ T := min_le_right _ _
        obtain ⟨γ', hγ'cont, hγ't0, hγ'sol, hγ'bound, hγ'deriv⟩ :=
          exists_local_caratheodorySolutionOn_F_A_bundle G lam gamma0 gamma1 alpha beta zeta
            kappa1 kappa2 kappa3 umax u hu hu_umax hlam hgamma0 hgamma1 halpha hbeta.le hkappa1
            hkappa2 hkappa3.le humax tn (γn tn) R hR hγnnorm (tn1 - tn) hstep.1 hstep.2
        have heqiv : tn + (tn1 - tn) = tn1 := by ring
        rw [heqiv] at hγ'sol hγ'deriv
        obtain ⟨hgluedcont, hgluedsol⟩ := IsCaratheodorySolutionOn.glue hCarath ht0tn htntn1
          hγncont hγ'cont hγnsol hγ'sol hγnbound hγ'bound
        set glued : ℝ → StateVec N d := fun t => if t ≤ tn then γn t else γ' t with hglueddef
        have hglued_eq_γn : ∀ s, s ≤ tn → glued s = γn s := by
          intro s hs
          show (if s ≤ tn then γn s else γ' s) = γn s
          exact if_pos hs
        have hglued_eq_γ' : ∀ s, tn ≤ s → glued s = γ' s := by
          intro s hs
          show (if s ≤ tn then γn s else γ' s) = γ' s
          rcases hs.lt_or_eq with hlt | heqs
          · exact if_neg (not_le.mpr hlt)
          · rw [← heqs, if_pos le_rfl, hγ't0]
        have hgt0 : glued t0 = continuousStateToStateVec x0 := by
          rw [hglued_eq_γn t0 ht0tn]; exact hγnt0
        have hboundGlued : ∀ τ : ℝ,
            ‖F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u τ (glued τ)‖
              ≤ M := by
          intro τ
          show ‖F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u τ
            (if τ ≤ tn then γn τ else γ' τ)‖ ≤ M
          split_ifs with h
          · exact hγnbound τ
          · exact hγ'bound τ
        have hMH : ∀ i, ∀ s ∈ Icc t0 tn1, ‖(stateVecToContinuousState (glued s)).V i‖
            ≤ (Mnn : ℝ) := by
          intro i s _
          rw [hMnncoe]
          exact le_trans (norm_stateVec_le_aux
            (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u s (glued s))
            i).1 (hboundGlued s)
        have hMV : ∀ i, ∀ s ∈ Icc t0 tn1,
            ‖F_A_V G lam gamma0 gamma1 zeta u s (stateVecToContinuousState (glued s)) i‖
              ≤ (Mnn : ℝ) := by
          intro i s _
          rw [hMnncoe]
          exact le_trans (norm_stateVec_le_aux
            (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u s (glued s))
            i).2.1 (hboundGlued s)
        have hbundleEq : ∀ s ∈ Icc t0 tn1, glued s = glued t0 + ∫ r in t0..s,
            F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (glued r) := by
          intro s hs
          rw [hgt0]
          exact hgluedsol s hs
        have hintGlued : ∀ s ∈ Icc t0 tn1, IntervalIntegrable
            (fun r => F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r
              (glued r)) volume t0 s := by
          intro s _
          exact hCarath.comp_intervalIntegrable hgluedcont (intervalIntegrable_const (c := M))
            (Filter.Eventually.of_forall hboundGlued)
        have hvolterraH_glued : ∀ i, ∀ s ∈ Icc t0 tn1,
            (stateVecToContinuousState (glued s)).H i
              = (stateVecToContinuousState (glued t0)).H i
                + ∫ r in t0..s, F_A_H (stateVecToContinuousState (glued r)) i :=
          fun i s hs => volterra_H_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
            kappa3 u glued t0 i (Icc t0 tn1) hbundleEq hintGlued s hs
        have hvolterraV_glued : ∀ i, ∀ s ∈ Icc t0 tn1,
            (stateVecToContinuousState (glued s)).V i
              = (stateVecToContinuousState (glued t0)).V i
                + ∫ r in t0..s,
                    F_A_V G lam gamma0 gamma1 zeta u r (stateVecToContinuousState (glued r)) i :=
          fun i s hs => volterra_V_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
            kappa3 u glued t0 i (Icc t0 tn1) hbundleEq hintGlued s hs
        have hvolterraTau_glued : ∀ i, ∀ s ∈ Icc t0 tn1,
            (stateVecToContinuousState (glued s)).tau i
              = (stateVecToContinuousState (glued t0)).tau i
                + ∫ r in t0..s, F_A_tau G alpha beta (stateVecToContinuousState (glued r)) i :=
          fun i s hs => volterra_tau_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
            kappa3 u glued t0 i (Icc t0 tn1) hbundleEq hintGlued s hs
        have hvolterraP_glued : ∀ i, ∀ s ∈ Icc t0 tn1,
            (stateVecToContinuousState (glued s)).P i
              = (stateVecToContinuousState (glued t0)).P i
                + ∫ r in t0..s,
                    F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (glued r)) i :=
          fun i s hs => volterra_P_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
            kappa3 u glued t0 i (Icc t0 tn1) hbundleEq hintGlued s hs
        have hcontH_glued : ∀ i, Continuous (fun s => (stateVecToContinuousState (glued s)).H i) :=
          fun i => continuousOn_univ.mp
            (continuousOn_H_of_bundle glued Set.univ i hgluedcont.continuousOn)
        have hcontV_glued : ∀ i, Continuous (fun s => (stateVecToContinuousState (glued s)).V i) :=
          fun i => continuousOn_univ.mp
            (continuousOn_V_of_bundle glued Set.univ i hgluedcont.continuousOn)
        have hcontTau_glued : ∀ i,
            Continuous (fun s => (stateVecToContinuousState (glued s)).tau i) :=
          fun i => continuousOn_univ.mp
            (continuousOn_tau_of_bundle glued Set.univ i hgluedcont.continuousOn)
        have hcontP_glued : ∀ i, Continuous (fun s => (stateVecToContinuousState (glued s)).P i) :=
          fun i => continuousOn_univ.mp
            (continuousOn_P_of_bundle glued Set.univ i hgluedcont.continuousOn)
        have hintV_glued : ∀ i, ∀ p q : ℝ, IntervalIntegrable
            (fun w => F_A_V G lam gamma0 gamma1 zeta u w
              (stateVecToContinuousState (glued w)) i) volume p q :=
          intervalIntegrable_V_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
            u glued hCarath hgluedcont M hboundGlued
        have hzY_glued : Continuous
            (fun s => Y (fun r => stateVecToContinuousState (glued r)) s) := by
          show Continuous (fun s => Finset.univ.sup' finUniv_nonempty
            (fun i => ‖(stateVecToContinuousState (glued s)).H i‖
              + ‖(stateVecToContinuousState (glued s)).V i‖))
          exact Continuous.finset_sup'_apply finUniv_nonempty
            (fun i _ => (hcontH_glued i).norm.add (hcontV_glued i).norm)
        have hderivn' : ∀ᵐ t ∂volume, t ∈ Ico t0 tn →
            HasDerivWithinAt γn
              (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γn t))
              (Ici t) t := by
          rwa [MeasureTheory.ae_restrict_iff' measurableSet_Ico] at hderivn
        have hderivn_glued : ∀ᵐ t ∂volume, t ∈ Ico t0 tn →
            HasDerivWithinAt glued
              (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (glued t))
              (Ici t) t := by
          filter_upwards [hderivn'] with t himpl htmem
          have hcongr : ∀ s ∈ Ici t ∩ Iio tn, glued s = γn s :=
            fun s hs => hglued_eq_γn s hs.2.le
          have hgt : glued t = γn t := hglued_eq_γn t htmem.2.le
          have hres := hasDerivWithinAt_Ici_congr_of_lt htmem.2 (himpl htmem) hcongr hgt
          rwa [← hgt] at hres
        have hγ'deriv' : ∀ᵐ t ∂volume, t ∈ Icc tn tn1 →
            HasDerivWithinAt γ'
              (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ' t))
              (Icc tn tn1) t := by
          rwa [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at hγ'deriv
        have hderivγ'_glued : ∀ᵐ t ∂volume, t ∈ Ico tn tn1 →
            HasDerivWithinAt glued
              (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (glued t))
              (Ici t) t := by
          filter_upwards [hγ'deriv'] with t himpl htmem
          have htmemIcc : t ∈ Icc tn tn1 := Ico_subset_Icc_self htmem
          have hcongr : ∀ s ∈ Ici t ∩ Iio tn1, glued s = γ' s :=
            fun s hs => hglued_eq_γ' s (le_trans htmem.1 hs.1)
          have hgt : glued t = γ' t := hglued_eq_γ' t htmem.1
          have hres := hasDerivWithinAt_Ici_of_Icc_congr htmem (himpl htmemIcc) hcongr hgt
          rwa [← hgt] at hres
        have hunion_dom : Ico t0 tn1 = Ico t0 tn ∪ Ico tn tn1 := by
          ext x
          simp only [mem_Ico, mem_union]
          constructor
          · rintro ⟨h1, h2⟩
            rcases lt_or_ge x tn with hlt | hge
            · exact Or.inl ⟨h1, hlt⟩
            · exact Or.inr ⟨hge, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, lt_of_lt_of_le h2 htntn1⟩
            · exact ⟨le_trans ht0tn h1, h2⟩
        have hderiv_combined : ∀ᵐ t ∂volume, t ∈ Ico t0 tn1 →
            HasDerivWithinAt glued
              (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (glued t))
              (Ici t) t := by
          filter_upwards [hderivn_glued, hderivγ'_glued] with t htA htB htmem
          rw [hunion_dom] at htmem
          rcases htmem with h1 | h2
          · exact htA h1
          · exact htB h2
        have hderiv_glued_final : ∀ᵐ t ∂volume.restrict (Ico t0 tn1),
            HasDerivWithinAt glued
              (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (glued t))
              (Ici t) t := by
          rwa [MeasureTheory.ae_restrict_iff' measurableSet_Ico]
        have hdV_glued : ∀ᵐ t ∂volume.restrict (Ico t0 tn1), ∀ i,
            HasDerivWithinAt (fun s => (stateVecToContinuousState (glued s)).V i)
              (F_A_V G lam gamma0 gamma1 zeta u t (stateVecToContinuousState (glued t)) i)
              (Ici t) t := by
          filter_upwards [hderiv_glued_final] with t ht i
          exact hasDerivWithinAt_V_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
            kappa3 u t glued (Ici t) i ht
        have hbound_tn1 := norm_stateVec_le_R_max_on G lam gamma0 gamma1 alpha beta zeta kappa1
          kappa2 kappa3 umax u hlam hgamma0 hgamma1 hbeta halpha hkappa3 hkappa1 hkappa2
          (fun r => stateVecToContinuousState (glued r)) t0 tn1 (le_trans ht0tn htntn1)
          hu_umax hzY_glued hcontH_glued hcontV_glued hcontTau_glued hcontP_glued
          hvolterraH_glued hvolterraV_glued hintV_glued hvolterraTau_glued hvolterraP_glued
          Mnn hMH hMV hdV_glued tn1 (Set.right_mem_Icc.mpr (le_trans ht0tn htntn1))
        rw [continuousStateToStateVec_stateVecToContinuousState, hgt0,
          stateVecToContinuousState_continuousStateToStateVec] at hbound_tn1
        have hnormtn1 : ‖glued tn1‖ ≤ R :=
          le_trans hbound_tn1
            (R_max_on_mono alpha beta zeta kappa1 kappa2 kappa3 umax t0 tn1 T humax hkappa1
              hkappa2 hkappa3 htn1_le_T x0)
        exact ⟨glued, hgluedcont, hgt0, hgluedsol, hboundGlued, hnormtn1, hderiv_glued_final⟩
    obtain ⟨n, hn⟩ := Archimedean.arch (T - t0) hΔtpos
    have hn' : T - t0 ≤ (n : ℝ) * Δt := by rwa [nsmul_eq_mul] at hn
    have hnT : min (t0 + (n : ℝ) * Δt) T = T := min_eq_right (by linarith)
    obtain ⟨γ, hγcont, hγt0, hγsol, -, -, -⟩ := key n
    rw [hnT] at hγsol
    exact ⟨γ, hγcont, hγt0, hγsol⟩

/-! ## B1b-v : unicité sur `[t0,T]`

Deux solutions de Carathéodory quelconques de `F_A_bundle`, de même donnée initiale, coïncident sur
`[t0,T]` tout entier. Contrairement à B1b-iv, aucune borne n'est recalculée pas à pas : `R_max_on`
est appliqué UNE SEULE FOIS à chacune des deux trajectoires directement sur `[t0,T]` (elles sont
déjà, par hypothèse, solutions sur cet intervalle entier — pas besoin de la récurrence de B1b-iv
pour établir leur borne). Seule l'ÉGALITÉ est propagée pas à pas, par recollement de l'unicité
locale de Picard-Lindelöf (`eqOn_of_isCaratheodorySolutionOn`, `CaratheodoryPicardLindelof.lean`,
jamais utilisée jusqu'ici pour `F_A_bundle`) — avec la MÊME instance `(a=1,r=1/2,L,K)` que celle que
B1b-i construit déjà, réutilisable telle quelle : toute solution bornée globalement par `R` reste,
sur un pas de longueur `≤stepSize(...,R)`, à distance `≤1/2` de son point de départ (même identité
`boundL(...,R)*stepSize(...,R)=1/2` que B1b-i). `eqOn_of_isCaratheodorySolutionOn` exige la boule
`∀t:ℝ` (calibrée pour les témoins `compProj`-étendus de Picard-Lindelöf) : `clampTrajectory`
(ci-dessous, adaptateur local, cf. discussion avec Benoît du 26/09/2026) comble cet écart
d'interface sans toucher à `CaratheodoryPicardLindelof.lean`. -/

private def clampTrajectory {E : Type*} (a b : ℝ) (γ : ℝ → E) : ℝ → E :=
  fun t => γ (max a (min t b))

private theorem continuous_clampTrajectory {E : Type*} [TopologicalSpace E] (a b : ℝ) (γ : ℝ → E)
    (hγ : Continuous γ) : Continuous (clampTrajectory a b γ) :=
  hγ.comp (continuous_const.max (continuous_id.min continuous_const))

private theorem clampTrajectory_eqOn {E : Type*} (a b : ℝ) (γ : ℝ → E) :
    EqOn (clampTrajectory a b γ) γ (Icc a b) := by
  intro t ht
  show γ (max a (min t b)) = γ t
  rw [min_eq_left ht.2, max_eq_right ht.1]

private theorem clampTrajectory_mem_closedBall {E : Type*} [SeminormedAddGroup E]
    (a b : ℝ) (hab : a ≤ b) (γ : ℝ → E) (x0 : E) (R : ℝ)
    (hball : ∀ t ∈ Icc a b, γ t ∈ Metric.closedBall x0 R) :
    ∀ t : ℝ, clampTrajectory a b γ t ∈ Metric.closedBall x0 R := by
  intro t
  show γ (max a (min t b)) ∈ Metric.closedBall x0 R
  exact hball _ ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

theorem eqOn_of_caratheodorySolutionOn_finite_horizon [NeZero N] (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ)
    (u : ℝ → Fin N → InternalVec d) (hu : ∀ i, Measurable (fun t => u t i))
    (hu_umax : ∀ t i, ‖u t i‖ ≤ umax)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 < kappa3) (humax : 0 ≤ umax)
    (t0 T : ℝ) (hT : t0 ≤ T) (x0 : ContinuousState N d)
    (γ1 γ2 : ℝ → StateVec N d) (hγ1cont : Continuous γ1) (hγ2cont : Continuous γ2)
    (hsol1 : IsCaratheodorySolutionOn γ1
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) t0
      (continuousStateToStateVec x0) (Icc t0 T))
    (hsol2 : IsCaratheodorySolutionOn γ2
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) t0
      (continuousStateToStateVec x0) (Icc t0 T)) :
    EqOn γ1 γ2 (Icc t0 T) := by
  rcases eq_or_lt_of_le hT with heq | hTlt
  · intro t ht
    have ht0 : t = t0 := by
      have h2 : t ≤ t0 := by rw [heq]; exact ht.2
      exact le_antisymm h2 ht.1
    have hx1 : γ1 t0 = continuousStateToStateVec x0 := by
      have h := hsol1 t0 (Set.left_mem_Icc.mpr hT)
      rwa [intervalIntegral.integral_same, add_zero] at h
    have hx2 : γ2 t0 = continuousStateToStateVec x0 := by
      have h := hsol2 t0 (Set.left_mem_Icc.mpr hT)
      rwa [intervalIntegral.integral_same, add_zero] at h
    rw [ht0, hx1, hx2]
  · set R : ℝ := R_max_on alpha beta zeta kappa1 kappa2 kappa3 umax t0 T x0 with hRdef
    have hR : 0 ≤ R := R_max_on_nonneg alpha beta zeta kappa1 kappa2 kappa3 umax t0 T x0
    set Δt : ℝ := stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R
      with hΔtdef
    have hΔtpos : 0 < Δt := stepSize_pos gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d
      R hR hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le humax
    set M : ℝ := boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R with hMdef
    have hMpos : 0 < M := boundL_pos gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R hR
      hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le humax
    set K : ℝ := boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R with hKdef
    have hKpos : 0 < K := boundK_pos lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R hR
      hlam hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le
    set Lnn : ℝ≥0 := Real.toNNReal M with hLnndef
    set Knn : ℝ≥0 := Real.toNNReal K with hKnndef
    have hLnncoe : (Lnn : ℝ) = M := Real.coe_toNNReal M hMpos.le
    have hKnncoe : (Knn : ℝ) = K := Real.coe_toNNReal K hKpos.le
    have hMΔt : M * Δt = 1 / 2 := by
      have hne : boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R ≠ 0 :=
        hMpos.ne'
      rw [hMdef, hΔtdef]
      unfold stepSize
      field_simp
    have hCarath : IsCaratheodory
        (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) :=
      isCaratheodory_F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 hlam u hu
    have hx1 : γ1 t0 = continuousStateToStateVec x0 := by
      have h := hsol1 t0 (Set.left_mem_Icc.mpr hTlt.le)
      rwa [intervalIntegral.integral_same, add_zero] at h
    have hx2 : γ2 t0 = continuousStateToStateVec x0 := by
      have h := hsol2 t0 (Set.left_mem_Icc.mpr hTlt.le)
      rwa [intervalIntegral.integral_same, add_zero] at h
    have hglobalBound : ∀ γ : ℝ → StateVec N d, Continuous γ →
        γ t0 = continuousStateToStateVec x0 →
        IsCaratheodorySolutionOn γ
          (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) t0
          (continuousStateToStateVec x0) (Icc t0 T) →
        ∀ s ∈ Icc t0 T, ‖γ s‖ ≤ R := by
      intro γ hγcont hγt0 hγsol
      set γc : ℝ → StateVec N d := clampTrajectory t0 T γ with hγcdef
      have hγccont : Continuous γc := continuous_clampTrajectory t0 T γ hγcont
      have hγceqOn : EqOn γc γ (Icc t0 T) := clampTrajectory_eqOn t0 T γ
      have hγct0 : γc t0 = continuousStateToStateVec x0 := by
        rw [hγceqOn (Set.left_mem_Icc.mpr hTlt.le)]; exact hγt0
      have hγcsol : IsCaratheodorySolutionOn γc
          (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) t0
          (continuousStateToStateVec x0) (Icc t0 T) := by
        intro s hs
        rw [hγceqOn hs, hγsol s hs]
        congr 1
        apply intervalIntegral.integral_congr
        intro r hr
        have hrIcc : r ∈ Icc t0 T := by
          rw [Set.uIcc_of_le hs.1] at hr
          exact ⟨hr.1, hr.2.trans hs.2⟩
        show F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r)
          = F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γc r)
        rw [hγceqOn hrIcc]
      have hcptImg : IsCompact ((fun s => ‖γ s‖) '' Icc t0 T) := isCompact_Icc.image hγcont.norm
      obtain ⟨R', hR'⟩ := hcptImg.bddAbove
      have hRbound : ∀ s ∈ Icc t0 T, ‖γ s‖ ≤ R' := fun s hs => hR' (Set.mem_image_of_mem _ hs)
      have hR'nn : 0 ≤ R' :=
        le_trans (norm_nonneg (γ t0)) (hRbound t0 (Set.left_mem_Icc.mpr hTlt.le))
      have hRbound' : ∀ s ∈ Icc t0 T, γ s ∈ Metric.closedBall (0 : StateVec N d) R' := by
        intro s hs
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hRbound s hs
      have hγcboundGlobal : ∀ t : ℝ, ‖γc t‖ ≤ R' := by
        intro t
        have hmem := clampTrajectory_mem_closedBall t0 T hTlt.le γ 0 R' hRbound' t
        rwa [Metric.mem_closedBall, dist_zero_right] at hmem
      set L' : ℝ := boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R'
        with hL'def
      have hL'pos : 0 < L' := boundL_pos gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d
        R' hR'nn hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le humax
      have hLH' : R' + 1 ≤ L' := boundL_ge_termH gamma0 gamma1 alpha beta zeta kappa1 kappa2
        kappa3 umax d R' hR'nn hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le humax
      have hLV' : (gamma0 + gamma1 * (R' + 1)) * (R' + 1) + (R' + 1) + |zeta| * Real.sqrt d + umax
          ≤ L' := boundL_ge_termV gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R'
        hR'nn hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le humax
      have hLtau' : alpha * Real.sqrt d + beta * (R' + 1) ≤ L' :=
        boundL_ge_termTau gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R' hR'nn
          hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le humax
      have hLP' : kappa1 * (R' + 1) + kappa2 * (R' + 1) + kappa3 * (R' + 1) ≤ L' :=
        boundL_ge_termP gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R' hR'nn
          hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le humax
      have hFboundc : ∀ τ : ℝ,
          ‖F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u τ (γc τ)‖
            ≤ L' := by
        intro τ
        exact norm_F_A_bundle_le G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u τ
          (γc τ) (R' + 1) umax L' hlam hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le
          hLH' hLV' hLtau' hLP' (le_trans (hγcboundGlobal τ) (by linarith)) (hu_umax τ)
      set L'nn : ℝ≥0 := Real.toNNReal L' with hL'nndef
      have hL'nncoe : (L'nn : ℝ) = L' := Real.coe_toNNReal L' hL'pos.le
      have hintγc : ∀ s ∈ Icc t0 T, IntervalIntegrable
          (fun r => F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r
            (γc r)) volume t0 s := by
        intro s _
        exact hCarath.comp_intervalIntegrable hγccont (intervalIntegrable_const (c := L'))
          (Filter.Eventually.of_forall hFboundc)
      have hMHc : ∀ i, ∀ s ∈ Icc t0 T, ‖(stateVecToContinuousState (γc s)).V i‖ ≤ (L'nn : ℝ) := by
        intro i s _
        rw [hL'nncoe]
        exact le_trans (norm_stateVec_le_aux
          (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u s (γc s)) i).1
          (hFboundc s)
      have hMVc : ∀ i, ∀ s ∈ Icc t0 T,
          ‖F_A_V G lam gamma0 gamma1 zeta u s (stateVecToContinuousState (γc s)) i‖
            ≤ (L'nn : ℝ) := by
        intro i s _
        rw [hL'nncoe]
        exact le_trans (norm_stateVec_le_aux
          (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u s (γc s)) i).2.1
          (hFboundc s)
      have hbundleEqc : ∀ s ∈ Icc t0 T, γc s = γc t0 + ∫ r in t0..s,
          F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γc r) := by
        intro s hs
        rw [hγct0]
        exact hγcsol s hs
      have hvolterraHc : ∀ i, ∀ s ∈ Icc t0 T,
          (stateVecToContinuousState (γc s)).H i
            = (stateVecToContinuousState (γc t0)).H i
              + ∫ r in t0..s, F_A_H (stateVecToContinuousState (γc r)) i :=
        fun i s hs => volterra_H_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
          kappa3 u γc t0 i (Icc t0 T) hbundleEqc hintγc s hs
      have hvolterraVc : ∀ i, ∀ s ∈ Icc t0 T,
          (stateVecToContinuousState (γc s)).V i
            = (stateVecToContinuousState (γc t0)).V i
              + ∫ r in t0..s,
                  F_A_V G lam gamma0 gamma1 zeta u r (stateVecToContinuousState (γc r)) i :=
        fun i s hs => volterra_V_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
          kappa3 u γc t0 i (Icc t0 T) hbundleEqc hintγc s hs
      have hvolterraTauc : ∀ i, ∀ s ∈ Icc t0 T,
          (stateVecToContinuousState (γc s)).tau i
            = (stateVecToContinuousState (γc t0)).tau i
              + ∫ r in t0..s, F_A_tau G alpha beta (stateVecToContinuousState (γc r)) i :=
        fun i s hs => volterra_tau_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
          kappa3 u γc t0 i (Icc t0 T) hbundleEqc hintγc s hs
      have hvolterraPc : ∀ i, ∀ s ∈ Icc t0 T,
          (stateVecToContinuousState (γc s)).P i
            = (stateVecToContinuousState (γc t0)).P i
              + ∫ r in t0..s, F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (γc r)) i :=
        fun i s hs => volterra_P_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
          kappa3 u γc t0 i (Icc t0 T) hbundleEqc hintγc s hs
      have hcontHc : ∀ i, Continuous (fun s => (stateVecToContinuousState (γc s)).H i) :=
        fun i => continuousOn_univ.mp
          (continuousOn_H_of_bundle γc Set.univ i hγccont.continuousOn)
      have hcontVc : ∀ i, Continuous (fun s => (stateVecToContinuousState (γc s)).V i) :=
        fun i => continuousOn_univ.mp
          (continuousOn_V_of_bundle γc Set.univ i hγccont.continuousOn)
      have hcontTauc : ∀ i, Continuous (fun s => (stateVecToContinuousState (γc s)).tau i) :=
        fun i => continuousOn_univ.mp
          (continuousOn_tau_of_bundle γc Set.univ i hγccont.continuousOn)
      have hcontPc : ∀ i, Continuous (fun s => (stateVecToContinuousState (γc s)).P i) :=
        fun i => continuousOn_univ.mp
          (continuousOn_P_of_bundle γc Set.univ i hγccont.continuousOn)
      have hintVc : ∀ i, ∀ p q : ℝ, IntervalIntegrable
          (fun w => F_A_V G lam gamma0 gamma1 zeta u w
            (stateVecToContinuousState (γc w)) i) volume p q :=
        intervalIntegrable_V_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
          u γc hCarath hγccont L' hFboundc
      have hzYc : Continuous (fun s => Y (fun r => stateVecToContinuousState (γc r)) s) := by
        show Continuous (fun s => Finset.univ.sup' finUniv_nonempty
          (fun i => ‖(stateVecToContinuousState (γc s)).H i‖
            + ‖(stateVecToContinuousState (γc s)).V i‖))
        exact Continuous.finset_sup'_apply finUniv_nonempty
          (fun i _ => (hcontHc i).norm.add (hcontVc i).norm)
      have hderivγc_icc : ∀ᵐ t ∂volume.restrict (Icc t0 T), HasDerivWithinAt γc
          (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γc t))
          (Icc t0 T) t := by
        have h := IsCaratheodorySolutionOn.ae_hasDerivWithinAt (E := StateVec N d) (γ := γc)
          (f := F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u)
          (t₀ := t0) (x₀ := continuousStateToStateVec x0) (a := t0) (b := T)
          (by rw [Set.uIcc_of_le hTlt.le]; exact hγcsol)
          (by rw [Set.uIcc_of_le hTlt.le]; exact Set.left_mem_Icc.mpr hTlt.le)
          (hintγc T (Set.right_mem_Icc.mpr hTlt.le))
        rwa [Set.uIcc_of_le hTlt.le] at h
      have hderivγc_icc' : ∀ᵐ t ∂volume, t ∈ Icc t0 T → HasDerivWithinAt γc
          (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γc t))
          (Icc t0 T) t := by
        rwa [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at hderivγc_icc
      have hderivγc_ici : ∀ᵐ t ∂volume, t ∈ Ico t0 T → HasDerivWithinAt γc
          (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γc t))
          (Ici t) t := by
        filter_upwards [hderivγc_icc'] with t himpl htmem
        have htmemIcc : t ∈ Icc t0 T := Ico_subset_Icc_self htmem
        exact hasDerivWithinAt_Ici_of_Icc_congr htmem (himpl htmemIcc) (fun s _ => rfl) rfl
      have hderivγc_ici' : ∀ᵐ t ∂volume.restrict (Ico t0 T), HasDerivWithinAt γc
          (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γc t))
          (Ici t) t := by
        rwa [MeasureTheory.ae_restrict_iff' measurableSet_Ico]
      have hdVc : ∀ᵐ t ∂volume.restrict (Ico t0 T), ∀ i, HasDerivWithinAt
          (fun s => (stateVecToContinuousState (γc s)).V i)
          (F_A_V G lam gamma0 gamma1 zeta u t (stateVecToContinuousState (γc t)) i)
          (Ici t) t := by
        filter_upwards [hderivγc_ici'] with t ht i
        exact hasDerivWithinAt_V_of_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
          kappa3 u t γc (Ici t) i ht
      have hboundAll := norm_stateVec_le_R_max_on G lam gamma0 gamma1 alpha beta zeta kappa1
        kappa2 kappa3 umax u hlam hgamma0 hgamma1 hbeta halpha hkappa3 hkappa1 hkappa2
        (fun r => stateVecToContinuousState (γc r)) t0 T hTlt.le
        hu_umax hzYc hcontHc hcontVc hcontTauc hcontPc
        hvolterraHc hvolterraVc hintVc hvolterraTauc hvolterraPc
        L'nn hMHc hMVc hdVc
      intro s hs
      have h1 := hboundAll s hs
      rw [continuousStateToStateVec_stateVecToContinuousState, hγct0,
        stateVecToContinuousState_continuousStateToStateVec] at h1
      rw [hγceqOn hs] at h1
      exact h1
    have hbound1 : ∀ s ∈ Icc t0 T, ‖γ1 s‖ ≤ R := hglobalBound γ1 hγ1cont hx1 hsol1
    have hbound2 : ∀ s ∈ Icc t0 T, ‖γ2 s‖ ≤ R := hglobalBound γ2 hγ2cont hx2 hsol2
    have hLH : R + 1 ≤ M := boundL_ge_termH gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3
      umax d R hR hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le humax
    have hLV : (gamma0 + gamma1 * (R + 1)) * (R + 1) + (R + 1) + |zeta| * Real.sqrt d + umax
        ≤ M := boundL_ge_termV gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R hR
      hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le humax
    have hLtau : alpha * Real.sqrt d + beta * (R + 1) ≤ M :=
      boundL_ge_termTau gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R hR
        hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le humax
    have hLP : kappa1 * (R + 1) + kappa2 * (R + 1) + kappa3 * (R + 1) ≤ M :=
      boundL_ge_termP gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R hR
        hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le humax
    have hFbound1 : ∀ τ ∈ Icc t0 T,
        ‖F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u τ (γ1 τ)‖ ≤ M :=
      fun τ hτ => norm_F_A_bundle_le G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u τ
        (γ1 τ) (R + 1) umax M hlam hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le
        hLH hLV hLtau hLP (le_trans (hbound1 τ hτ) (by linarith)) (hu_umax τ)
    have hFbound2 : ∀ τ ∈ Icc t0 T,
        ‖F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u τ (γ2 τ)‖ ≤ M :=
      fun τ hτ => norm_F_A_bundle_le G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u τ
        (γ2 τ) (R + 1) umax M hlam hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le
        hLH hLV hLtau hLP (le_trans (hbound2 τ hτ) (by linarith)) (hu_umax τ)
    have hint1 : ∀ s ∈ Icc t0 T, IntervalIntegrable
        (fun r => F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r
          (γ1 r)) volume t0 s := by
      intro s hs
      apply hCarath.comp_intervalIntegrable hγ1cont (intervalIntegrable_const (c := M))
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      apply Filter.Eventually.of_forall
      intro r hr
      have hrIcc : r ∈ Icc t0 T := by
        rw [Set.uIoc_of_le hs.1] at hr
        exact ⟨hr.1.le, hr.2.trans hs.2⟩
      exact hFbound1 r hrIcc
    have hint2 : ∀ s ∈ Icc t0 T, IntervalIntegrable
        (fun r => F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r
          (γ2 r)) volume t0 s := by
      intro s hs
      apply hCarath.comp_intervalIntegrable hγ2cont (intervalIntegrable_const (c := M))
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      apply Filter.Eventually.of_forall
      intro r hr
      have hrIcc : r ∈ Icc t0 T := by
        rw [Set.uIoc_of_le hs.1] at hr
        exact ⟨hr.1.le, hr.2.trans hs.2⟩
      exact hFbound2 r hrIcc
    have hexcursion : ∀ γ : ℝ → StateVec N d,
        (∀ t ∈ Icc t0 T, γ t = continuousStateToStateVec x0 + ∫ r in t0..t,
          F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r)) →
        (∀ s ∈ Icc t0 T, IntervalIntegrable
          (fun r => F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r
            (γ r)) volume t0 s) →
        (∀ τ ∈ Icc t0 T,
          ‖F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u τ (γ τ)‖ ≤ M) →
        ∀ a b : ℝ, t0 ≤ a → a ≤ b → b ≤ T → ‖γ b - γ a‖ ≤ M * (b - a) := by
      intro γ hγsol hintγ hFboundγ a b hta hab hbT
      have haIcc : a ∈ Icc t0 T := ⟨hta, le_trans hab hbT⟩
      have hbIcc : b ∈ Icc t0 T := ⟨le_trans hta hab, hbT⟩
      have hsub : γ b - γ a = ∫ r in a..b,
          F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r) := by
        rw [hγsol a haIcc, hγsol b hbIcc, add_sub_add_left_eq_sub,
          intervalIntegral.integral_interval_sub_left (hintγ b hbIcc) (hintγ a haIcc)]
      have hbound : ‖∫ r in a..b,
          F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r (γ r)‖
          ≤ M * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr => by
          have hrIcc : r ∈ Icc t0 T := by
            rw [Set.uIoc_of_le hab] at hr
            exact ⟨le_trans hta hr.1.le, le_trans hr.2 hbT⟩
          exact hFboundγ r hrIcc)
      rw [hsub]
      rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hbound
    have hcplAt : ∀ (tstart : ℝ) (x : StateVec N d), ‖x‖ ≤ R →
        ∀ d' : ℝ, (hd'0 : 0 ≤ d') → d' ≤ Δt →
        IsCaratheodoryPicardLindelof
          (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u)
          (⟨tstart, le_refl tstart, le_add_of_nonneg_right hd'0⟩ :
            Set.Icc tstart (tstart + d')) x
          (1 : ℝ≥0) (1 / 2 : ℝ≥0) Lnn Knn := by
      intro tstart x hxR d' hd'0 hd'
      have hxnn : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
      have hLxle := boundL_le_boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d
        hxnn hxR hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le
      have hKxle := boundK_le_boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d hxnn
        hxR hlam hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le
      have ha1 : ((1 : ℝ≥0) : ℝ) = 1 := NNReal.coe_one
      have har : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      have htsubval : ((⟨tstart, le_refl tstart, le_add_of_nonneg_right hd'0⟩ :
          Set.Icc tstart (tstart + d')) : ℝ) = tstart := rfl
      refine isCaratheodoryPicardLindelof_F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1
        kappa2 kappa3 u hu umax hu_umax _ x (1 : ℝ≥0) (1 / 2 : ℝ≥0) Lnn Knn hlam hgamma0 hgamma1
        halpha hbeta.le hkappa1 hkappa2 hkappa3.le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [ha1, hLnncoe]
        have h := boundL_ge_termH gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d ‖x‖
          hxnn hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le humax
        linarith
      · rw [ha1, hLnncoe]
        have h := boundL_ge_termV gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d ‖x‖
          hxnn hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le humax
        linarith
      · rw [ha1, hLnncoe]
        have h := boundL_ge_termTau gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d ‖x‖
          hxnn hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le humax
        linarith
      · rw [ha1, hLnncoe]
        have h := boundL_ge_termP gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d ‖x‖
          hxnn hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le humax
        linarith
      · rw [hKnncoe]
        have h := boundK_ge_termH lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d ‖x‖
          hxnn hlam hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le
        linarith
      · rw [ha1, hKnncoe]
        have h := boundK_ge_termV lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d ‖x‖
          hxnn hlam hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le
        linarith
      · rw [hKnncoe]
        have h := boundK_ge_termTau lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d ‖x‖
          hxnn hlam hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le
        linarith
      · rw [hKnncoe]
        have h := boundK_ge_termP lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d ‖x‖
          hxnn hlam hgamma0 hgamma1 halpha hbeta.le hkappa1 hkappa2 hkappa3.le
        linarith
      · rw [htsubval, ha1, har]
        have hrw : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        rw [hrw, hLnncoe]
        have hmax : max (tstart + d' - tstart) (tstart - tstart) = d' := by
          have h1 : tstart + d' - tstart = d' := by ring
          rw [h1, sub_self]
          exact max_eq_left hd'0
        rw [hmax]
        calc M * d' ≤ M * Δt := mul_le_mul_of_nonneg_left hd' hMpos.le
          _ = 1 / 2 := hMΔt
    have key : ∀ n : ℕ, EqOn γ1 γ2 (Icc t0 (min (t0 + (n : ℝ) * Δt) T)) := by
      intro n
      induction n with
      | zero =>
        have h0 : min (t0 + ((0 : ℕ) : ℝ) * Δt) T = t0 := by
          have hz : ((0 : ℕ) : ℝ) * Δt = 0 := by norm_num
          rw [hz, add_zero]
          exact min_eq_left hTlt.le
        rw [h0]
        intro t ht
        have ht0 : t = t0 := le_antisymm ht.2 ht.1
        rw [ht0, hx1, hx2]
      | succ n ih =>
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast rfl
        rw [hcast]
        set tn : ℝ := min (t0 + (n : ℝ) * Δt) T with htndef
        set tn1 : ℝ := min (t0 + ((n : ℝ) + 1) * Δt) T with htn1def
        have hstep : 0 ≤ tn1 - tn ∧ tn1 - tn ≤ Δt := by
          have h := step_time_bounds t0 T Δt hΔtpos.le n
          rwa [← htndef, ← htn1def] at h
        have ht0tn : t0 ≤ tn := le_min (by nlinarith [hΔtpos.le]) hTlt.le
        have htntn1 : tn ≤ tn1 := by linarith [hstep.1]
        have htn1_le_T : tn1 ≤ T := min_le_right _ _
        have htnT : tn ≤ T := le_trans htntn1 htn1_le_T
        set xn : StateVec N d := γ1 tn with hxndef
        have hxneq : γ2 tn = xn := (ih (Set.right_mem_Icc.mpr ht0tn)).symm
        have hxnR : ‖xn‖ ≤ R := hbound1 tn ⟨ht0tn, htnT⟩
        have hexc1' : ∀ s ∈ Icc tn tn1, ‖γ1 s - xn‖ ≤ 1 := by
          intro s hs
          have h := hexcursion γ1 hsol1 hint1 hFbound1 tn s ht0tn hs.1 (le_trans hs.2 htn1_le_T)
          calc ‖γ1 s - xn‖ ≤ M * (s - tn) := h
            _ ≤ M * Δt := mul_le_mul_of_nonneg_left (by linarith [hstep.2, hs.2]) hMpos.le
            _ = 1 / 2 := hMΔt
            _ ≤ 1 := by norm_num
        have hexc2' : ∀ s ∈ Icc tn tn1, ‖γ2 s - xn‖ ≤ 1 := by
          intro s hs
          have h := hexcursion γ2 hsol2 hint2 hFbound2 tn s ht0tn hs.1 (le_trans hs.2 htn1_le_T)
          rw [hxneq] at h
          calc ‖γ2 s - xn‖ ≤ M * (s - tn) := h
            _ ≤ M * Δt := mul_le_mul_of_nonneg_left (by linarith [hstep.2, hs.2]) hMpos.le
            _ = 1 / 2 := hMΔt
            _ ≤ 1 := by norm_num
        have hball1 : ∀ s ∈ Icc tn tn1, γ1 s ∈ Metric.closedBall xn 1 := by
          intro s hs
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact hexc1' s hs
        have hball2 : ∀ s ∈ Icc tn tn1, γ2 s ∈ Metric.closedBall xn 1 := by
          intro s hs
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact hexc2' s hs
        set clamp1 : ℝ → StateVec N d := clampTrajectory tn tn1 γ1 with hclamp1def
        set clamp2 : ℝ → StateVec N d := clampTrajectory tn tn1 γ2 with hclamp2def
        have hclamp1cont : Continuous clamp1 := continuous_clampTrajectory tn tn1 γ1 hγ1cont
        have hclamp2cont : Continuous clamp2 := continuous_clampTrajectory tn tn1 γ2 hγ2cont
        have hclamp1eqOn : EqOn clamp1 γ1 (Icc tn tn1) := clampTrajectory_eqOn tn tn1 γ1
        have hclamp2eqOn : EqOn clamp2 γ2 (Icc tn tn1) := clampTrajectory_eqOn tn tn1 γ2
        have hclamp1ball : ∀ t : ℝ, clamp1 t ∈ Metric.closedBall xn 1 :=
          clampTrajectory_mem_closedBall tn tn1 htntn1 γ1 xn 1 hball1
        have hclamp2ball : ∀ t : ℝ, clamp2 t ∈ Metric.closedBall xn 1 :=
          clampTrajectory_mem_closedBall tn tn1 htntn1 γ2 xn 1 hball2
        have hcpl' := hcplAt tn xn hxnR (tn1 - tn) hstep.1 hstep.2
        have htnval : ((⟨tn, le_refl tn, by linarith [hstep.1]⟩ :
            Set.Icc tn (tn + (tn1 - tn))) : ℝ) = tn := rfl
        have hclamp1sol : ∀ t ∈ Set.Icc tn (tn + (tn1 - tn)), clamp1 t
            = caratheodoryPicard
                (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u)
                (⟨tn, le_refl tn, by linarith [hstep.1]⟩ : Set.Icc tn (tn + (tn1 - tn))) xn
                clamp1 t := by
          intro t ht
          rw [caratheodoryPicard_apply, htnval]
          have htIcctn : t ∈ Icc tn tn1 := ⟨ht.1, by have := ht.2; linarith⟩
          have hTIcc : t ∈ Icc t0 T := ⟨le_trans ht0tn htIcctn.1, le_trans htIcctn.2 htn1_le_T⟩
          have hintTnT : IntervalIntegrable
              (fun r => F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r
                (γ1 r)) volume tn t := by
            apply hCarath.comp_intervalIntegrable hγ1cont (intervalIntegrable_const (c := M))
            rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
            apply Filter.Eventually.of_forall
            intro r hr
            have hrIcc : r ∈ Icc t0 T := by
              rw [Set.uIoc_of_le htIcctn.1] at hr
              exact ⟨le_trans ht0tn hr.1.le, le_trans hr.2 hTIcc.2⟩
            exact hFbound1 r hrIcc
          have hcongrClamp : (∫ s in tn..t,
              F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u s (clamp1 s))
              = ∫ s in tn..t, F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
                  kappa3 u s (γ1 s) := by
            apply intervalIntegral.integral_congr
            intro s hs
            have hsIcctn : s ∈ Icc tn tn1 := by
              rw [Set.uIcc_of_le htIcctn.1] at hs
              exact ⟨hs.1, le_trans hs.2 htIcctn.2⟩
            show F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u s
                (clamp1 s)
              = F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u s (γ1 s)
            rw [hclamp1eqOn hsIcctn]
          rw [hclamp1eqOn htIcctn, hxndef, hsol1 t hTIcc, hsol1 tn ⟨ht0tn, htnT⟩, add_assoc,
            hcongrClamp,
            intervalIntegral.integral_add_adjacent_intervals (hint1 tn ⟨ht0tn, htnT⟩) hintTnT]
        have hclamp2sol : ∀ t ∈ Set.Icc tn (tn + (tn1 - tn)), clamp2 t
            = caratheodoryPicard
                (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u)
                (⟨tn, le_refl tn, by linarith [hstep.1]⟩ : Set.Icc tn (tn + (tn1 - tn))) xn
                clamp2 t := by
          intro t ht
          rw [caratheodoryPicard_apply, htnval]
          have htIcctn : t ∈ Icc tn tn1 := ⟨ht.1, by have := ht.2; linarith⟩
          have hTIcc : t ∈ Icc t0 T := ⟨le_trans ht0tn htIcctn.1, le_trans htIcctn.2 htn1_le_T⟩
          have hintTnT : IntervalIntegrable
              (fun r => F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u r
                (γ2 r)) volume tn t := by
            apply hCarath.comp_intervalIntegrable hγ2cont (intervalIntegrable_const (c := M))
            rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
            apply Filter.Eventually.of_forall
            intro r hr
            have hrIcc : r ∈ Icc t0 T := by
              rw [Set.uIoc_of_le htIcctn.1] at hr
              exact ⟨le_trans ht0tn hr.1.le, le_trans hr.2 hTIcc.2⟩
            exact hFbound2 r hrIcc
          have hcongrClamp : (∫ s in tn..t,
              F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u s (clamp2 s))
              = ∫ s in tn..t, F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2
                  kappa3 u s (γ2 s) := by
            apply intervalIntegral.integral_congr
            intro s hs
            have hsIcctn : s ∈ Icc tn tn1 := by
              rw [Set.uIcc_of_le htIcctn.1] at hs
              exact ⟨hs.1, le_trans hs.2 htIcctn.2⟩
            show F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u s
                (clamp2 s)
              = F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u s (γ2 s)
            rw [hclamp2eqOn hsIcctn]
          rw [hclamp2eqOn htIcctn, hxneq.symm, hsol2 t hTIcc, hsol2 tn ⟨ht0tn, htnT⟩, add_assoc,
            hcongrClamp,
            intervalIntegral.integral_add_adjacent_intervals (hint2 tn ⟨ht0tn, htnT⟩) hintTnT]
        have heqLocal : EqOn clamp1 clamp2 (Icc tn (tn + (tn1 - tn))) :=
          eqOn_of_isCaratheodorySolutionOn hcpl'
            (Metric.mem_closedBall_self (NNReal.coe_nonneg _))
            hclamp1cont hclamp2cont hclamp1ball hclamp2ball hclamp1sol hclamp2sol
        have heqTn1eq : tn + (tn1 - tn) = tn1 := by ring
        rw [heqTn1eq] at heqLocal
        have heqStep : EqOn γ1 γ2 (Icc tn tn1) := by
          intro t ht
          rw [← hclamp1eqOn ht, ← hclamp2eqOn ht]
          exact heqLocal ht
        intro t ht
        rcases le_total t tn with hle | hge
        · exact ih ⟨ht.1, hle⟩
        · exact heqStep ⟨hge, ht.2⟩
    obtain ⟨n, hn⟩ := Archimedean.arch (T - t0) hΔtpos
    have hn' : T - t0 ≤ (n : ℝ) * Δt := by rwa [nsmul_eq_mul] at hn
    have hnT : min (t0 + (n : ℝ) * Δt) T = T := min_eq_right (by linarith)
    have hkeyres := key n
    rwa [hnT] at hkeyres

end IWS
