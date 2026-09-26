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
au prix d'une redite d'une centaine de lignes. -/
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
      ∀ t : ℝ, ‖F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ t)‖
        ≤ boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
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
  refine ⟨γ, hγcont, hγt0eq, hsol, fun t => ?_⟩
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

end IWS
