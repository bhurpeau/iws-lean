import IWS.Core.NonExplosion.DiniBounds

set_option linter.style.header false

namespace IWS

open MeasureTheory Set Filter Topology
open scoped Matrix NNReal RealInnerProductSpace

variable {N d : ℕ}

/-! ## `Y(t)=max_i(‖H_i(t)‖+‖V_i(t)‖)` et sa borne de Dini (Annexe A)

On suppose ici `N≠0` (`[NeZero N]`, un graphe a au moins un nœud) pour que `Fin N` soit non vide
et que le max `Finset.sup'` (qui n'a pas besoin d'un élément neutre, contrairement à `Finset.sup`)
soit défini. -/

section MaxOverNodes

variable [NeZero N]

/-- `Fin N` est non vide dès que `N≠0` — évite de dépendre d'une instance `Nonempty (Fin N)`
implicite. -/
theorem finUniv_nonempty : (Finset.univ : Finset (Fin N)).Nonempty :=
  ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, Finset.mem_univ _⟩

/-- `Y(t)=max_i(‖H_i(t)‖+‖V_i(t)‖)` (Annexe A, juste après la borne de Dini sur la somme
`‖H_i‖+‖V_i‖`). -/
noncomputable def Y (z : ℝ → ContinuousState N d) (t : ℝ) : ℝ :=
  Finset.univ.sup' finUniv_nonempty (fun i => ‖(z t).H i‖ + ‖(z t).V i‖)

/-- Chaque `‖H_i‖+‖V_i‖` est majoré par `Y`. -/
theorem le_Y (z : ℝ → ContinuousState N d) (t : ℝ) (i : Fin N) :
    ‖(z t).H i‖ + ‖(z t).V i‖ ≤ Y z t := by
  show ‖(z t).H i‖ + ‖(z t).V i‖
    ≤ Finset.univ.sup' finUniv_nonempty (fun i => ‖(z t).H i‖ + ‖(z t).V i‖)
  exact Finset.le_sup' (fun i => ‖(z t).H i‖ + ‖(z t).V i‖) (Finset.mem_univ i)

/-- `Y(t)≥0` (max de quantités positives, via le nœud témoin `0`). -/
theorem Y_nonneg (z : ℝ → ContinuousState N d) (t : ℝ) : (0 : ℝ) ≤ Y z t := by
  have hle := le_Y z t (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N)
  have hnn : (0 : ℝ) ≤ ‖(z t).H (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N)‖
      + ‖(z t).V (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N)‖ := by positivity
  linarith

/-- **Borne de Dini pour `Y`** (forme "Eventually"), combinant `eventually_slope_sum_lt` sur TOUS
les `i` (`Filter.eventually_all`, `Fin N` fini) puis l'inégalité `y_i(zz)<y_i(t)+r(zz-t)` sommée
au max (`Finset.sup'_lt_iff`). Annexe A : `D⁺Y(t)≤Y(t)+B`, juste avant l'inégalité de Grönwall. -/
theorem eventually_slope_Y_lt (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t0 t : ℝ) (z : ℝ → ContinuousState N d)
    (umax : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (hu : ∀ i, ‖u t i‖ ≤ umax)
    (hzV : ∀ i, Continuous (fun s => (z s).V i))
    (hvolterra : ∀ i, ∀ s, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hd : ∀ i, HasDerivWithinAt (fun s => (z s).V i)
      (F_A_V G lam gamma0 gamma1 zeta u t (z t) i) (Ici t) t)
    (r : ℝ) (hr : Y z t + (|zeta| * Real.sqrt d + umax) < r) :
    ∀ᶠ zz in 𝓝[>] t, (zz - t)⁻¹ * (Y z zz - Y z t) < r := by
  have hall : ∀ i, ∀ᶠ zz in 𝓝[>] t,
      (zz - t)⁻¹ * ((‖(z zz).H i‖ + ‖(z zz).V i‖) - (‖(z t).H i‖ + ‖(z t).V i‖)) < r := by
    intro i
    exact eventually_slope_sum_lt G lam gamma0 gamma1 zeta u t0 t z i umax hlam hgamma0 hgamma1
      (hu i) (hzV i) (hvolterra i) (hd i) r (lt_of_le_of_lt (by linarith [le_Y z t i]) hr)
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

/-- **Borne sur `deriv Y`**, combinant `eventually_slope_Y_lt` — même schéma que
`deriv_norm_H_le`/`deriv_norm_V_le`/`deriv_norm_sum_le` (cas `DifferentiableAt`/pas, puis passage
à la limite via `le_of_tendsto_frequently_le`). C'est `D⁺Y(t)≤Y(t)+B` de l'Annexe A. -/
theorem deriv_Y_le (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t0 t : ℝ) (z : ℝ → ContinuousState N d)
    (umax : ℝ) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (hu : ∀ i, ‖u t i‖ ≤ umax)
    (hzV : ∀ i, Continuous (fun s => (z s).V i))
    (hvolterra : ∀ i, ∀ s, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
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
    have hev := eventually_slope_Y_lt G lam gamma0 gamma1 zeta u t0 t z umax hlam hgamma0 hgamma1
      hu hzV hvolterra hd (Y z t + (|zeta| * Real.sqrt d + umax) + eps) (by linarith)
    have hDle := le_of_tendsto_frequently_le htendsto (hev.frequently.mono fun x hx => hx.le)
    linarith
  · rw [deriv_zero_of_not_differentiableAt hdiff]
    have h1 := Y_nonneg z t
    have h2 : (0 : ℝ) ≤ |zeta| * Real.sqrt d := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have h3 : (0 : ℝ) ≤ umax :=
      le_trans (norm_nonneg _) (hu (⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ : Fin N))
    linarith

omit [NeZero N] in
/-- `H_i` est continue : elle est dérivable EN TOUT point (`hasDerivAt_H_of_volterra`), donc a
fortiori continue. -/
theorem continuous_H_of_volterra (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzV : Continuous (fun s => (z s).V i))
    (hvolterra : ∀ s, (z s).H i = (z t0).H i + ∫ u in t0..s, F_A_H (z u) i) :
    Continuous (fun s => (z s).H i) :=
  continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_H_of_volterra z i t0 hzV hvolterra s).continuousAt

/-- **`Y` est continue** : max fini (`Fin N`) de fonctions continues
(`Continuous.finset_sup'_apply`, mathlib, `Topology/Order/Lattice.lean`), chacune somme des
normes de `H_i` (continue par `continuous_H_of_volterra`) et `V_i` (continue par hypothèse). -/
theorem continuous_Y (z : ℝ → ContinuousState N d) (t0 : ℝ)
    (hzV : ∀ i, Continuous (fun s => (z s).V i))
    (hvolterra : ∀ i, ∀ s, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i) :
    Continuous (fun t => Y z t) := by
  show Continuous (fun t => Finset.univ.sup' finUniv_nonempty
    (fun i => ‖(z t).H i‖ + ‖(z t).V i‖))
  exact Continuous.finset_sup'_apply finUniv_nonempty fun i _ =>
    (continuous_H_of_volterra z i t0 (hzV i) (hvolterra i)).norm.add (hzV i).norm


/-! ### Caractère lipschitzien de `H_i` sur un compact, via sa seule équation de Volterra

Première brique de l'absolue continuité de `Y` (nécessaire pour appliquer le théorème
fondamental du calcul aux fonctions AC, `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`,
à la toute dernière étape de Grönwall). Contrairement à `continuous_H_of_volterra`, la preuve
n'utilise PAS la dérivabilité en tout point : c'est l'estimation intégrale élémentaire
`‖∫_y^x F‖ ≤ M|x-y|` (mathlib, `intervalIntegral.norm_integral_le_of_norm_le_const`), appliquée à
l'intégrande `F_A_H(z(·))=V_i(·)` de l'équation de Volterra, borné par hypothèse sur `[a,b]`. -/
omit [NeZero N] in
theorem lipschitzOnWith_H_of_volterra (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzV : Continuous (fun s => (z s).V i))
    (hvolterra : ∀ s, (z s).H i = (z t0).H i + ∫ u in t0..s, F_A_H (z u) i)
    (a b : ℝ) (M : ℝ≥0) (hM : ∀ s ∈ Set.Icc a b, ‖(z s).V i‖ ≤ (M : ℝ)) :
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
    rw [hvolterra x, hvolterra y, ← hsub]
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

omit [NeZero N] in
/-- Même énoncé pour `‖H_i·‖` : composition de `lipschitzOnWith_H_of_volterra` avec la norme,
elle-même globalement `1`-lipschitzienne (`lipschitzWith_one_norm'`, mathlib,
`Analysis/Normed/Group/Uniform.lean`). -/
theorem lipschitzOnWith_norm_H_of_volterra (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzV : Continuous (fun s => (z s).V i))
    (hvolterra : ∀ s, (z s).H i = (z t0).H i + ∫ u in t0..s, F_A_H (z u) i)
    (a b : ℝ) (M : ℝ≥0) (hM : ∀ s ∈ Set.Icc a b, ‖(z s).V i‖ ≤ (M : ℝ)) :
    LipschitzOnWith M (fun s => ‖(z s).H i‖) (Set.Icc a b) := by
  have hH := lipschitzOnWith_H_of_volterra z i t0 hzV hvolterra a b M hM
  have hnorm : LipschitzOnWith 1 (norm : InternalVec d → ℝ) Set.univ :=
    lipschitzWith_one_norm.lipschitzOnWith
  have hcomp := hnorm.comp hH (Set.mapsTo_univ _ _)
  rw [one_mul] at hcomp
  exact hcomp


/-! ### Caractère lipschitzien de `V_i` sur un compact, via sa propre équation de Volterra

Analogue de `lipschitzOnWith_H_of_volterra` pour `V_i`. Contrairement à `H_i`, l'intégrande
`F_A_V` n'est PAS nécessairement continue en `t` (sa dépendance temporelle passe par l'entrée
seulement mesurable `u`) : on ne peut donc pas déduire l'intégrabilité de la continuité comme
pour `hcont.intervalIntegrable` ci-dessus, et `hintV` est fournie séparément (exactement comme
`hint` dans `volterra_H_of_bundle`/`volterra_V_of_bundle`). L'argument lui-même — estimation
intégrale élémentaire sur l'intégrande borné — est identique à celui de `H_i` et n'utilise
toujours aucune dérivabilité. -/
omit [NeZero N] in
theorem lipschitzOnWith_V_of_volterra (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hvolterra : ∀ s, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (a b : ℝ) (M : ℝ≥0)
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
    rw [hvolterra x, hvolterra y, ← hsub]
    abel
  rw [dist_eq_norm, hdiff]
  have hincl : Set.uIoc y x ⊆ Set.Icc a b :=
    Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hy hx)
  have hbound : ∀ w ∈ Set.uIoc y x, ‖F_A_V G lam gamma0 gamma1 zeta u w (z w) i‖ ≤ (M : ℝ) :=
    fun w hw => hM w (hincl hw)
  calc ‖∫ w in y..x, F_A_V G lam gamma0 gamma1 zeta u w (z w) i‖ ≤ (M : ℝ) * |x - y| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (M : ℝ) * dist x y := by rw [Real.dist_eq]

omit [NeZero N] in
/-- Même énoncé pour `‖V_i·‖`, par composition avec la norme (`lipschitzWith_one_norm`), comme
pour `lipschitzOnWith_norm_H_of_volterra`. -/
theorem lipschitzOnWith_norm_V_of_volterra (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hvolterra : ∀ s, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (a b : ℝ) (M : ℝ≥0)
    (hM : ∀ s ∈ Set.Icc a b, ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ)) :
    LipschitzOnWith M (fun s => ‖(z s).V i‖) (Set.Icc a b) := by
  have hV := lipschitzOnWith_V_of_volterra G lam gamma0 gamma1 zeta u z i t0 hvolterra hintV a b M
    hM
  have hnorm : LipschitzOnWith 1 (norm : InternalVec d → ℝ) Set.univ :=
    lipschitzWith_one_norm.lipschitzOnWith
  have hcomp := hnorm.comp hV (Set.mapsTo_univ _ _)
  rw [one_mul] at hcomp
  exact hcomp

omit [NeZero N] in
/-- **`y_i:=‖H_i‖+‖V_i‖` est lipschitzienne** sur `[a,b]`, somme des deux morceaux lipschitziens
`lipschitzOnWith_norm_H_of_volterra`/`lipschitzOnWith_norm_V_of_volterra` (même borne uniforme `M`
pour les deux, comme dans la majoration sur les compacts de l'Annexe A). Mathlib n'a pas de
combinateur `LipschitzOnWith.add` tout fait : l'argument (inégalité triangulaire sur `dist`) est
refait à la main. -/
theorem lipschitzOnWith_sum_of_volterra (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzV : Continuous (fun s => (z s).V i))
    (hvolterraH : ∀ s, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hvolterraV : ∀ s, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (a b : ℝ) (M : ℝ≥0)
    (hMH : ∀ s ∈ Set.Icc a b, ‖(z s).V i‖ ≤ (M : ℝ))
    (hMV : ∀ s ∈ Set.Icc a b, ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ)) :
    LipschitzOnWith (M + M) (fun s => ‖(z s).H i‖ + ‖(z s).V i‖) (Set.Icc a b) := by
  have hH := lipschitzOnWith_norm_H_of_volterra z i t0 hzV hvolterraH a b M hMH
  have hV := lipschitzOnWith_norm_V_of_volterra G lam gamma0 gamma1 zeta u z i t0 hvolterraV hintV
    a b M hMV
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

/-- **`Y` est lipschitzienne** sur `[a,b]` : combine `lipschitzOnWith_sum_of_volterra` sur TOUS les
nœuds via le même argument de double majoration du max que `eventually_slope_Y_lt`
(`Finset.sup'_le` de chaque côté, au lieu de `Finset.sup'_lt_iff`). Avant-dernière brique de
l'absolue continuité de `Y` : `LipschitzOnWith.absolutelyContinuousOnInterval` (mathlib,
`MeasureTheory/Function/AbsolutelyContinuous.lean`) donnera directement le résultat voulu. -/
theorem lipschitzOnWith_Y_of_volterra (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (z : ℝ → ContinuousState N d) (t0 : ℝ)
    (hzV : ∀ i, Continuous (fun s => (z s).V i))
    (hvolterraH : ∀ i, ∀ s, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hvolterraV : ∀ i, ∀ s, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ i, ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (a b : ℝ) (M : ℝ≥0)
    (hMH : ∀ i, ∀ s ∈ Set.Icc a b, ‖(z s).V i‖ ≤ (M : ℝ))
    (hMV : ∀ i, ∀ s ∈ Set.Icc a b, ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ)) :
    LipschitzOnWith (M + M) (fun s => Y z s) (Set.Icc a b) := by
  have hall : ∀ i, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      dist (‖(z x).H i‖ + ‖(z x).V i‖) (‖(z y).H i‖ + ‖(z y).V i‖) ≤ ↑(M + M) * dist x y :=
    fun i => lipschitzOnWith_iff_dist_le_mul.mp
      (lipschitzOnWith_sum_of_volterra G lam gamma0 gamma1 zeta u z i t0 (hzV i)
        (hvolterraH i) (hvolterraV i) (hintV i) a b M (hMH i) (hMV i))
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

/-- **`Y` est absolument continue** sur `[a,b]` (au sens non ordonné `Set.uIcc`, comme le veut
`AbsolutelyContinuousOnInterval`) : conséquence directe de `lipschitzOnWith_Y_of_volterra`, via
`LipschitzOnWith.absolutelyContinuousOnInterval` (mathlib,
`MeasureTheory/Function/AbsolutelyContinuous.lean`). Puisque `Set.uIcc a b` est, par définition,
`Set.Icc (a⊓b) (a⊔b)`, il suffit d'instancier `lipschitzOnWith_Y_of_volterra` en `(a⊓b,a⊔b)` : pas
de réécriture nécessaire. Avant-dernière étape de l'Annexe A : reste le théorème fondamental du
calcul pour les fonctions AC, puis l'astuce `ψ` pour conclure Grönwall. -/
theorem absolutelyContinuousOnInterval_Y_of_volterra (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (z : ℝ → ContinuousState N d) (t0 : ℝ)
    (hzV : ∀ i, Continuous (fun s => (z s).V i))
    (hvolterraH : ∀ i, ∀ s, (z s).H i = (z t0).H i + ∫ w in t0..s, F_A_H (z w) i)
    (hvolterraV : ∀ i, ∀ s, (z s).V i
      = (z t0).V i + ∫ w in t0..s, F_A_V G lam gamma0 gamma1 zeta u w (z w) i)
    (hintV : ∀ i, ∀ p q, IntervalIntegrable
      (fun w => F_A_V G lam gamma0 gamma1 zeta u w (z w) i) volume p q)
    (a b : ℝ) (M : ℝ≥0)
    (hMH : ∀ i, ∀ s ∈ Set.uIcc a b, ‖(z s).V i‖ ≤ (M : ℝ))
    (hMV : ∀ i, ∀ s ∈ Set.uIcc a b, ‖F_A_V G lam gamma0 gamma1 zeta u s (z s) i‖ ≤ (M : ℝ)) :
    AbsolutelyContinuousOnInterval (fun s => Y z s) a b :=
  (lipschitzOnWith_Y_of_volterra G lam gamma0 gamma1 zeta u z t0 hzV hvolterraH hvolterraV hintV
    (a ⊓ b) (a ⊔ b) M hMH hMV).absolutelyContinuousOnInterval

/-- **Inégalité intégrale pour `Y`**, via le théorème fondamental du calcul pour les fonctions
absolument continues (`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`) combiné à la borne
de Dini presque partout sur `[t0,T]` (obtenue de `deriv_Y_le`, valable là où l'hypothèse `hd` —
dérivabilité p.p. de `V_i` le long d'une trajectoire de Carathéodory — est satisfaite : c'est
exactement presque partout). Contrairement à `deriv_Y_le` elle-même (ponctuelle, seulement là où
`hd` est disponible), cette inégalité vaut pour TOUT `T` : c'est tout l'intérêt du détour par
l'absolue continuité plutôt que par le lemme de Grönwall "brut" de mathlib
(`le_gronwallBound_of_liminf_deriv_right_le`, `Analysis/ODE/Gronwall.lean`), qui exigerait la borne
de Dini PARTOUT et non presque partout. -/
theorem integral_deriv_Y_le (z : ℝ → ContinuousState N d) (t0 T B : ℝ) (hT : t0 ≤ T)
    (hAC : AbsolutelyContinuousOnInterval (fun s => Y z s) t0 T)
    (hcont : Continuous (fun s => Y z s))
    (hDini : ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), deriv (fun s => Y z s) t ≤ Y z t + B) :
    Y z T ≤ Y z t0 + ∫ s in t0..T, (Y z s + B) := by
  have hFTC : (∫ x in t0..T, deriv (fun s => Y z s) x) = Y z T - Y z t0 :=
    hAC.integral_deriv_eq_sub
  have hIntDeriv : IntervalIntegrable (deriv (fun s => Y z s)) volume t0 T :=
    hAC.intervalIntegrable_deriv
  have hIntBound : IntervalIntegrable (fun s => Y z s + B) volume t0 T :=
    (hcont.add continuous_const).intervalIntegrable t0 T
  have hmono : (∫ u in t0..T, deriv (fun s => Y z s) u) ≤ ∫ u in t0..T, (Y z u + B) :=
    intervalIntegral.integral_mono_ae_restrict hT hIntDeriv hIntBound hDini
  linarith [hFTC, hmono]

/-- **Version "pour tout `t≤T`"** de `integral_deriv_Y_le` : restreint `hAC`/`hDini` de `[t0,T]` à
`[t0,t]` (`AbsolutelyContinuousOnInterval.mono`, `ae_restrict_of_ae_restrict_of_subset`) pour
appliquer `integral_deriv_Y_le` à chaque `t∈[t0,T]` individuellement. C'est la forme nécessaire
pour la comparaison de Grönwall finale : il faut `Y(t)≤φ(t)` en TOUT point, pas seulement en `T`. -/
theorem integral_deriv_Y_le_forall (z : ℝ → ContinuousState N d) (t0 T B : ℝ) (hT : t0 ≤ T)
    (hAC : AbsolutelyContinuousOnInterval (fun s => Y z s) t0 T)
    (hcont : Continuous (fun s => Y z s))
    (hDini : ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), deriv (fun s => Y z s) t ≤ Y z t + B) :
    ∀ t ∈ Set.Icc t0 T, Y z t ≤ Y z t0 + ∫ s in t0..t, (Y z s + B) := by
  intro t ht
  have ht0t : t0 ≤ t := ht.1
  have hsub : Set.Icc t0 t ⊆ Set.Icc t0 T := Set.Icc_subset_Icc_right ht.2
  have hACt : AbsolutelyContinuousOnInterval (fun s => Y z s) t0 t := by
    apply hAC.mono
    rw [Set.uIcc_of_le ht0t, Set.uIcc_of_le hT]
    exact hsub
  have hDinit : ∀ᵐ s ∂volume.restrict (Set.Icc t0 t), deriv (fun s => Y z s) s ≤ Y z s + B :=
    ae_restrict_of_ae_restrict_of_subset hsub hDini
  exact integral_deriv_Y_le z t0 t B ht0t hACt hcont hDinit

/-- Fonction auxiliaire `φ(t):=Y(t0)+∫_{t0}^t(Y(s)+B)ds` de la dernière étape de Grönwall :
contrairement à `Y`, elle est dérivable EN TOUT point (théorème fondamental du calcul pour
intégrande continue, `intervalIntegral.integral_hasDerivAt_right` — même schéma que
`hasDerivAt_H_of_volterra`), ce qui permettra d'appliquer directement le lemme de Grönwall "brut"
de mathlib (`le_gronwallBound_of_liminf_deriv_right_le`) à `φ`, sans les subtilités p.p. propres à
`Y`. -/
private noncomputable def phiOfY (z : ℝ → ContinuousState N d) (t0 B : ℝ) (t : ℝ) : ℝ :=
  Y z t0 + ∫ s in t0..t, (Y z s + B)

private theorem hasDerivAt_phiOfY (z : ℝ → ContinuousState N d) (t0 B : ℝ)
    (hcont : Continuous (fun s => Y z s)) (x : ℝ) :
    HasDerivAt (phiOfY z t0 B) (Y z x + B) x := by
  show HasDerivAt (fun t => Y z t0 + ∫ s in t0..t, (Y z s + B)) (Y z x + B) x
  have hcontB : Continuous (fun s => Y z s + B) := hcont.add continuous_const
  have hint := intervalIntegral.integral_hasDerivAt_right (hcontB.intervalIntegrable t0 x)
    (hcontB.stronglyMeasurableAtFilter volume (𝓝 x)) hcontB.continuousAt
  exact hint.const_add (Y z t0)

/-- **Grönwall pour `Y`** : le résultat encadré de l'Annexe A,
`Y(t)≤(Y(t0)+B)e^{t-t0}-B`. Combine `integral_deriv_Y_le_forall` (`Y≤φ` en tout point de `[t0,T]`)
et le lemme de Grönwall "brut" de mathlib appliqué à `φ` (dérivable PARTOUT, donc sans les
subtilités p.p. de `Y`) : `le_gronwallBound_of_liminf_deriv_right_le`
(`Analysis/ODE/Gronwall.lean`). Le calcul de `gronwallBound(Y(t0),1,B,T-t0)` se simplifie
exactement en `(Y(t0)+B)e^{T-t0}-B`. -/
theorem gronwall_Y (z : ℝ → ContinuousState N d) (t0 T B : ℝ) (hT : t0 ≤ T)
    (hAC : AbsolutelyContinuousOnInterval (fun s => Y z s) t0 T)
    (hcont : Continuous (fun s => Y z s))
    (hDini : ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), deriv (fun s => Y z s) t ≤ Y z t + B) :
    Y z T ≤ (Y z t0 + B) * Real.exp (T - t0) - B := by
  have hle : ∀ t ∈ Set.Icc t0 T, Y z t ≤ phiOfY z t0 B t :=
    integral_deriv_Y_le_forall z t0 T B hT hAC hcont hDini
  have hφderiv : ∀ x, HasDerivAt (phiOfY z t0 B) (Y z x + B) x :=
    hasDerivAt_phiOfY z t0 B hcont
  have hφcont : ContinuousOn (phiOfY z t0 B) (Set.Icc t0 T) :=
    fun x _ => (hφderiv x).continuousAt.continuousWithinAt
  have hφa : phiOfY z t0 B t0 ≤ Y z t0 := by
    show Y z t0 + ∫ s in t0..t0, (Y z s + B) ≤ Y z t0
    rw [intervalIntegral.integral_same, add_zero]
  have hbound : ∀ x ∈ Set.Ico t0 T, Y z x + B ≤ 1 * phiOfY z t0 B x + B := by
    intro x hx
    have h1 := hle x ⟨hx.1, hx.2.le⟩
    linarith
  have hslope : ∀ x ∈ Set.Ico t0 T, ∀ r, Y z x + B < r →
      ∃ᶠ zz in 𝓝[>] x, (zz - x)⁻¹ * (phiOfY z t0 B zz - phiOfY z t0 B x) < r := by
    intro x _ r hr
    exact (eventually_slope_le (hφderiv x).hasDerivWithinAt hr).frequently
  have hgron := le_gronwallBound_of_liminf_deriv_right_le hφcont hslope hφa hbound
  have hfin := hgron T ⟨hT, le_refl T⟩
  have heq : gronwallBound (Y z t0) 1 B (T - t0) = (Y z t0 + B) * Real.exp (T - t0) - B := by
    have h := congrFun
      (gronwallBound_of_K_ne_0 (δ := Y z t0) (K := (1 : ℝ)) (ε := B) one_ne_zero) (T - t0)
    simp only [one_mul, div_one] at h
    rw [h]; ring
  rw [heq] at hfin
  have hYT := hle T ⟨hT, le_refl T⟩
  linarith [hYT, hfin]

/-- **Version "pour tout `t≤T`"** de `gronwall_Y` : extrait la borne pour CHAQUE `t∈[t0,T]`, pas
seulement au point terminal `T` — nécessaire pour borner `Y` (et donc `H`,`V`) uniformément sur
tout un intervalle `[t0,t]`, ingrédient requis par la borne sur `P` (`abs_P_le_max`, section
suivante), qui a besoin d'une constante `R` valable sur tout l'intervalle d'intégration, pas
seulement à l'instant final. Même démonstration que `gronwall_Y`, en conservant la quantification
universelle de `le_gronwallBound_of_liminf_deriv_right_le` au lieu de la spécialiser en `T`. -/
theorem gronwall_Y_forall (z : ℝ → ContinuousState N d) (t0 T B : ℝ) (hT : t0 ≤ T)
    (hAC : AbsolutelyContinuousOnInterval (fun s => Y z s) t0 T)
    (hcont : Continuous (fun s => Y z s))
    (hDini : ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), deriv (fun s => Y z s) t ≤ Y z t + B) :
    ∀ t ∈ Set.Icc t0 T, Y z t ≤ (Y z t0 + B) * Real.exp (t - t0) - B := by
  have hle : ∀ t ∈ Set.Icc t0 T, Y z t ≤ phiOfY z t0 B t :=
    integral_deriv_Y_le_forall z t0 T B hT hAC hcont hDini
  have hφderiv : ∀ x, HasDerivAt (phiOfY z t0 B) (Y z x + B) x :=
    hasDerivAt_phiOfY z t0 B hcont
  have hφcont : ContinuousOn (phiOfY z t0 B) (Set.Icc t0 T) :=
    fun x _ => (hφderiv x).continuousAt.continuousWithinAt
  have hφa : phiOfY z t0 B t0 ≤ Y z t0 := by
    show Y z t0 + ∫ s in t0..t0, (Y z s + B) ≤ Y z t0
    rw [intervalIntegral.integral_same, add_zero]
  have hbound : ∀ x ∈ Set.Ico t0 T, Y z x + B ≤ 1 * phiOfY z t0 B x + B := by
    intro x hx
    have h1 := hle x ⟨hx.1, hx.2.le⟩
    linarith
  have hslope : ∀ x ∈ Set.Ico t0 T, ∀ r, Y z x + B < r →
      ∃ᶠ zz in 𝓝[>] x, (zz - x)⁻¹ * (phiOfY z t0 B zz - phiOfY z t0 B x) < r := by
    intro x _ r hr
    exact (eventually_slope_le (hφderiv x).hasDerivWithinAt hr).frequently
  have hgron := le_gronwallBound_of_liminf_deriv_right_le hφcont hslope hφa hbound
  intro t ht
  have h1 := hgron t ht
  have heq : gronwallBound (Y z t0) 1 B (t - t0) = (Y z t0 + B) * Real.exp (t - t0) - B := by
    have h := congrFun
      (gronwallBound_of_K_ne_0 (δ := Y z t0) (K := (1 : ℝ)) (ε := B) one_ne_zero) (t - t0)
    simp only [one_mul, div_one] at h
    rw [h]; ring
  rw [heq] at h1
  have h2 := hle t ht
  linarith [h1, h2]

end MaxOverNodes

/-! ## Variation de la constante pour `P_i`

Dernière pièce de la section « Absence d'explosion en temps fini » (Annexe A) : `P_i` vérifie
`Ṗ_i+κ₃P_i=κ₁‖H_i‖₂+κ₂‖V_i‖₂` (`F_A_P`, `IWS/Core/VectorField.lean`), une équation linéaire
scalaire de MÊME STRUCTURE que celle de `τ_i` (`τ̇_i=α\tanh((ÃH)_i)-βτ_i`) — même argument du
facteur intégrant, simplifié ici en arithmétique réelle ordinaire (`*` au lieu de `•`) puisque
`P_i:ℝ` plutôt que `P_i:InternalVec d`. -/

/-- Continuité de `F_A_P` composée le long d'une trajectoire (analogue de
`continuous_F_A_tau_apply`), nécessaire pour appliquer le théorème fondamental du calcul. -/
private theorem continuous_F_A_P_apply (kappa1 kappa2 kappa3 : ℝ)
    (z : ℝ → ContinuousState N d) (i : Fin N)
    (hzH : Continuous (fun s => (z s).H i)) (hzV : Continuous (fun s => (z s).V i))
    (hzP : Continuous (fun s => (z s).P i)) :
    Continuous (fun s => F_A_P kappa1 kappa2 kappa3 (z s) i) := by
  show Continuous (fun s => kappa1 * ‖(z s).H i‖ + kappa2 * ‖(z s).V i‖ - kappa3 * (z s).P i)
  exact ((hzH.norm.const_mul kappa1).add (hzV.norm.const_mul kappa2)).sub (hzP.const_mul kappa3)

/-- `P_i` est dérivable en tout point le long d'une trajectoire dont `P_i` satisfait l'équation
intégrale associée à `F_A_P` (même schéma que `hasDerivAt_tau_of_volterra`/
`hasDerivAt_H_of_volterra` : différence finie constante + FTC pour intégrande continue). -/
theorem hasDerivAt_P_of_volterra (kappa1 kappa2 kappa3 : ℝ)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 : ℝ)
    (hzH : Continuous (fun s => (z s).H i)) (hzV : Continuous (fun s => (z s).V i))
    (hzP : Continuous (fun s => (z s).P i))
    (hvolterra : ∀ s, (z s).P i
      = (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i)
    (s : ℝ) :
    HasDerivAt (fun s => (z s).P i) (F_A_P kappa1 kappa2 kappa3 (z s) i) s := by
  have hcont : Continuous (fun u => F_A_P kappa1 kappa2 kappa3 (z u) i) :=
    continuous_F_A_P_apply kappa1 kappa2 kappa3 z i hzH hzV hzP
  have hfun_eq : (fun s => (z s).P i)
      = fun s => (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i := funext hvolterra
  rw [hfun_eq]
  have hint := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable t0 s)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt
  exact hint.const_add ((z t0).P i)

/-- Analogue `ContinuousOn` de `continuous_F_A_P_apply`, sur un ensemble `s` quelconque : même
combinaison de continuité (norme, `const_mul`, `add`, `sub`), restreinte à `s`. -/
private theorem continuousOn_F_A_P_apply (kappa1 kappa2 kappa3 : ℝ)
    (z : ℝ → ContinuousState N d) (i : Fin N) (s : Set ℝ)
    (hzH : ContinuousOn (fun t => (z t).H i) s) (hzV : ContinuousOn (fun t => (z t).V i) s)
    (hzP : ContinuousOn (fun t => (z t).P i) s) :
    ContinuousOn (fun t => F_A_P kappa1 kappa2 kappa3 (z t) i) s := by
  show ContinuousOn (fun t => kappa1 * ‖(z t).H i‖ + kappa2 * ‖(z t).V i‖ - kappa3 * (z t).P i) s
  exact ((hzH.norm.const_mul kappa1).add (hzV.norm.const_mul kappa2)).sub (hzP.const_mul kappa3)

/-- **Variante LOCALE de `hasDerivAt_P_of_volterra`** : mêmes hypothèses, mais `hzH`/`hzV`/`hzP`
en `ContinuousOn (Icc t0 t1)` et `hvolterra` restreint à `Icc t0 t1`, conclusion en
`HasDerivWithinAt` plutôt que `HasDerivAt` plein. Exactement ce que porte `IsFlowSegment` (Volterra
restreint au segment) — nécessaire pour recoller `P_i` sur une fenêtre anti-Zénon qui peut
chevaucher plusieurs segments, sans jamais supposer une équation de Volterra globale qui n'a
aucune raison d'exister au niveau d'une `HybridExecution`. Preuve : FTC via
`intervalIntegral.integral_hasDerivWithinAt_right` (variante « within » de
`integral_hasDerivAt_right`, instanciée via l'instance `FTCFilter.nhdsIcc` de mathlib — valide
précisément pour un point `s ∈ Icc t0 t1` avec `s`,`t` (filtres) tous deux `𝓝[Icc t0 t1] s`),
`StronglyMeasurableAtFilter` étant obtenue directement depuis `ContinuousOn.aestronglyMeasurable`
(témoin `Icc t0 t1` lui-même). -/
theorem hasDerivWithinAt_P_of_volterra_on (kappa1 kappa2 kappa3 : ℝ)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 t1 : ℝ)
    (hzH : ContinuousOn (fun s => (z s).H i) (Icc t0 t1))
    (hzV : ContinuousOn (fun s => (z s).V i) (Icc t0 t1))
    (hzP : ContinuousOn (fun s => (z s).P i) (Icc t0 t1))
    (hvolterra : ∀ s ∈ Icc t0 t1, (z s).P i
      = (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i)
    (s : ℝ) (hs : s ∈ Icc t0 t1) :
    HasDerivWithinAt (fun s => (z s).P i) (F_A_P kappa1 kappa2 kappa3 (z s) i) (Icc t0 t1) s := by
  have hcont : ContinuousOn (fun u => F_A_P kappa1 kappa2 kappa3 (z u) i) (Icc t0 t1) :=
    continuousOn_F_A_P_apply kappa1 kappa2 kappa3 z i (Icc t0 t1) hzH hzV hzP
  have hsub : Set.uIcc t0 s ⊆ Icc t0 t1 := by
    rw [Set.uIcc_of_le hs.1]
    exact Set.Icc_subset_Icc (le_refl t0) hs.2
  have hint : IntervalIntegrable (fun u => F_A_P kappa1 kappa2 kappa3 (z u) i) volume t0 s :=
    (hcont.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun u => F_A_P kappa1 kappa2 kappa3 (z u) i)
      (𝓝[Icc t0 t1] s) volume :=
    ⟨Icc t0 t1, self_mem_nhdsWithin, hcont.aestronglyMeasurable measurableSet_Icc⟩
  have hcontWithin : ContinuousWithinAt (fun u => F_A_P kappa1 kappa2 kappa3 (z u) i)
      (Icc t0 t1) s := hcont s hs
  have : Fact (s ∈ Icc t0 t1) := ⟨hs⟩
  have hfd := intervalIntegral.integral_hasDerivWithinAt_right hint (t := Icc t0 t1)
    (s := Icc t0 t1) hmeas hcontWithin
  have hfd2 := hfd.const_add ((z t0).P i)
  exact hfd2.congr hvolterra (hvolterra s hs)

/-- **Bascule dérivée-à-droite locale → globale.** Si `f` a une dérivée dans `Icc a b` en un point
`x∈Icc a b` (typiquement obtenue localement, via `hasDerivWithinAt_P_of_volterra_on` sur UN
segment `Icc a b`, en un point `x` quelconque du segment, pas nécessairement son extrémité gauche
`a`) et que `x<b`, alors elle est valide dans `Ici x` tout entier — seul le comportement de `f`
PRÈS de `x` compte, car `Icc a b` est un voisinage de `x` DANS `Ici x` dès que `a≤x` (`Iio b` est
un voisinage de `x` dans `ℝ` puisque `x<b`, donc `Ici x∩Iio b⊆Icc a b` — tout `y≥x≥a` avec `y<b`
est bien dans `Icc a b` — est un voisinage de `x` dans `Ici x`). Nécessaire pour appliquer
`image_le_of_deriv_right_le_deriv_boundary` (qui exige `Ici x`) à partir d'informations qui ne
sont, par construction d'`IsFlowSegment`, valables que sur UN segment `Icc t0 t1`, sans jamais
supposer que `f` soit définie/dérivable au-delà de `b`. -/
theorem hasDerivWithinAt_Ici_of_Icc {f : ℝ → ℝ} {f' a x b : ℝ} (ha : a ≤ x) (hb : x < b)
    (h : HasDerivWithinAt f f' (Icc a b) x) : HasDerivWithinAt f f' (Ici x) x := by
  have hIio : Iio b ∈ 𝓝 x := Iio_mem_nhds hb
  have hIioWithin : Iio b ∈ 𝓝[Ici x] x := mem_nhdsWithin_of_mem_nhds hIio
  have hInter : Ici x ∩ Iio b ∈ 𝓝[Ici x] x := Filter.inter_mem self_mem_nhdsWithin hIioWithin
  have hsubset : Ici x ∩ Iio b ⊆ Icc a b := fun y hy => ⟨le_trans ha hy.1, hy.2.le⟩
  have hmem : Icc a b ∈ 𝓝[Ici x] x := Filter.mem_of_superset hInter hsubset
  exact HasDerivWithinAt.mono_of_mem_nhdsWithin h hmem

/-- **Variation de la constante pour `Ṗ_i+κ₃P_i=κ₁‖H_i‖₂+κ₂‖V_i‖₂`** : le long d'une trajectoire de
Carathéodory dont `P_i` satisfait l'équation intégrale associée à `F_A_P`, `P_i` satisfait la
représentation explicite
`P_i(t) = e^{-κ₃(t-t₀)}P_i(t₀) + ∫_{t₀}^t e^{-κ₃(t-s)}(κ₁‖H_i(s)‖₂+κ₂‖V_i(s)‖₂)\,ds`
(Annexe A, juste après la borne de Grönwall sur `Y`). Obtenue via le facteur intégrant
`w(s)=e^{κ₃s}P_i(s)` : `w'(s)=e^{κ₃s}·(κ₁‖H_i(s)‖+κ₂‖V_i(s)‖)` (les deux termes en `κ₃P_i(s)`
s'annulent), puis le théorème fondamental du calcul — même preuve que
`tau_eq_variationOfConstants`, en arithmétique réelle scalaire. -/
theorem P_eq_variationOfConstants (kappa1 kappa2 kappa3 : ℝ)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 t : ℝ)
    (hzH : Continuous (fun s => (z s).H i)) (hzV : Continuous (fun s => (z s).V i))
    (hzP : Continuous (fun s => (z s).P i))
    (hvolterra : ∀ s, (z s).P i
      = (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i) :
    (z t).P i
      = Real.exp (-kappa3 * (t - t0)) * (z t0).P i
        + ∫ s in t0..t,
            Real.exp (-kappa3 * (t - s)) * (kappa1 * ‖(z s).H i‖ + kappa2 * ‖(z s).V i‖) := by
  set p : ℝ → ℝ := fun r => (z r).P i with hpdef
  set g : ℝ → ℝ := fun r => kappa1 * ‖(z r).H i‖ + kappa2 * ‖(z r).V i‖ with hgdef
  have hpderiv : ∀ r, HasDerivAt p (g r - kappa3 * p r) r := by
    intro r
    have hd := hasDerivAt_P_of_volterra kappa1 kappa2 kappa3 z i t0 hzH hzV hzP hvolterra r
    have heq : F_A_P kappa1 kappa2 kappa3 (z r) i = g r - kappa3 * p r := rfl
    rwa [heq] at hd
  have hpcont : Continuous p := hzP
  have hgcont : Continuous g := by
    show Continuous (fun r => kappa1 * ‖(z r).H i‖ + kappa2 * ‖(z r).V i‖)
    exact (hzH.norm.const_mul kappa1).add (hzV.norm.const_mul kappa2)
  set w : ℝ → ℝ := fun r => Real.exp (kappa3 * r) * p r with hwdef
  have hwderiv : ∀ r, HasDerivAt w (Real.exp (kappa3 * r) * kappa3 * p r
      + Real.exp (kappa3 * r) * (g r - kappa3 * p r)) r := by
    intro r
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (kappa3 * r))
        (Real.exp (kappa3 * r) * kappa3) r := by
      have h1 : HasDerivAt (fun r : ℝ => kappa3 * r) kappa3 r := by
        simpa using (hasDerivAt_id r).const_mul kappa3
      exact h1.exp
    exact hexp.mul (hpderiv r)
  have hwderiv' : ∀ r, HasDerivAt w (Real.exp (kappa3 * r) * g r) r := by
    intro r
    have hval : Real.exp (kappa3 * r) * kappa3 * p r + Real.exp (kappa3 * r) * (g r - kappa3 * p r)
        = Real.exp (kappa3 * r) * g r := by ring
    have hd := hwderiv r
    rwa [hval] at hd
  have hgint : IntervalIntegrable (fun r => Real.exp (kappa3 * r) * g r) volume t0 t := by
    have hcont : Continuous (fun r => Real.exp (kappa3 * r) * g r) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hgcont
    exact hcont.intervalIntegrable t0 t
  have hFTC : (∫ r in t0..t, Real.exp (kappa3 * r) * g r) = w t - w t0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hwderiv' r) hgint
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

/-- **`P_i` reste positive ou nulle** (Annexe A : « le saut... préserve également `P_i≥0` » —
préservation le long du FLOT CONTINU, préalable implicite à la majoration `Ṗ_i≤(κ₁+κ₂)R_T` de
`annexe-existence-non-zenon`, qui laisse tomber le terme `-κ₃P_i`). Conséquence immédiate de
`P_eq_variationOfConstants` : le préfacteur exponentiel est positif et l'intégrande
`κ₁‖H_i‖+κ₂‖V_i‖` est positif (`κ₁,κ₂≥0`), donc toute la somme reste positive dès que
`P_i(t0)≥0`. -/
theorem P_nonneg (kappa1 kappa2 kappa3 : ℝ) (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2)
    (z : ℝ → ContinuousState N d) (i : Fin N) (t0 t : ℝ) (ht : t0 ≤ t)
    (h0 : 0 ≤ (z t0).P i)
    (hzH : Continuous (fun s => (z s).H i)) (hzV : Continuous (fun s => (z s).V i))
    (hzP : Continuous (fun s => (z s).P i))
    (hvolterra : ∀ s, (z s).P i
      = (z t0).P i + ∫ u in t0..s, F_A_P kappa1 kappa2 kappa3 (z u) i) :
    0 ≤ (z t).P i := by
  rw [P_eq_variationOfConstants kappa1 kappa2 kappa3 z i t0 t hzH hzV hzP hvolterra]
  have hterm1 : 0 ≤ Real.exp (-kappa3 * (t - t0)) * (z t0).P i :=
    mul_nonneg (Real.exp_pos _).le h0
  have hterm2 : 0 ≤ ∫ s in t0..t,
      Real.exp (-kappa3 * (t - s)) * (kappa1 * ‖(z s).H i‖ + kappa2 * ‖(z s).V i‖) := by
    apply intervalIntegral.integral_nonneg ht
    intro s _
    have h1 : 0 ≤ kappa1 * ‖(z s).H i‖ := mul_nonneg hkappa1 (norm_nonneg _)
    have h2 : 0 ≤ kappa2 * ‖(z s).V i‖ := mul_nonneg hkappa2 (norm_nonneg _)
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  linarith [hterm1, hterm2]

end IWS
