import IWS.Vendor.Caratheodory
import Mathlib.Analysis.ODE.PicardLindelof

/-! # Existence-unicité locale de Carathéodory, restreinte en boule (Annexe A,
§annexe-existence-locale)

Porte l'architecture `IsPicardLindelof`/`FunSpace`/`next` de mathlib
(`Mathlib/Analysis/ODE/PicardLindelof.lean`, classique, continu en `t`) vers le cadre de
Carathéodory (`IWS/Vendor/Caratheodory.lean`, seulement mesurable en `t`) : c'est exactement
l'écart qu'exige le .tex — « toute entrée mesurable essentiellement bornée », pas nécessairement
continue (`IWS_ANNEXE_A.tex`, prop:A-existence-unicite-locale).

Ce premier incrément pose l'hypothèse `IsCaratheodoryPicardLindelof` (analogue Carathéodory de
`IsPicardLindelof`) et établit l'intégrabilité de l'intégrande du futur opérateur de Picard
restreint en boule. `FunSpace` (l'espace des courbes `L`-lipschitziennes proches de `x₀`) et
toute son API de base (`compProj`, `mem_closedBall`, l'espace métrique complet induit) sont
réutilisés TELS QUELS depuis mathlib : rien là-dedans ne suppose la continuité en `t` de `f`,
donc rien n'a besoin d'être porté. Seule la partie qui repose sur `ContinuousOn`-en-`t`
(`continuousOn_comp_compProj`, `intervalIntegrable_comp_compProj`, `next`, et tout ce qui en
découle par récurrence/contraction) a besoin d'un remplacement Carathéodory — cet incrément
couvre le premier maillon de cette chaîne ; `next` et la contraction suivront dans un incrément
séparé, plus lourd. -/

namespace IWS

open MeasureTheory Filter Topology Set Metric ODE Function intervalIntegral
open scoped Nat NNReal Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ x : E} {a r L K : ℝ≥0}

/-- Analogue Carathéodory (mesurable en `t`, pas nécessairement continu) de `IsPicardLindelof`
(mathlib) : `f` satisfait les hypothèses de Carathéodory, est presque-partout-en-`t`
lipschitzienne de constante `K` sur `closedBall x₀ a`, et y est presque-partout-en-`t` bornée
par `L`. Cette dernière hypothèse en « presque partout » (plutôt que `∀ t` comme dans
`IsPicardLindelof`) est ce qui permet à `L` de borner une entrée seulement *essentiellement*
bornée, pas nécessairement bornée partout. `mul_max_le` est identique à `IsPicardLindelof`
(condition purement arithmétique sur l'intervalle de validité, indépendante de la régularité
de `f`). -/
structure IsCaratheodoryPicardLindelof (f : ℝ → E → E) (t₀ : Icc tmin tmax) (x₀ : E)
    (a r L K : ℝ≥0) : Prop where
  /-- `f` satisfait les hypothèses de Carathéodory (mesurable en `t`, continue en l'état, pour
  presque tout `t`). -/
  caratheodory : IsCaratheodory f
  /-- Le champ est, pour presque tout `t`, lipschitzien de constante `K` sur `closedBall x₀ a`.
  -/
  lipschitzOnWith : ∀ᵐ t, LipschitzOnWith K (f t) (closedBall x₀ a)
  /-- `L` est, pour presque tout `t`, un majorant de la norme du champ sur la boule. -/
  norm_le : ∀ᵐ t, ∀ x ∈ closedBall x₀ a, ‖f t x‖ ≤ L
  /-- Intervalle de temps de validité (identique à `IsPicardLindelof.mul_max_le`). -/
  mul_max_le : L * max (tmax - t₀) (t₀ - tmin) ≤ a - r

omit [NormedSpace ℝ E] in
/-- L'intégrande du futur opérateur de Picard restreint en boule est intégrable sur tout segment :
l'analogue Carathéodory de `intervalIntegrable_comp_compProj` (mathlib), qui utilise
`ContinuousOn.intervalIntegrable` — invalide ici puisque `f` n'est que mesurable en `t`. On
utilise à la place `IsCaratheodory.comp_intervalIntegrable` (`IWS/Vendor/Caratheodory.lean`) avec
la borne CONSTANTE `L` (trivialement intégrable via `intervalIntegrable_const`), obtenue en
restreignant `hf.norm_le` (presque partout sur `ℝ`) à `uIoc t₀ t` via `ae_restrict_of_ae`, puis en
utilisant que `α.compProj` reste dans la boule (`FunSpace.compProj_mem_closedBall`, mathlib, elle
aussi indépendante de la continuité de `f`). -/
theorem intervalIntegrable_comp_compProj (hf : IsCaratheodoryPicardLindelof f t₀ x₀ a r L K)
    (α : FunSpace t₀ x₀ r L) (t : Icc tmin tmax) :
    IntervalIntegrable (fun t' ↦ f t' (α.compProj t')) volume t₀ t := by
  apply hf.caratheodory.comp_intervalIntegrable α.continuous_compProj
    (intervalIntegrable_const (c := (L : ℝ)))
  filter_upwards [ae_restrict_of_ae hf.norm_le] with s hs
  exact hs _ (α.compProj_mem_closedBall hf.mul_max_le)

/-! ## L'opérateur de Picard restreint en boule

Analogue Carathéodory de la section « Contracting map on the space of Lipschitz functions » de
mathlib (`next`, `next_apply`, `next_apply₀`, `isFixedPt_next_iff`) : mêmes énoncés, `picard`
(`ODE.picard`, mathlib) remplacé par `caratheodoryPicard` (`IWS/Vendor/Caratheodory.lean`), et la
preuve de Lipschitz de `next` adaptée pour utiliser la borne PRESQUE PARTOUT `hf.norm_le`
(`intervalIntegral.norm_integral_le_of_norm_le_const_ae`) plutôt que la version « pour tout `t` »
qu'utilise mathlib (`intervalIntegral.norm_integral_le_of_norm_le_const`, invalide ici puisque `f`
n'est que mesurable en `t`). -/

/-- L'endomorphisme de `FunSpace` donné par l'opérateur de Picard de Carathéodory : dont un
itéré sera une application contractante (incrément suivant). -/
noncomputable def next (hf : IsCaratheodoryPicardLindelof f t₀ x₀ a r L K)
    (hx : x ∈ closedBall x₀ r) (α : FunSpace t₀ x₀ r L) : FunSpace t₀ x₀ r L where
  toFun t := caratheodoryPicard f t₀ x α.compProj t
  lipschitzWith := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [dist_eq_norm, caratheodoryPicard_apply, caratheodoryPicard_apply,
      add_sub_add_left_eq_sub,
      integral_interval_sub_left (intervalIntegrable_comp_compProj hf _ t₁)
        (intervalIntegrable_comp_compProj hf _ t₂), Subtype.dist_eq, Real.dist_eq]
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [hf.norm_le] with s hs
    intro _
    exact hs _ (α.compProj_mem_closedBall hf.mul_max_le)
  mem_closedBall₀ := by simp [hx]

@[simp]
theorem next_apply (hf : IsCaratheodoryPicardLindelof f t₀ x₀ a r L K)
    (hx : x ∈ closedBall x₀ r) (α : FunSpace t₀ x₀ r L) {t : Icc tmin tmax} :
    next hf hx α t = caratheodoryPicard f t₀ x α.compProj t := rfl

theorem next_apply₀ (hf : IsCaratheodoryPicardLindelof f t₀ x₀ a r L K)
    (hx : x ∈ closedBall x₀ r) (α : FunSpace t₀ x₀ r L) : next hf hx α t₀ = x := by simp

/-- `α` est un point fixe de `next` ssi il satisfait l'équation intégrale
`α t = x + ∫_{t₀}^t f τ (α τ) dτ` pour tout `t` — l'équation intégrale de Carathéodory
(`IsCaratheodorySolutionOn`, `IWS/Vendor/Caratheodory.lean`) restreinte à `Icc tmin tmax`. -/
theorem isFixedPt_next_iff (hf : IsCaratheodoryPicardLindelof f t₀ x₀ a r L K)
    (hx : x ∈ closedBall x₀ r) {α : FunSpace t₀ x₀ r L} :
    IsFixedPt (next hf hx) α ↔ ∀ t, α t = caratheodoryPicard f t₀ x α.compProj t := by
  constructor
  · exact fun hα t ↦ congrArg (· t) hα |>.symm
  · intro h
    ext t
    rw [h, next_apply]

/-! ## Estimations de distance par récurrence

Analogue Carathéodory de `dist_comp_iterate_next_le`/`dist_iterate_next_apply_le` (mathlib). C'est
ici, et nulle part ailleurs dans ce portage, qu'apparaît la vraie divergence structurelle avec
mathlib : dans `IsPicardLindelof`, `lipschitzOnWith` vaut POUR TOUT `t`, donc
`dist_comp_iterate_next_le` y extrait directement de `hf` la borne de Lipschitz ponctuelle dont il a
besoin. Ici, `hf.lipschitzOnWith` n'est vraie que PRESQUE PARTOUT en `t` (c'est précisément ce qui
permet à l'entrée de n'être qu'essentiellement bornée, fidèlement au .tex) :
`dist_comp_iterate_next_le` prend donc cette borne ponctuelle en hypothèse EXPLICITE plutôt que de
la dériver de `hf`, et c'est à l'appelant — ici `dist_iterate_next_apply_le`, qui intègre sur `τ` —
de la produire pour presque tout `τ` du domaine d'intégration, en combinant `hf.lipschitzOnWith`
(restreint via `ae_restrict_of_ae`)
avec `ae_restrict_mem` via `filter_upwards`, exactement comme le fait déjà
`intervalIntegrable_comp_compProj` ci-dessus. -/

/-- Une étape-clé du cas inductif de `dist_iterate_next_apply_le`. À la différence de mathlib, la
borne de Lipschitz ponctuelle `hL` en `t` est prise en hypothèse plutôt que dérivée de `hf`
(seulement vraie presque partout ici). -/
theorem dist_comp_iterate_next_le (hf : IsCaratheodoryPicardLindelof f t₀ x₀ a r L K)
    (hx : x ∈ closedBall x₀ r) (n : ℕ) (t : Icc tmin tmax)
    (hL : LipschitzOnWith K (f t) (closedBall x₀ a)) {α β : FunSpace t₀ x₀ r L}
    (h : dist ((next hf hx)^[n] α t) ((next hf hx)^[n] β t) ≤
      (K * |t - t₀.1|) ^ n / n ! * dist α β) :
    dist (f t ((next hf hx)^[n] α t)) (f t ((next hf hx)^[n] β t)) ≤
      K ^ (n + 1) * |t - t₀.1| ^ n / n ! * dist α β :=
  calc
    _ ≤ K * dist ((next hf hx)^[n] α t) ((next hf hx)^[n] β t) :=
      hL.dist_le_mul
        _ (FunSpace.mem_closedBall hf.mul_max_le) _ (FunSpace.mem_closedBall hf.mul_max_le)
    _ ≤ K ^ (n + 1) * |t - t₀.1| ^ n / n ! * dist α β := by
      rw [pow_succ', mul_assoc, mul_div_assoc, mul_assoc]
      gcongr
      rwa [← mul_pow]

/-- Une borne, dépendante du temps, sur la distance entre les `n`-ièmes itérés de `next` appliqués
à deux courbes. -/
theorem dist_iterate_next_apply_le (hf : IsCaratheodoryPicardLindelof f t₀ x₀ a r L K)
    (hx : x ∈ closedBall x₀ r) (α β : FunSpace t₀ x₀ r L) (n : ℕ) (t : Icc tmin tmax) :
    dist ((next hf hx)^[n] α t) ((next hf hx)^[n] β t) ≤
      (K * |t.1 - t₀.1|) ^ n / n ! * dist α β := by
  induction n generalizing t with
  | zero =>
    simpa using!
      (ContinuousMap.dist_apply_le_dist
        (f := FunSpace.toContinuousMap α) (g := FunSpace.toContinuousMap β) _)
  | succ n hn =>
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm, next_apply,
      next_apply, caratheodoryPicard_apply, caratheodoryPicard_apply, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (intervalIntegrable_comp_compProj hf _ t)
        (intervalIntegrable_comp_compProj hf _ t)]
    calc
      _ ≤ ∫ τ in uIoc t₀.1 t.1, K ^ (n + 1) * |τ - t₀| ^ n / n ! * dist α β := by
        rw [intervalIntegral.norm_intervalIntegral_eq]
        apply MeasureTheory.norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop))
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hf.lipschitzOnWith]
          with t' ht' hLip
        have ht' : t' ∈ Icc tmin tmax :=
          subset_trans uIoc_subset_uIcc (uIcc_subset_Icc t₀.2 t.2) ht'
        rw [← dist_eq_norm, FunSpace.compProj_of_mem, FunSpace.compProj_of_mem]
        exact dist_comp_iterate_next_le hf hx n ⟨t', ht'⟩ hLip (hn _)
      _ ≤ (K * |t.1 - t₀.1|) ^ (n + 1) / (n + 1) ! * dist α β := by
        apply le_of_abs_le
        rw [← intervalIntegral.abs_intervalIntegral_eq, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_div, intervalIntegral.integral_const_mul, abs_mul, abs_div,
          abs_mul, intervalIntegral.abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc, abs_div,
          abs_pow, abs_pow, abs_dist, NNReal.abs_eq, abs_abs, mul_div, div_div, ← abs_mul,
          ← Nat.cast_succ, ← Nat.cast_mul, ← Nat.factorial_succ, Nat.abs_cast, ← mul_pow]

/-- Le `n`-ième itéré de `next` est lipschitzien par rapport à `FunSpace`, de constante
`(K * max (tmax - t₀) (t₀ - tmin)) ^ n / n !`. Identique à mathlib : ne dépend que de
`dist_iterate_next_apply_le`, qui a déjà absorbé toute l'adaptation presque-partout. -/
theorem dist_iterate_next_iterate_next_le (hf : IsCaratheodoryPicardLindelof f t₀ x₀ a r L K)
    (hx : x ∈ closedBall x₀ r) (α β : FunSpace t₀ x₀ r L) (n : ℕ) :
    dist ((next hf hx)^[n] α) ((next hf hx)^[n] β) ≤
      (K * max (tmax - t₀) (t₀ - tmin)) ^ n / n ! * dist α β := by
  rw [← MetricSpace.isometry_induced FunSpace.toContinuousMap FunSpace.toContinuousMap.injective
    |>.dist_eq, ContinuousMap.dist_le]
  · intro t
    apply le_trans <| dist_iterate_next_apply_le hf hx α β n t
    gcongr
    exact abs_sub_le_max_sub t.2.1 t.2.2 _
  · have : 0 ≤ max (tmax - t₀) (t₀ - tmin) := le_max_of_le_left <| sub_nonneg_of_le t₀.2.2
    positivity

/-- Un certain `n`-ième itéré de `next` est une application contractante, de constante de Lipschitz
indépendante du point initial. Identique à mathlib. -/
theorem exists_contractingWith_iterate_next (hf : IsCaratheodoryPicardLindelof f t₀ x₀ a r L K) :
    ∃ (n : ℕ) (C : ℝ≥0), ∀ (x : E) (hx : x ∈ closedBall x₀ r),
      ContractingWith C (next hf hx)^[n] := by
  obtain ⟨n, hn⟩ := FloorSemiring.tendsto_pow_div_factorial_atTop (K * max (tmax - t₀) (t₀ - tmin))
    |>.eventually (gt_mem_nhds zero_lt_one) |>.exists
  have : (0 : ℝ) ≤ (K * max (tmax - t₀) (t₀ - tmin)) ^ n / n ! := by
    have : 0 ≤ max (tmax - t₀) (t₀ - tmin) := le_max_of_le_left <| sub_nonneg_of_le t₀.2.2
    positivity
  refine ⟨n, ⟨_, this⟩, fun x hx ↦ ?_⟩
  exact ⟨hn, LipschitzWith.of_dist_le_mul fun α β ↦ dist_iterate_next_iterate_next_le hf hx α β n⟩

/-- `next` a un point fixe dans l'espace des courbes : c'est la solution de l'équation intégrale de
Carathéodory qui servira à construire la solution `α : ℝ → E` de l'EDO (incrément suivant).
Identique à mathlib. -/
theorem exists_isFixedPt_next [CompleteSpace E] (hf : IsCaratheodoryPicardLindelof f t₀ x₀ a r L K)
    (hx : x ∈ closedBall x₀ r) :
    ∃ α : FunSpace t₀ x₀ r L, IsFixedPt (next hf hx) α :=
  let ⟨_, _, h⟩ := exists_contractingWith_iterate_next hf
  ⟨_, h x hx |>.isFixedPt_fixedPoint_iterate⟩

/-! ## Existence de solutions à l'EDO de Carathéodory

C'est ici que se conclut `prop:A-existence-unicite-locale` (`IWS_ANNEXE_A.tex`) côté existence :
`exists_eq_forall_mem_Icc_eq_caratheodoryPicard` est l'analogue direct de
`exists_eq_forall_mem_Icc_eq_picard` (mathlib, sous `namespace IsPicardLindelof`), et ne dépend que
de `exists_isFixedPt_next` — aucune adaptation presque-partout supplémentaire n'y est nécessaire.
`exists_ae_hasDerivWithinAt` va plus loin que son analogue mathlib : elle combine ce résultat avec
`IsCaratheodorySolutionOn.ae_hasDerivWithinAt` (vendu dans `IWS/Vendor/Caratheodory.lean`) pour
obtenir une solution satisfaisant l'ÉQUATION DIFFÉRENTIELLE presque partout sur `Icc tmin tmax` —
exactement l'énoncé du .tex : « il existe une solution locale absolument continue [...] satisfait
les équations presque partout ». L'intégrabilité globale sur `tmin..tmax` qu'exige cette dernière
étape (absente côté mathlib, où `ContinuousOn.intervalIntegrable` la donne trivialement sur tout
intervalle) est obtenue en recollant deux applications de `intervalIntegrable_comp_compProj` (sur
`t₀..tmin` puis `t₀..tmax`) via `IntervalIntegrable.symm`/`.trans`. -/

/-- Existence d'une solution de l'équation intégrale de Carathéodory, sous forme intégrale.
Analogue Carathéodory de `exists_eq_forall_mem_Icc_eq_picard` (mathlib). -/
theorem exists_eq_forall_mem_Icc_eq_caratheodoryPicard [CompleteSpace E]
    (hf : IsCaratheodoryPicardLindelof f t₀ x₀ a r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ γ : ℝ → E, γ t₀ = x ∧ ∀ t ∈ Icc tmin tmax, γ t = caratheodoryPicard f t₀ x γ t := by
  obtain ⟨α, hα⟩ := exists_isFixedPt_next hf hx
  refine ⟨(next hf hx α).compProj, by simp, fun t ht ↦ ?_⟩
  rw [FunSpace.compProj_apply, next_apply, hα, projIcc_of_mem _ ht]

/-- **Existence locale de Carathéodory**, forme différentielle : il existe une solution `γ` de
condition initiale `γ t₀ = x` qui satisfait l'équation différentielle
`HasDerivWithinAt γ (f t (γ t)) (Icc tmin tmax) t` pour presque tout `t ∈ Icc tmin tmax` —
l'ingrédient d'existence de `prop:A-existence-unicite-locale`. -/
theorem exists_ae_hasDerivWithinAt [CompleteSpace E]
    (hf : IsCaratheodoryPicardLindelof f t₀ x₀ a r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ γ : ℝ → E, γ t₀ = x ∧
      ∀ᵐ t ∂volume.restrict (Icc tmin tmax),
        HasDerivWithinAt γ (f t (γ t)) (Icc tmin tmax) t := by
  obtain ⟨α, hα⟩ := exists_isFixedPt_next hf hx
  have hle : tmin ≤ tmax := t₀.2.1.trans t₀.2.2
  have hIcc : Icc tmin tmax = uIcc tmin tmax := (uIcc_of_le hle).symm
  have hsol : IsCaratheodorySolutionOn (next hf hx α).compProj f t₀ x (uIcc tmin tmax) := by
    rw [← hIcc]
    intro t ht
    rw [FunSpace.compProj_apply, next_apply, hα, projIcc_of_mem _ ht, caratheodoryPicard_apply]
  have ht₀mem : (t₀ : ℝ) ∈ uIcc tmin tmax := hIcc ▸ t₀.2
  have hint : IntervalIntegrable (fun τ ↦ f τ ((next hf hx α).compProj τ)) volume tmin tmax :=
    (intervalIntegrable_comp_compProj hf (next hf hx α)
        ⟨tmin, le_refl tmin, hle⟩).symm.trans
      (intervalIntegrable_comp_compProj hf (next hf hx α) ⟨tmax, hle, le_refl tmax⟩)
  refine ⟨(next hf hx α).compProj, ?_, ?_⟩
  · simp
  · rw [hIcc]
    exact hsol.ae_hasDerivWithinAt ht₀mem hint

end IWS
