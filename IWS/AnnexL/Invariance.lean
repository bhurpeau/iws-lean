import IWS.AnnexL.Geometry
import IWS.AnnexK.Presentations

/-!
# Annexe L, L3 : invariance, résumés, monotonie et regraduation

Référence : `Volume_I/Annexes/IWS_ANNEXE_L.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
`annexe-L-invariance`, `cor:L-invariance-rebapteme`, `annexe-L-resumes`,
`annexe-L-monotonie` (`eq:annexe-L-monotonie-ell`), `annexe-L-limites`. Dossier :
`docs/AnnexL/L0_conception.md` (V-L3, V-L5, V-L6, V-L7) ; précisions PR-L-K, PR-L-mon, PR-L-c,
PR-L-stoch : `docs/AnnexL/L0_propositions.md`.

## Contenu

* **Conservation des cartes de réponse** (`PreservesResponse R R' f D 𝔅`) : séparateurs,
  profondeur, équivalence et distance sont conservés sur `D` (même jauge). `f` n'est **pas**
  supposée injective.
* **Indépendance du représentant** : la profondeur passe au quotient d'observation de G3
  (`obsDepth`).
* **Injection isométrique** induite sur les classes de points de `D` dans les quotients
  métriques (`inducedMap`). **Aucune surjectivité** n'est affirmée.
* **Corollaire K, conditionnel** : sous `ExecCorrespond` (conclusion de K3, hypothèse, OI-K1) et
  `ObsByExec` ((P5)), les deux présentations ont la même profondeur et la même distance sur `D`.
  K3, OI-K1, OI-K2 et R-G0-17 restent **ouverts**.
* **Résumés suffisants** : égalité de résumé ⇒ profondeur infinie, distance nulle. Le quotient
  d'observation n'est pas identifié à un quotient de Nerode (S1, N5) ; la minimalité au sens de
  la factorisation (G7) n'est pas une minimalité dimensionnelle.
* **Monotonie** : budget, raffinement de la lecture (`Refines`, O3), coûts ponctuels ; pour les
  distances, à **même jauge**.
* **Regraduation** (PR-L-c) : exacte pour `g` croissante, `g(+∞) = +∞`, continue **au point de
  profondeur** ; exacte sans continuité si l'infimum est atteint.
* **Critères déclarés** (PR-L-stoch) : pour une équivalence déclarée sur les réponses, la
  profondeur selon ce critère est celle des réponses quotientées ; l'inégalité forte en résulte.
-/

open scoped ENNReal NNReal
open Set IWS.AnnexG

namespace IWS.AnnexL

variable {E 𝔛 𝔛' 𝒴 𝒴₁ 𝒴₂ : Type*}

/-! ## Indépendance du représentant -/

section Representative

variable {c : FreeMonoid E → ℝ≥0} {R : 𝔛 → FreeMonoid E → 𝒴} {𝔅 : Set (FreeMonoid E)}
  {X X' Y Y' : 𝔛}

theorem sepSet_congr_left (h : ObsEquiv R 𝔅 X X') : sepSet R 𝔅 X Y = sepSet R 𝔅 X' Y := by
  ext H; exact and_congr_right fun hH => by rw [h H hH]

theorem sepSet_congr_right (h : ObsEquiv R 𝔅 Y Y') : sepSet R 𝔅 X Y = sepSet R 𝔅 X Y' := by
  ext H; exact and_congr_right fun hH => by rw [h H hH]

/-- **Indépendance du représentant** : la profondeur ne dépend que des classes. -/
theorem sepDepth_congr (hX : ObsEquiv R 𝔅 X X') (hY : ObsEquiv R 𝔅 Y Y') :
    sepDepth c R 𝔅 X Y = sepDepth c R 𝔅 X' Y' := by
  rw [sepDepth, sepDepth, sepSet_congr_left hX, sepSet_congr_right hY]

theorem sepDist_congr (φ : Gauge) (hX : ObsEquiv R 𝔅 X X') (hY : ObsEquiv R 𝔅 Y Y') :
    sepDist φ c R 𝔅 X Y = sepDist φ c R 𝔅 X' Y' := by
  rw [sepDist, sepDist, sepDepth_congr hX hY]

/-- La profondeur sur le quotient d'observation de G3 (sans structure métrique). -/
noncomputable def obsDepth (c : FreeMonoid E → ℝ≥0) (R : 𝔛 → FreeMonoid E → 𝒴)
    (𝔅 : Set (FreeMonoid E)) : ObsQuotient R 𝔅 → ObsQuotient R 𝔅 → ℝ≥0∞ :=
  Quotient.lift₂ (sepDepth c R 𝔅) fun _ _ _ _ hX hY =>
    sepDepth_congr (obsSetoid_r_iff.1 hX) (obsSetoid_r_iff.1 hY)

@[simp] theorem obsDepth_obsMk (X Y : 𝔛) :
    obsDepth c R 𝔅 (obsMk R 𝔅 X) (obsMk R 𝔅 Y) = sepDepth c R 𝔅 X Y := rfl

/-- Sur le quotient, profondeur infinie ⇔ égalité des classes. -/
theorem obsDepth_eq_top_iff (q q' : ObsQuotient R 𝔅) : obsDepth c R 𝔅 q q' = ⊤ ↔ q = q' := by
  induction q using ObsQuotient.ind with | h X => ?_
  induction q' using ObsQuotient.ind with | h Y => ?_
  rw [obsDepth_obsMk, sepDepth_eq_top_iff, obsMk_eq_iff]

end Representative

/-! ## Conservation des cartes de réponse -/

section Map

variable {c : FreeMonoid E → ℝ≥0} {R : 𝔛 → FreeMonoid E → 𝒴} {R' : 𝔛' → FreeMonoid E → 𝒴}
  {𝔅 : Set (FreeMonoid E)} {f : 𝔛 → 𝔛'} {D : Set 𝔛} {X Y : 𝔛}

/-- **Conservation des cartes de réponse** sur `D × 𝔅` : `R'(f X, H) = R(X, H)`. Aucune
injectivité de `f` n'est supposée. -/
def PreservesResponse (R : 𝔛 → FreeMonoid E → 𝒴) (R' : 𝔛' → FreeMonoid E → 𝒴) (f : 𝔛 → 𝔛')
    (D : Set 𝔛) (𝔅 : Set (FreeMonoid E)) : Prop :=
  ∀ X ∈ D, ∀ H ∈ 𝔅, R' (f X) H = R X H

theorem sepSet_map_eq (hf : PreservesResponse R R' f D 𝔅) (hX : X ∈ D) (hY : Y ∈ D) :
    sepSet R' 𝔅 (f X) (f Y) = sepSet R 𝔅 X Y := by
  ext H; exact and_congr_right fun hH => by rw [hf X hX H hH, hf Y hY H hH]

/-- **`cor:L-invariance-rebapteme`, forme générique** : conservation de `ℓ` sur `D`. -/
theorem sepDepth_map_eq (hf : PreservesResponse R R' f D 𝔅) (hX : X ∈ D) (hY : Y ∈ D) :
    sepDepth c R' 𝔅 (f X) (f Y) = sepDepth c R 𝔅 X Y := by
  rw [sepDepth, sepDepth, sepSet_map_eq hf hX hY]

theorem obsEquiv_map_iff (hf : PreservesResponse R R' f D 𝔅) (hX : X ∈ D) (hY : Y ∈ D) :
    ObsEquiv R' 𝔅 (f X) (f Y) ↔ ObsEquiv R 𝔅 X Y := by
  rw [← sepDepth_eq_top_iff (c := fun _ => 0), ← sepDepth_eq_top_iff (c := fun _ => 0),
    sepDepth_map_eq hf hX hY]

/-- Conservation de `d` sur `D`, **à jauge fixée**. -/
theorem sepDist_map_eq (φ : Gauge) (hf : PreservesResponse R R' f D 𝔅) (hX : X ∈ D)
    (hY : Y ∈ D) : sepDist φ c R' 𝔅 (f X) (f Y) = sepDist φ c R 𝔅 X Y := by
  rw [sepDist, sepDist, sepDepth_map_eq hf hX hY]

/-- **Préservation de la pseudo-distance sur `D`**, dans les espaces `SepSpace`. -/
theorem dist_toSep_map (φ : Gauge) (hf : PreservesResponse R R' f D 𝔅) (hX : X ∈ D)
    (hY : Y ∈ D) :
    dist (toSep φ c R' 𝔅 (f X)) (toSep φ c R' 𝔅 (f Y)) =
      dist (toSep φ c R 𝔅 X) (toSep φ c R 𝔅 Y) := by
  rw [dist_toSep, dist_toSep, sepDist_map_eq φ hf hX hY]

/-- Classes des points de `D` dans le quotient métrique. -/
noncomputable def classesOf (φ : Gauge) (c : FreeMonoid E → ℝ≥0) (R : 𝔛 → FreeMonoid E → 𝒴)
    (𝔅 : Set (FreeMonoid E)) (D : Set 𝔛) : Set (SeparationQuotient (SepSpace φ c R 𝔅)) :=
  sepMk φ c R 𝔅 '' D

/-- **Application induite** sur les classes des points de `D` : `[X] ↦ [f X]`. -/
noncomputable def inducedMap (φ : Gauge) (c : FreeMonoid E → ℝ≥0)
    (_hf : PreservesResponse R R' f D 𝔅) :
    classesOf φ c R 𝔅 D → SeparationQuotient (SepSpace φ c R' 𝔅) :=
  fun q => sepMk φ c R' 𝔅 (f q.2.choose)

theorem inducedMap_apply (φ : Gauge) (hf : PreservesResponse R R' f D 𝔅)
    (q : classesOf φ c R 𝔅 D) (hX : X ∈ D) (hq : (q : SeparationQuotient (SepSpace φ c R 𝔅)) =
      sepMk φ c R 𝔅 X) :
    inducedMap φ c hf q = sepMk φ c R' 𝔅 (f X) := by
  obtain ⟨hX', heq⟩ := q.2.choose_spec
  exact (sepMk_eq_iff φ).2 ((obsEquiv_map_iff hf hX' hX).2 ((sepMk_eq_iff φ).1 (heq.trans hq)))

/-- **Injection isométrique induite** : l'application induite est une isométrie (donc injective)
des classes des points de `D` vers le quotient métrique d'arrivée. Sa surjectivité n'est pas
affirmée. -/
theorem isometry_inducedMap (φ : Gauge) (hf : PreservesResponse R R' f D 𝔅) :
    Isometry (inducedMap φ c hf) := by
  refine Isometry.of_dist_eq fun a b => ?_
  obtain ⟨X, hX, hXa⟩ := a.2
  obtain ⟨Y, hY, hYb⟩ := b.2
  rw [inducedMap_apply φ hf a hX hXa.symm, inducedMap_apply φ hf b hY hYb.symm, Subtype.dist_eq,
    ← hXa, ← hYb, dist_sepMk, dist_sepMk, sepDist_map_eq φ hf hX hY]

theorem inducedMap_injective (φ : Gauge) (hf : PreservesResponse R R' f D 𝔅) :
    Function.Injective (inducedMap φ c hf) :=
  (isometry_inducedMap φ hf).injective

end Map

/-! ## Corollaire conditionnel de K -/

section K

open IWS.AnnexK

variable {𝔛p 𝔛f Exp Exf Cm : Type*} {Φp : E → 𝔛p → 𝔛p} {Φf : E → 𝔛f → 𝔛f}
  {Mp : ExecModel Φp Exp} {Mf : ExecModel Φf Exf} {ι : 𝔛p → 𝔛f} {jp : Exp → Cm}
  {jf : Exf → Cm} {D : Set 𝔛p} {𝔅 : Set (FreeMonoid E)} {ωp : Exp → 𝒴} {ωf : Exf → 𝒴}
  {c : FreeMonoid E → ℝ≥0}

/-- Sous la conclusion de K3 et (P5), `ι` conserve les cartes de réponse sur `D × 𝔅`. -/
theorem preservesResponse_of_correspond (hK3 : ExecCorrespond Mp Mf ι jp jf D 𝔅)
    (hP5 : ObsByExec jp jf ωp ωf) :
    PreservesResponse (pathResponse Mp ωp) (pathResponse Mf ωf) ι D 𝔅 :=
  fun _ hX _ hH => (response_eq_of_correspond hK3 hP5 hX hH).symm

/-- **`cor:L-invariance-rebapteme`, lecture K, conditionnelle** (PR-L-K) : profondeur conservée
sur `D`. `ExecCorrespond` et `ObsByExec` sont des **hypothèses** ; `ι` n'est pas supposée
injective. -/
theorem sepDepth_eq_of_correspond (hK3 : ExecCorrespond Mp Mf ι jp jf D 𝔅)
    (hP5 : ObsByExec jp jf ωp ωf) {X Y : 𝔛p} (hX : X ∈ D) (hY : Y ∈ D) :
    sepDepth c (pathResponse Mf ωf) 𝔅 (ι X) (ι Y) = sepDepth c (pathResponse Mp ωp) 𝔅 X Y :=
  sepDepth_map_eq (preservesResponse_of_correspond hK3 hP5) hX hY

/-- Lecture K : distance conservée sur `D`, à jauge fixée. -/
theorem sepDist_eq_of_correspond (φ : Gauge) (hK3 : ExecCorrespond Mp Mf ι jp jf D 𝔅)
    (hP5 : ObsByExec jp jf ωp ωf) {X Y : 𝔛p} (hX : X ∈ D) (hY : Y ∈ D) :
    sepDist φ c (pathResponse Mf ωf) 𝔅 (ι X) (ι Y) = sepDist φ c (pathResponse Mp ωp) 𝔅 X Y :=
  sepDist_map_eq φ (preservesResponse_of_correspond hK3 hP5) hX hY

/-- Lecture K : injection isométrique des classes des points de `D` (présentation plastique)
dans le quotient métrique de la présentation figée. Surjectivité non affirmée. -/
theorem isometry_inducedMap_of_correspond (φ : Gauge) (hK3 : ExecCorrespond Mp Mf ι jp jf D 𝔅)
    (hP5 : ObsByExec jp jf ωp ωf) :
    Isometry (inducedMap φ c (preservesResponse_of_correspond hK3 hP5)) :=
  isometry_inducedMap φ _

end K

/-! ## Résumés suffisants -/

section Summary

variable {𝒵 : Type*} {c : FreeMonoid E → ℝ≥0} {R : 𝔛 → FreeMonoid E → 𝒴}
  {𝔅 : Set (FreeMonoid E)} {Z : 𝔛 → 𝒵} {X Y : 𝔛}

/-- **`annexe-L-resumes`** : un résumé suffisant ne contracte que des paires de profondeur
infinie. -/
theorem sepDepth_eq_top_of_summary (hZ : IsSufficientSummary Z R 𝔅) (h : Z X = Z Y) :
    sepDepth c R 𝔅 X Y = ⊤ :=
  sepDepth_eq_top_iff.2 (hZ X Y h)

theorem sepDist_eq_zero_of_summary (φ : Gauge) (hZ : IsSufficientSummary Z R 𝔅)
    (h : Z X = Z Y) : sepDist φ c R 𝔅 X Y = 0 :=
  (sepDist_eq_zero_iff φ).2 (hZ X Y h)

end Summary

/-! ## Monotonie -/

section Mono

variable {c c' : FreeMonoid E → ℝ≥0} {X Y : 𝔛}

/-- **Budget** (`annexe-L-monotonie`), à jauge fixée : `𝔅₁ ⊆ 𝔅₂ ⇒ d_{𝔅₁} ≤ d_{𝔅₂}`. -/
theorem sepDist_mono_budget (φ : Gauge) {R : 𝔛 → FreeMonoid E → 𝒴}
    {𝔅₁ 𝔅₂ : Set (FreeMonoid E)} (h𝔅 : 𝔅₁ ⊆ 𝔅₂) :
    sepDist φ c R 𝔅₁ X Y ≤ sepDist φ c R 𝔅₂ X Y :=
  (φ.le_iff _ _).2 (sepDepth_anti_budget h𝔅)

/-- **Raffinement de la lecture** (O3, PR-L-mon), à jauge fixée : `𝔯₁ ⪯ 𝔯₂ ⇒ d_{𝔯₁} ≤ d_{𝔯₂}`.
-/
theorem sepDist_mono_refines (φ : Gauge) {R₁ : 𝔛 → FreeMonoid E → 𝒴₁}
    {R₂ : 𝔛 → FreeMonoid E → 𝒴₂} {𝔅 : Set (FreeMonoid E)} (hρ : Refines R₁ R₂) :
    sepDist φ c R₁ 𝔅 X Y ≤ sepDist φ c R₂ 𝔅 X Y :=
  (φ.le_iff _ _).2 (sepDepth_anti_refines hρ)

/-- **`eq:annexe-L-monotonie-ell`, forme distance**, à jauge fixée. -/
theorem sepDist_mono (φ : Gauge) {R₁ : 𝔛 → FreeMonoid E → 𝒴₁} {R₂ : 𝔛 → FreeMonoid E → 𝒴₂}
    {𝔅₁ 𝔅₂ : Set (FreeMonoid E)} (h𝔅 : 𝔅₁ ⊆ 𝔅₂) (hρ : Refines R₁ R₂) :
    sepDist φ c R₁ 𝔅₁ X Y ≤ sepDist φ c R₂ 𝔅₂ X Y :=
  (φ.le_iff _ _).2 (sepDepth_anti h𝔅 hρ)

/-- **Comparaison ponctuelle des coûts** sur `𝔅` : des coûts plus grands donnent une profondeur
plus grande. -/
theorem sepDepth_mono_cost {R : 𝔛 → FreeMonoid E → 𝒴} {𝔅 : Set (FreeMonoid E)}
    (h : ∀ H ∈ 𝔅, c H ≤ c' H) : sepDepth c R 𝔅 X Y ≤ sepDepth c' R 𝔅 X Y :=
  le_sepDepth fun H hH hne => (sepDepth_le hH hne).trans (ENNReal.coe_le_coe.2 (h H hH))

theorem sepDist_anti_cost (φ : Gauge) {R : 𝔛 → FreeMonoid E → 𝒴} {𝔅 : Set (FreeMonoid E)}
    (h : ∀ H ∈ 𝔅, c H ≤ c' H) : sepDist φ c' R 𝔅 X Y ≤ sepDist φ c R 𝔅 X Y :=
  (φ.le_iff _ _).2 (sepDepth_mono_cost h)

end Mono

/-! ## Regraduation (PR-L-c) -/

section Regrade

variable {c c' : FreeMonoid E → ℝ≥0} {R : 𝔛 → FreeMonoid E → 𝒴} {𝔅 : Set (FreeMonoid E)}
  {g : ℝ≥0∞ → ℝ≥0∞} {X Y : 𝔛}

/-- **Regraduation exacte** : si `c' = g ∘ c` avec `g` croissante, `g(+∞) = +∞` et `g`
**continue au point** `ℓ_c(X,Y)`, alors `ℓ_{c'}(X,Y) = g(ℓ_c(X,Y))`. La monotonie seule ne
suffit pas (`Toy.regrade_fails`). -/
theorem sepDepth_comp_of_continuousAt (hg : Monotone g) (hgtop : g ⊤ = ⊤)
    (hc' : ∀ H, (c' H : ℝ≥0∞) = g (c H)) (hgc : ContinuousAt g (sepDepth c R 𝔅 X Y)) :
    sepDepth c' R 𝔅 X Y = g (sepDepth c R 𝔅 X Y) := by
  have e : ∀ c₀ : FreeMonoid E → ℝ≥0, sepDepth c₀ R 𝔅 X Y =
      ⨅ H : sepSet R 𝔅 X Y, (c₀ H : ℝ≥0∞) := fun c₀ => by
    rw [sepDepth, iInf_subtype']
  rw [e] at hgc ⊢
  rw [e, hg.map_iInf_of_continuousAt hgc hgtop]
  simp only [Function.comp_def, hc']

/-- **Regraduation exacte, infimum atteint** : sans continuité ni condition en `+∞`. -/
theorem sepDepth_comp_of_attained (hg : Monotone g) (hc' : ∀ H, (c' H : ℝ≥0∞) = g (c H))
    {H₀ : FreeMonoid E} (hH₀ : H₀ ∈ sepSet R 𝔅 X Y) (hatt : sepDepth c R 𝔅 X Y = c H₀) :
    sepDepth c' R 𝔅 X Y = g (sepDepth c R 𝔅 X Y) := by
  refine le_antisymm ?_ (le_sepDepth fun H hH hne => ?_)
  · rw [hatt, ← hc']; exact sepDepth_le hH₀.1 hH₀.2
  · rw [hc']; exact hg (sepDepth_le hH hne)

/-- Regraduation, absence de séparateur : les deux profondeurs sont infinies dès que
`g(+∞) = +∞`. -/
theorem sepDepth_comp_of_obsEquiv (hgtop : g ⊤ = ⊤) (h : ObsEquiv R 𝔅 X Y) :
    sepDepth c' R 𝔅 X Y = g (sepDepth c R 𝔅 X Y) := by
  rw [sepDepth_eq_top_iff.2 h, sepDepth_eq_top_iff.2 h, hgtop]

end Regrade

/-! ## Critères d'indiscernabilité déclarés (PR-L-stoch) -/

section Criterion

variable {c : FreeMonoid E → ℝ≥0} {R : 𝔛 → FreeMonoid E → 𝒴} {𝔅 : Set (FreeMonoid E)}

/-- Séparateurs selon un critère de non-séparation déclaré `s` sur les réponses. -/
def critSepSet (s : 𝒴 → 𝒴 → Prop) (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E))
    (X Y : 𝔛) : Set (FreeMonoid E) :=
  {H | H ∈ 𝔅 ∧ ¬ s (R X H) (R Y H)}

/-- Profondeur selon le critère `s`. Pour `s` l'égalité, c'est `sepDepth`. -/
noncomputable def critDepth (c : FreeMonoid E → ℝ≥0) (s : 𝒴 → 𝒴 → Prop)
    (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) (X Y : 𝔛) : ℝ≥0∞ :=
  ⨅ H ∈ critSepSet s R 𝔅 X Y, (c H : ℝ≥0∞)

theorem critDepth_eq_eq (X Y : 𝔛) : critDepth c (· = ·) R 𝔅 X Y = sepDepth c R 𝔅 X Y := rfl

/-- **Équivalence déclarée** : la profondeur selon une équivalence `≈` sur les réponses est la
profondeur des réponses quotientées `𝒴 / ≈`. -/
theorem critDepth_setoid (S : Setoid 𝒴) (X Y : 𝔛) :
    critDepth c S.r R 𝔅 X Y = sepDepth c (fun X H => (Quotient.mk S (R X H) : Quotient S)) 𝔅 X Y := by
  have : critSepSet S.r R 𝔅 X Y = sepSet (fun X H => (Quotient.mk S (R X H) : Quotient S)) 𝔅 X Y := by
    ext H; exact and_congr_right fun _ => (not_congr Quotient.eq).symm
  rw [critDepth, sepDepth, this]

/-- **Inégalité forte pour une équivalence déclarée.** -/
theorem min_critDepth_le (S : Setoid 𝒴) (X Y Z : 𝔛) :
    min (critDepth c S.r R 𝔅 X Y) (critDepth c S.r R 𝔅 Y Z) ≤ critDepth c S.r R 𝔅 X Z := by
  simp only [critDepth_setoid]
  exact min_sepDepth_le X Y Z

end Criterion

end IWS.AnnexL
