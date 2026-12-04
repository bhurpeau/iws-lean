import IWS.AnnexG.Readouts
import IWS.AnnexG.Summaries
import IWS.Analysis.FactorThroughProj
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Constructions

/-!
# Annexe K, HK4 : présentations état–loi

Référence : `Volume_I/Annexes/IWS_ANNEXE_K.tex` au tag `iws-notations-v1.0`,
`annexe-K-hypotheses`, `lem:K-identite-executions` (K3), `thm:K-equivalence-plasticite` (K4),
`cor:K-horloge-ontologie`, `prop:K-cinquieme-coordonnee` (K6), `cor:K-invariance-frontiere` (K7).
Dossier : `docs/HIJK/HK0_conception.md`, § 5 ; arbitrage A-5 (R-G0-17).

## Traduction

* Deux modèles d'exécution **distincts** : `Mp : ExecModel Φp Exp` sur `𝔛p` (présentation
  plastique) et `Mf : ExecModel Φf Exf` sur `𝔛f` (présentation figée à état augmenté).
* Identification des états `ι : 𝔛p → 𝔛f` ; **applications de comparaison** `jp : Exp → Cm`,
  `jf : Exf → Cm`, **non supposées injectives**. L'égalité dans `Cm` n'est pas l'identité
  intégrale des exécutions ; les comparaisons **fidèles** (injectives) sont distinguées.
* `ExecCorrespond Mp Mf ι jp jf D 𝔅` : énoncé de K3 sur le domaine `D` et la classe commune `𝔅`.
  C'est une **hypothèse** de la couche abstraite ; sa preuve dynamique (sous (P1)–(P4), (P6))
  est l'obligation OI-K1. Elle n'est jamais obtenue en définissant les exécutions comme
  identiques.
* `ObsByExec jp jf ωp ωf` : (P5), les deux lectures sont une même lecture des exécutions
  comparées.

## R-G0-17

Statut : **interface observationnelle résolue ; preuve dynamique ouverte.** Le lemme d'interface
`obsEquiv_of_exec_eq` et la séparation correspondance / lecture (`response_eq_of_correspond`)
constituent l'interface ; l'identité dynamique des exécutions reste une obligation.
-/

namespace IWS.AnnexK

open Set IWS.AnnexG IWS.Analysis

section Interface

variable {E 𝔛 Ex 𝒴 : Type*} {Φ : E → 𝔛 → 𝔛}

/-- **Lemme d'interface de R-G0-17 (K2).** Pour une lecture de chemin, l'égalité des exécutions
sur `𝔅` implique l'équivalence observationnelle. Rien n'est dit de l'origine de cette égalité. -/
theorem obsEquiv_of_exec_eq (M : ExecModel Φ Ex) (ω : Ex → 𝒴) {𝔅 : Set (FreeMonoid E)}
    {X Y : 𝔛} (h : ∀ H ∈ 𝔅, M.Exec H X = M.Exec H Y) :
    ObsEquiv (pathResponse M ω) 𝔅 X Y := fun H hH => by
  simp only [pathResponse, h H hH]

end Interface

section Presentations

variable {E 𝔛p 𝔛f Exp Exf Cm 𝒴 : Type*} {Φp : E → 𝔛p → 𝔛p} {Φf : E → 𝔛f → 𝔛f}

/-- **Correspondance des exécutions** (énoncé de `lem:K-identite-executions`), à travers
l'identification `ι` et les applications de comparaison `jp`, `jf`, sur le domaine `D` et la
classe commune `𝔅`. Hypothèse de la couche abstraite (OI-K1). -/
def ExecCorrespond (Mp : ExecModel Φp Exp) (Mf : ExecModel Φf Exf) (ι : 𝔛p → 𝔛f)
    (jp : Exp → Cm) (jf : Exf → Cm) (D : Set 𝔛p) (𝔅 : Set (FreeMonoid E)) : Prop :=
  ∀ X ∈ D, ∀ H ∈ 𝔅, jp (Mp.Exec H X) = jf (Mf.Exec H (ι X))

/-- **(P5)** : les deux lectures sont une même lecture `ω'` des exécutions comparées. -/
def ObsByExec (jp : Exp → Cm) (jf : Exf → Cm) (ωp : Exp → 𝒴) (ωf : Exf → 𝒴) : Prop :=
  ∃ ω' : Cm → 𝒴, ωp = ω' ∘ jp ∧ ωf = ω' ∘ jf

variable {Mp : ExecModel Φp Exp} {Mf : ExecModel Φf Exf} {ι : 𝔛p → 𝔛f} {jp : Exp → Cm}
  {jf : Exf → Cm} {D D' : Set 𝔛p} {𝔅 𝔅' : Set (FreeMonoid E)} {ωp : Exp → 𝒴} {ωf : Exf → 𝒴}

/-- La correspondance se restreint à un sous-domaine et à une sous-classe. -/
theorem ExecCorrespond.mono (h : ExecCorrespond Mp Mf ι jp jf D 𝔅) (hD : D' ⊆ D)
    (h𝔅 : 𝔅' ⊆ 𝔅) : ExecCorrespond Mp Mf ι jp jf D' 𝔅' :=
  fun X hX H hH => h X (hD hX) H (h𝔅 hH)

/-- **K4 (`thm:K-equivalence-plasticite`), forme ponctuelle.** Correspondance et (P5) entraînent
l'égalité des réponses de chemin. N'utilise que la **conclusion** de K3 et (P5) ; aucune
injectivité. -/
theorem response_eq_of_correspond (hK3 : ExecCorrespond Mp Mf ι jp jf D 𝔅)
    (hP5 : ObsByExec jp jf ωp ωf) {X : 𝔛p} (hX : X ∈ D) {H : FreeMonoid E} (hH : H ∈ 𝔅) :
    pathResponse Mp ωp X H = pathResponse Mf ωf (ι X) H := by
  obtain ⟨ω', rfl, rfl⟩ := hP5
  simp only [pathResponse, Function.comp_apply, hK3 X hX H hH]

/-- **K4, cartes de réponse.** Restreintes à `𝔅`, les cartes de réponse des deux présentations
coïncident en tout point de `D` (après identification). -/
theorem responseOn_eq_of_correspond (hK3 : ExecCorrespond Mp Mf ι jp jf D 𝔅)
    (hP5 : ObsByExec jp jf ωp ωf) {X : 𝔛p} (hX : X ∈ D) :
    (fun H : 𝔅 => pathResponse Mp ωp X H) = fun H : 𝔅 => pathResponse Mf ωf (ι X) H :=
  funext fun H => response_eq_of_correspond hK3 hP5 hX H.2

/-- **`cor:K-horloge-ontologie`, forme abstraite.** Toute expérience dont le verdict ne dépend que
des réponses sur `𝔅` donne le même verdict dans les deux présentations : elle ne peut pas décider
si la coordonnée relève de la loi ou de l'état. -/
theorem experiment_indistinguishable (hK3 : ExecCorrespond Mp Mf ι jp jf D 𝔅)
    (hP5 : ObsByExec jp jf ωp ωf) (Exp' : (𝔅 → 𝒴) → Prop) {X : 𝔛p} (hX : X ∈ D) :
    Exp' (fun H => pathResponse Mp ωp X H) ↔ Exp' (fun H => pathResponse Mf ωf (ι X) H) := by
  rw [responseOn_eq_of_correspond hK3 hP5 hX]

/-- **K4, forme quotient.** Sur `D`, les deux présentations ont les mêmes classes d'équivalence
observationnelle pour `𝔅`. -/
theorem obsEquiv_iff_of_correspond (hK3 : ExecCorrespond Mp Mf ι jp jf D 𝔅)
    (hP5 : ObsByExec jp jf ωp ωf) {X Y : 𝔛p} (hX : X ∈ D) (hY : Y ∈ D) :
    ObsEquiv (pathResponse Mp ωp) 𝔅 X Y ↔ ObsEquiv (pathResponse Mf ωf) 𝔅 (ι X) (ι Y) := by
  constructor <;> intro h H hH
  · rw [← response_eq_of_correspond hK3 hP5 hX hH, ← response_eq_of_correspond hK3 hP5 hY hH]
    exact h H hH
  · rw [response_eq_of_correspond hK3 hP5 hX hH, response_eq_of_correspond hK3 hP5 hY hH]
    exact h H hH

/-- **Conséquence observationnelle, sans injectivité.** Sous la correspondance, l'égalité des
exécutions comparées de deux états de `D` entraîne leur équivalence observationnelle pour toute
lecture vérifiant (P5). -/
theorem obsEquiv_of_comparison_eq (hK3 : ExecCorrespond Mp Mf ι jp jf D 𝔅)
    (hP5 : ObsByExec jp jf ωp ωf) {X Y : 𝔛p} (hX : X ∈ D) (hY : Y ∈ D)
    (h : ∀ H ∈ 𝔅, jp (Mp.Exec H X) = jp (Mp.Exec H Y)) :
    ObsEquiv (pathResponse Mf ωf) 𝔅 (ι X) (ι Y) := by
  rw [← obsEquiv_iff_of_correspond hK3 hP5 hX hY]
  obtain ⟨ω', rfl, -⟩ := hP5
  intro H hH
  simp only [pathResponse, Function.comp_apply, h H hH]

/-- **Comparaisons fidèles.** Si `jp` et `jf` sont injectives, la correspondance transporte
l'égalité **intégrale** des exécutions d'une présentation à l'autre. L'injectivité n'est requise
que pour ce transport, non pour les résultats observationnels. -/
theorem exec_eq_iff_of_faithful (hK3 : ExecCorrespond Mp Mf ι jp jf D 𝔅)
    (hjp : Function.Injective jp) (hjf : Function.Injective jf) {X Y : 𝔛p} (hX : X ∈ D)
    (hY : Y ∈ D) {H : FreeMonoid E} (hH : H ∈ 𝔅) :
    Mp.Exec H X = Mp.Exec H Y ↔ Mf.Exec H (ι X) = Mf.Exec H (ι Y) := by
  constructor
  · intro h
    apply hjf
    rw [← hK3 X hX H hH, ← hK3 Y hY H hH, h]
  · intro h
    apply hjp
    rw [hK3 X hX H hH, hK3 Y hY H hH, h]

/-! ## Frontières (K7) -/

/-- **K7, frontières ambiantes (`cor:K-invariance-frontiere`, PD-K7).** Pour une lecture binaire,
une correspondance sur **tout** l'espace et une identification `ι` **homéomorphe**, l'ensemble
d'appropriation et la frontière se correspondent par `ι`. -/
theorem frontier_eq_of_correspond [TopologicalSpace 𝔛p] [TopologicalSpace 𝔛f] (ι : 𝔛p ≃ₜ 𝔛f)
    {ωp : Exp → Bool} {ωf : Exf → Bool} (hK3 : ExecCorrespond Mp Mf ι jp jf univ 𝔅)
    (hP5 : ObsByExec jp jf ωp ωf) {Pr : FreeMonoid E} (hPr : Pr ∈ 𝔅) :
    ι ⁻¹' frontier {Z | pathResponse Mf ωf Z Pr = true} =
      frontier {X | pathResponse Mp ωp X Pr = true} := by
  rw [ι.preimage_frontier]
  congr 1
  ext X
  simp only [mem_preimage, mem_ofPred_eq]
  rw [response_eq_of_correspond hK3 hP5 (mem_univ X) hPr]

/-- **K7, correspondance restreinte (PD-K7).** Pour une correspondance sur `D` seulement, avec
`ι` homéomorphe, les frontières **relatives** à `D` et à son image `ι '' D` se correspondent par
l'homéomorphisme restreint `ι.image D`. -/
theorem relFrontier_eq_of_correspond [TopologicalSpace 𝔛p] [TopologicalSpace 𝔛f]
    (ι : 𝔛p ≃ₜ 𝔛f) {ωp : Exp → Bool} {ωf : Exf → Bool} (hK3 : ExecCorrespond Mp Mf ι jp jf D 𝔅)
    (hP5 : ObsByExec jp jf ωp ωf) {Pr : FreeMonoid E} (hPr : Pr ∈ 𝔅) :
    ι.image D ⁻¹' frontier {Z : ι '' D | pathResponse Mf ωf Z Pr = true} =
      frontier {X : D | pathResponse Mp ωp X Pr = true} := by
  rw [(ι.image D).preimage_frontier]
  congr 1
  ext X
  simp only [mem_preimage, mem_ofPred_eq]
  rw [response_eq_of_correspond hK3 hP5 X.2 hPr]
  rfl

end Presentations

/-! ## Critère de la cinquième coordonnée (K6) -/

section FifthCoordinate

variable {Z₄ Γ 𝒴 : Type*}

/-- **K6 (`prop:K-cinquieme-coordonnee`).** Si deux états réalisables de `D ⊆ Z₄ × Γ` ont même
projection `π₄` et des réponses différentes, aucune carte définie sur `Z₄` ne reproduit la réponse
sur `D`. Aucune hypothèse de K. -/
theorem not_factor_fifth {D : Set (Z₄ × Γ)} {Ω5 : Z₄ × Γ → 𝒴} {z z' : Z₄ × Γ} (hz : z ∈ D)
    (hz' : z' ∈ D) (hπ : z.1 = z'.1) (hne : Ω5 z ≠ Ω5 z') :
    ¬ ∃ Ω4 : Z₄ → 𝒴, ∀ w ∈ D, Ω5 w = Ω4 w.1 :=
  not_exists_factor_of_witness D Ω5 Prod.fst hz hz' hπ hne

/-- **`annexe-K-fermeture`.** Le résumé à quatre coordonnées est suffisant sur `D` si et seulement
si la réponse se factorise par `π₄` (`𝒴` non vide). -/
theorem factor_fifth_iff [Nonempty 𝒴] (D : Set (Z₄ × Γ)) (Ω5 : Z₄ × Γ → 𝒴) :
    (∃ Ω4 : Z₄ → 𝒴, ∀ w ∈ D, Ω5 w = Ω4 w.1) ↔
      ∀ w ∈ D, ∀ w' ∈ D, w.1 = w'.1 → Ω5 w = Ω5 w' :=
  exists_factor_iff D Ω5 Prod.fst

/-- **Insuffisance d'un résumé déclaré** (`cor:K-horloge-ontologie` (1)) : une paire de même
résumé, séparée par une sonde de `𝔅`, réfute la suffisance au sens de G. -/
theorem not_isSufficientSummary_of_witness {E 𝔛 𝒵 : Type*} {Zs : 𝔛 → 𝒵}
    {R : 𝔛 → FreeMonoid E → 𝒴} {𝔅 : Set (FreeMonoid E)} {X Y : 𝔛} (hZ : Zs X = Zs Y)
    {Pr : FreeMonoid E} (hPr : Pr ∈ 𝔅) (hne : R X Pr ≠ R Y Pr) :
    ¬ IsSufficientSummary Zs R 𝔅 :=
  fun h => hne (h X Y hZ Pr hPr)

end FifthCoordinate

end IWS.AnnexK
