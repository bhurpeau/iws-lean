import IWS.AnnexG.Histories
import IWS.AnnexG.ScalarInstance.Existence

/-!
# Annexe G, G10a, palier P1b : alphabet, transitions et chemins canoniques

Instanciation scalaire de l'annexe G sur le système de l'annexe D. Dossier :
`docs/AnnexG/G10a_faisabilite.md`, § 3.2, § 3.3, § 13.2, § 13.3 (obligations O2, O3, O4) ;
rapport : `docs/AnnexG/G10a_P1b_rapport.md`.

## Contenu

* `Episode` : alphabet en **somme disjointe** `act g T` (épisode actif d'intensité `g`) et
  `delay T` (délai), avec `T : ℝ≥0`. Intensité nulle et durée nulle sont admises.
* `epParams p w e` : paramètres du champ sous l'épisode `e` (forçage constant `u = g·w`, ou `0`).
* `Solves p w e z γ` : `γ` est une courbe intégrale du champ de `e` sur **l'intervalle déclaré**
  `[0, T]`, issue de `z`.
* `Phi p w hlam e z` : état atteint en fin d'épisode. Il est construit à partir de l'existence
  démontrée en P1a ; l'hypothèse `hlam : 0 ≤ p.lam` est un **argument explicite** de la
  construction. Aucune instance n'est fournie pour des paramètres arbitraires.
* `canonicalPath p w hlam e z` : chemin local canonique, égal à la solution sur `[0, T]`,
  prolongé par des constantes hors de `[0, T]`.

## Résultats

* Indépendance du témoin : `Phi_eq`, `canonicalPath_eq_of_solves`, `eqOn_canonicalPath`.
* `Phi_act_zero` : `Φ (act 0 T) = Φ (delay T)` ; `canonicalPath_act_zero` : mêmes chemins.
  Les **lettres** restent distinctes (`Episode.act_ne_delay`).
* Durée nulle : `Phi_of_dur_eq_zero` (`Φ e = id`), `canonicalPath_of_dur_eq_zero` (chemin
  constant). La lettre reste distincte de l'histoire vide (`Episode.of_ne_one`).

## Conventions et distinctions

* **Prolongement constant.** Hors de `[0, T]`, `canonicalPath` vaut `z` (avant `0`) ou `Φ e z`
  (après `T`). C'est une **convention de représentation** d'un chemin sur `[0, T]` par une
  fonction `ℝ → ℝ³` : on n'affirme nulle part qu'il résout le champ hors de `[0, T]`, et les
  énoncés de solution portent tous sur `Icc 0 T`.
* **Unicité sur l'intervalle déclaré.** Deux solutions ne sont identifiées que sur `[0, T]`
  (`Solves.eqOn`). Le chemin canonique, lui, est une fonction sur `ℝ` entièrement déterminée :
  c'est la composition avec `projIcc` qui rend la représentation indépendante du témoin.
* **Aucune normalisation.** Les histoires restent des mots de `FreeMonoid Episode` : ni
  suppression des épisodes de durée nulle, ni identification de `act 0 T` avec `delay T`.
-/

open Set
open scoped NNReal
open IWS.AnnexC IWS.AnnexD IWS.Analysis

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace IWS.AnnexG.ScalarInstance

/-! ## Alphabet -/

/-- **Alphabet des épisodes** (D-06), en somme disjointe : épisode actif d'intensité `g` et de
durée `T`, ou délai de durée `T`. Un délai est un générateur à part entière, distinct de l'épisode
actif d'intensité nulle. -/
inductive Episode
  /-- Épisode actif d'intensité `g` (forçage `u = g·w`) et de durée `T`. -/
  | act (g : ℝ) (T : ℝ≥0)
  /-- Délai de durée `T` (forçage nul). -/
  | delay (T : ℝ≥0)

namespace Episode

/-- Durée d'un épisode. -/
def dur : Episode → ℝ≥0
  | act _ T => T
  | delay T => T

@[simp] theorem dur_act (g : ℝ) (T : ℝ≥0) : (act g T).dur = T := rfl

@[simp] theorem dur_delay (T : ℝ≥0) : (delay T).dur = T := rfl

/-- Les lettres `act g T` et `delay T'` sont distinctes, même pour `g = 0` et `T = T'`. -/
theorem act_ne_delay (g : ℝ) (T T' : ℝ≥0) : act g T ≠ delay T' := by
  intro h; cases h

/-- Un épisode, même de durée nulle, n'est pas l'histoire vide. -/
theorem of_ne_one (e : Episode) : FreeMonoid.of e ≠ (1 : FreeMonoid Episode) :=
  FreeMonoid.of_ne_one e

end Episode

/-! ## Paramètres et solutions d'un épisode -/

/-- Paramètres du champ sous l'épisode `e` : forçage constant `u = g·w` pour `act g T`, nul pour
`delay T`. Les autres paramètres sont ceux de `p`. -/
def epParams (p : ScalarParams) (w : ℝ) : Episode → ScalarParams
  | .act g _ => { p with u := g * w }
  | .delay _ => { p with u := 0 }

@[simp] theorem epParams_lam (p : ScalarParams) (w : ℝ) (e : Episode) :
    (epParams p w e).lam = p.lam := by
  cases e <;> rfl

/-- L'épisode actif d'intensité nulle et le délai de même durée ont le même champ. -/
theorem epParams_act_zero (p : ScalarParams) (w : ℝ) (T T' : ℝ≥0) :
    epParams p w (.act 0 T) = epParams p w (.delay T') := by
  simp [epParams]

/-- `γ` résout l'épisode `e` depuis `z` : courbe intégrale du champ de `e` sur l'intervalle déclaré
`[0, T]`, issue de `z`. Rien n'est exigé hors de `[0, T]`. -/
def Solves (p : ScalarParams) (w : ℝ) (e : Episode) (z : ℝ³) (γ : ℝ → ℝ³) : Prop :=
  γ 0 = z ∧ IsIntegralCurveOn γ (fun _ => field (epParams p w e)) (Icc 0 (e.dur : ℝ))

variable {p : ScalarParams} {w : ℝ}

theorem solves_act_zero_iff {T : ℝ≥0} {z : ℝ³} {γ : ℝ → ℝ³} :
    Solves p w (.act 0 T) z γ ↔ Solves p w (.delay T) z γ := by
  simp only [Solves, epParams_act_zero p w T T, Episode.dur_act, Episode.dur_delay]

/-- **Existence** pour tout épisode et tout état initial (P1a, `exists_isIntegralCurveOn_field`). -/
theorem exists_solves (hlam : 0 ≤ p.lam) (e : Episode) (z : ℝ³) : ∃ γ, Solves p w e z γ := by
  obtain ⟨γ, h0, hγ⟩ := exists_isIntegralCurveOn_field_Icc_zero (epParams p w e)
    (by simpa using hlam) z e.dur.coe_nonneg
  exact ⟨γ, h0, hγ⟩

/-- **Unicité sur l'intervalle déclaré** : deux solutions d'un même épisode depuis un même état
coïncident sur `[0, T]`. Rien n'est affirmé hors de `[0, T]`. -/
theorem Solves.eqOn (hlam : 0 ≤ p.lam) {e : Episode} {z : ℝ³} {γ₁ γ₂ : ℝ → ℝ³}
    (h₁ : Solves p w e z γ₁) (h₂ : Solves p w e z γ₂) : EqOn γ₁ γ₂ (Icc 0 (e.dur : ℝ)) :=
  eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz
    (locallyLipschitz_field (epParams p w e) (by simpa using hlam)) h₁.2 h₂.2 (h₁.1.trans h₂.1.symm)

/-! ## Transitions -/

variable (p w)

/-- Une solution choisie de l'épisode `e` depuis `z`. Seules ses valeurs sur `[0, T]` sont
utilisées : elles ne dépendent pas du choix (`Solves.eqOn`). -/
noncomputable def sol (hlam : 0 ≤ p.lam) (e : Episode) (z : ℝ³) : ℝ → ℝ³ :=
  Classical.choose (exists_solves (w := w) hlam e z)

theorem sol_solves (hlam : 0 ≤ p.lam) (e : Episode) (z : ℝ³) : Solves p w e z (sol p w hlam e z) :=
  Classical.choose_spec (exists_solves (w := w) hlam e z)

/-- **Transition élémentaire** `Φ_e` : état atteint en fin d'épisode. L'hypothèse `0 ≤ p.lam` est
un argument explicite. -/
noncomputable def Phi (hlam : 0 ≤ p.lam) (e : Episode) (z : ℝ³) : ℝ³ :=
  sol p w hlam e z e.dur

variable {p w}

/-- **Indépendance du témoin** : pour toute solution `γ` de `e` depuis `z`, `Φ_e(z) = γ(T)`. -/
theorem Phi_eq (hlam : 0 ≤ p.lam) {e : Episode} {z : ℝ³} {γ : ℝ → ℝ³} (h : Solves p w e z γ) :
    Phi p w hlam e z = γ e.dur :=
  (sol_solves p w hlam e z).eqOn hlam h ⟨e.dur.coe_nonneg, le_rfl⟩

/-- **`Φ (act 0 T) = Φ (delay T)`** : même transition, lettres distinctes. -/
theorem Phi_act_zero (hlam : 0 ≤ p.lam) (T : ℝ≥0) :
    Phi p w hlam (.act 0 T) = Phi p w hlam (.delay T) := by
  funext z
  exact Phi_eq hlam (solves_act_zero_iff.2 (sol_solves p w hlam (.delay T) z))

/-- **Durée nulle** : une transition de durée nulle est l'identité. -/
theorem Phi_of_dur_eq_zero (hlam : 0 ≤ p.lam) {e : Episode} (he : e.dur = 0) :
    Phi p w hlam e = id := by
  funext z
  have h0 := (sol_solves p w hlam e z).1
  simp only [Phi, he, NNReal.coe_zero, id]
  exact h0

@[simp] theorem Phi_act_zero_dur (hlam : 0 ≤ p.lam) (g : ℝ) : Phi p w hlam (.act g 0) = id :=
  Phi_of_dur_eq_zero hlam rfl

@[simp] theorem Phi_delay_zero (hlam : 0 ≤ p.lam) : Phi p w hlam (.delay 0) = id :=
  Phi_of_dur_eq_zero hlam rfl

/-- Une lettre de durée nulle agit comme l'histoire vide, sans lui être identifiée
(`Episode.of_ne_one`). -/
theorem histMap_of_dur_eq_zero (hlam : 0 ≤ p.lam) {e : Episode} (he : e.dur = 0) :
    histMap (Phi p w hlam) (FreeMonoid.of e) = histMap (Phi p w hlam) 1 := by
  rw [histMap_of, histMap_one, Phi_of_dur_eq_zero hlam he]

/-! ## Chemins locaux canoniques -/

variable (p w)

/-- **Chemin local canonique** de l'épisode `e` depuis `z` : la solution sur `[0, T]`, lue à travers
`projIcc`. Hors de `[0, T]`, il est constant (convention de représentation, sans prétention de
solution). -/
noncomputable def canonicalPath (hlam : 0 ≤ p.lam) (e : Episode) (z : ℝ³) (t : ℝ) : ℝ³ :=
  sol p w hlam e z (projIcc 0 (e.dur : ℝ) e.dur.coe_nonneg t)

variable {p w}

/-- **Indépendance du témoin** : le chemin canonique est déterminé par n'importe quelle solution. -/
theorem canonicalPath_eq_of_solves (hlam : 0 ≤ p.lam) {e : Episode} {z : ℝ³} {γ : ℝ → ℝ³}
    (h : Solves p w e z γ) :
    canonicalPath p w hlam e z = fun t => γ (projIcc 0 (e.dur : ℝ) e.dur.coe_nonneg t) := by
  funext t
  exact (sol_solves p w hlam e z).eqOn hlam h (projIcc 0 (e.dur : ℝ) e.dur.coe_nonneg t).2

theorem canonicalPath_of_mem (hlam : 0 ≤ p.lam) (e : Episode) (z : ℝ³) {t : ℝ}
    (ht : t ∈ Icc 0 (e.dur : ℝ)) : canonicalPath p w hlam e z t = sol p w hlam e z t := by
  rw [canonicalPath, projIcc_of_mem _ ht]

/-- **Coïncidence avec les solutions sur l'intervalle déclaré.** -/
theorem eqOn_canonicalPath (hlam : 0 ≤ p.lam) {e : Episode} {z : ℝ³} {γ : ℝ → ℝ³}
    (h : Solves p w e z γ) : EqOn (canonicalPath p w hlam e z) γ (Icc 0 (e.dur : ℝ)) :=
  fun _ ht => (canonicalPath_of_mem hlam e z ht).trans ((sol_solves p w hlam e z).eqOn hlam h ht)

/-- Le chemin canonique résout l'épisode (sur `[0, T]`). -/
theorem canonicalPath_solves (hlam : 0 ≤ p.lam) (e : Episode) (z : ℝ³) :
    Solves p w e z (canonicalPath p w hlam e z) := by
  obtain ⟨h0, hγ⟩ := sol_solves p w hlam e z
  have heq : EqOn (canonicalPath p w hlam e z) (sol p w hlam e z) (Icc 0 (e.dur : ℝ)) :=
    fun _ ht => canonicalPath_of_mem hlam e z ht
  refine ⟨(heq ⟨le_rfl, e.dur.coe_nonneg⟩).trans h0, fun t ht => ?_⟩
  rw [heq ht]
  exact (hγ t ht).congr_of_mem heq ht

@[simp] theorem canonicalPath_zero (hlam : 0 ≤ p.lam) (e : Episode) (z : ℝ³) :
    canonicalPath p w hlam e z 0 = z :=
  (canonicalPath_solves hlam e z).1

@[simp] theorem canonicalPath_dur (hlam : 0 ≤ p.lam) (e : Episode) (z : ℝ³) :
    canonicalPath p w hlam e z e.dur = Phi p w hlam e z :=
  canonicalPath_of_mem hlam e z ⟨e.dur.coe_nonneg, le_rfl⟩

/-- Convention de représentation, avant l'épisode : valeur initiale. -/
theorem canonicalPath_of_nonpos (hlam : 0 ≤ p.lam) (e : Episode) (z : ℝ³) {t : ℝ} (ht : t ≤ 0) :
    canonicalPath p w hlam e z t = z := by
  rw [canonicalPath, projIcc_of_le_left _ ht]
  exact (sol_solves p w hlam e z).1

/-- Convention de représentation, après l'épisode : valeur finale `Φ_e(z)`. -/
theorem canonicalPath_of_dur_le (hlam : 0 ≤ p.lam) (e : Episode) (z : ℝ³) {t : ℝ}
    (ht : (e.dur : ℝ) ≤ t) : canonicalPath p w hlam e z t = Phi p w hlam e z := by
  rw [canonicalPath, projIcc_of_right_le _ ht]
  rfl

/-- Le chemin canonique est continu sur `ℝ`. -/
theorem continuous_canonicalPath (hlam : 0 ≤ p.lam) (e : Episode) (z : ℝ³) :
    Continuous (canonicalPath p w hlam e z) := by
  have hc : ContinuousOn (sol p w hlam e z) (Icc 0 (e.dur : ℝ)) :=
    fun t ht => ((sol_solves p w hlam e z).2 t ht).continuousWithinAt
  exact hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    (fun t => (projIcc 0 (e.dur : ℝ) e.dur.coe_nonneg t).2)

/-- `act 0 T` et `delay T` ont le même chemin canonique. -/
theorem canonicalPath_act_zero (hlam : 0 ≤ p.lam) (T : ℝ≥0) (z : ℝ³) :
    canonicalPath p w hlam (.act 0 T) z = canonicalPath p w hlam (.delay T) z := by
  rw [canonicalPath_eq_of_solves hlam (solves_act_zero_iff.2 (sol_solves p w hlam (.delay T) z))]
  rfl

/-- **Durée nulle** : le chemin canonique est constant. -/
theorem canonicalPath_of_dur_eq_zero (hlam : 0 ≤ p.lam) {e : Episode} (he : e.dur = 0)
    (z : ℝ³) : canonicalPath p w hlam e z = fun _ => z := by
  funext t
  have hm := (projIcc 0 (e.dur : ℝ) e.dur.coe_nonneg t).2
  have hd : (e.dur : ℝ) = 0 := by rw [he, NNReal.coe_zero]
  have h0 : (projIcc 0 (e.dur : ℝ) e.dur.coe_nonneg t : ℝ) = 0 :=
    le_antisymm (hm.2.trans hd.le) hm.1
  rw [canonicalPath, h0]
  exact (sol_solves p w hlam e z).1

end IWS.AnnexG.ScalarInstance
