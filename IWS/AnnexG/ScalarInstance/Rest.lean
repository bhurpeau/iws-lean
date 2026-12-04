import IWS.Analysis.OmegaLimitTendsto
import IWS.AnnexD.RestInvariance
import IWS.AnnexG.Equivalence
import IWS.AnnexG.ScalarInstance.Basin

/-!
# Annexe G, G10a, jalon P3 : exemple calculable sur la variété de repos

Dossier `docs/AnnexG/G10a_faisabilite.md` (O13) ; rapport `docs/AnnexG/G10a_P3_rapport.md`.
Variété de repos `restManifold = {z | z 0 = 0 ∧ z 1 = 0}` (`x = v = 0`), annexe D,
`prop:D-repos-invariant`.

## Contenu et hypothèses

Hypothèse de paramètre commune : `0 ≤ p.lam`. Les hypothèses sur `β` sont **locales** aux
résultats qui les requièrent et ne sont pas propagées aux résultats généraux (P1a à P2b).

* **Invariance** (sans hypothèse sur `β`) : `Phi_mem_restManifold` (épisodes actifs et délais),
  `histMap_mapsTo_restManifold` (toute histoire finie).
* **Flot explicite** (`p.β ≠ 0`) : `Phi_rest`, `Φ_e(0, 0, θ) = (0, 0, restTrace (epParams p w e) θ 0 T)`.
* **Convergence autonome vers l'origine** (`0 < p.β`) : `tendsto_globalSol_rest`.
* **Ensemble ω-limite** (`0 < p.β`) : `hasAutonomousOmega_rest`, l'ensemble ω-limite autonome
  d'un état de repos est `{0}`.
* **Lecture du bassin** (`0 < p.β`) : `basin_rest`, `basin p {0} z` pour tout état de repos.

## Illustration de G3 (`0 < p.β`)

* `terminalResponse_basin_rest` : la réponse terminale du bassin de l'origine est vraie, pour
  toute histoire, depuis tout état de repos.
* `obsEquiv_basin_rest` : deux états de repos sont équivalents (`ObsEquiv`) pour cette réponse,
  pour **toute** classe d'histoires, à cette résolution fixée.
* `not_obsEquiv_trace_rest` : en revanche, la lecture d'état de la trace sépare deux états de
  repos de traces distinctes, dès l'histoire vide. Les états de repos ne sont donc **pas**
  indiscernables pour toutes les lectures.

Aucune caractérisation de la classe observationnelle contenant la variété de repos n'est
affirmée : d'autres états, hors de cette variété, peuvent relever du même bassin. Aucun bassin
hors de la variété de repos n'est étudié. `{0}` n'est pas qualifié d'attracteur : seule l'égalité
de l'ensemble ω-limite des trajectoires issues de la variété de repos est établie.
-/

open Set Filter Topology
open scoped NNReal
open IWS.AnnexC IWS.AnnexD IWS.Analysis

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace IWS.AnnexG.ScalarInstance

/-! ## La variété de repos et le champ sur elle -/

/-- La **variété de repos** `{x = 0, v = 0}`. -/
def restManifold : Set ℝ³ := {z | z 0 = 0 ∧ z 1 = 0}

theorem mem_restManifold_iff {z : ℝ³} : z ∈ restManifold ↔ z = !₂[0, 0, z 2] := by
  constructor
  · rintro ⟨h0, h1⟩
    ext i; fin_cases i <;> simp [h0, h1]
  · intro h
    rw [h]; simp [restManifold]

theorem rest_mem_restManifold (θ : ℝ) : (!₂[0, 0, θ] : ℝ³) ∈ restManifold := by
  simp [restManifold]

/-- Sur la variété de repos, le champ se réduit à `θ̇ = u − βθ`. -/
theorem field_rest (q : ScalarParams) (θ : ℝ) :
    field q !₂[0, 0, θ] = !₂[0, 0, q.u - q.β * θ] := by
  ext i; fin_cases i <;> simp [field]

/-- L'équation scalaire `θ̇ = u − βθ` admet une solution issue de `θ₀`, **pour tout `β`** : la
trace explicite `restTrace` de l'annexe D si `β ≠ 0`, la droite `θ₀ + u t` si `β = 0`. -/
theorem exists_restTrace_solution (q : ScalarParams) (θ₀ : ℝ) :
    ∃ f : ℝ → ℝ, f 0 = θ₀ ∧ ∀ t, HasDerivAt f (q.u - q.β * f t) t := by
  by_cases hβ : q.β = 0
  · refine ⟨fun t => θ₀ + q.u * t, by simp, fun t => ?_⟩
    simpa [hβ] using ((hasDerivAt_id t).const_mul q.u).const_add θ₀
  · exact ⟨restTrace q θ₀ 0, restTrace_start q θ₀ 0, hasDerivAt_restTrace q hβ θ₀ 0⟩

/-- Une solution de `θ̇ = u − βθ`, plongée dans la variété de repos, est une courbe intégrale de
`field q` sur `ℝ`. -/
theorem hasDerivAt_rest_of_trace (q : ScalarParams) {f : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (q.u - q.β * f t) t) (t : ℝ) :
    HasDerivAt (fun s => (!₂[0, 0, f s] : ℝ³)) (field q !₂[0, 0, f t]) t := by
  have hfun : (fun s => (!₂[0, 0, f s] : ℝ³)) = fun s => f s • (!₂[0, 0, 1] : ℝ³) := by
    funext s; ext i; fin_cases i <;> simp
  rw [hfun, field_rest]
  convert (hf t).smul_const (!₂[0, 0, 1] : ℝ³) using 1
  ext i; fin_cases i <;> simp

/-! ## Invariance sous les épisodes et les histoires (sans hypothèse sur `β`) -/

variable {p : ScalarParams} {w : ℝ}

/-- **Invariance de la variété de repos** sous tout épisode, actif ou délai, et pour tout `β`. -/
theorem Phi_mem_restManifold (hlam : 0 ≤ p.lam) (e : Episode) {z : ℝ³}
    (hz : z ∈ restManifold) : Phi p w hlam e z ∈ restManifold := by
  rw [mem_restManifold_iff] at hz
  obtain ⟨f, hf0, hf⟩ := exists_restTrace_solution (epParams p w e) (z 2)
  have h := Phi_eq hlam (w := w) (e := e) (z := z) (γ := fun s => !₂[0, 0, f s])
    ⟨by rw [hz]; simp [hf0], fun t _ =>
      (hasDerivAt_rest_of_trace (epParams p w e) hf t).hasDerivWithinAt⟩
  rw [h]
  exact rest_mem_restManifold _

theorem Phi_mapsTo_restManifold (hlam : 0 ≤ p.lam) (e : Episode) :
    MapsTo (Phi p w hlam e) restManifold restManifold :=
  fun _ hz => Phi_mem_restManifold hlam e hz

/-- **Invariance sous toute histoire finie.** -/
theorem histMap_mapsTo_restManifold (hlam : 0 ≤ p.lam) (H : FreeMonoid Episode) :
    MapsTo (histMap (Phi p w hlam) H) restManifold restManifold := by
  induction H using FreeMonoid.inductionOn' with
  | one => simpa [histMap_one] using mapsTo_id restManifold
  | of_mul e H ih =>
    intro z hz
    rw [histMap_mul_apply, histMap_of]
    exact ih (Phi_mem_restManifold hlam e hz)

/-! ## Flot explicite (`β ≠ 0`) -/

theorem epParams_β (e : Episode) : (epParams p w e).β = p.β := by
  cases e <;> rfl

/-- **Correspondance avec le flot explicite** de l'annexe D (`restTrace`), sous `β ≠ 0`. -/
theorem Phi_rest (hlam : 0 ≤ p.lam) (hβ : p.β ≠ 0) (e : Episode) (θ : ℝ) :
    Phi p w hlam e !₂[0, 0, θ] = !₂[0, 0, restTrace (epParams p w e) θ 0 e.dur] := by
  have hβ' : (epParams p w e).β ≠ 0 := by rwa [epParams_β]
  exact Phi_eq hlam (γ := restState (epParams p w e) θ 0)
    ⟨by simp [restState, restTrace_start], fun t _ =>
      (hasDerivAt_restState (epParams p w e) hβ' θ 0 t).hasDerivWithinAt⟩

/-! ## Convergence autonome, ensemble ω-limite et bassin (`0 < β`) -/

/-- Le système autonome `ẋ = field {p with u := 0} x`, sans sortie, au format de l'annexe D. -/
noncomputable def autSystem (p : ScalarParams) : ContinuousSystem ℝ³ Unit Unit :=
  ⟨fun _ z _ => field { p with u := 0 } z, fun _ _ _ => ()⟩

/-- **Convergence autonome vers l'origine** depuis tout état de repos, sous `0 < β`
(`IWS.AnnexD.tendsto_rest`). -/
theorem tendsto_globalSol_rest (hlam : 0 ≤ p.lam) (hβ : 0 < p.β) {z : ℝ³}
    (hz : z ∈ restManifold) :
    Tendsto (globalSol { p with u := 0 } (autLam hlam) z) atTop (𝓝 0) := by
  have h := tendsto_rest { p with u := 0 } (autLam hlam) hβ (sys := autSystem p)
    (fun _ _ => rfl) (γ := globalSol { p with u := 0 } (autLam hlam) z) (a := 0)
    (isIntegralCurveOn_globalSol _ (autLam hlam) z)
    (by rw [globalSol_zero]; exact hz.1) (by rw [globalSol_zero]; exact hz.2)
  have h0 : (!₂[0, 0, (0 : ℝ) / p.β] : ℝ³) = 0 := by
    ext i; fin_cases i <;> simp
  rwa [h0] at h

/-- **Ensemble ω-limite** : sous `0 < β`, l'ensemble ω-limite autonome de tout état de repos
est le singleton de l'origine. Aucune qualification d'attracteur n'est affirmée. -/
theorem hasAutonomousOmega_rest (hlam : 0 ≤ p.lam) (hβ : 0 < p.β) {z : ℝ³}
    (hz : z ∈ restManifold) : HasAutonomousOmega p z {0} :=
  (hasAutonomousOmega_iff_omegaLimit hlam z {0}).2
    (omegaLimit_curve_eq_singleton_of_tendsto (tendsto_globalSol_rest hlam hβ hz))

/-- **Lecture du bassin** de l'origine sur la variété de repos, sous `0 < β`. -/
theorem basin_rest (hlam : 0 ≤ p.lam) (hβ : 0 < p.β) {z : ℝ³} (hz : z ∈ restManifold) :
    basin p {0} z :=
  hasAutonomousOmega_rest hlam hβ hz

/-! ## Illustration de G3 (`0 < β`) -/

/-- La réponse terminale du bassin de l'origine est **constante** (vraie) sur la variété de
repos, pour toute histoire finie. -/
theorem terminalResponse_basin_rest (hlam : 0 ≤ p.lam) (hβ : 0 < p.β) {X : ℝ³}
    (hX : X ∈ restManifold) (H : FreeMonoid Episode) :
    terminalResponse (Phi p w hlam) (basin p {0}) X H :=
  basin_rest hlam hβ (histMap_mapsTo_restManifold hlam H hX)

/-- **Équivalence observationnelle** de deux états de repos pour la réponse terminale du bassin
de l'origine, pour **toute** classe d'histoires `𝔅`, à cette résolution fixée. -/
theorem obsEquiv_basin_rest (hlam : 0 ≤ p.lam) (hβ : 0 < p.β) (𝔅 : Set (FreeMonoid Episode))
    {X Y : ℝ³} (hX : X ∈ restManifold) (hY : Y ∈ restManifold) :
    ObsEquiv (terminalResponse (Phi p w hlam) (basin p {0})) 𝔅 X Y := fun H _ =>
  propext ⟨fun _ => terminalResponse_basin_rest hlam hβ hY H,
    fun _ => terminalResponse_basin_rest hlam hβ hX H⟩

/-- **Garde-fou** : la lecture d'état de la trace sépare deux états de repos de traces
distinctes, dès l'histoire vide. L'équivalence précédente est relative à la résolution. -/
theorem not_obsEquiv_trace_rest (hlam : 0 ≤ p.lam) {X Y : ℝ³} (h : X 2 ≠ Y 2) :
    ¬ ObsEquiv (terminalResponse (Phi p w hlam) (fun z : ℝ³ => z 2)) {1} X Y := fun hE =>
  h (by simpa [terminalResponse, histMap_one] using hE 1 rfl)

end IWS.AnnexG.ScalarInstance
