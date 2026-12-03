import IWS.Analysis.ODEGlobal
import IWS.AnnexG.ScalarInstance.Existence

/-!
# Annexe G, G10a, jalon P2a : existence globale, unicité et flot sous forçage constant

Champ autonome `field p` sur `ℝ³` (annexe D), pour **tous** les paramètres vérifiant
`0 ≤ p.lam` et **tout** état initial. Dossier `docs/AnnexG/G10a_faisabilite.md` (O5d, O6) ;
rapport `docs/AnnexG/G10a_P2a_rapport.md`.

## Contenu

* `exists_isIntegralCurveOn_field_Ici` : **existence globale** sur `[a, +∞)`. Elle est construite
  à partir de l'existence sur tout horizon fini (P1a) **et** de l'unicité
  (`exists_isIntegralCurveOn_Ici_of_forall_Icc`), jamais de l'unicité seule.
* `eqOn_Ici_field` : **unicité sur `[a, +∞)`**, sur ce seul domaine temporel.
* `globalSol p hlam z` : une trajectoire globale choisie ; `flow p hlam t z`, pour `t : ℝ≥0`,
  sa valeur au temps `t`. Le flot n'est défini qu'en temps **non négatif** : aucune valeur n'est
  attribuée en temps négatif, et aucune réversibilité n'est affirmée. `flow` est un semi-flot
  au sens **algébrique** seulement : aucune propriété de régularité ne lui est attribuée.
* Indépendance du témoin et correspondance avec les horizons finis : `flow_eq_of_Ici`,
  `flow_eq_of_Icc`.
* **Restriction et translation, redémarrage** : `isIntegralCurveOn_comp_add_Ici`,
  `isIntegralCurveOn_comp_add_Icc`.
* **Cocycle** : `flow_add`, démontré par translation de la trajectoire globale puis unicité.

## Ce qui n'est pas supposé

Aucune restriction de domaine ; aucune hypothèse de signe sur `γ₀, γ₁, α, β, ζ, c, u` ; ni
bornitude globale, ni dissipation, ni stabilité, ni convergence. L'existence globale ne dit rien
de l'ensemble ω-limite (non-vacuité, qualification d'attracteur) : ces questions relèvent de P2b
ou restent hors périmètre.
-/

open Set
open scoped NNReal
open IWS.AnnexC IWS.AnnexD IWS.Analysis

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace IWS.AnnexG.ScalarInstance

variable {p : ScalarParams}

/-! ## Existence globale et unicité -/

/-- **Existence globale** (O5d) : depuis tout état, une courbe intégrale de `field p` existe sur
`[a, +∞)`, sous la seule hypothèse `0 ≤ p.lam`. -/
theorem exists_isIntegralCurveOn_field_Ici (hlam : 0 ≤ p.lam) (z : ℝ³) (a : ℝ) :
    ∃ γ : ℝ → ℝ³, γ a = z ∧ IsIntegralCurveOn γ (fun _ => field p) (Ici a) :=
  exists_isIntegralCurveOn_Ici_of_forall_Icc (locallyLipschitz_field p hlam) z a
    fun _ hab => exists_isIntegralCurveOn_field p hlam z hab

/-- **Unicité sur `[a, +∞)`.** Rien n'est affirmé avant `a`. -/
theorem eqOn_Ici_field (hlam : 0 ≤ p.lam) {γ₁ γ₂ : ℝ → ℝ³} {a : ℝ}
    (h₁ : IsIntegralCurveOn γ₁ (fun _ => field p) (Ici a))
    (h₂ : IsIntegralCurveOn γ₂ (fun _ => field p) (Ici a)) (ha : γ₁ a = γ₂ a) :
    EqOn γ₁ γ₂ (Ici a) :=
  eqOn_Ici_of_isIntegralCurveOn_of_locallyLipschitz (locallyLipschitz_field p hlam) h₁ h₂ ha

/-- Existence et unicité sur `[a, +∞)`. -/
theorem existsUnique_isIntegralCurveOn_field_Ici (hlam : 0 ≤ p.lam) (z : ℝ³) (a : ℝ) :
    ∃ γ : ℝ → ℝ³, γ a = z ∧ IsIntegralCurveOn γ (fun _ => field p) (Ici a) ∧
      ∀ γ' : ℝ → ℝ³, γ' a = z → IsIntegralCurveOn γ' (fun _ => field p) (Ici a) →
        EqOn γ' γ (Ici a) := by
  obtain ⟨γ, h0, hγ⟩ := exists_isIntegralCurveOn_field_Ici hlam z a
  exact ⟨γ, h0, hγ, fun γ' h0' hγ' => eqOn_Ici_field hlam hγ' hγ (h0'.trans h0.symm)⟩

/-! ## Restriction, translation, redémarrage -/

/-- **Redémarrage sur la demi-droite** : si `γ` est une trajectoire sur `[0, +∞)`, alors, pour
`s ≥ 0`, `τ ↦ γ (τ + s)` est une trajectoire sur `[0, +∞)`, issue de l'état atteint `γ s`. -/
theorem isIntegralCurveOn_comp_add_Ici {γ : ℝ → ℝ³}
    (h : IsIntegralCurveOn γ (fun _ => field p) (Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    IsIntegralCurveOn (fun τ => γ (τ + s)) (fun _ => field p) (Ici 0) :=
  h.comp_add_const_of_mapsTo s fun τ (hτ : 0 ≤ τ) => (add_nonneg hτ hs : 0 ≤ τ + s)

/-- **Redémarrage sur un horizon fini** : si `γ` est une trajectoire sur `[0, T]` et
`s ∈ [0, T]`, alors `τ ↦ γ (τ + s)` est une trajectoire sur `[0, T − s]`, issue de `γ s`. -/
theorem isIntegralCurveOn_comp_add_Icc {γ : ℝ → ℝ³} {T : ℝ}
    (h : IsIntegralCurveOn γ (fun _ => field p) (Icc 0 T)) {s : ℝ} (hs : 0 ≤ s) :
    IsIntegralCurveOn (fun τ => γ (τ + s)) (fun _ => field p) (Icc 0 (T - s)) :=
  h.comp_add_const_of_mapsTo s fun τ hτ => ⟨add_nonneg hτ.1 hs, by linarith [hτ.2]⟩

/-! ## Trajectoire globale et flot -/

variable (p)

/-- Une trajectoire globale choisie, issue de `z` en `0`. Seules ses valeurs sur `[0, +∞)` sont
utilisées ; elles ne dépendent pas du choix (`eqOn_Ici_field`). -/
noncomputable def globalSol (hlam : 0 ≤ p.lam) (z : ℝ³) : ℝ → ℝ³ :=
  Classical.choose (exists_isIntegralCurveOn_field_Ici hlam z 0)

theorem globalSol_zero (hlam : 0 ≤ p.lam) (z : ℝ³) : globalSol p hlam z 0 = z :=
  (Classical.choose_spec (exists_isIntegralCurveOn_field_Ici hlam z 0)).1

theorem isIntegralCurveOn_globalSol (hlam : 0 ≤ p.lam) (z : ℝ³) :
    IsIntegralCurveOn (globalSol p hlam z) (fun _ => field p) (Ici 0) :=
  (Classical.choose_spec (exists_isIntegralCurveOn_field_Ici hlam z 0)).2

/-- **Flot** en temps non négatif : `flow p hlam t z` est l'état au temps `t` de la trajectoire
issue de `z`.

`flow` est un **semi-flot au sens algébrique** : `flow_zero` et `flow_add` sont ses seules
propriétés structurelles établies. Aucune régularité de `flow` n'est démontrée ici : ni continuité
en l'état initial, ni continuité conjointe en `(t, z)`. Aucune inversibilité n'est étudiée. -/
noncomputable def flow (hlam : 0 ≤ p.lam) (t : ℝ≥0) (z : ℝ³) : ℝ³ :=
  globalSol p hlam z t

variable {p}

@[simp] theorem flow_zero (hlam : 0 ≤ p.lam) (z : ℝ³) : flow p hlam 0 z = z := by
  simp [flow, globalSol_zero]

/-- **Indépendance du témoin** : le flot se lit sur **toute** trajectoire globale issue de `z`. -/
theorem flow_eq_of_Ici (hlam : 0 ≤ p.lam) {z : ℝ³} {γ : ℝ → ℝ³} (h0 : γ 0 = z)
    (h : IsIntegralCurveOn γ (fun _ => field p) (Ici 0)) (t : ℝ≥0) : flow p hlam t z = γ t :=
  eqOn_Ici_field hlam (isIntegralCurveOn_globalSol p hlam z) h ((globalSol_zero p hlam z).trans
    h0.symm) (t.coe_nonneg : (0 : ℝ) ≤ t)

/-- **Compatibilité avec les horizons finis** : toute solution sur `[0, T]` issue de `z` coïncide
avec le flot sur `[0, T]`. -/
theorem flow_eq_of_Icc (hlam : 0 ≤ p.lam) {z : ℝ³} {γ : ℝ → ℝ³} {T : ℝ} (h0 : γ 0 = z)
    (h : IsIntegralCurveOn γ (fun _ => field p) (Icc 0 T)) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    flow p hlam t z = γ t :=
  eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz (locallyLipschitz_field p hlam)
    ((isIntegralCurveOn_globalSol p hlam z).mono Icc_subset_Ici_self) h
    ((globalSol_zero p hlam z).trans h0.symm) ⟨t.coe_nonneg, ht⟩

/-- **Cocycle** sous forçage constant : `φ_{s+t} = φ_t ∘ φ_s`. Démonstration : la translatée de la
trajectoire issue de `z` est une trajectoire issue de `φ_s(z)` (redémarrage), et l'unicité sur
`[0, +∞)` conclut. Aucun recollement analytique n'est utilisé. -/
theorem flow_add (hlam : 0 ≤ p.lam) (s t : ℝ≥0) (z : ℝ³) :
    flow p hlam (s + t) z = flow p hlam t (flow p hlam s z) := by
  have hγ := isIntegralCurveOn_comp_add_Ici (isIntegralCurveOn_globalSol p hlam z) s.coe_nonneg
  have h0 : (fun τ => globalSol p hlam z (τ + s)) 0 = flow p hlam s z := by
    simp [flow]
  rw [flow_eq_of_Ici hlam h0 hγ t]
  simp only [flow, NNReal.coe_add, add_comm]

theorem flow_add_apply (hlam : 0 ≤ p.lam) (s t : ℝ≥0) :
    flow p hlam (s + t) = flow p hlam t ∘ flow p hlam s :=
  funext (flow_add hlam s t)

end IWS.AnnexG.ScalarInstance
