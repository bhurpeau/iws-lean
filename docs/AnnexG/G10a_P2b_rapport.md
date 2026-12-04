# Annexe G — G10a, jalon P2b : lecture propositionnelle du bassin, (O2′), appropriation

Date : 3 décembre 2026. Statut : **validé** (28 déclarations, cinq écarts) ; palier 2 clos.
Cumul retenu provisoirement pour G10a : 159 déclarations écrites, 284 constantes auditées.

Branche : `annexe-g/g10a-palier2b`, créée depuis `annexe-g/g10a-palier2a` = `6bfc516` (P2a
validé, commité et poussé). La branche P2b n'est pas poussée.

Références :
- Dossier `G10a_faisabilite.md` : O9b, O10a, O10b, O10c, O12 ; § 5 (distinctions), § 6 (analyse
  de (O2′)) ; § 13.4 à 13.7.
- Manuscrit : (O2′), l. 278–279 ; lecture binaire « repos ou appropriation, l'attracteur de
  référence étant fixé », l. 293–296 ; annexe D, `def:D-appropriation`. Le manuscrit n'est pas
  modifié.

## 1. Fichiers

| Fichier | Nature | Contenu |
|---|---|---|
| `IWS/Analysis/OmegaLimitCurve.lean` | nouveau, générique (5 déclarations) | ω-limite d'une courbe : caractérisation, égalité à terme, coïncidence sur `[a, +∞)`, translation temporelle |
| `IWS/AnnexG/ScalarInstance/Basin.lean` | nouveau (23 déclarations) | trajectoire autonome globale, correspondance ω-limite, élimination de la vacuité, `basin`, (O2′), contre-exemple, raccord avec `IsAppropriated` |
| `IWS.lean` | modifié | 2 imports ajoutés |
| `scripts/AuditScalarInstance.lean` | modifié | 2 modules ajoutés à la liste |
| `audits/AuditScalarInstance-lean-4.36.0.txt` | régénéré | en-tête, totaux et lignes des deux modules ; lignes antérieures inchangées |
| `docs/AnnexG/G10a_P2b_rapport.md` | nouveau | ce rapport |

Aucun module certifié, aucun module du palier 1 ni de P2a n'est modifié. `IWS.AnnexD.Appropriation`
(`HasAutonomousOmega`, `IsAppropriated`) est utilisé tel quel.

## 2. Hypothèses

- `0 ≤ p.lam`, explicite, dans tous les énoncés.
- `p.β ≠ 0` **uniquement** pour le contre-exemple O10c (`Phi_delay_one_rest`,
  `not_forall_readout_delay_eq`). Ce n'est une hypothèse ni de (O2′) ni de l'appropriation.
- Domaine `ℝ³` entier. Aucune hypothèse de dissipation, de bornitude, de convergence ou de
  stabilité. Aucune hypothèse sur la non-vacuité, la compacité ou le caractère attractif des
  ensembles de référence.

## 3. Signatures exactes

Notation : `ω(γ) := omegaLimit atTop (fun t (_ : Unit) => γ t) univ` (abréviation de ce rapport,
**non** introduite en Lean) ; `p₀ := { p with u := 0 }`.

### `IWS/Analysis/OmegaLimitCurve.lean` (générique)

```lean
theorem mem_omegaLimit_curve_iff {f : Filter τ} {γ : τ → β} (y : β) :
    y ∈ omegaLimit f (fun t (_ : Unit) => γ t) univ ↔ ∀ n ∈ 𝓝 y, ∃ᶠ t in f, γ t ∈ n
theorem omegaLimit_curve_congr {f : Filter τ} {γ₁ γ₂ : τ → β} (h : γ₁ =ᶠ[f] γ₂) :
    omegaLimit f (fun t _ => γ₁ t) univ = omegaLimit f (fun t _ => γ₂ t) univ
theorem omegaLimit_curve_congr_of_eqOn_Ici {γ₁ γ₂ : ℝ → β} {a : ℝ} (h : EqOn γ₁ γ₂ (Ici a)) :
    ω(γ₁) = ω(γ₂)
theorem omegaLimit_curve_comp_add (γ : ℝ → β) (s : ℝ) : ω(fun t => γ (t + s)) = ω(γ)
```
(plus un lemme privé, `unit_curve_nonempty_iff`.)

### `IWS/AnnexG/ScalarInstance/Basin.lean`

Trajectoire autonome globale et ensemble ω-limite :
```lean
theorem autLam (hlam : 0 ≤ p.lam) : 0 ≤ ({ p with u := 0 } : ScalarParams).lam
theorem epParams_delay (T : ℝ≥0) : epParams p w (.delay T) = { p with u := 0 }      -- rfl
theorem exists_autonomousTrajectory (hlam) (z) :
    ∃ γ, IsIntegralCurveOn γ (fun _ => field { p with u := 0 }) (Ici 0) ∧ γ 0 = z
theorem omegaLimit_eq_of_isIntegralCurveOn (hlam) (hγ : IsIntegralCurveOn γ (fun _ => field p₀) (Ici 0))
    (h0 : γ 0 = z) : ω(γ) = ω(globalSol p₀ (autLam hlam) z)
theorem hasAutonomousOmega_iff_omegaLimit (hlam) (z) (A) :
    HasAutonomousOmega p z A ↔ ω(globalSol p₀ (autLam hlam) z) = A
theorem existsUnique_hasAutonomousOmega (hlam) (z) : ∃! A, HasAutonomousOmega p z A
theorem HasAutonomousOmega.unique (hlam) (hA : HasAutonomousOmega p z A)
    (hB : HasAutonomousOmega p z B) : A = B
theorem not_forall_hasAutonomousOmega (hlam) (z) : ¬ ∀ A, HasAutonomousOmega p z A
theorem not_hasAutonomousOmega_of_ne (hlam) (h : HasAutonomousOmega p z A₀) (hne : A₁ ≠ A₀) :
    ¬ HasAutonomousOmega p z A₁
```

Lecture du bassin et (O2′) :
```lean
def basin (p : ScalarParams) (A : Set ℝ³) (z : ℝ³) : Prop := HasAutonomousOmega p z A
theorem basin_iff (A z) : basin p A z ↔ HasAutonomousOmega p z A                   -- Iff.rfl
theorem basin_flow (hlam) (A) (T : ℝ≥0) (z) :
    basin p A (flow { p with u := 0 } (autLam hlam) T z) ↔ basin p A z
theorem basin_Phi_delay (hlam) (A) (T : ℝ≥0) (z) :
    basin p A (Phi p w hlam (.delay T) z) ↔ basin p A z
theorem basin_Phi_act_zero (hlam) (A) (T : ℝ≥0) (z) :
    basin p A (Phi p w hlam (.act 0 T) z) ↔ basin p A z
theorem terminalResponse_basin_mul_delay (hlam) (A) (X) (H : FreeMonoid Episode) (T : ℝ≥0) :
    terminalResponse (Phi p w hlam) (basin p A) X (H * of (.delay T)) ↔
      terminalResponse (Phi p w hlam) (basin p A) X H
```

Lectures d'état :
```lean
theorem Phi_delay_of_field_eq_zero (hlam) (hz : field { p with u := 0 } z = 0) (T : ℝ≥0) :
    Phi p w hlam (.delay T) z = z
theorem readout_Phi_delay_of_equilibrium (τ : ℝ³ → 𝒴) (hlam) (hz : field { p with u := 0 } z = 0)
    (T : ℝ≥0) : τ (Phi p w hlam (.delay T) z) = τ z
theorem terminalResponse_mul_delay_of_equilibrium (τ : ℝ³ → 𝒴) (hlam)
    (hH : field { p with u := 0 } (histMap (Phi p w hlam) H X) = 0) (T : ℝ≥0) :
    terminalResponse (Phi p w hlam) τ X (H * of (.delay T)) = terminalResponse (Phi p w hlam) τ X H
theorem Phi_delay_one_rest (hlam) (hβ : p.β ≠ 0) :
    Phi p w hlam (.delay 1) !₂[0, 0, 1] = !₂[0, 0, Real.exp (-p.β)]
theorem not_forall_readout_delay_eq (hlam) (hβ : p.β ≠ 0) :
    ¬ ∀ (z : ℝ³) (T : ℝ≥0), (Phi p w hlam (.delay T) z) 2 = z 2
```

Appropriation :
```lean
theorem isAppropriated_abrupt_iff (hlam) (g : ℝ) (T : ℝ≥0) (z) (A₀ A₁) :
    IsAppropriated p w (abruptProtocol g) T z A₀ A₁ ↔
      basin p A₀ z ∧ A₁ ≠ A₀ ∧ basin p A₁ (Phi p w hlam (.act g T) z)
theorem isAppropriated_abrupt_iff_terminalResponse (hlam) (g) (T : ℝ≥0) (z) (A₀ A₁) :
    IsAppropriated p w (abruptProtocol g) T z A₀ A₁ ↔
      basin p A₀ z ∧ A₁ ≠ A₀ ∧ terminalResponse (Phi p w hlam) (basin p A₁) z (of (.act g T))
theorem isAppropriated_abrupt_iff_omegaLimit (hlam) (g) (T : ℝ≥0) (z) (A₀ A₁) :
    IsAppropriated p w (abruptProtocol g) T z A₀ A₁ ↔
      ω(globalSol p₀ _ z) = A₀ ∧ A₁ ≠ A₀ ∧ ω(globalSol p₀ _ (Phi p w hlam (.act g T) z)) = A₁
```

## 4. Démonstrations (esquisse)

- **Correspondance ω-limite.** (⇒) On applique `HasAutonomousOmega` à la trajectoire globale de
  P2a. (⇐) Toute trajectoire autonome globale issue de `z` coïncide avec elle sur `[0, +∞)`
  (unicité globale), donc à terme, donc a le même ensemble ω-limite
  (`omegaLimit_curve_congr_of_eqOn_Ici`).
- **Élimination de la vacuité.** `HasAutonomousOmega p z A` est universellement quantifiée sur
  les trajectoires autonomes globales issues de `z`. Sans telle trajectoire, elle serait vraie
  pour **tout** `A`. L'existence globale de P2a (`exists_autonomousTrajectory`) l'exclut : par
  la correspondance, `A` est déterminé, d'où `∃!` et `¬ ∀ A` (en comparant `∅` et `univ`).
- **(O2′) pour le bassin.** La translatée `τ ↦ γ(τ + T)` de la trajectoire globale issue de `z`
  est une trajectoire globale issue de `φ_T(z)` (redémarrage, P2a). Par la correspondance,
  le bassin de `φ_T(z)` se lit sur son ensemble ω-limite, qui est celui de `γ` par invariance
  par translation (`omegaLimit_curve_comp_add`). Enfin `Φ_{delay T} = φ_T` (`Phi_eq_flow`).
  Les deux sens sont obtenus ensemble, **sans recollement analytique**.
- **Équilibres.** La courbe constante en un zéro du champ autonome résout l'épisode de délai ;
  `Phi_eq` conclut.
- **Contre-exemple.** `restState p₀ 1 0` (annexe D, `hasDerivAt_restState`, sous `β ≠ 0`)
  résout le délai de durée `1` depuis `(0, 0, 1)`. Sa trace finale est `e^{-β} ≠ 1`.
- **Appropriation.** `isExposure_iff_eq_Phi` (P1b) : l'état final de toute exposition abrupte est
  `Φ_{act g T}(z)` ; le témoin existentiel `z₁` de `IsAppropriated` est donc déterminé.

## 5. Précisions demandées

| Exigence | Réalisation |
|---|---|
| Réutiliser l'existence et l'unicité globales | `exists_isIntegralCurveOn_field_Ici`, `eqOn_Ici_field`, `globalSol`, `isIntegralCurveOn_comp_add_Ici` (P2a) |
| Lecture propositionnelle à référence fixée, conforme à `HasAutonomousOmega` | `basin p A := fun z => HasAutonomousOmega p z A` ; `A` est un paramètre |
| Correspondance avec l'ω-limite de la trajectoire globale | `hasAutonomousOmega_iff_omegaLimit` |
| Élimination de la vérité par vacuité | `exists_autonomousTrajectory`, `not_forall_hasAutonomousOmega` |
| Existence et unicité de `A` | `existsUnique_hasAutonomousOmega`, `HasAutonomousOmega.unique` |
| Existence ≠ non-vacuité | Aucune non-vacuité affirmée ; `A` peut être vide (docstrings, § 8) |
| Pas de seconde interface à valeur ω-limite | Aucune lecture `ℝ³ → Set ℝ³` n'est définie ; l'ω-limite n'apparaît que dans des énoncés de correspondance |
| `A` non qualifié d'attracteur | Aucune propriété d'attracteur énoncée ni supposée |
| (O2′) du bassin pour tout état de `ℝ³` | `basin_Phi_delay`, `terminalResponse_basin_mul_delay` |
| Preuve directe par cocycle, translation, invariance de l'ω-limite | § 4 ; aucun recollement analytique |
| (O2′) des lectures arbitraires, régime des équilibres | `readout_Phi_delay_of_equilibrium`, `terminalResponse_mul_delay_of_equilibrium` |
| Régime suffisant, ni nécessaire ni maximal | Docstrings ; aucun énoncé de nécessité ni de maximalité |
| Contre-exemple conservé | `not_forall_readout_delay_eq` (lecture de la trace) |
| Raccord avec `IsAppropriated`, expositions abruptes de durée non négative | `isAppropriated_abrupt_iff` et ses deux formes ; `T : ℝ≥0`, `abruptProtocol g` |
| Condition sur le bassin initial, `A₀ ≠ A₁`, bassin de l'état terminal, référence fixée | Les trois conjoints sont conservés tels quels ; `A₀`, `A₁` sont des paramètres |
| Ni protocoles arbitraires, ni appropriation effective | Aucun énoncé en ce sens |

## 6. Écarts avec le dossier de faisabilité (signalés)

1. **O10a sans recollement.** Le dossier (§ 6) prévoyait, pour le sens (⇒), de recoller le chemin
   de l'épisode et `η(· − T)` en une trajectoire globale issue de `z`. Ce n'est pas nécessaire :
   la caractérisation par la trajectoire globale (existence **et** unicité de P2a) donne les deux
   sens à la fois.
2. **Usage de l'existence globale.** Le dossier notait que (O10a) est démontrable sans O5d, mais
   seulement par vacuité dans le cas sans trajectoire globale. La preuve retenue utilise O5d
   (P2a) ; l'énoncé obtenu est identique et désormais **informatif**.
3. **Module générique `OmegaLimitCurve`.** Le prototype `omegaLimit_comp_add` du dossier est
   remplacé par `omegaLimit_curve_comp_add` ; s'y ajoute l'égalité à terme
   (`omegaLimit_curve_congr`), non listée dans le dossier.
4. **O10c.** Le dossier citait l'exemple `β = 1`. L'énoncé est donné pour tout `p` vérifiant
   `0 ≤ λ` et `β ≠ 0`, avec le même état `(0, 0, 1)`, la durée `1` et la lecture de la trace.
   C'est une forme plus générale du même contre-exemple ; le périmètre scientifique n'est pas
   étendu.
5. **Ajouts.**
   - `not_hasAutonomousOmega_of_ne` décharge l'hypothèse `hex` de
     `IWS.AnnexD.not_appropriated_of_transient`, qui n'est pas modifié.
   - Deux formes équivalentes de O12 sont ajoutées : réponse terminale et ω-limite.
   - `basin_Phi_act_zero` couvre l'épisode actif d'intensité nulle.

## 7. Résultats Lean réutilisés

- P2a : `exists_isIntegralCurveOn_field_Ici`, `eqOn_Ici_field`, `globalSol`, `globalSol_zero`,
  `isIntegralCurveOn_globalSol`, `flow`, `isIntegralCurveOn_comp_add_Ici`, `Phi_eq_flow`.
- P1b : `Phi_eq`, `Phi_act_zero`, `epParams`, `isExposure_iff_eq_Phi`.
- Annexe D : `HasAutonomousOmega`, `IsAppropriated`, `abruptProtocol`,
  `not_appropriated_of_transient`, `restState`, `restTrace_start`, `hasDerivAt_restState`.
- Annexe G (abstrait) : `terminalResponse`, `histMap_mul_apply`, `histMap_of`.
- Mathlib : `mem_omegaLimit_iff_frequently`, `Filter.map_add_atTop_eq`, `Filter.frequently_map`,
  `Filter.frequently_congr`, `eventually_ge_atTop`.

## 8. Difficultés et observations

- **Mathématiques** : aucune difficulté imprévue.
- **Non-vacuité (observation, non formalisée).** L'ensemble `A` dont l'existence et l'unicité
  sont démontrées peut être **vide**. Par exemple, sur la variété de repos avec `β < 0`, la trace
  diverge (dossier, § 13.5 : témoin non formalisé). La lecture du bassin est donc **définie,
  informative (sans vacuité) et invariante (O2′)**, mais elle peut porter sur `A = ∅`. Sa valeur n'est
  calculable que sur la variété de repos, objet éventuel de P3.
- **Techniques** (résolues) : une importation dépréciée de Mathlib (remplacée), une réécriture
  appliquée aux deux membres (`conv_rhs`), un nom de lemme inexistant (`WithLp.toLp_apply`,
  remplacé par `simp`), une importation manquante (`Exposure`).

## 9. Compilation et audit

- `lake env lean` sur les deux modules : 0 erreur, 0 avertissement.
- Build **propre** complet (suppression de `.lake/build`, puis `lake build`) : succès, **6690
  tâches** (6686 en P2a), 2 min 02 s. Aucun avertissement propre aux nouveaux fichiers, hors
  « module system ».
- `scripts/AuditScalarInstance.lean` (10 modules) :
  - **284 constantes** (247 en P2a, inchangées, et 37 nouvelles), dont **185 objets `theorem`** ;
  - déclarations écrites de P2b : **28** (5 + 23) ; cumul G10a : **159** ;
  - aucune déclaration `axiom`, aucun axiome non autorisé, aucun `sorryAx`.
- `scripts/AuditAnnexG.lean` (abstrait, non modifié) : 353 = 242 + 111 ; aucun axiome ; couche
  réponse de 141 constantes sans dépendance dynamique. Totaux identiques.
- `scripts/AuditAxioms.lean` (global) : **1302 théorèmes** (1276 en P2a, soit 26 nouveaux) ;
  axiomes `{propext, Classical.choice, Quot.sound}` ; aucun `sorryAx`.
  `audits/AuditAxioms-lean-4.36.0.txt` n'est pas modifié.
- Jetons interdits, `maxHeartbeats`, `maxRecDepth` : aucun.
- `main` (`15587e3`), tags `annex-g-abstract-certified-v4.36.0` (`874fbc1`) et
  `annex-d-certified-v4.36.0` (`e9fb1a6`) : intacts. Aucun tag concret créé.

## 10. Changements d'hypothèses ou d'énoncés

Aucun. Aucune définition ni aucun énoncé existant n'est modifié. `basin` est une définition
nouvelle, égale par définition à `HasAutonomousOmega` à référence fixée.

## 11. Précisions de validation et consignes pour G11b

- **Quatre propriétés distinctes**, maintenues : existence d'une trajectoire globale (P2a) ;
  existence et unicité de l'ensemble satisfaisant `HasAutonomousOmega` (P2b) ; non-vacuité de cet
  ensemble (**non** établie en général) ; qualification comme attracteur (**non** étudiée).
- **Relativité de la lecture** : `basin p A` est relative à l'ensemble de référence `A` déclaré.
- **Équilibres autonomes** : régime suffisant pour (O2′) des lectures d'état arbitraires ; ni
  nécessaire ni maximal.
- **Appropriation** : la condition sur le bassin initial et la référence `A₀` sont conservées ;
  aucune appropriation effective n'est revendiquée.
- **À consigner pour G11b.** L'hypothèse d'existence `hex` de
  `IWS.AnnexD.not_appropriated_of_transient` (existence d'une trajectoire autonome globale) est
  désormais **satisfaite** pour tout état, sous `0 ≤ λ` (`exists_autonomousTrajectory`) ; le
  raccord est `not_hasAutonomousOmega_of_ne`. Aucun module de D n'est modifié.

## 12. Prochain objectif

Clôture du palier 2. P3, optionnel, limité à un exemple calculable sur la variété de repos (O13),
sans étude d'attracteurs hors de cette variété ni hypothèse nouvelle de dissipation ou de
convergence. G11b et le tag concret ne sont pas engagés.
