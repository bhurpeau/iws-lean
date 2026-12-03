# Annexe G — G10a, jalon P2a : existence globale, unicité, redémarrage et cocycle

Date : 3 décembre 2026. Statut : **validé** (28 déclarations, quatre écarts, absence de lemme de
recollement). Cumul retenu provisoirement pour G10a : 131 déclarations écrites, 247 constantes
auditées.

Branche : `annexe-g/g10a-palier2a`, créée depuis `annexe-g/g10a-palier1` = `b83b627` (palier 1
validé, commité, poussé et clos). La branche P2a n'est pas poussée.

Références :
- Dossier `G10a_faisabilite.md` : obligations O5d (existence globale) et O6 (redémarrage,
  cocycle) ; § 13.3 (cocycle par restriction, translation et unicité).
- Manuscrit : aucune proposition du manuscrit n'est formalisée. P2a établit des propriétés du
  système de l'annexe D que l'instanciation de G requiert. Le manuscrit n'est pas modifié.

## 1. Fichiers

| Fichier | Nature | Contenu |
|---|---|---|
| `IWS/Analysis/ODEGlobal.lean` | nouveau, générique (4 déclarations) | translation, horizons emboîtés, unicité sur `Ici a`, construction globale |
| `IWS/AnnexG/ScalarInstance/GlobalFlow.lean` | nouveau (14 déclarations) | existence et unicité globales, redémarrage, `globalSol`, `flow`, cocycle |
| `IWS/AnnexG/ScalarInstance/Cocycle.lean` | nouveau (10 déclarations) | correspondance flot / `Phi`, cocycle des épisodes, distinction des histoires |
| `IWS.lean` | modifié | 3 imports ajoutés |
| `scripts/AuditScalarInstance.lean` | modifié | 3 modules ajoutés à la liste |
| `audits/AuditScalarInstance-lean-4.36.0.txt` | régénéré | en-tête et totaux ; lignes du palier 1 inchangées |
| `docs/AnnexG/G10a_P2a_rapport.md` | nouveau | ce rapport |

Aucun module certifié n'est modifié. Les modules du palier 1 (`ODEExistence`, `Existence`,
`Transitions`, `ExecutionModel`, `Exposure`) ne sont pas modifiés ; la représentation des
exécutions de P1b est inchangée.

## 2. Hypothèses

- Pour le champ scalaire : **seule** `hlam : 0 ≤ p.lam`. Tous paramètres, sans hypothèse de signe ;
  tout état de `ℝ³` ; aucune restriction de domaine.
- Aucune bornitude globale, aucune dissipation, aucune stabilité, aucune convergence.
- Lemmes génériques : `E` normé réel et propre, `v : E → E` autonome et **localement**
  lipschitzien. L'existence sur tout horizon fini est une **hypothèse** du lemme générique de
  construction, démontrée pour le champ scalaire en P1a.

## 3. Énoncés (exacts)

### 3.1 Générique (`IWS.Analysis`, `ODEGlobal`)

```lean
theorem IsIntegralCurveOn.comp_add_const_of_mapsTo {v : E → E} {γ : ℝ → E} {S T : Set ℝ}
    (h : IsIntegralCurveOn γ (fun _ => v) S) (s : ℝ) (hT : MapsTo (· + s) T S) :
    IsIntegralCurveOn (fun t => γ (t + s)) (fun _ => v) T

-- [ProperSpace E] pour les trois suivants
theorem eqOn_Icc_min_of_isIntegralCurveOn (hv : LocallyLipschitz v)
    (h₁ : IsIntegralCurveOn γ₁ (fun _ => v) (Icc a b₁)) (h₂ : IsIntegralCurveOn γ₂ (fun _ => v) (Icc a b₂))
    (ha : γ₁ a = γ₂ a) : EqOn γ₁ γ₂ (Icc a (min b₁ b₂))

theorem eqOn_Ici_of_isIntegralCurveOn_of_locallyLipschitz (hv : LocallyLipschitz v)
    (h₁ : IsIntegralCurveOn γ₁ (fun _ => v) (Ici a)) (h₂ : IsIntegralCurveOn γ₂ (fun _ => v) (Ici a))
    (ha : γ₁ a = γ₂ a) : EqOn γ₁ γ₂ (Ici a)

theorem exists_isIntegralCurveOn_Ici_of_forall_Icc (hv : LocallyLipschitz v) (x : E) (a : ℝ)
    (hex : ∀ b, a ≤ b → ∃ γ : ℝ → E, γ a = x ∧ IsIntegralCurveOn γ (fun _ => v) (Icc a b)) :
    ∃ γ : ℝ → E, γ a = x ∧ IsIntegralCurveOn γ (fun _ => v) (Ici a)
```

### 3.2 Champ scalaire (`GlobalFlow`)

```lean
theorem exists_isIntegralCurveOn_field_Ici (hlam : 0 ≤ p.lam) (z : ℝ³) (a : ℝ) :
    ∃ γ : ℝ → ℝ³, γ a = z ∧ IsIntegralCurveOn γ (fun _ => field p) (Ici a)
theorem eqOn_Ici_field (hlam) (h₁ : IsIntegralCurveOn γ₁ (fun _ => field p) (Ici a))
    (h₂ : IsIntegralCurveOn γ₂ (fun _ => field p) (Ici a)) (ha : γ₁ a = γ₂ a) : EqOn γ₁ γ₂ (Ici a)
theorem existsUnique_isIntegralCurveOn_field_Ici (hlam) (z) (a) :
    ∃ γ, γ a = z ∧ IsIntegralCurveOn γ (fun _ => field p) (Ici a) ∧
      ∀ γ', γ' a = z → IsIntegralCurveOn γ' (fun _ => field p) (Ici a) → EqOn γ' γ (Ici a)

theorem isIntegralCurveOn_comp_add_Ici (h : IsIntegralCurveOn γ (fun _ => field p) (Ici 0))
    (hs : 0 ≤ s) : IsIntegralCurveOn (fun τ => γ (τ + s)) (fun _ => field p) (Ici 0)
theorem isIntegralCurveOn_comp_add_Icc (h : IsIntegralCurveOn γ (fun _ => field p) (Icc 0 T))
    (hs : 0 ≤ s) : IsIntegralCurveOn (fun τ => γ (τ + s)) (fun _ => field p) (Icc 0 (T - s))

noncomputable def globalSol (p) (hlam : 0 ≤ p.lam) (z : ℝ³) : ℝ → ℝ³        -- Classical.choose
theorem globalSol_zero (p hlam z) : globalSol p hlam z 0 = z
theorem isIntegralCurveOn_globalSol (p hlam z) :
    IsIntegralCurveOn (globalSol p hlam z) (fun _ => field p) (Ici 0)

noncomputable def flow (p) (hlam : 0 ≤ p.lam) (t : ℝ≥0) (z : ℝ³) : ℝ³ := globalSol p hlam z t
theorem flow_zero (hlam z) : flow p hlam 0 z = z
theorem flow_eq_of_Ici (hlam) (h0 : γ 0 = z) (h : IsIntegralCurveOn γ (fun _ => field p) (Ici 0))
    (t : ℝ≥0) : flow p hlam t z = γ t
theorem flow_eq_of_Icc (hlam) (h0 : γ 0 = z) (h : IsIntegralCurveOn γ (fun _ => field p) (Icc 0 T))
    (ht : (t : ℝ) ≤ T) : flow p hlam t z = γ t
theorem flow_add (hlam) (s t : ℝ≥0) (z : ℝ³) : flow p hlam (s + t) z = flow p hlam t (flow p hlam s z)
theorem flow_add_apply (hlam) (s t : ℝ≥0) : flow p hlam (s + t) = flow p hlam t ∘ flow p hlam s
```

### 3.3 Correspondance avec P1b et cocycle des épisodes (`Cocycle`)

```lean
theorem epParams_lam_nonneg (hlam : 0 ≤ p.lam) (e : Episode) : 0 ≤ (epParams p w e).lam
theorem Phi_eq_flow (hlam) (e z) :
    Phi p w hlam e z = flow (epParams p w e) (epParams_lam_nonneg hlam e) e.dur z
theorem canonicalPath_eq_flow (hlam) (e z) (ht : t ≤ e.dur) :
    canonicalPath p w hlam e z t = flow (epParams p w e) (epParams_lam_nonneg hlam e) t z

theorem Phi_act_add (hlam) (g : ℝ) (s t : ℝ≥0) :
    Phi p w hlam (.act g (s + t)) = Phi p w hlam (.act g t) ∘ Phi p w hlam (.act g s)
theorem Phi_delay_add (hlam) (s t : ℝ≥0) :
    Phi p w hlam (.delay (s + t)) = Phi p w hlam (.delay t) ∘ Phi p w hlam (.delay s)
theorem histMap_act_add (hlam) (g s t) :
    histMap (Phi p w hlam) (of (.act g s) * of (.act g t)) = histMap (Phi p w hlam) (of (.act g (s + t)))
theorem histMap_delay_add (hlam) (s t) : (idem pour les délais)

theorem of_mul_of_ne_of (e₁ e₂ e : Episode) : of e₁ * of e₂ ≠ of e
theorem exec_act_split_ne (hlam) (g s t z) :
    (execModel p w hlam).Exec (of (.act g s) * of (.act g t)) z ≠ (execModel p w hlam).Exec (of (.act g (s + t))) z
theorem exec_delay_split_ne (hlam) (s t z) : (idem pour les délais)
```

(`of` abrège `FreeMonoid.of`.)

## 4. Démonstrations (esquisse)

- **Construction globale.**
  - Pour chaque `n`, une solution `Γ n` sur `[a, a + n]` existe (hypothèse ; P1a pour le champ
    scalaire).
  - **Unicité sur les horizons emboîtés** : `Γ m` et `Γ n` coïncident sur `[a, a + min m n]`.
  - La courbe est définie par `γ t = Γ (⌈t − a⌉₊ + 1) t`. Elle coïncide avec `Γ n` sur
    `[a, a + n]`, pour tout `n`.
  - En `t ≥ a`, avec `n = ⌈t − a⌉₊ + 1 > t − a`, l'intervalle `[a, a + n]` est un voisinage de `t`
    dans `[a, +∞)`. La dérivée de `Γ n` dans `[a, a + n]` devient une dérivée dans `[a, +∞)`
    (`mono_of_mem_nhdsWithin`), puis se transporte à `γ`, qui coïncide avec `Γ n` sur ce
    voisinage (`congr_of_eventuallyEq`).
  - L'existence vient des horizons finis ; l'unicité ne sert qu'à rendre les choix compatibles.
- **Unicité sur `[a, +∞)`.** Restriction des deux courbes à `[a, t]` et unicité sur le segment.
- **Translation.** Composition avec `τ ↦ τ + s` (dérivée 1), via `HasDerivWithinAt.scomp`.
- **Cocycle `flow_add`.** La translatée `τ ↦ γ(τ + s)` de la trajectoire globale issue de `z` est
  une trajectoire sur `[0, +∞)` issue de `φ_s(z)` (redémarrage). Par unicité sur `[0, +∞)`,
  `φ_t(φ_s(z)) = γ(t + s) = φ_{s+t}(z)`. C'est la voie **restriction, translation, unicité**
  retenue au § 13.3 du dossier.
- **Correspondance avec P1b.** La solution choisie de P1b, sur `[0, T]`, coïncide avec le flot
  (`flow_eq_of_Icc`) ; d'où `Phi_eq_flow`. Comme `epParams (act g s) = epParams (act g t)` par
  définition, `Phi_act_add` se ramène à `flow_add`.

## 5. Précisions demandées

| Exigence | Réalisation |
|---|---|
| Existence globale par horizons finis et unicité, jamais par l'unicité seule | `exists_isIntegralCurveOn_Ici_of_forall_Icc` prend l'existence sur tout `[a, b]` en hypothèse |
| Unicité sur le domaine déclaré | Conclusions `EqOn … (Ici a)` ou `EqOn … (Icc a b)` ; rien avant `a` |
| Flot en temps non négatif seulement | `flow` prend `t : ℝ≥0` ; aucune valeur ni réversibilité en temps négatif |
| Indépendance du choix de trajectoire globale | `flow_eq_of_Ici` |
| Compatibilité des horizons emboîtés | `eqOn_Icc_min_of_isIntegralCurveOn`, `flow_eq_of_Icc` |
| Restriction et translation | `IsIntegralCurveOn.mono` (Mathlib), `comp_add_const_of_mapsTo`, `isIntegralCurveOn_comp_add_Ici`, `isIntegralCurveOn_comp_add_Icc` |
| Cocycle par translation et unicité | `flow_add` ; aucun lemme de recollement analytique |
| Égalité des transitions ≠ identité des histoires | `histMap_act_add` (transformations) contre `of_mul_of_ne_of` et `exec_act_split_ne` (histoires et exécutions) |
| Représentation des exécutions inchangée | `ExecutionModel.lean` non modifié |
| Ni dissipation, ni bornitude globale, ni asymptotique | Aucune hypothèse de ce type ; les bornes a priori de P1a dépendent de l'horizon et peuvent croître avec lui |

**Recollement.** La construction globale ne recolle pas deux courbes intégrales distinctes en un
point de jonction : au voisinage de chaque instant, la courbe construite **est** une solution
d'horizon fini. Aucun lemme générique de recollement analytique n'a donc été nécessaire.

## 6. Écarts avec le dossier de faisabilité (signalés)

1. **O6 et `HasDerivWithinAt.union`.** Le tableau O6 du dossier mentionnait comme lemme
   intermédiaire le recollement de deux courbes en une jonction. Il n'a pas été nécessaire : le
   cocycle est démontré par translation et unicité, conformément au § 13.3.
2. **Flot sur `ℝ≥0`.** Le dossier ne nommait pas de flot. `flow` est introduit pour exprimer la
   correspondance demandée entre trajectoire globale et transitions finies ; il est défini en
   temps non négatif seulement.
3. **Forme de O5d.** Le dossier visait `∃ γ, IsIntegralCurveOn γ … (Ici 0) ∧ γ 0 = z`. L'énoncé
   est donné pour tout instant initial `a` (`Ici a`), ce qui contient le cas `a = 0`.
4. **Cocycle des délais.** Ajouté à côté de celui des épisodes actifs, par le même argument.

## 7. Résultats Lean réutilisés

- P1a : `exists_isIntegralCurveOn_field`. P1b : `sol_solves`, `canonicalPath_solves`, `Phi`,
  `epParams`, `execModel`, `segments`.
- Annexe D / `Analysis` : `locallyLipschitz_field`,
  `eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz`.
- Annexe G (abstrait) : `histMap_mul`, `histMap_of`.
- Mathlib : `IsIntegralCurveOn.mono`, `HasDerivWithinAt.scomp`,
  `HasDerivWithinAt.mono_of_mem_nhdsWithin`, `HasDerivWithinAt.congr_of_eventuallyEq`,
  `mem_nhdsWithin`, `Nat.le_ceil`, `min_add_add_left`, `Nat.cast_min`.

## 8. Difficultés

- **Mathématiques** : aucune difficulté imprévue. Aucune restriction de domaine.
- **Techniques** (résolues) : un nom de lemme inexistant (`add_min_add_left`, remplacé par
  `min_add_add_left` sous `simp`), une variable liée inutilisée.
- **Observation, sans conséquence sur P2a.** L'existence globale ne garantit ni la non-vacuité de
  l'ensemble ω-limite ni sa qualification comme attracteur (dossier, § 13.5). Ces questions ne
  sont pas abordées ici.

## 9. Compilation et audit

- `lake env lean` sur les trois modules : 0 erreur, 0 avertissement.
- Build **propre** complet (suppression de `.lake/build`, puis `lake build`) : succès, **6686
  tâches** (6680 au palier 1), 2 min 01 s. Aucun avertissement propre aux nouveaux fichiers, hors
  « module system ».
- `scripts/AuditScalarInstance.lean` (8 modules) :
  - **247 constantes** (209 au palier 1, inchangées, et 38 nouvelles), dont **154 objets
    `theorem`** ;
  - déclarations écrites de P2a : **28** (4 + 14 + 10) ; cumul G10a : **131** ;
  - aucune déclaration `axiom`, aucun axiome non autorisé, aucun `sorryAx`.
- `scripts/AuditAnnexG.lean` (abstrait, non modifié) : 353 = 242 + 111 ; aucun axiome ; couche
  réponse de 141 constantes sans dépendance dynamique. Totaux identiques.
- `scripts/AuditAxioms.lean` (global) : **1276 théorèmes** (1247 au palier 1, soit 29 nouveaux) ;
  axiomes `{propext, Classical.choice, Quot.sound}` ; aucun `sorryAx`.
  `audits/AuditAxioms-lean-4.36.0.txt` n'est pas modifié.
- Jetons interdits, `maxHeartbeats`, `maxRecDepth` : aucun.
- `main` (`15587e3`), tags `annex-g-abstract-certified-v4.36.0` (`874fbc1`) et
  `annex-d-certified-v4.36.0` (`e9fb1a6`) : intacts. Aucun tag concret créé.

## 10. Changements d'hypothèses ou d'énoncés

Aucun. Aucune définition ni aucun énoncé existant n'est modifié.

## 11. Précisions de portée (après validation)

Seules des docstrings ont été complétées ; aucun énoncé ni aucune preuve n'a changé.

- **Semi-flot algébrique.** `flow` vérifie `flow_zero` et `flow_add`, et rien d'autre de
  structurel. Aucune régularité ne lui est attribuée : la continuité en l'état initial et la
  continuité conjointe en `(t, z)` ne sont **pas** établies. Aucune inversibilité n'est étudiée.
- **Domaine et hypothèse.** `ℝ³` entier, seule hypothèse `0 ≤ λ`. Aucune convergence, stabilité
  ou bornitude asymptotique n'est déduite.
- **`exec_act_split_ne`.** La non-identité porte sur la représentation segmentée (deux segments
  contre un), non sur la trajectoire physique sous-jacente. Aucune différence entre les états
  parcourus n'est affirmée ; l'état terminal est le même (`histMap_act_add`).

## 12. Prochain objectif

P2b : lecture propositionnelle du bassin à ensemble de référence fixé (`HasAutonomousOmega`),
(O2′) pour le bassin (O10a), régime des équilibres autonomes (O10b), contre-exemple pour une
lecture d'état générale (O10c), raccord avec l'appropriation à protocole, état initial et
référence fixés (O12). Rien n'en est engagé.
