# Annexe G — G10a, jalon P3 : exemple calculable sur la variété de repos

Date : 4 décembre 2026. Statut : **validé** (validation de P3, clôture de G10a). Commité sur `annexe-g/g10a-palier3`.

Branche : `annexe-g/g10a-palier3`, créée depuis `annexe-g/g10a-palier2b` = `e7fbd0a` (P2b
validé, commité et poussé ; palier 2 clos).

Références :
- Dossier `G10a_faisabilite.md` : O13 (variété de repos, flot explicite).
- Annexe D : `prop:D-repos-invariant` (`RestInvariance.lean` : `restTrace`, `restState`,
  `hasDerivAt_restTrace`, `hasDerivAt_restState`, `tendsto_rest`).
- Annexe G : G3 (`Equivalence.lean` : `ObsEquiv`).
- Le manuscrit n'est pas modifié. Aucun module de D ni module validé n'est modifié.

## 1. Fichiers

| Fichier | Nature | Contenu |
|---|---|---|
| `IWS/Analysis/OmegaLimitTendsto.lean` | nouveau, générique (1 déclaration) | ω-limite d'une courbe convergente : `{x}` |
| `IWS/AnnexG/ScalarInstance/Rest.lean` | nouveau (18 déclarations) | variété de repos : invariance, flot explicite, convergence, ω-limite, bassin, illustration de G3 |
| `IWS.lean` | modifié | 2 imports ajoutés |
| `scripts/AuditScalarInstance.lean` | modifié | 2 modules ajoutés à la liste |
| `audits/AuditScalarInstance-lean-4.36.0.txt` | régénéré | en-tête, totaux et lignes des deux modules ; lignes antérieures inchangées |
| `docs/AnnexG/G10a_P3_rapport.md` | nouveau | ce rapport |

## 2. Hypothèses, par résultat

| Résultats | Hypothèses |
|---|---|
| Invariance par épisode et par histoire | `0 ≤ λ` seulement, **aucune** hypothèse sur `β` |
| Flot explicite `Phi_rest` | `0 ≤ λ`, `β ≠ 0` (la formule `restTrace` divise par `β`) |
| Convergence, ω-limite, bassin, illustration de G3 | `0 ≤ λ`, `0 < β` |
| Garde-fou `not_obsEquiv_trace_rest` | `0 ≤ λ` |

Les hypothèses sur `β` sont locales : aucun résultat de P1a à P2b n'est modifié ni restreint.

## 3. Signatures exactes

### `IWS/Analysis/OmegaLimitTendsto.lean`

```lean
theorem omegaLimit_curve_eq_singleton_of_tendsto [T2Space β] {f : Filter τ} [f.NeBot]
    {γ : τ → β} {x : β} (h : Tendsto γ f (𝓝 x)) :
    omegaLimit f (fun t (_ : Unit) => γ t) univ = {x}
```

### `IWS/AnnexG/ScalarInstance/Rest.lean`

Variété de repos et champ :
```lean
def restManifold : Set ℝ³ := {z | z 0 = 0 ∧ z 1 = 0}
theorem mem_restManifold_iff {z : ℝ³} : z ∈ restManifold ↔ z = !₂[0, 0, z 2]
theorem rest_mem_restManifold (θ : ℝ) : (!₂[0, 0, θ] : ℝ³) ∈ restManifold
theorem field_rest (q : ScalarParams) (θ : ℝ) : field q !₂[0, 0, θ] = !₂[0, 0, q.u - q.β * θ]
theorem exists_restTrace_solution (q : ScalarParams) (θ₀ : ℝ) :
    ∃ f : ℝ → ℝ, f 0 = θ₀ ∧ ∀ t, HasDerivAt f (q.u - q.β * f t) t
theorem hasDerivAt_rest_of_trace (q : ScalarParams) {f : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (q.u - q.β * f t) t) (t : ℝ) :
    HasDerivAt (fun s => (!₂[0, 0, f s] : ℝ³)) (field q !₂[0, 0, f t]) t
```

Invariance (sans hypothèse sur `β`) :
```lean
theorem Phi_mem_restManifold (hlam : 0 ≤ p.lam) (e : Episode) {z : ℝ³} (hz : z ∈ restManifold) :
    Phi p w hlam e z ∈ restManifold
theorem Phi_mapsTo_restManifold (hlam) (e) : MapsTo (Phi p w hlam e) restManifold restManifold
theorem histMap_mapsTo_restManifold (hlam) (H : FreeMonoid Episode) :
    MapsTo (histMap (Phi p w hlam) H) restManifold restManifold
```

Flot explicite (`β ≠ 0`) :
```lean
theorem epParams_β (e : Episode) : (epParams p w e).β = p.β
theorem Phi_rest (hlam) (hβ : p.β ≠ 0) (e : Episode) (θ : ℝ) :
    Phi p w hlam e !₂[0, 0, θ] = !₂[0, 0, restTrace (epParams p w e) θ 0 e.dur]
```

Convergence, ω-limite, bassin (`0 < β`) :
```lean
noncomputable def autSystem (p : ScalarParams) : ContinuousSystem ℝ³ Unit Unit :=
  ⟨fun _ z _ => field { p with u := 0 } z, fun _ _ _ => ()⟩
theorem tendsto_globalSol_rest (hlam) (hβ : 0 < p.β) {z} (hz : z ∈ restManifold) :
    Tendsto (globalSol { p with u := 0 } (autLam hlam) z) atTop (𝓝 0)
theorem hasAutonomousOmega_rest (hlam) (hβ : 0 < p.β) {z} (hz : z ∈ restManifold) :
    HasAutonomousOmega p z {0}
theorem basin_rest (hlam) (hβ : 0 < p.β) {z} (hz : z ∈ restManifold) : basin p {0} z
```

Illustration de G3 :
```lean
theorem terminalResponse_basin_rest (hlam) (hβ : 0 < p.β) {X} (hX : X ∈ restManifold)
    (H : FreeMonoid Episode) : terminalResponse (Phi p w hlam) (basin p {0}) X H
theorem obsEquiv_basin_rest (hlam) (hβ : 0 < p.β) (𝔅 : Set (FreeMonoid Episode)) {X Y}
    (hX : X ∈ restManifold) (hY : Y ∈ restManifold) :
    ObsEquiv (terminalResponse (Phi p w hlam) (basin p {0})) 𝔅 X Y
theorem not_obsEquiv_trace_rest (hlam) {X Y : ℝ³} (h : X 2 ≠ Y 2) :
    ¬ ObsEquiv (terminalResponse (Phi p w hlam) (fun z : ℝ³ => z 2)) {1} X Y
```

## 4. Démonstrations (esquisse)

- **Champ sur le repos.** En `x = v = 0`, les deux premières composantes du champ s'annulent
  (`tanh 0 = 0`) et la troisième vaut `u − βθ` (`field_rest`, calcul composante par composante).
- **Invariance sans hypothèse sur `β`.** L'équation `θ̇ = u − βθ` a une solution issue de tout
  `θ₀` : la trace `restTrace` de D si `β ≠ 0`, la droite `θ₀ + ut` si `β = 0`. Plongée dans la
  variété de repos (`θ ↦ θ · (0, 0, 1)`), c'est une courbe intégrale de `field q`. Par `Phi_eq`
  (P1b), `Φ_e(z)` est sa valeur en `T`, donc reste dans la variété. L'invariance par histoire
  s'en déduit par récurrence sur le mot (`FreeMonoid.inductionOn'`, `histMap_mul_apply`).
- **Flot explicite.** `restState (epParams p w e) θ 0` résout l'épisode (`hasDerivAt_restState`
  de D, qui requiert `β ≠ 0`) ; `Phi_eq` conclut.
- **Convergence.** La trajectoire autonome globale de P2a est une trajectoire de `autSystem p`
  au sens de D ; `tendsto_rest` de D donne la limite `(0, 0, 0/β) = 0`.
- **ω-limite et bassin.** Le lemme générique donne `ω = {0}` ; la correspondance de P2b
  (`hasAutonomousOmega_iff_omegaLimit`) conclut.
- **Illustration de G3.** Par invariance, l'état terminal de toute histoire issue d'un état de
  repos est un état de repos ; la réponse terminale du bassin de l'origine y est vraie. Les
  réponses de deux états de repos coïncident donc sur toute classe (égalité de propositions
  vraies, par `propext`).
- **Garde-fou.** Pour l'histoire vide, la réponse terminale de la lecture de la trace est la
  trace elle-même.

## 5. Précisions demandées

| Exigence | Réalisation |
|---|---|
| Correspondance de `Phi` avec le flot explicite | `Phi_rest` (`β ≠ 0`) |
| Invariance sous épisodes actifs et délais | `Phi_mem_restManifold`, pour tout épisode et **sans** hypothèse sur `β` |
| Convergence autonome vers l'origine (`β > 0`) | `tendsto_globalSol_rest` |
| ω-limite = singleton de l'origine | `hasAutonomousOmega_rest` |
| Lecture propositionnelle du bassin | `basin_rest` |
| Hypothèses sur `β` locales, non propagées | § 2 ; aucun module antérieur modifié |
| Complément : invariance par histoire finie | `histMap_mapsTo_restManifold` |
| Complément : constance de la réponse terminale du bassin | `terminalResponse_basin_rest` |
| Complément : équivalence observationnelle, toute classe, résolution fixée | `obsEquiv_basin_rest` |
| Pas d'indiscernabilité pour toutes les lectures | `not_obsEquiv_trace_rest` |
| Pas de caractérisation de la classe observationnelle | Aucun énoncé : des états hors du repos peuvent relever du même bassin |
| Pas de théorie des attracteurs | `{0}` n'est pas qualifié d'attracteur ; seule l'égalité d'ensembles ω-limites est établie |
| Pas de bassin hors du repos, pas d'appropriation effective | Aucun énoncé en ce sens |

Le complément conditionnel (§ 6 de la demande) découlait directement de l'invariance par épisode
et des interfaces existantes. Il est formalisé et présenté comme une **illustration concrète de
G3**, sans plus.

## 6. Écarts avec le dossier de faisabilité (signalés)

1. **Invariance sans hypothèse sur `β`.** Le dossier (O13) et D (`isForwardInvariant_rest`)
   supposent `β ≠ 0`. L'invariance est établie pour tout `β`, via une solution de `θ̇ = u − βθ`
   choisie selon le cas `β = 0` ou `β ≠ 0`. C'est un affaiblissement d'hypothèse, pas une extension
   du périmètre.
2. **Forme du flot explicite.** Le dossier écrivait `restTrace (epParams p w e) θ 0 T` ; l'énoncé
   est identique, avec `T = e.dur`.
3. **Système autonome `autSystem`.** C'est une définition d'interface, introduite pour réutiliser
   `tendsto_rest` de D, qui est formulé pour un `ContinuousSystem`. Elle n'a pas d'autre rôle.
4. **Complément G3 et garde-fou.** Ils ne figuraient pas dans le dossier ; ils sont ajoutés sur
   demande. `not_obsEquiv_trace_rest` n'utilise pas `β`.
5. **Lemme générique `OmegaLimitTendsto`.** Il n'était pas listé dans le dossier. Il est
   introduit dans un module nouveau, sans modifier `OmegaLimitCurve` (validé).

## 7. Résultats Lean réutilisés

- Annexe D : `restTrace`, `restTrace_start`, `hasDerivAt_restTrace`, `restState`,
  `hasDerivAt_restState`, `tendsto_rest`, `HasAutonomousOmega`.
- P1b : `Phi_eq`, `epParams`. P2a : `globalSol`, `globalSol_zero`,
  `isIntegralCurveOn_globalSol`. P2b : `autLam`, `basin`, `hasAutonomousOmega_iff_omegaLimit`,
  `mem_omegaLimit_curve_iff`.
- Annexe G (abstrait) : `histMap_mul_apply`, `histMap_of`, `histMap_one`, `terminalResponse`,
  `ObsEquiv`.
- Mathlib : `t2_separation`, `Filter.Frequently.and_eventually`, `Filter.Eventually.frequently`,
  `Filter.Tendsto.eventually_mem`, `HasDerivAt.smul_const`, `FreeMonoid.inductionOn'`.

## 8. Difficultés

- **Mathématiques.** Aucune difficulté imprévue. Une observation : l'hypothèse `β ≠ 0` de D pour
  l'invariance du repos tient à la forme explicite de `restTrace`, et non à la propriété
  elle-même. P3 l'établit sans cette hypothèse. D n'est pas modifié.
- **Techniques** (résolues) :
  - une projection de filtre non dépliée, remplacée par `Tendsto.eventually_mem` ;
  - un nom d'alternative de récurrence (`of_mul`) ;
  - une réécriture de la limite `(0, 0, 0/β) = 0`.

## 9. Compilation et audit

- `lake env lean` sur les deux modules : 0 erreur, 0 avertissement.
- Build **propre** complet (suppression de `.lake/build`, puis `lake build`) : succès, **6694
  tâches** (6690 en P2b), 2 min 08 s. Aucun avertissement propre aux nouveaux fichiers, hors
  « module system ».
- `scripts/AuditScalarInstance.lean` (12 modules) :
  - **308 constantes** (284 en P2b, inchangées, et 24 nouvelles), dont **204 objets
    `theorem`** ;
  - déclarations écrites de P3 : **19** (1 + 18) ; cumul G10a : **178** ;
  - aucune déclaration `axiom`, aucun axiome non autorisé, aucun `sorryAx`.
- `scripts/AuditAnnexG.lean` (abstrait, non modifié) : 353 = 242 + 111 ; aucun axiome ; couche
  réponse de 141 constantes sans dépendance dynamique. Totaux identiques.
- `scripts/AuditAxioms.lean` (global) : **1320 théorèmes** (1302 en P2b, soit 18 nouveaux) ;
  axiomes `{propext, Classical.choice, Quot.sound}` ; aucun `sorryAx`.
  `audits/AuditAxioms-lean-4.36.0.txt` n'est pas modifié.
- Jetons interdits, `maxHeartbeats`, `maxRecDepth` : aucun.
- `main` (`15587e3`), tags `annex-g-abstract-certified-v4.36.0` (`874fbc1`) et
  `annex-d-certified-v4.36.0` (`e9fb1a6`) : intacts. Aucun tag concret créé.

## 10. Changements d'hypothèses ou d'énoncés

Aucun. Aucune définition ni aucun énoncé existant n'est modifié. Définitions nouvelles :
`restManifold` et `autSystem`.

## 11. Précisions de validation

- **Validé** : `OmegaLimitTendsto.lean`, `Rest.lean`, ce rapport, les 19 déclarations nouvelles et
  les cinq écarts du § 6, y compris les hypothèses `T2Space` et `NeBot` du lemme générique.
- **Statut de `β ≠ 0`.** Dans D, l'hypothèse `β ≠ 0` est liée à l'utilisation de la formule
  explicite `restTrace` ; elle n'est **pas** une condition nécessaire à l'invariance de la variété
  de repos, établie ici pour tout `β`. D n'est pas modifié.
- **Inclusion et caractérisation.** `obsEquiv_basin_rest` établit l'**inclusion** de la variété
  de repos dans une classe d'équivalence observationnelle (pour la réponse du bassin de l'origine,
  à cette résolution fixée) ; il ne **caractérise** pas cette classe.
- **Garde-fou.** `not_obsEquiv_trace_rest` ne requiert pas l'appartenance à la variété de repos :
  il vaut pour deux états quelconques de traces distinctes.
- **Origine.** L'origine n'est pas qualifiée d'attracteur ; seule l'égalité des ensembles
  ω-limites est établie.
- Aucune caractérisation des bassins hors du repos, aucune appropriation effective n'est
  revendiquée.

## 12. Prochain objectif

Clôture de G10a. G11b, la certification de l'instance concrète, sera engagée sur autorisation. Elle
comparera les **inventaires normalisés** de l'audit abstrait et consignera le raccord avec
`not_appropriated_of_transient`. Ni G10b, ni tag concret, ni fusion dans `main` ne sont engagés.
