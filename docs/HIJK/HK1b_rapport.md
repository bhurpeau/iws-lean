# Programme H–K — HK1b : formalisation de l'annexe H (rapport)

Date : 4 décembre 2026. Branche : `annexe-hijk/hk1b`, issue de `annexe-hijk/hk1a` = `dd82fb5`
(HK1a validé, commité et poussé). Statut : **validé** (message « Validation de HK1b, clôture de H et ouverture de HK2 »),
précisions au § 11 ; H est clos documentairement (`HK1_cloture.md`). I, J et K ne sont pas commencés.

Source : `Volume_I/Annexes/IWS_ANNEXE_H.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`). Cadre :
`docs/HIJK/HK0_conception.md` amendé (§ 15) et `docs/HIJK/HK0_propositions.md`.

## 1. Modules

| Module | Contenu | Résultats du manuscrit |
|---|---|---|
| `IWS.AnnexH.Framework` | État, résumé, (E1), (E2), (E3) N3 et N1, `omegaH`, ponts | `eq:annexe-H-regraine`, `eq:annexe-H-etat-reduit`, hypothèses (E1)–(E3), `eq:annexe-H-definition-omega` |
| `IWS.AnnexH.SurvivingContent` | Réduction, composition, compression | `thm:H-contenu-survivant`, `cor:H-prediction-prefixe`, `cor:H-compression-sous-critique` (périmètre abstrait) |
| `IWS.AnnexH.Threshold` | Famille préfixée, localisation, équation de seuil corrigée | `cor:H-localisation-bascules`, `cor:H-equation-seuil` (CN-H2) |
| `IWS.AnnexH.Toy` | Modèle jouet non dégénéré et témoins | — |

Les modules réutilisent G (`Readouts`, `PrefixTransport`) et HK1a (`SwitchLocalization`). **Aucun
module de G ni de HK1a n'est modifié.** Le répertoire `IWS/AnnexHIJK/` n'est pas créé : aucun outil
d'exécution commun n'est nécessaire à H (`traceModel` est reporté à K).

## 2. Signatures exactes

Notations : `𝔛 = Y × P × S × O`, `[Zero P]`, `Φ : E → 𝔛 → 𝔛`.

### 2.1 Cadre (`Framework`)

```lean
def residual (X : 𝔛) : P := X.2.1
def content (X : 𝔛) : S := X.2.2.1
def hproj (X : 𝔛) : Y × P × S := (X.1, X.2.1, X.2.2.1)
def IsRegraine (Φ) (g : E) (y₀ : Y) : Prop := ∀ X, hproj (Φ g X) = (y₀, residual X, content X)   -- (E1), N1
def Extinct : Set 𝔛 := {X | residual X = 0}                                                       -- (E2), régime
def E3Resp (R : 𝔛 → FreeMonoid E → 𝒴) (𝔓 : Set (FreeMonoid E)) (y₀ : Y) : Prop :=                  -- (E3), N3
  ∀ Pr ∈ 𝔓, ∀ s o o', R (y₀, 0, s, o) Pr = R (y₀, 0, s, o') Pr
def E3Dyn (Φ) (Ψ : E → Y × P × S → Y × P × S) : Prop := ∀ e X, hproj (Φ e X) = Ψ e (hproj X)   -- N1
def omegaH (R) (y₀ : Y) (o₀ : O) (Pr : FreeMonoid E) (s : S) : 𝒴 := R (y₀, 0, s, o₀) Pr

theorem omegaH_indep (hE3 : E3Resp R 𝔓 y₀) (o₀ o₁ : O) (hPr : Pr ∈ 𝔓) :
    omegaH R y₀ o₀ Pr = omegaH R y₀ o₁ Pr                                                  -- PD-H1
theorem regraine_eq_reduced (hE1 : IsRegraine Φ g y₀) (hX : X ∈ Extinct) :
    Φ g X = (y₀, 0, content X, (Φ g X).2.2.2)                                              -- N2
theorem hproj_histMap (h : E3Dyn Φ Ψ) (H X) : hproj (histMap Φ H X) = histMap Ψ H (hproj X)  -- N2
theorem e3Resp_of_e3Dyn (h : E3Dyn Φ Ψ) (τ : Y × P × S → 𝒴) (𝔓) (y₀) :
    E3Resp (terminalResponse Φ (τ ∘ hproj)) 𝔓 y₀                                           -- pont N1 → N3
theorem e3Resp_of_exec_eq (M : ExecModel Φ Ex) (ω) (𝔓) (y₀)
    (h : ∀ Pr ∈ 𝔓, ∀ s o o', M.Exec Pr (y₀,0,s,o) = M.Exec Pr (y₀,0,s,o')) :
    E3Resp (pathResponse M ω) 𝔓 y₀                                                         -- condition suffisante
```

Plus trois lemmes `@[simp]` de calcul : `residual_mk`, `content_mk` et `hproj_mk`.

### 2.2 Réduction, composition, compression (`SurvivingContent`)

```lean
def writeMap (Φ) (A : FreeMonoid E) (X₀ : 𝔛) : S := content (histMap Φ A X₀)       -- eq:annexe-H-carte-ecriture

theorem response_regraine_eq_omegaH (hE1) (hE3 : E3Resp R 𝔓 y₀) (o₀) (hX : X ∈ Extinct)
    (hPr : Pr ∈ 𝔓) : R (Φ g X) Pr = omegaH R y₀ o₀ Pr (content X)               -- thm:H-contenu-survivant
theorem exists_responseMap (hE1) (hE3) (o₀) (hPr) :
    ∃ Ω : S → 𝒴, ∀ X ∈ Extinct, R (Φ g X) Pr = Ω (content X)                    -- forme existentielle
theorem terminal_prefix_eq_omegaH (hE1) (hE3 : E3Resp (terminalResponse Φ τ) 𝔓 y₀) (o₀) (X₀) (A)
    (hA : histMap Φ A X₀ ∈ Extinct) (hPr : Pr ∈ 𝔓) :
    terminalResponse Φ τ X₀ (A * of g * Pr) = omegaH (terminalResponse Φ τ) y₀ o₀ Pr (writeMap Φ A X₀)
theorem anchored_prefix_eq_omegaH (hsc : IsSuffixCompatible M ω ωfin) (hE1)
    (hE3 : E3Resp (pathResponse M ω) 𝔓 y₀) (o₀) (X₀) (A) (hA) (hPr) :
    anchoredResponse M ωfin X₀ (A * of g) Pr = omegaH (pathResponse M ω) y₀ o₀ Pr (writeMap Φ A X₀)
theorem terminal_compression (hE1) (hE3) (hA : histMap Φ A X₀ ∈ Extinct)
    (hA' : histMap Φ A' X₀' ∈ Extinct) (hs : writeMap Φ A X₀ = writeMap Φ A' X₀') (hPr) :
    terminalResponse Φ τ X₀ (A * of g * Pr) = terminalResponse Φ τ X₀' (A' * of g * Pr)
theorem terminal_injection (hE1) (hE3) (X₀) (A) (hA) (o : O) (hPr) :
    terminalResponse Φ τ X₀ (A * of g * Pr) = terminalResponse Φ τ (y₀, 0, writeMap Φ A X₀, o) Pr
theorem anchored_compression (hsc) (hE1) (hE3) (hA) (hA') (hs) (hPr) :
    anchoredResponse M ωfin X₀ (A * of g) Pr = anchoredResponse M ωfin X₀' (A' * of g) Pr
```

### 2.3 Famille préfixée et bascules (`Threshold`)

Cadre :
- `Λ : Set ℝ` est le domaine des contenus alignés, avec la topologie induite ;
- `line : Λ → S` est l'injection `s ↦ s 𝐮₁` ;
- `X₀ : ℝ → 𝔛` est la famille, `SA : ℝ → Λ` la carte d'écriture scalaire, `I : Set ℝ` le
  domaine des paramètres.

```lean
theorem isSwitch_congr (h : EqOn f f' I) : IsSwitch I f b ↔ IsSwitch I f' b
theorem terminal_family_eq (hE1) (hE3) (o₀) (line : Λ → S) (X₀ : ℝ → 𝔛) (A) (SA : ℝ → Λ)
    (hext : ∀ s₀ ∈ I, histMap Φ A (X₀ s₀) ∈ Extinct)
    (hwrite : ∀ s₀ ∈ I, writeMap Φ A (X₀ s₀) = line (SA s₀)) (hPr : Pr ∈ 𝔓) :
    EqOn (fun s₀ => terminalResponse Φ τ (X₀ s₀) (A * of g * Pr))
      ((fun s => omegaH (terminalResponse Φ τ) y₀ o₀ Pr (line s)) ∘ SA) I
theorem anchored_family_eq (hsc) (hE1) (hE3) (o₀) (line) (X₀) (A) (SA) (hext) (hwrite) (hPr) : EqOn … I
theorem prefixed_switch_mem_frontier (hf : EqOn f (Ωs ∘ SA) I)
    (hS : ContinuousWithinAt SA I b) (h : IsSwitch I f b) :
    SA b ∈ frontier (Ωs ⁻¹' {true})                       -- frontière relative à Λ
theorem prefixed_isSwitch_iff_threshold (hf : EqOn f (Ωs ∘ SA) I)
    (hunique : ∀ s₀ ∈ I, Ωs (SA s₀) = closedThreshold sStar (SA s₀))
    (hS : ContinuousWithinAt (fun u => (SA u : ℝ)) I b) :
    IsSwitch I f b ↔ b ∈ I ∧ (SA b : ℝ) = sStar ∧ b ∈ closure ({u | (SA u : ℝ) < sStar} ∩ I)   -- CN-H2
theorem prefixed_isSwitch_iff_translation [I.OrdConnected] (hf) (hunique)
    (htrans : ∀ s₀ ∈ I, (SA s₀ : ℝ) = s₀ + δ) :
    IsSwitch I f b ↔ b ∈ I ∧ b + δ = sStar ∧ ∃ u ∈ I, u < b
```

### 2.4 Modèle jouet (`Toy`, namespace `IWS.AnnexH.Toy`)

- **État** : `ℝ × ℝ × ℝ × ℕ`, avec un compteur caché `o`.
- **Épisodes** :
  - `act a` : `y, p, s += a` ;
  - `delay` : `p := 0` ;
  - `regraine` : `y := 0` ;
  - `bend` : `s := 1 + s²`.
  Chacun incrémente `o`.
- **Lecture** : `𝟏{1 ≤ s + p}`.

| Énoncé | Contenu |
|---|---|
| `E3Dyn_toy`, `E1_toy`, `E3_toy` | (E3) dynamique et (E1) vérifiées ; (E3) littérale **déduite** par le pont |
| `delay_extinct` | Accessibilité de l'extinction **dans le jouet** |
| `omega_toy`, `toy_omega_separates` | `Ω = 𝟏_{[1, +∞)}` ; plusieurs réponses |
| `toy_hidden_differs` | Les états diffèrent par la variable cachée |
| `toy_extinction_needed` | Témoin de **non-suppression générale** de (E2) |
| `toy_compression` | Réduction effective : histoires et états initiaux distincts, même réponse pour toute sonde |
| `famResp_eqOn` | Raccord de la famille préfixée à `cor:H-prediction-prefixe` |
| `toy_switch_interior` | Bascule effective, écriture par translation |
| `toy_endpoint_not_switch` | Sur `I = [1/2, +∞)`, la solution `b = 1/2` est l'extrémité gauche et n'est pas une bascule |
| `toy_tangent_not_switch` | Écriture `1 + s₀²` : `b = 0` résout `S_𝒜(b) = s*` sans bascule. La forme non corrigée est fausse **dans un modèle de H**, et l'inclusion de `cor:H-localisation-bascules` y est stricte |
| `drift_E3Resp`, `drift_not_E3Dyn` | (E3) littérale vraie, (E3) dynamique fausse : la suffisance comportementale n'est pas l'autonomie dynamique du résumé |

## 3. Hypothèses effectivement utilisées

| Résultat | Hypothèses |
|---|---|
| `response_regraine_eq_omegaH` | (E1), état éteint (E2), (E3) N3 sur `𝔓`, `Pr ∈ 𝔓`, référence `o₀`. **Pas** (E3) dynamique |
| `terminal_prefix_eq_omegaH` | Les mêmes, plus l'extinction **effective** après `𝒜`. L'identité de transport terminale est sans hypothèse |
| `anchored_prefix_eq_omegaH` | Les mêmes, plus la compatibilité au suffixe |
| `terminal_compression`, `anchored_compression` | (E1), (E3) N3, extinction effective des deux préfixes, égalité des contenus. **Aucune linéarité.** La référence `o₀` est prise dans l'état initial, donc sans hypothèse d'habitation |
| `exists_responseMap` | Comme H2. `o₀` sert à **définir** `Ω` |
| `prefixed_switch_mem_frontier` | `f = Ωs ∘ SA` sur `I` et continuité relative de `SA` en `b` |
| `prefixed_isSwitch_iff_threshold` | Idem, plus la commutation unique **sur les contenus atteints depuis `I`** |
| `prefixed_isSwitch_iff_translation` | Idem, plus la translation sur `I` et `I` **intervalle** |
| `e3Resp_of_e3Dyn` | (E3) dynamique et lecture factorisée par le résumé |
| `e3Resp_of_exec_eq` | Égalité intégrale des exécutions sur `𝔓`. Condition suffisante, non nécessaire |

## 4. Réutilisations

- **G** :
  - `histMap`, `histMap_mul_apply`, `histMap_of` ;
  - `terminalResponse`, `pathResponse`, `anchoredResponse`, `ExecModel`, `SplitExec`,
    `IsSuffixCompatible` ;
  - **identité de transport** : `terminalResponse_transport` et
    `anchoredResponse_eq_of_suffixCompatible`.
  - Aucun transport d'équivalence de chemin (`obsEquiv_transport_path`, `AnchoredEquiv`) n'est
    utilisé. **S1 est préservée.**
- **HK1a** : `IsSwitch`, `switch_mem_frontier`, `closedThreshold`, `isSwitch_closedThreshold_iff`
  et `isSwitch_translation_iff`.
- **Mathlib** : `eventually_nhdsWithin_of_forall`, `Filter.Eventually.of_forall`, `Set.EqOn`,
  `Set.OrdConnected`.

## 5. Écarts avec HK0

| Point | HK0 (prototype) | HK1b | Nature |
|---|---|---|---|
| Accès aux composantes | `X.2.1`, `X.2.2.1` | `residual`, `content`, avec lemmes `simp` | Lisibilité |
| Lemme d'état réduit | `eq_of_hproj` | `regraine_eq_reduced`, forme directe de `eq:annexe-H-etat-reduit` | Reformulation |
| Pont de chemin | `e3Resp_of_exec` | `e3Resp_of_exec_eq` | Renommage |
| Carte d'écriture | Implicite | `writeMap` | Ajout définitionnel, fidèle à `eq:annexe-H-carte-ecriture` |
| Forme existentielle de H2 | — | `exists_responseMap` | Ajout, fidèle au manuscrit |
| H5 | Non prototypé | `terminal_compression`, `terminal_injection`, `anchored_compression` | Ajout ; périmètre abstrait |
| H4 et H6 | Lemmes génériques seulement | Famille préfixée, `Λ` comme sous-type, frontière relative à `Λ` comme dans le manuscrit | Raccord |
| Commutation unique | Sur un intervalle `J` de contenus | Sur les contenus **atteints** depuis `I` | Hypothèse minimale. La condition sur `J ⊇ S_𝒜(I)` l'entraîne |
| Jouet | Sur `ℚ` | Sur `ℝ`, plus l'épisode `bend` et le témoin `drift` | Nécessaire pour les bascules ; témoins ajoutés (A-4) |
| `IWS/AnnexHIJK/`, `traceModel` | Prévus | Non créés | Inutiles pour H ; reportés à K |

Aucun énoncé, aucune définition ni aucune preuve existante du projet n'est modifié. `IWS.lean`
reçoit quatre imports.

## 6. Obligations d'instanciation (inchangées, non déchargées)

| # | Obligation |
|---|---|
| OI-H1 | Le modèle canonique vérifie (E1) |
| OI-H2 | (E3) dans le modèle canonique, avec `ssc` inerte sous `𝒢_lin`, en N1 ou directement en N3 sur la classe déclarée |
| OI-H3 | Extinction **exacte** atteinte par les préfixes considérés : hypothèses `hA`, `hext` |
| OI-H4 | Carte d'écriture scalaire (`hwrite`), sa continuité relative, et la commutation unique sur les contenus atteints |
| OI-G | Régime terminal déclaré (C9 de G11b) et référence fixée (D3 de G11a) pour une lecture binaire d'appropriation |

Ni l'existence générale d'histoires réalisant l'extinction, ni l'extinction approchée, ni la
superposition linéaire ne sont affirmées.

## 7. Compilation et audit

| Contrôle | Résultat |
|---|---|
| `lake env lean` sur les quatre modules | Sans erreur ni avertissement |
| `lake build` intégral | Succès, 6708 tâches. Avertissements « module system » seulement, comme pour HK1a et G10a |
| `scripts/AuditHK1b.lean` → `audits/AuditHK1b-lean-4.36.0.txt` | 99 constantes : 60 théorèmes, 33 définitions, 6 autres (inductif `Ep`, ses 4 constructeurs, `Ep.rec`) |
| `scripts/AuditAxioms.lean` (global) | **1405** théorèmes (1345 + 60) ; axiomes `{propext, Classical.choice, Quot.sound}` ; aucun `sorryAx` |
| `scripts/AuditHK1a.lean` | Sortie **identique** à l'archive |
| `sorry`, `admit`, `axiom`, `set_option` dans `IWS/AnnexH/` | Aucun |

**Décompte des déclarations.**
- **Écrites** : 60.
  - 41 théorèmes : Framework 8, SurvivingContent 7, Threshold 6, Toy 20.
  - 18 définitions, dont 2 `abbrev` : Framework 8, SurvivingContent 1, Toy 9.
  - 1 inductif.
- **Engendrées** : 39.
  - 19 théorèmes : équations `*.eq_n`, `Ep.act.inj`, `Ep.act.injEq`, `sizeOf_spec`.
  - 15 définitions : `match_`, `casesOn`, `recOn`, `noConfusion`, `ctorIdx`, `ctorElim`, `elim`.
  - 5 constructeurs et récurseur.

**Profils d'axiomes** : 8 théorèmes sans axiome, les autres dans les axiomes autorisés.

## 8. Difficultés

- **Mathématiques** : aucune nouvelle.
  - La correction CN-H2 s'applique sans adaptation à la famille préfixée, par `isSwitch_congr`.
  - La commutation unique n'est requise que sur les contenus atteints.
- **Techniques** :
  - `𝒫` est un jeton réservé de Mathlib (ensemble des parties). Les sondes sont donc notées `Pr`
    dans le code.
  - Le jouet est passé sur `ℝ`, pour que les bascules et `closedThreshold` s'appliquent.

## 9. Fichiers

| Fichier | Statut |
|---|---|
| `IWS/AnnexH/Framework.lean`, `SurvivingContent.lean`, `Threshold.lean`, `Toy.lean` | Créés |
| `IWS.lean` | Modifié : 4 imports |
| `scripts/AuditHK1b.lean`, `audits/AuditHK1b-lean-4.36.0.txt` | Créés |
| `docs/HIJK/HK1b_rapport.md` | Créé (ce rapport) |

`lakefile.toml` garde sa modification locale préexistante ; elle n'est ni modifiée ni incluse.

## 10. Prochain objectif

Après validation :
- commit de HK1b ;
- **clôture documentaire de H** (`HK1_cloture.md`) ;
- puis HK2 (annexe I), sur une branche dédiée.

## 11. Précisions scientifiques (validation)

- **Contribution `drift`** (B-H1 de `HK0_propositions.md`) : la suffisance observationnelle
  n'entraîne pas en général l'autonomie dynamique du résumé. Réduction observationnelle et
  réduction dynamique ne sont pas confondues.
- **Commutation unique restreinte aux contenus atteints** (B-H2) : affaiblissement validé ; il
  n'en est déduit aucune caractérisation globale de `Ω` ni de sa frontière sur `Λ`.
- La localisation générale par la frontière (`prefixed_switch_mem_frontier`, inclusion) reste
  distincte de la caractérisation exacte des bascules d'une famille préfixée
  (`prefixed_isSwitch_iff_threshold`).
- OI-H1 à OI-H4 et OI-G restent ouvertes. S1 est préservée.
