# Programme H–K — HK1a : lemmes génériques (rapport)

Date : 4 décembre 2026. Branche : `annexe-hijk/hk1a`, issue de `annexe-hijk/hk0-conception` =
`71a8670` (clôture documentaire de HK0, poussée). Statut : **validé** (message « Programme H–K —
Validation de HK1a et ouverture de HK1b »), précisions de portée au § 10.
HK1b n'est pas engagé ; I, J et K ne sont pas commencés ; aucune condition différentielle n'est
formalisée.

## 1. Périmètre

Trois modules génériques dans `IWS/Analysis/`, **sans dépendance à l'annexe G** (imports Mathlib
seulement) :

| Module | Objet | Annexes servies |
|---|---|---|
| `IWS.Analysis.SwitchLocalization` | Bascules, localisation, convention fermée, correction CN-H2 | H (H4, H6), I (I6 a) |
| `IWS.Analysis.RelativeFrontier` | Trace d'une frontière, niveau zéro, correction CN-J4 (partie topologique), CD-J2 | I (I8), J (J4, J9) |
| `IWS.Analysis.FactorThroughProj` | Factorisation sur l'image et extension, témoin, unicité | I (I3, I7), K (K6) |

## 2. Signatures exactes

### 2.1 `SwitchLocalization` (namespace `IWS.Analysis`)

```lean
def IsSwitch {α Y} [TopologicalSpace α] (I : Set α) (f : α → Y) (a : α) : Prop :=
  a ∈ I ∧ ¬ ∀ᶠ u in 𝓝[I] a, f u = f a

theorem isSwitch_iff_mem_closure :
    IsSwitch I f a ↔ a ∈ I ∧ a ∈ closure ({u | f u ≠ f a} ∩ I)

theorem switch_mem_frontier {Λ} [TopologicalSpace Λ] {Ω : Λ → Bool}
    (hS : ContinuousWithinAt S I a) (h : IsSwitch I (Ω ∘ S) a) :
    S a ∈ frontier (Ω ⁻¹' {true})

noncomputable def closedThreshold (s x : ℝ) : Bool := decide (s ≤ x)
theorem closedThreshold_preimage_true (s) : closedThreshold s ⁻¹' {true} = Ici s
theorem frontier_closedThreshold (s) : frontier (closedThreshold s ⁻¹' {true}) = {s}

theorem isSwitch_closedThreshold_iff_of_le (hb : s ≤ S b) :
    IsSwitch I (closedThreshold s ∘ S) b ↔ b ∈ I ∧ b ∈ closure ({u | S u < s} ∩ I)
theorem switch_solves (hS : ContinuousWithinAt S I b)
    (h : IsSwitch I (closedThreshold s ∘ S) b) : S b = s
theorem isSwitch_closedThreshold_iff (hS : ContinuousWithinAt S I b) :
    IsSwitch I (closedThreshold s ∘ S) b ↔ b ∈ I ∧ S b = s ∧ b ∈ closure ({u | S u < s} ∩ I)
theorem isSwitch_translation_iff {I : Set ℝ} [I.OrdConnected] {δ s b : ℝ} :
    IsSwitch I (closedThreshold s ∘ fun u => u + δ) b ↔ b ∈ I ∧ b + δ = s ∧ ∃ u ∈ I, u < b

theorem tangent_solution_not_switch (s) :
    (fun b => s + b ^ 2) 0 = s ∧ ¬ IsSwitch univ (closedThreshold s ∘ fun b => s + b ^ 2) 0
theorem tangent_solution_not_switch_open (s) :
    (fun b => s - b ^ 2) 0 = s ∧ ¬ IsSwitch univ ((fun x => decide (s < x)) ∘ fun b => s - b ^ 2) 0
theorem switch_without_solution (s) :
    IsSwitch univ (closedThreshold s ∘ fun b => if b < 0 then s - 1 else s + 1) 0 ∧
      ∀ b, (if b < 0 then s - 1 else s + 1) ≠ s
```

Ici `α` est un espace topologique quelconque, `I : Set α`, `S : α → ℝ` (ou `S : α → Λ` pour la
localisation générale).

### 2.2 `RelativeFrontier`

```lean
theorem frontier_preimage_val_subset (D A : Set α) :
    frontier ((↑) ⁻¹' A : Set D) ⊆ (↑) ⁻¹' frontier A
theorem frontier_preimage_val_of_isOpen (hU : IsOpen U) (A : Set α) :
    frontier ((↑) ⁻¹' A : Set U) = (↑) ⁻¹' frontier A
theorem tangency_frontier_preimage_val :
    ((0 : ℝ), (0 : ℝ)) ∈ frontier {p : ℝ × ℝ | p.1 ^ 2 < p.2} ∧
      ((↑) ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 < p.2} : Set {p : ℝ × ℝ | p.2 = 0}) = ∅

theorem frontier_pos_eq (hg : Continuous g) :
    frontier {x | 0 < g x} = {x | g x = 0} ∩ closure {x | 0 < g x}
theorem frontier_pos_eq_zero_iff (hg : Continuous g) :
    frontier {x | 0 < g x} = {x | g x = 0} ↔ ∀ z, g z = 0 → z ∈ closure {x | 0 < g x}
theorem frontier_pos_eq_zero_of_twoSided (hg : Continuous g)
    (h : ∀ z, g z = 0 → z ∈ closure {x | 0 < g x} ∧ z ∈ closure {x | g x < 0}) :
    frontier {x | 0 < g x} = {x | g x = 0}
theorem sq_zero_accessible_not_twoSided :
    frontier {x : ℝ | 0 < x ^ 2} = {x | x ^ 2 = 0} ∧ (0 : ℝ) ∉ closure {x : ℝ | x ^ 2 < 0}
theorem neg_sq_frontier_pos :
    (∀ U : Set ℝ, IsOpen U → U.Nonempty → ∃ x ∈ U, -x ^ 2 ≠ 0) ∧
      frontier {x : ℝ | 0 < -x ^ 2} = ∅ ∧ {x : ℝ | -x ^ 2 = 0} = {0}
```

Pour `g : X → ℝ`, `X` est un espace topologique quelconque. Le cas d'une cellule `C` s'obtient avec
`X = C` muni de la topologie induite : `frontier_pos_eq` donne alors exactement
`∂_C{g > 0} = {g = 0} ∩ adh_C{g > 0}`.

### 2.3 `FactorThroughProj`

```lean
theorem exists_factor_image_iff (D : Set α) (f : α → β) (π : α → γ) :
    (∃ F : π '' D → β, ∀ x (hx : x ∈ D), f x = F ⟨π x, mem_image_of_mem π hx⟩) ↔
      ∀ x ∈ D, ∀ y ∈ D, π x = π y → f x = f y
theorem exists_factor_iff [Nonempty β] (D f π) :
    (∃ F : γ → β, ∀ x ∈ D, f x = F (π x)) ↔ ∀ x ∈ D, ∀ y ∈ D, π x = π y → f x = f y
theorem not_exists_factor_of_witness (D f π) (hx : x ∈ D) (hy : y ∈ D) (hπ : π x = π y)
    (hf : f x ≠ f y) : ¬ ∃ F : γ → β, ∀ z ∈ D, f z = F (π z)
theorem factor_eqOn_image (hF : ∀ x ∈ D, f x = F (π x)) (hG : ∀ x ∈ D, f x = G (π x)) :
    EqOn F G (π '' D)
theorem factor_update_of_not_mem_image [DecidableEq γ] (hF : ∀ x ∈ D, f x = F (π x))
    (hc : c ∉ π '' D) (b : β) : ∀ x ∈ D, f x = Function.update F c b (π x)
```

## 3. Hypothèses et contenu mathématique

**Correction CN-H2 (arbitrage A-1).**
- `isSwitch_iff_mem_closure` : une bascule est un point de `I` qui est adhérent, relativement à `I`,
  à la région de réponse opposée. C'est l'**accessibilité locale de la région de réponse
  opposée**, sans hypothèse.
- Convention fermée, réponse `1` en `b` : `isSwitch_closedThreshold_iff_of_le` donne la
  caractérisation **sans continuité**. Elle contient la réciproque, qui était `switch_of_crossing`
  dans le prototype.
- **Caractérisation exacte** sous continuité relative (`isSwitch_closedThreshold_iff`) :
  `b ∈ I ∧ S b = s* ∧ b ∈ adh({u | S u < s*} ∩ I)`. L'appartenance au domaine est conservée, et
  aucune traversée stricte des deux côtés n'est exigée.
- **Translation sur un domaine intervalle** (`isSwitch_translation_iff`, `I.OrdConnected`) : la
  seule exclusion est l'extrémité gauche, exprimée par `∃ u ∈ I, u < b`.
- Les contre-exemples de tangence (deux conventions) et de discontinuité sont conservés.

**Correction CN-J4, partie topologique (arbitrage A-2).**
- `frontier_pos_eq` : résultat fondamental.
- `frontier_pos_eq_zero_iff` : condition nécessaire et suffisante (tout zéro adhérent à la région
  positive).
- `frontier_pos_eq_zero_of_twoSided` et `sq_zero_accessible_not_twoSided` : l'accessibilité des
  deux signes stricts est suffisante et **strictement plus forte**.
- `neg_sq_frontier_pos` : l'absence d'ouvert d'annulation ne suffit pas (CD-J2).
- Aucune structure différentielle n'est imposée. La condition différentielle suffisante et le
  contre-exemple du demi-plan sont reportés en HK3.

**Factorisation (arbitrage A-7).**
- La forme **sur l'image** n'exige pas `Nonempty`. Le choix d'un antécédent utilise
  `Classical.choice`, qui est sa seule dépendance axiomatique.
- L'**extension** au codomaine exige `Nonempty β` et réutilise la forme sur l'image.
- L'unicité vaut sur l'image (`factor_eqOn_image`), et la non-unicité hors de l'image est
  générique (`factor_update_of_not_mem_image`).

## 4. Réutilisations

**Mathlib** :
- filtres et voisinages : `not_eventually`, `frequently_nhdsWithin_iff`,
  `mem_closure_iff_frequently`, `ContinuousWithinAt.eventually`, `mem_interior_iff_mem_nhds`,
  `interior_compl` ;
- ordre : `frontier_Ici`, `closure_Ico`, `closure_Iio`, `closure_Ioi`, `closure_lt_subset_le`,
  `isOpen_lt`, `Set.OrdConnected` ;
- traces et sous-espaces : `Continuous.frontier_preimage_subset`, `IsOpen.isOpenMap_subtype_val`,
  `IsOpenMap.preimage_frontier_eq_frontier_preimage` ;
- suites : `mem_closure_iff_seq_limit`, `tendsto_one_div_add_atTop_nhds_zero_nat`.

**G** : aucune réutilisation, conformément à A-7. Le raccord de `FactorThroughProj` avec
`IsSufficientSummary` relève de HK2.

**Preuves nouvelles** par rapport aux prototypes :
- `isSwitch_iff_mem_closure` ;
- `isSwitch_closedThreshold_iff_of_le` ;
- `isSwitch_closedThreshold_iff` ;
- `isSwitch_translation_iff` ;
- `frontier_pos_eq_zero_iff` ;
- `frontier_pos_eq_zero_of_twoSided` ;
- `sq_zero_accessible_not_twoSided` ;
- `exists_factor_image_iff` ;
- `factor_update_of_not_mem_image`.

## 5. Écarts avec HK0

| Prototype HK0 | HK1a | Nature |
|---|---|---|
| `thr` | `closedThreshold` | Renommage |
| `switch_of_crossing` | Contenu dans `isSwitch_closedThreshold_iff_of_le` | Généralisation : `α` quelconque, équivalence |
| `tangency_counterexample` (avec `let`) | `tangency_frontier_preimage_val` | Énoncé sans `let` |
| `no_plateau_counterexample` | `neg_sq_frontier_pos` | Renommage |
| `factor_unique_on_range`, `factor_not_unique_off_range` | `factor_eqOn_image`, `factor_update_of_not_mem_image` | Placement générique ; la non-unicité devient un énoncé général |
| `exists_factor_iff` (preuve directe) | Dérivé de `exists_factor_image_iff` | Factorisation sur l'image d'abord (A-7) |
| `halfplane_counterexample`, `nonopen_cell_frontier`, `closure_inter_open_disjoint` | **Reportés en HK3** | Les deux premiers sont propres à J, et le premier est différentiel ; le troisième est un enrobage trivial de `Disjoint.closure_right` |
| `IsSwitch` sur `α` avec `Y` quelconque | Inchangé | — |
| `Λ` muni de la topologie induite (manuscrit) | `S : α → ℝ` pour la convention fermée ; `S : α → Λ` générale pour la localisation | La caractérisation CN-H2 ne fait intervenir que `I` et `ℝ`. Elle reste valable quand `S` prend ses valeurs dans `Λ ⊆ ℝ` |

Aucun énoncé, aucune définition ni aucune preuve existante du projet n'est modifié. `IWS.lean`
reçoit trois imports.

## 6. Compilation et audit

| Contrôle | Résultat |
|---|---|
| `lake env lean` sur les trois modules | Sans erreur ni avertissement |
| `lake build` des trois modules | Succès. Seuls des avertissements « module system » apparaissent pour les imports Mathlib, comme dans les modules de G10a |
| `lake build` intégral (incrémental) | Succès, 6700 tâches |
| `scripts/AuditHK1a.lean` → `audits/AuditHK1a-lean-4.36.0.txt` | 28 constantes, dont 25 théorèmes et 3 définitions |
| `scripts/AuditAxioms.lean` (global) | **1345** théorèmes (1320 + 25) ; axiomes `{propext, Classical.choice, Quot.sound}` ; aucun `sorryAx` |
| `sorry`, `admit`, `axiom`, `set_option` dans les trois modules | Aucun |

Décompte de l'audit ciblé :
- **déclarations écrites** : 26, soit 24 théorèmes et 2 définitions ;
- **constantes engendrées** : 2, soit `closedThreshold.eq_1` (théorème d'équation) et
  `neg_sq_frontier_pos.match_1_3` (filtrage de `rintro`).

Profils d'axiomes :
- `factor_eqOn_image`, `factor_update_of_not_mem_image` et `not_exists_factor_of_witness` : aucun
  axiome ;
- `exists_factor_image_iff` : `Classical.choice` seul ;
- toutes les autres constantes : les trois axiomes autorisés, hérités de Mathlib (réels,
  topologie).

## 7. Fichiers

| Fichier | Statut |
|---|---|
| `IWS/Analysis/SwitchLocalization.lean` | Créé |
| `IWS/Analysis/RelativeFrontier.lean` | Créé |
| `IWS/Analysis/FactorThroughProj.lean` | Créé |
| `IWS.lean` | Modifié : 3 imports |
| `scripts/AuditHK1a.lean` | Créé |
| `audits/AuditHK1a-lean-4.36.0.txt` | Créé |
| `docs/HIJK/HK1a_rapport.md` | Créé (ce rapport) |

`lakefile.toml` porte toujours la modification locale préexistante (`0.1.11` → `0.4.11`). Elle
n'est ni modifiée ni incluse.

## 8. Difficultés

- **Mathématiques** : aucune nouvelle. La caractérisation CN-H2 se ramène à l'accessibilité de la
  région opposée, ce qui rend la direction « ⇐ » indépendante de la continuité.
- **Techniques** : les noms dépréciés de Mathlib (`mem_setOf_eq`, `if_pos`, `dif_pos`,
  `not_mem_empty`) ont été remplacés par leurs successeurs ; aucun avertissement ne subsiste.

## 9. Prochain objectif

HK1b, après validation : formalisation de H sur les interfaces de G.
- Modules : `IWS/AnnexHIJK/` pour `traceModel`, si l'usage commun est confirmé, et `IWS/AnnexH/`.
- Hypothèses : (E1), (E2), (E3) en formes N3 sur la classe `𝔓` et N1 suffisantes, avec leurs
  ponts.
- Résultats : H2, H3 avec `𝒜 · g · 𝒫` et `𝒜_complet = 𝒜 · g`, H4 corrigé à partir de
  `isSwitch_closedThreshold_iff`, H5 (implication), H6 à partir de `switch_mem_frontier`.
- Modèle jouet H.

## 10. Précisions de portée (validation)

- **Trois niveaux distincts** : la *définition* d'une bascule (`IsSwitch`, non-constance relative),
  sa *localisation topologique* (`switch_mem_frontier`, `isSwitch_closedThreshold_iff`) et toute
  *description différentielle* (reportée en HK3, pour J) ne sont pas confondues.
- **Cas de translation** : `isSwitch_translation_iff` suppose explicitement un domaine intervalle
  (`I.OrdConnected`) ; l'exclusion de l'extrémité gauche n'a de sens que sous cette hypothèse.
- **`Nonempty β`** dans `exists_factor_iff` : hypothèse **suffisante** pour l'extension générale au
  codomaine entier, non nécessaire dans toute situation particulière (par exemple `π` surjective).
  Seule la docstring du module a été précisée en ce sens ; aucune preuve ni aucun énoncé n'est
  modifié.

Décomptes retenus : 26 déclarations écrites (24 théorèmes, 2 définitions), 28 constantes auditées,
1345 théorèmes selon le critère de l'audit global.
