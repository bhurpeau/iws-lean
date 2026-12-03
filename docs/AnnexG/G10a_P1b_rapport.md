# Annexe G — G10a, jalon P1b : instanciation du modèle d'exécution scalaire

Date : 3 décembre 2026. Statut : **validé** (message « Validation de P1b, clôture du palier 1 et
ouverture de P2a »). Commité sur `annexe-g/g10a-palier1`. Le palier 1 est **clos**.

Branche : `annexe-g/g10a-palier1`, au-dessus de `715a0ba` (P1a validé et commité). Les branches
`annexe-g/g10a-faisabilite` et `annexe-g/g10a-palier1` sont poussées (P1a inclus).

Références :
- Dossier `G10a_faisabilite.md` : § 3.2 à 3.4, § 13.2, § 13.3 ; obligations O2, O3, O4, O7, O8,
  O11.
- Manuscrit : aucune proposition du manuscrit n'est formalisée ici. P1b construit une
  **instance** de l'interface abstraite `ExecModel` (G2, `eq:annexe-G-concatenation-executions`)
  pour le système de l'annexe D. Le manuscrit n'est pas modifié.

## 1. Fichiers

| Fichier | Nature | Contenu |
|---|---|---|
| `IWS/AnnexG/ScalarInstance/Transitions.lean` | nouveau (34 déclarations) | alphabet, `epParams`, `Solves`, `Phi`, chemins canoniques |
| `IWS/AnnexG/ScalarInstance/ExecutionModel.lean` | nouveau (29 déclarations) | `Segment`, `Run`, `execModel`, validité, raccords |
| `IWS/AnnexG/ScalarInstance/Exposure.lean` | nouveau (6 déclarations) | raccord avec `IsExposure` (O11) |
| `IWS.lean` | modifié | 3 imports ajoutés |
| `scripts/AuditScalarInstance.lean` | modifié | liste des modules complétée (3 modules) |
| `audits/AuditScalarInstance-lean-4.36.0.txt` | régénéré | en-tête mis à jour ; lignes P1a inchangées ; lignes P1b ajoutées |
| `docs/AnnexG/G10a_P1b_rapport.md` | nouveau | ce rapport |

Aucun module certifié (A, C, D, G abstrait, `Core`, `Analysis` existant) n'est modifié. Les
modules P1a ne sont pas modifiés.

## 2. Hypothèse de paramètre

- **Seule hypothèse** : `hlam : 0 ≤ p.lam`. Elle est un **argument explicite** de `sol`, `Phi`,
  `canonicalPath`, `canonicalSegment`, `segments`, `execModel`, `IsChain` et `RunValid`.
- Aucune instance n'est construite pour des paramètres arbitraires : sans preuve de `0 ≤ p.lam`,
  ni `Phi` ni `execModel` ne peuvent être formés. Aucune valeur par défaut, aucun
  `Classical.epsilon` de repli.
- **Aucune hypothèse d'existence provisoire** : l'`ExistenceHyp` du prototype a disparu ;
  l'existence est le théorème `exists_solves`, dérivé de P1a.
- Paramètres `p : ScalarParams` et `w : ℝ` quelconques, sans hypothèse de signe ; domaine `ℝ³`
  entier ; intensités `g : ℝ` quelconques ; durées `T : ℝ≥0`, y compris `0`.

## 3. Énoncés principaux (exacts)

Notations : `ℝ³ = EuclideanSpace ℝ (Fin 3)`, espace de noms `IWS.AnnexG.ScalarInstance`.

### 3.1 Alphabet et champ (`Transitions`)

```lean
inductive Episode
  | act (g : ℝ) (T : ℝ≥0)
  | delay (T : ℝ≥0)

def Episode.dur : Episode → ℝ≥0
theorem Episode.act_ne_delay (g : ℝ) (T T' : ℝ≥0) : act g T ≠ delay T'
theorem Episode.of_ne_one (e : Episode) : FreeMonoid.of e ≠ (1 : FreeMonoid Episode)

def epParams (p : ScalarParams) (w : ℝ) : Episode → ScalarParams
  | .act g _ => { p with u := g * w }
  | .delay _ => { p with u := 0 }
theorem epParams_act_zero (p w) (T T' : ℝ≥0) : epParams p w (.act 0 T) = epParams p w (.delay T')

def Solves (p : ScalarParams) (w : ℝ) (e : Episode) (z : ℝ³) (γ : ℝ → ℝ³) : Prop :=
  γ 0 = z ∧ IsIntegralCurveOn γ (fun _ => field (epParams p w e)) (Icc 0 (e.dur : ℝ))
```

### 3.2 Existence, unicité, transitions

```lean
theorem exists_solves (hlam : 0 ≤ p.lam) (e : Episode) (z : ℝ³) : ∃ γ, Solves p w e z γ
theorem Solves.eqOn (hlam : 0 ≤ p.lam) (h₁ : Solves p w e z γ₁) (h₂ : Solves p w e z γ₂) :
    EqOn γ₁ γ₂ (Icc 0 (e.dur : ℝ))

noncomputable def sol (p w) (hlam : 0 ≤ p.lam) (e : Episode) (z : ℝ³) : ℝ → ℝ³  -- Classical.choose
noncomputable def Phi (p w) (hlam : 0 ≤ p.lam) (e : Episode) (z : ℝ³) : ℝ³ := sol p w hlam e z e.dur

theorem Phi_eq (hlam) (h : Solves p w e z γ) : Phi p w hlam e z = γ e.dur
theorem Phi_act_zero (hlam) (T : ℝ≥0) : Phi p w hlam (.act 0 T) = Phi p w hlam (.delay T)
theorem Phi_of_dur_eq_zero (hlam) (he : e.dur = 0) : Phi p w hlam e = id
theorem Phi_act_zero_dur (hlam) (g : ℝ) : Phi p w hlam (.act g 0) = id
theorem Phi_delay_zero (hlam) : Phi p w hlam (.delay 0) = id
theorem histMap_of_dur_eq_zero (hlam) (he : e.dur = 0) :
    histMap (Phi p w hlam) (FreeMonoid.of e) = histMap (Phi p w hlam) 1
```

### 3.3 Chemins locaux canoniques

```lean
noncomputable def canonicalPath (p w) (hlam) (e : Episode) (z : ℝ³) (t : ℝ) : ℝ³ :=
  sol p w hlam e z (projIcc 0 (e.dur : ℝ) e.dur.coe_nonneg t)

theorem canonicalPath_eq_of_solves (hlam) (h : Solves p w e z γ) :
    canonicalPath p w hlam e z = fun t => γ (projIcc 0 (e.dur : ℝ) e.dur.coe_nonneg t)
theorem eqOn_canonicalPath (hlam) (h : Solves p w e z γ) :
    EqOn (canonicalPath p w hlam e z) γ (Icc 0 (e.dur : ℝ))
theorem canonicalPath_solves (hlam) (e z) : Solves p w e z (canonicalPath p w hlam e z)
theorem canonicalPath_zero (hlam) (e z) : canonicalPath p w hlam e z 0 = z
theorem canonicalPath_dur  (hlam) (e z) : canonicalPath p w hlam e z e.dur = Phi p w hlam e z
theorem canonicalPath_of_nonpos (hlam) (e z) (ht : t ≤ 0) : canonicalPath p w hlam e z t = z
theorem canonicalPath_of_dur_le (hlam) (e z) (ht : (e.dur : ℝ) ≤ t) :
    canonicalPath p w hlam e z t = Phi p w hlam e z
theorem continuous_canonicalPath (hlam) (e z) : Continuous (canonicalPath p w hlam e z)
theorem canonicalPath_act_zero (hlam) (T z) :
    canonicalPath p w hlam (.act 0 T) z = canonicalPath p w hlam (.delay T) z
theorem canonicalPath_of_dur_eq_zero (hlam) (he : e.dur = 0) (z) :
    canonicalPath p w hlam e z = fun _ => z
```

### 3.4 Modèle d'exécution (`ExecutionModel`)

```lean
@[ext] structure Segment where (ep : Episode) (start : ℝ³) (path : ℝ → ℝ³)
@[ext] structure Run where (start : ℝ³) (segs : List Segment) (stop : ℝ³)

noncomputable def canonicalSegment (e z) : Segment := ⟨e, z, canonicalPath p w hlam e z⟩
noncomputable def segments : List Episode → ℝ³ → List Segment   -- segments canoniques successifs

noncomputable def execModel (p w) (hlam : 0 ≤ p.lam) : ExecModel (Phi p w hlam) Run where
  Exec H z := ⟨z, segments p w hlam H.toList z, histMap (Phi p w hlam) H z⟩
  Compat r₁ r₂ := r₁.stop = r₂.start
  concat r₁ r₂ _ := ⟨r₁.start, r₁.segs ++ r₂.segs, r₂.stop⟩
  exec_compat _ _ _ := rfl
  exec_mul H₁ H₂ z := by simp only [FreeMonoid.toList_mul, segments_append, histMap_mul_apply]; rfl

theorem execModel_compat_iff (r₁ r₂ : Run) :
    (execModel p w hlam).Compat r₁ r₂ ↔ r₁.stop = r₂.start
```

Validité :

```lean
def IsChain : ℝ³ → List Segment → ℝ³ → Prop
  | z, [], z' => z = z'
  | z, s :: l, z' => s.start = z ∧ s.path = canonicalPath p w hlam s.ep z ∧
                     IsChain (Phi p w hlam s.ep z) l z'
def RunValid (r : Run) : Prop := IsChain p w hlam r.start r.segs r.stop

theorem runValid_exec (H z) : RunValid p w hlam ((execModel p w hlam).Exec H z)
theorem runValid_iff (r : Run) : RunValid p w hlam r ↔
    (execModel p w hlam).Exec (FreeMonoid.ofList (r.segs.map Segment.ep)) r.start = r
theorem runValid_iff_exists (r : Run) : RunValid p w hlam r ↔ ∃ H z, (execModel p w hlam).Exec H z = r
theorem RunValid.concat (h₁ : RunValid p w hlam r₁) (h₂ : RunValid p w hlam r₂)
    (hc : (execModel p w hlam).Compat r₁ r₂) : RunValid p w hlam ((execModel p w hlam).concat r₁ r₂ hc)
theorem runValid_nil_iff (z z') : RunValid p w hlam ⟨z, [], z'⟩ ↔ z = z'
theorem exists_compat_not_runValid :
    ∃ r₁ r₂ : Run, (execModel p w hlam).Compat r₁ r₂ ∧ ¬ RunValid p w hlam r₁
```

Raccords et non-normalisation :

```lean
theorem IsChain.path_zero (h : IsChain p w hlam z (s :: l) z') : s.path 0 = z
theorem IsChain.path_dur (h : IsChain p w hlam z (s :: l) z') :
    s.path s.ep.dur = Phi p w hlam s.ep z ∧ IsChain p w hlam (Phi p w hlam s.ep z) l z'
theorem IsChain.junction (h : IsChain p w hlam z (s₁ :: s₂ :: l) z') : s₁.path s₁.ep.dur = s₂.path 0
theorem IsChain.continuous_path (h : IsChain p w hlam z l z') (hs : s ∈ l) : Continuous s.path

theorem exec_of_ne_exec_one (e z) :
    (execModel p w hlam).Exec (FreeMonoid.of e) z ≠ (execModel p w hlam).Exec 1 z
theorem zero_dur_same_transition_distinct_exec (he : e.dur = 0) (z) :
    histMap (Phi p w hlam) (FreeMonoid.of e) = histMap (Phi p w hlam) 1 ∧
      (execModel p w hlam).Exec (FreeMonoid.of e) z ≠ (execModel p w hlam).Exec 1 z
theorem exec_act_zero_ne_exec_delay (T z) :
    (execModel p w hlam).Exec (FreeMonoid.of (.act 0 T)) z ≠
      (execModel p w hlam).Exec (FreeMonoid.of (.delay T)) z
```

### 3.5 Raccord avec l'exposition D (`Exposure`, O11)

```lean
theorem protocolField_abrupt (g T) :
    protocolField p w (abruptProtocol g) = fun _ => field (epParams p w (.act g T))   -- rfl
theorem isExposure_iff_exists_solves (g T z z₁) :
    IsExposure p w (abruptProtocol g) T z z₁ ↔ ∃ γ, Solves p w (.act g T) z γ ∧ γ T = z₁
theorem isExposure_Phi (hlam) (g : ℝ) (T : ℝ≥0) (z : ℝ³) :
    IsExposure p w (abruptProtocol g) T z (Phi p w hlam (.act g T) z)
theorem isExposure_iff_eq_Phi (hlam) (g T z z₁) :
    IsExposure p w (abruptProtocol g) T z z₁ ↔ z₁ = Phi p w hlam (.act g T) z
theorem exists_isExposure (hlam) (g : ℝ) (hT : 0 ≤ T) (z) : ∃ z₁, IsExposure p w (abruptProtocol g) T z z₁
theorem isExposure_Phi_delay (hlam) (T z) :
    IsExposure p w (abruptProtocol 0) T z (Phi p w hlam (.delay T) z)
```

**Portée de `isExposure_iff_eq_Phi`** (précision de validation). La correspondance vaut pour les
seules expositions **abruptes** (`abruptProtocol g`, intensité constante), de durée **non
négative** (`T : ℝ≥0`), sous `0 ≤ p.lam`. Elle n'est pas généralisée aux protocoles temporels
arbitraires. Cette portée est écrite dans la docstring du théorème et dans celle du module (seule
modification après soumission ; aucune preuve modifiée).

## 4. Démonstrations (esquisse)

- **`Phi` et l'indépendance du témoin.** `sol` est une solution choisie, et `Phi = sol(T)`. Pour
  toute autre solution `γ`, `Solves.eqOn` (unicité de l'annexe D sur `[0, T]`) donne
  `Phi = γ(T)`.
- **`Φ (act 0 T) = Φ (delay T)`.** `0 * w = 0`, donc les deux épisodes ont le même champ et la
  même durée : la solution du délai résout l'épisode actif, et `Phi_eq` conclut. Les lettres sont
  distinctes par construction de l'inductif.
- **Durée nulle.** `Phi e z = sol(0) = z`. Pour le chemin, `projIcc 0 0 t = 0`.
- **Chemin canonique.** `projIcc` envoie `ℝ` dans `[0, T]` ; sur `[0, T]`, le chemin coïncide
  avec `sol`, donc avec toute solution. La dérivée dans `[0, T]` est transportée par
  `HasDerivWithinAt.congr_of_mem`. La continuité vient de celle de `sol` sur `[0, T]` (courbe
  intégrale) composée avec `projIcc`, qui est continue.
- **`exec_mul`.** `segments_append` (récurrence sur la liste) et `histMap_mul_apply`. Ni
  translation temporelle, ni redémarrage, ni recollement analytique ne sont utilisés, comme
  prévu au dossier (O8). `exec_compat` est `rfl` : l'état final de `Exec H₁ z` est
  `histMap Φ H₁ z`, état initial de `Exec H₂ (histMap Φ H₁ z)`.
- **Validité.** `isChain_iff` : une chaîne est exactement la liste des segments canoniques de ses
  épisodes, depuis son état initial, et son état final est l'état atteint. `runValid_iff` en
  découle.
- **Exposition.** `protocolField p w (abruptProtocol g)` est **définitionnellement** le champ de
  `act g T`. Une exposition est donc une solution de l'épisode, et l'unicité donne la réciproque.

## 5. Précisions demandées (§ 6 du message de validation)

| Exigence | Réalisation |
|---|---|
| `act 0 T` et `delay T` distincts | `Episode.act_ne_delay` ; exécutions distinctes : `exec_act_zero_ne_exec_delay` ; transitions et chemins égaux : `Phi_act_zero`, `canonicalPath_act_zero` |
| Durée nulle distincte de l'histoire vide | `Episode.of_ne_one` ; `zero_dur_same_transition_distinct_exec` (même transition, exécution distincte) |
| Aucune normalisation | Les histoires sont des mots de `FreeMonoid Episode` ; aucune fonction de normalisation n'est définie |
| Chemins canoniques = solutions sur l'intervalle déclaré | `eqOn_canonicalPath`, `canonicalPath_solves` |
| Indépendance du témoin | `canonicalPath_eq_of_solves` (égalité de fonctions sur `ℝ`), `Phi_eq` |
| Prolongement constant = convention | `canonicalPath_of_nonpos`, `canonicalPath_of_dur_le` ; aucun énoncé de solution hors de `Icc 0 T` |
| Validité des exécutions produites vs segment arbitraire | `RunValid`, `runValid_exec`, `runValid_iff`, `exists_compat_not_runValid` |
| Pas de dérivabilité aux raccords | Raccord par **valeurs** seulement (`IsChain.junction`) ; aucune courbe globale n'est construite ni supposée dérivable |
| `0 ≤ λ` explicite, pas d'instance inconditionnelle | § 2 |

**Trois notions distinctes.**
- Concaténation de listes : `concat`, sans condition analytique.
- Continuité au raccord : `IsChain.path_zero`, `IsChain.path_dur`, `IsChain.junction`, et
  continuité de chaque chemin.
- Recollement analytique : **non** utilisé dans P1b. Il reste réservé au palier 2 (O6, cocycle
  et redémarrage).

**Portée de la continuité au raccord.** Elle est énoncée segment par segment, chaque chemin dans
son temps local `[0, T]`. Aucune courbe globale en temps cumulé n'est construite : ce serait un
objet nouveau, non demandé en P1b.

## 6. Écarts avec le dossier de faisabilité (signalés)

1. **`hlam` dans les définitions.** Le § 3.1 du dossier portait `0 ≤ p.lam` « en hypothèse des
   théorèmes, et non dans les définitions ». Or `Phi` ne peut pas être défini sans l'existence,
   donc sans `0 ≤ p.lam`, sauf à introduire une valeur de repli arbitraire, ce qui reviendrait à
   prétendre à une instance pour tous les paramètres. Conformément au message de validation
   (« L'hypothèse 0 ≤ λ doit rester explicite dans la construction »), `hlam` est un **argument
   explicite** de `Phi`, des chemins et de `execModel`. Les définitions purement syntaxiques
   (`Episode`, `epParams`, `Solves`, `Segment`, `Run`) ne la portent pas.
2. **Structures nommées.** `Ex = ℝ³ × List Seg × ℝ³` et `Seg = Episode × ℝ³ × (ℝ → ℝ³)` sont
   réalisés par les structures `Run` et `Segment`, de contenu identique, pour la lisibilité des
   énoncés.
3. **Noms.** `canonicalPath` (dossier : `path`) ; `Solves` met la condition initiale en premier.
4. **Résultats supplémentaires, dans le périmètre.**
   - La caractérisation `runValid_iff` et `exists_compat_not_runValid`, qui rendent explicite la
     distinction demandée entre exécutions produites et éléments arbitraires de `Run`.
   - `isExposure_iff_eq_Phi` et `exists_isExposure` : l'état final d'une exposition abrupte est
     déterminé, et une exposition existe pour toute durée `T ≥ 0`. C'est l'ingrédient d'unicité
     qu'utilisera O12, mais **aucun** énoncé d'appropriation, de bassin ni de (O2′) n'est fait.
5. **Variante `Compat := True`.** Non formalisée : seule la variante à raccord effectif retenue au
   § 13.3 l'est.

## 7. Résultats Lean réutilisés

- P1a : `exists_isIntegralCurveOn_field_Icc_zero`.
- Annexe D : `locallyLipschitz_field`, `field`, `ScalarParams`, `IsExposure`, `protocolField`,
  `abruptProtocol` ; `IWS.Analysis.eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz`.
- Annexe G (abstrait) : `ExecModel`, `histMap`, `histMap_of`, `histMap_one`,
  `histMap_mul_apply`.
- Mathlib : `Set.projIcc`, `projIcc_of_mem`, `projIcc_of_le_left`, `projIcc_of_right_le`,
  `continuous_projIcc`, `ContinuousOn.comp_continuous`, `HasDerivWithinAt.congr_of_mem`,
  `FreeMonoid.toList_mul`, `FreeMonoid.of_ne_one`, `exists_ne`.

## 8. Difficultés

- **Mathématiques** : aucune difficulté nouvelle. Aucune restriction de domaine.
- **Techniques** (résolues) :
  - `e.dur.2` a pour type `0 ≤ Subtype.val e.dur`, non syntaxiquement égal à
    `0 ≤ (e.dur : ℝ)` (coercion `NNReal.toReal`) ; les réécritures `projIcc_*` échouaient.
    Remplacé par `e.dur.coe_nonneg`.
  - Durée nulle : réécrire `e.dur = 0` sous `projIcc` rend le motif mal typé ; contourné par une
    égalité réelle intermédiaire.
  - Forme exacte des conjonctions après `simp` dans `isChain_iff`.

## 9. Compilation et audit

- `lake env lean` sur les trois modules : 0 erreur, 0 avertissement.
- Build **propre** complet (suppression de `.lake/build`, puis `lake build`) : succès, **6680
  tâches** (6674 après P1a), 2 min 05 s. Aucun avertissement propre aux nouveaux fichiers, hors
  « module system ».
- `scripts/AuditScalarInstance.lean` (5 modules) :
  - **209 constantes** (39 de P1a, inchangées, et 170 nouvelles), dont **124 objets `theorem`** ;
  - déclarations écrites de P1b : **69** (34 + 29 + 6) ; le reste est engendré (constructeurs,
    récurseurs, projections, `ext`, `eq_n`, `congr_simp`, `match`, auxiliaires de notation) ;
  - aucune déclaration `axiom`, aucun axiome non autorisé, aucun `sorryAx`.
- `scripts/AuditAnnexG.lean` (abstrait, non modifié) : 353 = 242 + 111 ; aucun axiome ; couche
  réponse de 141 constantes, sans dépendance dynamique. Totaux identiques. La comparaison des
  inventaires normalisés est prévue pour G11b.
- `scripts/AuditAxioms.lean` (global) : **1247 théorèmes** (1159 après P1a, soit 88 nouveaux) ;
  axiomes `{propext, Classical.choice, Quot.sound}` ; aucun `sorryAx`.
  `audits/AuditAxioms-lean-4.36.0.txt` n'est pas modifié.
- Jetons interdits, `maxHeartbeats`, `maxRecDepth` dans `IWS/AnnexG/ScalarInstance/` : aucun.
- Tags `annex-g-abstract-certified-v4.36.0` et `annex-d-certified-v4.36.0` : intacts ; `main`
  inchangé.

## 10. Changements d'hypothèses ou d'énoncés

Aucun énoncé ni aucune définition existante n'est modifié. Aucune hypothèse nouvelle autre que
`0 ≤ p.lam`, déjà retenue. Voir l'écart 1 du § 6 sur la place de cette hypothèse.

## 11. Clôture du palier 1

- Les trois écarts du § 6 sont validés, ainsi que `hlam` comme argument explicite des
  constructions qui dépendent de l'existence, sans valeur de repli.
- Distinctions maintenues : **compatibilité** (égalité des états de raccord), **validité
  dynamique** (`RunValid`) et **production effective** par `Exec` (`runValid_iff`). La validité
  d'un élément arbitraire de `Run` ne se déduit pas de la seule compatibilité
  (`exists_compat_not_runValid`).
- Le prolongement constant des chemins canoniques reste une convention de représentation.
- Cumul retenu provisoirement pour le palier 1 : **103 déclarations écrites** (34 en P1a, 69 en
  P1b) et **209 constantes auditées**. Aucun tag concret n'est créé.

## 12. Prochain objectif

Palier 2, subdivisé en deux jalons :
- **P2a** : existence globale, unicité sur `Ici 0`, restriction et translation, redémarrage,
  cocycle sous forçage constant, correspondance avec les transitions de P1b ;
- **P2b** : lecture propositionnelle du bassin, (O2′), raccord avec l'appropriation.

P2a est soumis à validation avant P2b.
