# Programme H–K — HK4 : présentations plastique et figée (annexe K)

**Statut : validé** (message « Programme H–K — Validation de HK4, clôture de K et préparation de HK5 »).
Branche `annexe-hijk/hk4`, issue de `f4c44c2` (clôture de J).
Source : `Volume_I/Annexes/IWS_ANNEXE_K.tex` au tag `iws-notations-v1.0` (inchangé depuis le tag).
Dossier : `docs/HIJK/HK0_conception.md` § 5 ; `HK0_propositions.md` (PD-K7, PR-K1, § D R-G0-17).
Périmètre : message « Programme H–K — Validation de HK3b, clôture de J et ouverture de HK4 ».

---

## 1. Résultats démontrés

### 1.1 Modèle de trace commun — `IWS/AnnexHIJK/Trace.lean`

Introduit parce que les jouets K en ont besoin (présentation figée à exécution « trace de l'état
augmenté »). Repris du prototype HK0 sans changement, placé dans l'emplacement commun.

```lean
def traceList (Φ : E → 𝔛 → 𝔛) : List E → 𝔛 → List 𝔛
theorem traceList_append (Φ : E → 𝔛 → 𝔛) (l₁ l₂ : List E) (x : 𝔛) :
    traceList Φ (l₁ ++ l₂) x = traceList Φ l₁ x ++ traceList Φ l₂ (l₁.foldl (fun x e => Φ e x) x)
def traceModel (Φ : E → 𝔛 → 𝔛) : ExecModel Φ (List 𝔛)
```

### 1.2 Couche abstraite K — `IWS/AnnexK/Presentations.lean`

Deux modèles d'exécution **distincts** `Mp : ExecModel Φp Exp` (sur `𝔛p`) et
`Mf : ExecModel Φf Exf` (sur `𝔛f`) ; identification `ι : 𝔛p → 𝔛f` ; comparaison
`jp : Exp → Cm`, `jf : Exf → Cm`, **non supposées injectives**.

**Interface R-G0-17 (K2).**

```lean
theorem obsEquiv_of_exec_eq (M : ExecModel Φ Ex) (ω : Ex → 𝒴) {𝔅} {X Y : 𝔛}
    (h : ∀ H ∈ 𝔅, M.Exec H X = M.Exec H Y) : ObsEquiv (pathResponse M ω) 𝔅 X Y
```

**Correspondance et observation par les exécutions (K3 comme hypothèse, P5).**

```lean
def ExecCorrespond (Mp : ExecModel Φp Exp) (Mf : ExecModel Φf Exf) (ι : 𝔛p → 𝔛f)
    (jp : Exp → Cm) (jf : Exf → Cm) (D : Set 𝔛p) (𝔅 : Set (FreeMonoid E)) : Prop :=
  ∀ X ∈ D, ∀ H ∈ 𝔅, jp (Mp.Exec H X) = jf (Mf.Exec H (ι X))
def ObsByExec (jp : Exp → Cm) (jf : Exf → Cm) (ωp : Exp → 𝒴) (ωf : Exf → 𝒴) : Prop :=
  ∃ ω' : Cm → 𝒴, ωp = ω' ∘ jp ∧ ωf = ω' ∘ jf
theorem ExecCorrespond.mono (h : ExecCorrespond Mp Mf ι jp jf D 𝔅) (hD : D' ⊆ D) (h𝔅 : 𝔅' ⊆ 𝔅) :
    ExecCorrespond Mp Mf ι jp jf D' 𝔅'
```

**Théorème d'équivalence conditionnel (K4, `thm:K-equivalence-plasticite`).**

```lean
theorem response_eq_of_correspond (hK3 : ExecCorrespond Mp Mf ι jp jf D 𝔅)
    (hP5 : ObsByExec jp jf ωp ωf) {X} (hX : X ∈ D) {H} (hH : H ∈ 𝔅) :
    pathResponse Mp ωp X H = pathResponse Mf ωf (ι X) H
theorem responseOn_eq_of_correspond (hK3) (hP5) {X} (hX : X ∈ D) :
    (fun H : 𝔅 => pathResponse Mp ωp X H) = fun H : 𝔅 => pathResponse Mf ωf (ι X) H
```

**Conséquences observationnelles.**

```lean
-- cor:K-horloge-ontologie, volet « sous-détermination »
theorem experiment_indistinguishable (hK3) (hP5) (Exp' : (𝔅 → 𝒴) → Prop) {X} (hX : X ∈ D) :
    Exp' (fun H => pathResponse Mp ωp X H) ↔ Exp' (fun H => pathResponse Mf ωf (ι X) H)
-- conséquences sur ObsEquiv
theorem obsEquiv_iff_of_correspond (hK3) (hP5) {X Y} (hX : X ∈ D) (hY : Y ∈ D) :
    ObsEquiv (pathResponse Mp ωp) 𝔅 X Y ↔ ObsEquiv (pathResponse Mf ωf) 𝔅 (ι X) (ι Y)
theorem obsEquiv_of_comparison_eq (hK3) (hP5) {X Y} (hX : X ∈ D) (hY : Y ∈ D)
    (h : ∀ H ∈ 𝔅, jp (Mp.Exec H X) = jp (Mp.Exec H Y)) :
    ObsEquiv (pathResponse Mf ωf) 𝔅 (ι X) (ι Y)                 -- sans injectivité
theorem exec_eq_iff_of_faithful (hK3) (hjp : Injective jp) (hjf : Injective jf)
    {X Y} (hX : X ∈ D) (hY : Y ∈ D) {H} (hH : H ∈ 𝔅) :
    Mp.Exec H X = Mp.Exec H Y ↔ Mf.Exec H (ι X) = Mf.Exec H (ι Y)  -- comparaison fidèle
```

Seul `exec_eq_iff_of_faithful` suppose l'injectivité ; il porte sur les exécutions, non sur les
observations. Aucun résultat observationnel ne l'utilise.

**Invariance des frontières (K7, `cor:K-invariance-frontiere`, PD-K7).**

```lean
-- ambiante : ι homéomorphisme, correspondance sur tout l'espace
theorem frontier_eq_of_correspond [TopologicalSpace 𝔛p] [TopologicalSpace 𝔛f] (ι : 𝔛p ≃ₜ 𝔛f)
    {ωp : Exp → Bool} {ωf : Exf → Bool} (hK3 : ExecCorrespond Mp Mf ι jp jf univ 𝔅)
    (hP5 : ObsByExec jp jf ωp ωf) {Pr} (hPr : Pr ∈ 𝔅) :
    ι ⁻¹' frontier {Z | pathResponse Mf ωf Z Pr = true} = frontier {X | pathResponse Mp ωp X Pr = true}
-- relative : correspondance sur D seulement ; frontières relatives à D et à ι '' D
theorem relFrontier_eq_of_correspond … (ι : 𝔛p ≃ₜ 𝔛f) (hK3 : ExecCorrespond Mp Mf ι jp jf D 𝔅)
    (hP5) (hPr : Pr ∈ 𝔅) :
    ι.image D ⁻¹' frontier {Z : ι '' D | pathResponse Mf ωf Z Pr = true} =
      frontier {X : D | pathResponse Mp ωp X Pr = true}
```

**Critère de la cinquième coordonnée (K6, `prop:K-cinquieme-coordonnee`, `annexe-K-fermeture`).**
Aucune hypothèse de K.

```lean
theorem not_factor_fifth {D : Set (Z₄ × Γ)} {Ω5 : Z₄ × Γ → 𝒴} {z z'} (hz : z ∈ D) (hz' : z' ∈ D)
    (hπ : z.1 = z'.1) (hne : Ω5 z ≠ Ω5 z') : ¬ ∃ Ω4 : Z₄ → 𝒴, ∀ w ∈ D, Ω5 w = Ω4 w.1
theorem factor_fifth_iff [Nonempty 𝒴] (D) (Ω5) :
    (∃ Ω4 : Z₄ → 𝒴, ∀ w ∈ D, Ω5 w = Ω4 w.1) ↔ ∀ w ∈ D, ∀ w' ∈ D, w.1 = w'.1 → Ω5 w = Ω5 w'
theorem not_isSufficientSummary_of_witness {Zs : 𝔛 → 𝒵} {R : 𝔛 → FreeMonoid E → 𝒴} {𝔅} {X Y}
    (hZ : Zs X = Zs Y) {Pr} (hPr : Pr ∈ 𝔅) (hne : R X Pr ≠ R Y Pr) : ¬ IsSufficientSummary Zs R 𝔅
```

### 1.3 Jouets — `IWS/AnnexK/Toy.lean`

Faits sur des jouets ad hoc. **Aucun ne démontre K3 pour le modèle hybride canonique.**

| Jouet | Lean | Contenu |
|---|---|---|
| Positif | `modelPl`, `toy_correspond`, `toy_response_eq` | `phiPl u (x, γ) = (x + γu, γ + x)`. Plastique : exécution `List ℚ × List ℚ` (traces de `x` et de `γ`). Figée : `traceModel phiPl`, exécution `List (ℚ × ℚ)`. Types distincts ; correspondance `jp = zip`, `jf = id`, `ι = id`, sur `univ × univ`, par le lemme de listes `zip_map_fst_snd` ; K4 en découle pour toute lecture `ω'` |
| Négatif | `phiFrozen`, `toy_not_correspond` | `γ` gelée : réponses différentes sur `(1, 1)` et l'histoire `[1, 1]` ; la correspondance n'est pas automatique |
| Comparaison non fidèle | `trivial_comparison` | `jp = jf = const ()` fait « correspondre » `modelPl` et la présentation gelée, dont les exécutions comparées par `zip` diffèrent : l'égalité dans `Cm` n'est pas l'identité intégrale |
| Cinquième coordonnée | `ωx`, `Ω5`, `toy_fifth` | Dans la présentation figée, `(0, 0)` et `(0, 1)` (même `x`, `γ` différents) donnent des réponses différentes à la sonde `[1]` : pas de factorisation par `π₄ = Prod.fst`, `Prod.fst` n'est pas un résumé suffisant. `γ` est détectée active ; rien n'est dit de son support (loi ou état) |
| Correspondance restreinte | `staticModel`, `ωc`, `restricted_correspondence`, `restricted_relFrontier` | Sur `ℝ`, exécution statique, `jp = id`, `jf = max · 0`, `ω' = 𝟏[0 ≤ ·]`, `D = [0, ∞)`. Correspondance sur `D` seulement : `0` est dans la frontière plastique ambiante, la frontière figée ambiante est vide ; les frontières relatives à `D` coïncident (instance de `relFrontier_eq_of_correspond`) |

## 2. Fichiers créés ou modifiés

- Créés : `IWS/AnnexHIJK/Trace.lean`, `IWS/AnnexK/Presentations.lean`, `IWS/AnnexK/Toy.lean`,
  `scripts/AuditHK4.lean` (copie de `AuditHK3b.lean`, liste des modules et préfixe changés),
  `docs/HIJK/HK4_rapport.md`.
- Modifié : `IWS.lean` (trois imports après `IWS.AnnexJ.Transitions`).
- Non touchés : manuscrits, copies `tex/`, modules G, HK1a, H, I, J, scripts d'audit validés.
  Le changement local préexistant de `lakefile.toml` reste hors périmètre (non inclus, non modifié).

## 3. Hypothèses et énoncés ; écarts par rapport à HK0

Aucun énoncé ni définition existants modifiés. Les signatures cibles de HK0 § 5.2 sont réalisées
telles quelles. Écarts, tous des **ajouts** :

1. `responseOn_eq_of_correspond` : forme fonctionnelle de K4 sur `𝔅` (« les applications de
   réponse coïncident », dernière phrase de la preuve du manuscrit).
2. `experiment_indistinguishable` : traduction du volet « sous-détermination » de
   `cor:K-horloge-ontologie`. « Expérience fondée sur les exécutions » est lu comme : propriété
   quelconque de la réponse restreinte à `𝔅`, avec une lecture vérifiant (P5).
3. `obsEquiv_of_comparison_eq` : conséquence sur `ObsEquiv` **sans injectivité** (demande de
   distinguer comparaisons arbitraires et fidèles).
4. `exec_eq_iff_of_faithful` : seul résultat sous comparaison fidèle (injective) ; il porte sur les
   exécutions.
5. `relFrontier_eq_of_correspond` : version restreinte de K7, réalisant la seconde moitié de PD-K7.
6. `not_isSufficientSummary_of_witness` : volet « insuffisance d'un résumé déclaré » de la
   détection, dans le vocabulaire `IsSufficientSummary` de G. `not_factor_fifth` et
   `factor_fifth_iff` spécialisent `not_exists_factor_of_witness` / `exists_factor_iff` (HK1a) à
   `π₄ = Prod.fst` au lieu d'invoquer le lemme générique.
7. `traceModel` placé dans `IWS/AnnexHIJK/Trace.lean` (nécessaire au jouet positif et au jouet
   cinquième coordonnée).
8. Jouets supplémentaires : `trivial_comparison`, `toy_fifth`, `restricted_correspondence`,
   `restricted_relFrontier`.

### Divergences et précisions vis-à-vis du manuscrit

- **K3 (`lem:K-identite-executions`)** : non démontré ; `ExecCorrespond` est une hypothèse (V-K2).
  L'égalité du manuscrit est formalisée comme égalité **dans un type de comparaison** `Cm`, après
  identification `ι` ; sans injectivité de `jp`, `jf`, ce n'est pas l'identité intégrale.
- **K4** : énoncé pour une classe commune `𝔅`, un domaine `D` et une paire de lectures vérifiant
  (P5) ; la « résolution `ρ` » est encodée dans `ωp`, `ωf`. Conforme à PR-K1 : seules la
  conclusion de K3 et (P5) sont utilisées.
- **`cor:K-invariance-frontiere`** : exige `ι` homéomorphisme et la correspondance sur tout
  l'espace pour les frontières ambiantes ; sinon seules les frontières relatives se correspondent
  (PD-K7 ; jouet `restricted_correspondence` montrant que l'hypothèse globale n'est pas décorative).
  L'égalité des ensembles d'appropriation résulte de K4 point par point ; elle n'est pas énoncée
  séparément.
- **`annexe-K-fermeture`** : l'existence de `Ω̂⁽⁵⁾` « sous les hypothèses de l'annexe I appliquées à
  l'état augmenté » n'est pas reformalisée ; `Ω5` est une donnée. Seuls le critère de
  factorisation et la proposition K6 sont formalisés.
- **`cor:K-horloge-ontologie`** : points 1 et 2 (insuffisance, activité) formalisés ; point 3 (loi
  d'usage, échelle de temps) non formalisé (hors périmètre, relève de l'instanciation).

## 4. Résultats réutilisés

- G : `ExecModel`, `pathResponse`, `ObsEquiv`, `IsSufficientSummary`, `histMap`.
- HK1a : `exists_factor_iff`, `not_exists_factor_of_witness`.
- Mathlib : `Homeomorph.preimage_frontier`, `Homeomorph.image`, `frontier_Ici`, `frontier_univ`.

## 5. Obligations ouvertes

- **R-G0-17** : reste ouvert, statut « Interface observationnelle résolue ; preuve dynamique
  ouverte ». `obsEquiv_of_exec_eq` et `response_eq_of_correspond` réalisent l'interface ; l'identité
  dynamique (P4, P6) n'est pas démontrée.
- **OI-K1** : `ExecCorrespond` entre présentations plastique et figée du modèle hybride (K3
  dynamique). Demande une sémantique hybride (flot entre événements, unicité locale, prédicat
  d'événement, induction sur les événements, P6). Non engagée.
- **OI-K2** : choix canonique de `ι`, `jp`, `jf` et propriété homéomorphe de `ι` pour K7. Non engagé.
- COL-EQ-01 inchangé (classe commune `𝔅`).

## 6. Difficultés

- Mathématiques : aucune nouvelle. Le point substantiel est la distinction ambiant / relatif pour
  K7, confirmée par un contre-exemple formel.
- Techniques : `ι.image` se résolvait en `Equiv.image` faute d'import de
  `Mathlib.Topology.Homeomorph.Lemmas` ; arguments implicites `z`, `z'` à expliciter dans
  `toy_fifth`. Aucune augmentation de `maxHeartbeats` ou `maxRecDepth`.

## 7. Compilation et audits

- `lake env lean` sur les trois modules : sans erreur ni avertissement propre (seuls les
  avertissements génériques « module system » des imports Mathlib, présents dans tout le projet).
- `lake build` intégral : **succès** (6740 jobs).
- Audit ciblé `scripts/AuditHK4.lean` : **44 constantes** (32 théorèmes, 12 définitions) ;
  Trace 6, Presentations 15, Toy 23. Axiomes ⊆ {propext, Classical.choice, Quot.sound} ; aucun
  `sorryAx`.
- Attribution des `*.eq_n` : `traceModel.eq_1` est réalisé dans `Toy` (premier `simp` qui le
  déplie), donc compté dans le module `Toy`, non `Trace` ; total HK4 inchangé. Même phénomène
  qu'en HK3a/HK3b ; scripts non modifiés.
- Non-régression : HK1a 28, HK1b 99, HK2 130, HK3a 64, HK3b 71 (effectifs, inchangés).
- Audit global `AuditAxioms` : **1620** théorèmes IWS (1588 → 1620, +32 = théorèmes HK4) ;
  axiomes {propext, Classical.choice, Quot.sound} ; `sorryAx` : aucun.
- Déclarations écrites HK4 : **33** (Trace 3, Presentations 15, Toy 15).
- Cumul HK provisoire : **314** déclarations écrites, **436** constantes (392 + 44).

## 8. Prochain objectif

Après validation : commit et push de HK4 sur `annexe-hijk/hk4`, clôture documentaire de K
(`HK4_cloture.md`, mise à jour de `HK0_propositions.md` le cas échéant), puis HK5 (comparaison
normalisée des comptes d'audit incluse) sur autorisation.
