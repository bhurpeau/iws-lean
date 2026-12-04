# Programme H–K — HK3b : pli, couture et transitions (annexe J)

**Statut : validé** (message « Programme H–K — Validation de HK3b, clôture de J et ouverture de HK4 »).
Branche `annexe-hijk/hk3b`, issue de `73bb25b` (HK3a validé).
Source : `Volume_I/Annexes/IWS_ANNEXE_J.tex` au tag `iws-notations-v1.0`.
Dossier : `docs/HIJK/HK0_conception.md` § 4, amendé par A-2 et A-3 ; `HK0_propositions.md`
(CN-J4, CD-J2, PD-J2). Périmètre : message « Programme H–K — Validation de HK3a et ouverture de
HK3b », § 5 à 8.

---

## 1. Résultats démontrés

### 1.1 Pli cellulaire et CN-J4 — `IWS/AnnexJ/Fold.lean`

**Lecture au signe**, hypothèse déclarée :

```lean
def SignReading (Ω : X → Bool) (C : Set X) (g : X → ℝ) : Prop := ∀ q ∈ C, Ω q = true ↔ 0 < g q
```

**Résultat fondamental et raccord avec la frontière observable**, sur l'intérieur relatif :

```lean
theorem respFront_interior_eq (hs : SignReading Ω C g) (hg : ContinuousOn g (interior C)) :
    ((↑) ⁻¹' respFront Ω : Set (interior C)) =
      {q : interior C | g q = 0} ∩ closure {q : interior C | 0 < g q}
```

C'est `∂_C{g > 0} = {g = 0} ∩ adh_C{g > 0}`, transporté sur `int_{D_r} C`. La preuve combine
`frontier_interior_cell` (HK3a) et `frontier_pos_eq` (HK1a), sans redémonstration. Hypothèses : la
lecture au signe sur `C` et la continuité de `g` sur l'intérieur relatif.

**CN-J4, condition minimale nécessaire et suffisante** :

```lean
theorem respFront_interior_eq_zero_iff (hs) (hg) :
    ((↑) ⁻¹' respFront Ω : Set (interior C)) = {q : interior C | g q = 0} ↔
      ∀ q : interior C, g q = 0 → q ∈ closure {q : interior C | 0 < g q}
```

Seule l'adhérence de tout zéro à la région positive est requise. L'accessibilité des deux signes
stricts n'est pas exigée ; elle est strictement plus forte (`sq_zero_accessible_not_twoSided`,
HK1a).

**Condition différentielle suffisante, non nécessaire** :

```lean
theorem mem_closure_pos_of_hasFDerivAt {S : Set E} {g : E → ℝ} {g' : E →L[ℝ] ℝ} {z : E}
    (hS : S ∈ 𝓝 z) (hz : g z = 0) (hg : HasFDerivAt g g' z) (hg' : g' ≠ 0) :
    z ∈ closure ({x | 0 < g x} ∩ S)
theorem mem_closure_pos_subtype_of_hasFDerivAt (hzS : z ∈ S) (hS) (hz) (hg) (hg') :
    (⟨z, hzS⟩ : S) ∈ closure {q : S | 0 < g q}
theorem frontier_pos_eq_zero_of_hasFDerivAt (hg : ContinuousOn g S)
    (h : ∀ z ∈ S, g z = 0 → S ∈ 𝓝 z ∧ ∃ g', HasFDerivAt g g' z ∧ g' ≠ 0) :
    frontier {q : S | 0 < g q} = {q : S | g q = 0}
theorem image_val_mem_nhds (hU : IsOpen U) (hz : z ∈ U) (hDr : Dr ∈ 𝓝 (z : E)) :
    ((↑) '' U : Set E) ∈ 𝓝 (z : E)
theorem respFront_interior_eq_zero_of_hasFDerivAt {Dr : Set E} {Ω : Dr → Bool} {C : Set Dr}
    {g : E → ℝ} (hs : SignReading Ω C (g ∘ (↑))) (hg : ContinuousOn (g ∘ (↑)) (interior C))
    (h : ∀ q : interior C, g (q : Dr) = 0 →
      Dr ∈ 𝓝 ((q : Dr) : E) ∧ ∃ g', HasFDerivAt g g' ((q : Dr) : E) ∧ g' ≠ 0) :
    ((↑) ⁻¹' respFront Ω : Set (interior C)) = {q : interior C | g (q : Dr) = 0}
```

Réponse à la question du § 6 : la **différentiabilité au seul point**, au sens de Fréchet, avec une
différentielle non nulle, **suffit**. Aucune hypothèse `C¹` n'est faite sur un voisinage. Les
hypothèses explicites d'accessibilité ambiante sont conservées : `S ∈ 𝓝 z`, et sous la forme
cellulaire `D_r ∈ 𝓝 z`, ce qui suffit puisque l'intérieur relatif est ouvert dans `D_r`
(`image_val_mem_nhds`). La continuité de `g` sur le domaine reste requise, mais seulement pour le
résultat fondamental, pas pour la condition ponctuelle. La condition n'est pas nécessaire : `x²`
satisfait l'égalité avec une différentielle nulle en `0`.

**Contre-exemple du demi-plan** (CN-J4) :

```lean
theorem halfplane :
    IsCellOf κHp () univ ∧ SignReading ΩHp univ (fun q => (q : ℝ × ℝ).2) ∧
      (∀ z : ℝ × ℝ, HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z) ∧
      ContinuousLinearMap.snd ℝ ℝ ℝ ≠ 0 ∧
      respFront ΩHp = ∅ ∧ (oHp : ℝ × ℝ).2 = 0 ∧ Hp ∉ 𝓝 ((0 : ℝ), (0 : ℝ))
```

- `D_r = {y ≤ 0}` est **démontré** cellule (connexe, de signature constante).
- La différentielle ambiante est non nulle partout, et pourtant `Σ = ∅`, alors que le niveau zéro
  rencontre `C`.
- C'est l'hypothèse d'accessibilité ambiante qui fait défaut.

**CD-J2, portée de l'absence de plateau** :

```lean
theorem no_plateau_of_accessible (h : ∀ z, g z = 0 → z ∈ closure {x | 0 < g x}) :
    ∀ U : Set Y, IsOpen U → U.Nonempty → ∃ x ∈ U, g x ≠ 0
```

La condition PD-J2 entraîne l'absence de plateau. La réciproque est fausse : avec `g = −x²`, il n'y
a pas de plateau et pourtant `∂{g > 0} = ∅ ≠ {0}` (`neg_sq_frontier_pos`, HK1a). L'absence de
plateau, au sens d'« aucun ouvert d'annulation », est donc **trop faible** pour l'égalité. La
lecture correcte de l'hypothèse 4 est PD-J2.

### 1.2 Transitions C, K et mixte — `IWS/AnnexJ/Transitions.lean`

| Déclaration | Contenu | Hypothèses |
|---|---|---|
| `mem_respFront_iff` | `q ∈ Σ ↔ ¬ ∀ᶠ q' in 𝓝 q, Ω q' = Ω q` : `Σ` est exactement le lieu de non-constance locale de l'issue | — |
| `IsTypeC I Ω κ γ t := IsSwitch I (Ω ∘ γ) t ∧ ∀ᶠ u in 𝓝[I] t, κ (γ u) = κ (γ t)` | type C | — |
| `IsTypeK I Ω κ γ t := IsSwitch I (Ω ∘ γ) t ∧ IsSwitch I (κ ∘ γ) t` | type K | — |
| `IsMixed I Ω κ γ t := IsSwitch I (Ω ∘ γ) t ∧ γ t ∈ seam κ ∧ ∃ C, IsCell κ C ∧ γ t ∈ closure (respFront Ω ∩ C)` | type mixte | — |
| `isTypeC_or_isTypeK`, `not_isTypeC_and_isTypeK` | C et K épuisent les bascules et s'excluent | — |
| `mem_respFront_of_isSwitch` | une bascule de l'issue est dans `Σ` | `γ` continue en `t` relativement à `I` |
| `IsTypeK.mem_seam` | point (3) : une transition K est dans `K_κ` | idem |
| `IsTypeC.mem_cellFold` | une transition C hors de `K_κ` est portée par un pli `Σ ∩ C` | idem, et `γ t ∉ K_κ` |
| `isTypeC_of_mapsTo_cell` | point (2) : dans une cellule, toute bascule est de type C | aucune continuité |

### 1.3 Exemples J7, J8 et type mixte — `IWS/AnnexJ/Examples.lean`

**J8.** Sur `ℝ`, la signature est `κ₈ x = (𝟏[0 ≤ x], 𝟏[−1 ≤ x])` et la lecture
`Ω₈ x = 𝟏[x ≤ −1 ∨ 1 ≤ x]`.
- `j8_four_cases` donne les quatre configurations :
  - `5` : ni couture ni frontière ;
  - `1` : frontière seule ;
  - `0` : couture seule ;
  - `−1` : les deux.
- `j8_along_axis` donne, le long de `γ = id` :
  - une transition C en `1` ;
  - une transition K en `−1` ;
  - en `0`, un changement de signature **sans** changement d'issue (recomposition
    observationnellement neutre).

**J7.** `j7_axis_both_types` : le même axe produit une transition C et une transition K. Le
type n'est donc pas une fonction de l'axe, quelle que soit l'étiquette qu'il porte. L'étiquette
« paramètre de protocole » ou « variable d'état » n'est pas un objet mathématique et n'est pas
formalisée.

**Type mixte.** Sur `ℝ²`, avec `κ₂ = 𝟏[0 ≤ x]` et `Ω₂ = 𝟏[0 ≤ y]` :
- `mixed_typeK` : la diagonale réalise une transition **K et mixte** ;
- `mixed_typeC` : le chemin `t ↦ (0, t)`, le long de la couture, réalise une transition **C et
  mixte**. Le type mixte n'exclut donc ni C ni K ;
- `seam_front_fold_without_transition` : `(0,0) ∈ K_κ ∩ Σ` et `(0,0)` est adhérent au pli
  cellulaire. Pourtant le chemin `t ↦ (t, t²)` y change de signature sans changement d'issue ;
  aucune transition, mixte ou autre, n'a lieu. L'appartenance à l'intersection n'entraîne pas de
  transition mixte effective.

Les quatre notions restent distinctes dans les énoncés :
- appartenance à `K_κ` ;
- appartenance à `Σ` ;
- bascule de `κ ∘ γ` (changement de signature) ;
- bascule de `Ω̂ ∘ γ` (changement d'issue).

## 2. Fichiers créés ou modifiés

| Fichier | Nature |
|---|---|
| `IWS/AnnexJ/Fold.lean` | créé (14 déclarations écrites) |
| `IWS/AnnexJ/Transitions.lean` | créé (10) |
| `IWS/AnnexJ/Examples.lean` | créé (37) |
| `IWS.lean` | 3 imports ajoutés |
| `scripts/AuditHK3b.lean` | créé (même script, liste de modules adaptée) |
| `docs/HIJK/HK3b_rapport.md` | ce rapport |

Aucun module validé n'a été modifié, ni G, ni HK1a, ni H, ni I, ni HK3a. Aucun manuscrit non plus.
`lakefile.toml` garde sa modification locale préexistante, non incluse.

## 3. Observations sur le manuscrit et écarts

- **CN-J4 et CD-J2** : formalisées comme validées (A-2, A-3). Le demi-plan est démontré cellule, ce
  qui complète le contre-exemple de HK0. La condition différentielle est démontrée sous
  différentiabilité au seul point.
- **Notion de bascule, précision.** Le manuscrit définit la « bascule effective » par des valeurs
  différentes « de part et d'autre de `t*` ». HK3b emploie `IsSwitch` (H, I), plus faible : une
  bascule effective en est une. Les résultats qui supposent une bascule valent donc a fortiori pour
  les bascules effectives. Les bascules des exemples sont effectives des deux côtés.
- **Type mixte.** Le manuscrit parle d'« adhérence d'un pli cellulaire qui change déjà le signe de
  l'observable ». C'est traduit par `γ t ∈ adh(Σ ∩ C)` pour une cellule `C`, sans recours à `g_C`.
  Le type mixte **coexiste** avec C ou K (`mixed_typeC`, `mixed_typeK`). La classification n'est
  pas présentée comme exhaustive au-delà de ces définitions.
- **`Σ` comme lieu de non-constance** (`mem_respFront_iff`) : c'est le pendant de PR-J-K pour
  l'issue. Le résultat est utilitaire et n'implique aucune correction.
- **Écarts avec HK0** :
  - la condition différentielle demande la différentiabilité au point, au lieu de `C¹` au point ;
  - J7 est formalisé comme « un même axe, deux types » ;
  - le type mixte est illustré et rendu compatible avec C et K ;
  - les exemples J8 sont sur `ℝ`, comme prévu.

  L'hypersurface locale et le théorème des fonctions implicites ne sont pas formalisés.

## 4. Obligations ouvertes

- **OI-J1** : identifier `κ`, `C_k`, `D_r` et `g_C` dans le modèle ; justifier la lecture au signe
  et la continuité de `g_C` sur l'intérieur relatif.
- **CN-J4 (4)** : établir, en chaque zéro, la différentiabilité au point avec une différentielle
  non nulle et l'accessibilité ambiante (`D_r` voisinage du zéro). Faute de quoi, vérifier
  directement la condition minimale.
- **J2** : factorisation cellulaire, qui reste une hypothèse déclarée.
- **Chemins** : continuité au point considéré.
- OI-I*, OI-H* et OI-G restent ouvertes. Aucune vérification du modèle canonique n'est revendiquée.

## 5. Compilation et audits

| Contrôle | Résultat |
|---|---|
| `lake env lean` sur les 3 modules | sans erreur ni avertissement |
| `lake build` intégral | succès (6734 jobs) |
| `scripts/AuditHK3b.lean` | 71 constantes (57 théorèmes, 14 définitions) ; axiomes ⊆ {propext, Classical.choice, Quot.sound} ; aucun `sorryAx` |
| `scripts/AuditAxioms.lean` (global) | **1588** théorèmes (1533 + 55) ; aucun `sorryAx` |
| Non-régression HK1a, HK1b, HK2 | 28, 99, 130 constantes, inchangés |
| HK3a | 64 constantes affichées au lieu de 66 ; voir ci-dessous |

**Attribution des lemmes d'équation (constat méthodologique).** Les lemmes `sigOpen.eq_1` et
`respFront.eq_1` sont générés à la demande par Lean. Le script d'audit les attribue au module qui
les a matérialisés : `IWS.AnnexJ.Toy` dans l'audit HK3a initial, puis `IWS.AnnexJ.Fold` et
`IWS.AnnexJ.Transitions` une fois HK3b importé. Aucune déclaration de HK3a n'a disparu ni changé,
et l'audit global est cohérent (1533 + 55 = 1588). L'audit HK3b compte donc 2 constantes
**déjà comptées** en HK3a. Les scripts validés ne sont pas modifiés. Une amélioration possible,
soumise à autorisation, consisterait à exclure les lemmes `*.eq_n` générés de l'inventaire par
module.

**Décomptes proposés** (HK3a conservé à sa valeur validée) :

| Unité | Déclarations écrites | Constantes auditées |
|---|---|---|
| HK3b | 61 | 69 nettes (71 attribuées, dont 2 de HK3a) |
| Cumul HK | 220 + 61 = **281** | 323 + 69 = **392** |

## 6. Difficultés

- **Mathématiques** : aucune bloquante. La question de la régularité minimale est tranchée : la
  différentiabilité au point suffit.
- **Techniques** (résolues) :
  - imports de `Deriv.Mul` et `Deriv.Add` pour la dérivée le long d'une droite ;
  - double transport d'adhérence (`closure_subtype` deux fois) entre l'intérieur relatif, `D_r`
    et l'espace ambiant ;
  - attribution des lemmes d'équation dans l'audit (§ 5).

## 7. Prochain objectif

Après validation :
1. commit et push de HK3b (hors `lakefile.toml`) ;
2. clôture documentaire de J, qui reporte les précisions validées dans `HK0_propositions.md` ;
3. HK4 (annexe K) sur autorisation.

## 8. Arbitrages de validation

- Validation des trois modules, des 61 déclarations écrites et des résultats rapportés ; aucune
  reprise de preuve demandée.
- **Attribution des constantes.**
  - Attribution **scientifique** retenue : HK3a **66**, HK3b **69 nettes**.
  - Attribution **effective** dans l'environnement compilé (script inchangé) : HK3a **64**,
    HK3b **71**.
  - Constantes concernées, vérifiées individuellement
    (`docs/HIJK/prototype/VerifHK3b.lean.txt`, hors build) :
    - `IWS.AnnexJ.sigOpen.eq_1 : sigOpen κ k = interior {q | κ q = k}`, attribuée à
      `IWS.AnnexJ.Fold` ; aucun axiome ;
    - `IWS.AnnexJ.respFront.eq_1 : respFront Ω = frontier (Ω ⁻¹' {true})`, attribuée à
      `IWS.AnnexJ.Transitions` ; aucun axiome.

    Ce sont les équations de définition de deux définitions de HK3a (`Cells.lean`).
  - Les archives historiques sont conservées. Les lemmes `*.eq_n` ne sont pas exclus et aucun
    script validé n'est modifié. Une comparaison normalisée (contenu, provenance définitionnelle,
    attribution technique) est prévue en HK5.
- **Condition différentielle** : la différentiabilité au seul point, avec une différentielle non
  nulle, est **suffisante** sous l'hypothèse de voisinage ambiant admissible. Elle n'est pas
  nécessaire et n'impose pas `C¹` sur un voisinage. La caractérisation topologique reste le
  résultat principal.
- **PD-J-switch.** Relation exacte, vérifiée hors build (`VerifHK3b.lean.txt`). On lit
  « bascule effective » ainsi : des valeurs différentes sont prises arbitrairement près de part et
  d'autre, `∀ ε > 0, ∃ u ∈ (t−ε, t), ∃ v ∈ (t, t+ε), f u ≠ f v`.
  - Bascule effective ⇒ `IsSwitch univ f t` (`isSwitch_of_effective`).
  - La réciproque est **fausse** : `𝟏_{{0}}` vérifie `IsSwitch` en `0`, avec la même valeur de
    part et d'autre (`isSwitch_not_effective`). Les deux notions ne sont pas équivalentes.
  - Conséquence : les résultats Lean qui **supposent** une bascule ont une portée étendue ; ils
    valent pour toute bascule effective. Les résultats qui **concluent** à une bascule (exemples)
    produisent des bascules effectives, ce qui se vérifie directement sur les valeurs de part et
    d'autre.
- **Classification.** C et K forment une partition des bascules. Le caractère mixte est une
  propriété **transverse**, réalisée avec C et avec K ; ce n'est pas une troisième classe disjointe.
  On distingue les propriétés topologiques d'un point (appartenance à `K_κ`, à `Σ`, à l'adhérence
  d'un pli) des transitions le long d'un chemin (bascules de `κ ∘ γ` et de `Ω̂ ∘ γ`).
