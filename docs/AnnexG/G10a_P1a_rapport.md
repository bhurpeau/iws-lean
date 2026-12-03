# Annexe G — G10a, jalon P1a : existence sous forçage constant sur tout intervalle fini

Date : 3 décembre 2026. Statut : **validé** (message « Validation de P1a et ouverture de P1b »). Commité sur
`annexe-g/g10a-palier1`.

Branche : `annexe-g/g10a-palier1`, créée depuis `annexe-g/g10a-faisabilite` = `00c5fa9` (dossier
de faisabilité validé et commité).

Références :
- Dossier `G10a_faisabilite.md` : obligations O5a à O5d, § 7.1, § 13.1.
- Manuscrit : aucune proposition du manuscrit n'est formalisée ici. P1a comble une **obligation
  d'exécutabilité** que l'annexe G suppose (« l'exécution … est déterminée », (O1)), et que
  l'annexe D n'établit pas : elle prouve l'unicité, mais pas l'existence.

## 1. Fichiers

| Fichier | Nature |
|---|---|
| `IWS/Analysis/ODEExistence.lean` | **Nouveau**, générique (184 lignes) : 18 déclarations écrites |
| `IWS/AnnexG/ScalarInstance/Existence.lean` | **Nouveau**, propre au champ scalaire (235 lignes) : 16 déclarations écrites, dont 2 privées |
| `IWS.lean` | 2 imports ajoutés |
| `scripts/AuditScalarInstance.lean` | **Nouveau** : audit distinct de l'instanciation |
| `audits/AuditScalarInstance-lean-4.36.0.txt` | Sortie de cet audit |
| `docs/AnnexG/G10a_P1a_rapport.md` | Ce rapport |

**Aucun module certifié n'est modifié** : A, C, D, G abstrait, `Core`, `Vendor`, et les modules
`Analysis` existants. Le script `scripts/AuditAnnexG.lean` et son audit sont inchangés.

## 2. Énoncés principaux (exacts)

```lean
-- IWS.AnnexG.ScalarInstance
theorem exists_isIntegralCurveOn_field (p : ScalarParams) (hlam : 0 ≤ p.lam) (z : ℝ³)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ γ : ℝ → ℝ³, γ a = z ∧ IsIntegralCurveOn γ (fun _ => field p) (Icc a b)

theorem exists_isIntegralCurveOn_field_Icc_zero (p : ScalarParams) (hlam : 0 ≤ p.lam) (z : ℝ³)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ γ : ℝ → ℝ³, γ 0 = z ∧ IsIntegralCurveOn γ (fun _ => field p) (Icc 0 T)

theorem existsUnique_isIntegralCurveOn_field (p : ScalarParams) (hlam : 0 ≤ p.lam) (z : ℝ³)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ γ : ℝ → ℝ³, γ a = z ∧ IsIntegralCurveOn γ (fun _ => field p) (Icc a b) ∧
      ∀ γ' : ℝ → ℝ³, γ' a = z → IsIntegralCurveOn γ' (fun _ => field p) (Icc a b) →
        EqOn γ' γ (Icc a b)

theorem isIntegralCurveOn_field_Icc_self (p : ScalarParams) (γ : ℝ → ℝ³) (a : ℝ) :
    IsIntegralCurveOn γ (fun _ => field p) (Icc a a)

theorem norm_le_aprioriBound (p : ScalarParams) (hlam : 0 ≤ p.lam) {ρ : ℝ³ → ℝ³}
    (hρ : ∀ z i, |ρ z i| ≤ |z i|) {γ : ℝ → ℝ³} {a b : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ z => field p (ρ z)) (Icc a b)) :
    ∀ t ∈ Icc a b, ‖γ t‖ ≤ aprioriBound p ‖γ a‖ (b - a)

theorem norm_le_aprioriBound_field (p : ScalarParams) (hlam : 0 ≤ p.lam) {γ : ℝ → ℝ³}
    {a b : ℝ} (hγ : IsIntegralCurveOn γ (fun _ => field p) (Icc a b)) :
    ∀ t ∈ Icc a b, ‖γ t‖ ≤ aprioriBound p ‖γ a‖ (b - a)
```

Les bornes sont explicites :
```lean
thetaBound p δ T   := gronwallBound δ (|β| + 1) (|α| + |u|) T
aprioriBound p δ T := gronwallBound δ (3 + |γ₀| + |γ₁|·|c|·thetaBound p δ T + |β|) (|α| + |u| + |ζ|) T
```

**Hypothèses.**
- La seule hypothèse est `0 ≤ p.lam`, explicite.
- Aucune hypothèse de signe ni de taille sur `γ₀, γ₁, α, β, ζ, c` ou sur le forçage constant `u`
  (champ de `p`).
- Aucune restriction de domaine : tout état initial de `ℝ³` est admis.
- **Aucune hypothèse d'existence** ne subsiste : l'existence est démontrée.

Le forçage constant d'un épisode `act g T` correspond à `p` remplacé par `{p with u := g * w}`.
Les énoncés s'appliquent tels quels, car le champ `lam` de ce `p` modifié est inchangé.

## 3. Lemmes génériques (`IWS.Analysis`)

| Déclaration | Énoncé | Hypothèses |
|---|---|---|
| `isIntegralCurveOn_Icc_self` | toute courbe est une courbe intégrale sur `Icc a a` | aucune |
| `exists_isIntegralCurveOn_Icc_of_lipschitzWith` | `∃ γ, γ a = x ∧ IsIntegralCurveOn γ (fun _ => f) (Icc a b)` | `LipschitzWith K f`, `∀ x, ‖f x‖ ≤ L`, `a ≤ b`, `[CompleteSpace E]` |
| `exists_lipschitzWith_comp_of_locallyLipschitz` | `∃ K L, LipschitzWith K (f ∘ ρ) ∧ ∀ x, ‖f (ρ x)‖ ≤ L` | `LocallyLipschitz f`, `LipschitzWith 1 ρ`, `∀ x, ‖ρ x‖ ≤ R`, `[ProperSpace E]` |
| `gronwallBound_mono`, `gronwallBound_nonneg` | croissance et positivité en temps | `0 < K`, `0 ≤ δ`, `0 ≤ ε` (et `0 ≤ x`) |
| `norm_le_of_hasDerivWithinAt_Icc` | Grönwall uniforme `‖f t‖ ≤ gronwallBound δ K ε (b − a)` sur `[a, b]` | dérivées **dans `Icc a b`**, `‖f a‖ ≤ δ`, `‖f' t‖ ≤ K‖f t‖ + ε`, `0 < K`, `0 ≤ δ, ε` |
| `clampR`, `abs_clampR_le_abs`, `abs_clampR_le`, `clampR_eq_self`, `abs_clampR_sub_le` | rabot scalaire `max (−R) (min R t)` : réduit `|t|`, borné par `R`, identité si `|t| ≤ R`, 1-lipschitzien | `0 ≤ R` pour les deux premiers |
| `coordClamp`, `coordClamp_apply`, `abs_coordClamp_apply_le`, `coordClamp_eq_self`, `norm_coordClamp_le`, `lipschitzWith_coordClamp` | rabot coordonnée par coordonnée sur `EuclideanSpace ℝ ι` : réduit chaque coordonnée, identité sur le cube, image bornée par `card ι · R`, 1-lipschitzien | `[Fintype ι]` selon le cas ; `0 ≤ R` |
| `norm_le_sum_abs` | `‖z‖ ≤ ∑ i, |z i|` dans `EuclideanSpace ℝ ι` | `[Fintype ι]` |

## 4. Lemmes propres au champ (`IWS.AnnexG.ScalarInstance`)

| Déclaration | Énoncé | Hypothèses |
|---|---|---|
| `mpar_nonneg`, `mpar_le_one` | `0 ≤ mpar λ r ≤ 1` | `0 ≤ λ` |
| `abs_field_two_le` | `|field p w 2| ≤ |β|·|w 2| + (|α| + |u|)` | aucune |
| `norm_field_le` | `‖field p w‖ ≤ (3 + |γ₀| + |γ₁|·|c|·Θ + |β|)·‖z‖ + (|α| + |u| + |ζ|)` | `0 ≤ λ`, `∀ i, |w i| ≤ |z i|`, `|z 2| ≤ Θ` |
| `thetaBound`, `aprioriBound`, `thetaBound_nonneg`, `aprioriBound_nonneg` | bornes explicites et leur positivité | `0 ≤ δ`, `0 ≤ T` |
| `norm_le_aprioriBound`, `norm_le_aprioriBound_field` | § 2 | § 2 |
| `isIntegralCurveOn_field_Icc_self`, `exists_isIntegralCurveOn_field`, `exists_isIntegralCurveOn_field_Icc_zero`, `existsUnique_isIntegralCurveOn_field` | § 2 | § 2 |
| `abs_mul_tanh_le`, `abs_apply_le_norm` (privés) | `|k·tanh x| ≤ |k|` ; `|z i| ≤ ‖z‖` | aucune |

## 5. Démonstration et absence de circularité

1. **Bornes a priori.** Elles sont démontrées pour les courbes intégrales du champ composé
   `z ↦ field p (ρ z)`, pour **toute** `ρ` vérifiant `|ρ z i| ≤ |z i|`.
   - **Contrôle de θ.** La coordonnée 2 de la courbe est dérivable dans `[a, b]` (composition
     avec `EuclideanSpace.proj 2`). Sa dérivée vérifie
     `|θ̇| ≤ |β|·|ρ(z) 2| + |α| + |u| ≤ (|β| + 1)·|θ| + |α| + |u|`. Grönwall donne
     `|θ| ≤ thetaBound`.
   - **Contrôle de `(x, v)`, par l'état complet.** Sachant `|θ| ≤ Θ`, `norm_field_le` donne une
     majoration affine. On utilise `0 ≤ mpar ≤ 1`, `|tanh| ≤ 1` et `‖·‖ ≤ ∑ |·|`. Grönwall donne
     `‖z‖ ≤ aprioriBound`.
   - La constante 3 laisse du jeu : 2 suffirait. Ce choix évite un cas particulier et rend `K`
     strictement positif.
2. **Troncature.**
   - Pour `R = aprioriBound p ‖z‖ (b − a) + 1`, le champ `field p ∘ coordClamp R` est globalement
     lipschitzien et borné (`exists_lipschitzWith_comp_of_locallyLipschitz` et
     `locallyLipschitz_field`).
   - Picard–Lindelöf, appliqué en un seul pas, donne une solution **tronquée** `γ` sur `[a, b]`.
3. **Conclusion.**
   - La borne a priori s'applique **directement** à `γ`, car `coordClamp R` réduit chaque
     coordonnée. Elle donne `‖γ t‖ ≤ R − 1 < R`, donc `|γ t i| < R`, donc
     `coordClamp R (γ t) = γ t`.
   - `γ` est donc une courbe intégrale de `field p`.

**Écart avec la stratégie validée, signalé.**
- La stratégie validée prévoit un **argument de première sortie**. Il est **remplacé** par
  l'application directe de la borne à la solution tronquée.
- Ce remplacement est possible parce que la troncature retenue préserve les inégalités qui
  fondent la borne. La borne est donc la même pour toutes les troncatures `R` et pour le champ
  d'origine.
- La non-circularité est garantie par construction : la borne n'est appliquée qu'à des courbes
  dont on sait déjà qu'elles sont solutions du champ considéré, ici le champ tronqué.
- L'argument est plus court et évite le maniement d'un temps de sortie, c'est-à-dire d'une borne
  supérieure d'un ensemble de temps.
- **Validé.** Le remplacement est retenu comme **choix de démonstration**, couvert par la mention
  « ou tout argument équivalent sans circularité » du § 13.1 du dossier, qui est conservée
  (dossier, § 13.11). Il n'étend pas le périmètre scientifique.

**Distinctions.**
- **Existence locale.** Cas particulier, non énoncé séparément : prendre `b` proche de `a`.
- **Existence sur un intervalle déclaré.** Énoncés du § 2.
- **Existence globale sur `[0, +∞)`.** **Non** énoncée (palier 2). Elle découlera de
  l'existence sur `[0, n]` pour tout `n` et de l'unicité pour recoller. Elle n'est jamais déduite
  de l'unicité seule.
- **Durée nulle.** `a = b` est inclus dans l'énoncé général, et traité explicitement par
  `isIntegralCurveOn_field_Icc_self` : toute courbe convient sur `[a, a]`. Aucune hypothèse
  `0 ≤ λ` n'est requise dans ce cas.
- **Unicité.** Seule **la combinaison** avec l'unicité déjà certifiée
  (`eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz`) est nouvelle, et elle porte sur
  `[a, b]` seulement : la conclusion est `EqOn γ' γ (Icc a b)`. Les courbes sont des fonctions
  `ℝ → ℝ³`, mais aucune égalité de leurs prolongements hors de `[a, b]` n'est affirmée ni
  inférée.
- **Asymptotique.** Aucune hypothèse de convergence ni de stabilité asymptotique.

## 6. Résultats Lean réutilisés

- **Mathlib :**
  - `IsPicardLindelof`, `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀` ;
  - `norm_le_gronwallBound_of_norm_deriv_right_le`, `gronwallBound_of_K_ne_0`,
    `gronwallBound_x0` ;
  - `LocallyLipschitz.locallyLipschitzOn`, `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`,
    `IsCompact.exists_bound_of_continuousOn` ;
  - `Icc_mem_nhdsGE_of_mem`, `hasDerivWithinAt_iff_tendsto_slope` ;
  - `EuclideanSpace.norm_eq`, `EuclideanSpace.dist_eq`, `EuclideanSpace.proj`,
    `PiLp.norm_apply_le` ;
  - `Finset.sum_sq_le_sq_sum_of_nonneg`, `abs_max_sub_max_le_max`, `abs_min_sub_min_le_max`,
    `abs_tanh_lt_one`.
- **Projet (certifiés, non modifiés) :**
  - `IWS.AnnexC.field`, `mpar`, `mpar_den_pos` ;
  - `IWS.AnnexD.locallyLipschitz_field` ;
  - `IWS.Analysis.eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz`.

## 7. Difficultés

- **Mathématiques.** Aucune difficulté non anticipée. La borne a priori fonctionne pour tous les
  paramètres avec `λ ≥ 0`, sans hypothèse de signe. L'hypothèse `λ ≥ 0` sert deux fois : pour
  `mpar ≤ 1`, et pour le caractère localement lipschitzien du champ.
- **Techniques.**
  - Durée nulle : la dérivée dans un singleton s'obtient par la caractérisation par pentes, sur
    un filtre vide.
  - Accès aux coordonnées de `EuclideanSpace` (`WithLp.toLp` / `ofLp`).
  - Réassociation d'un produit pour `gcongr`.
  - Aucune augmentation de `maxHeartbeats` ni de `maxRecDepth`.
- **Remarque.** `Classical.choice` apparaît même dans `clampR`, à travers `max` et `min` sur
  `ℝ`, dont l'ordre n'est pas décidable constructivement. C'est attendu ; aucune indispensabilité
  logique n'est affirmée.

## 8. Compilation et audit

- `lake env lean` sur les deux modules : 0 erreur, 0 avertissement.
- Build **propre** complet (suppression de `.lake/build`, puis `lake build`) : succès, 6674
  tâches (contre 6670 avant P1a), 2 min 02 s. Aucun avertissement propre aux nouveaux fichiers, hors
  « module system ». Les avertissements de dépréciation de `Core/Hybrid` sont antérieurs.
- `scripts/AuditScalarInstance.lean` :
  - 39 constantes, soit 34 déclarations écrites, 2 auxiliaires `_proof_1` et 3 auxiliaires de la
    notation locale `ℝ³` ;
  - 32 objets `theorem` ;
  - aucune déclaration `axiom`, aucun axiome non autorisé, aucun `sorryAx`.
  - Dépendances : `{propext, Classical.choice, Quot.sound}` pour toutes les déclarations écrites ;
    `[propext]` pour les deux `_proof_1` ; `[]` pour les auxiliaires de notation.
- `scripts/AuditAnnexG.lean` (abstrait, non modifié) :
  - totaux **identiques** : 353 constantes = 242 + 111, aucun axiome, couche réponse de 141
    constantes sans dépendance dynamique ;
  - les nouveaux modules sont hors de son périmètre (liste de modules explicite).
- `scripts/AuditAxioms.lean` (global) :
  - 1159 théorèmes, soit 1131 + 28 (les 32 `theorem` moins 2 `_proof_1` et 2 privés, que l'audit
    global exclut comme noms internes) ;
  - axiomes `{propext, Classical.choice, Quot.sound}`, aucun `sorryAx`.
  - Le fichier `audits/AuditAxioms-lean-4.36.0.txt` **n'est pas modifié** : il reste l'audit de
    la certification abstraite. Une section dédiée sera ajoutée en G11b, si elle est validée.
- Tags `annex-g-abstract-certified-v4.36.0` (`874fbc1`) et `annex-d-certified-v4.36.0`
  (`e9fb1a6`) : intacts.
- Jetons interdits (`sorry`, `admit`, `axiom`) dans les nouveaux fichiers : aucun.

## 9. Changements d'hypothèses ou d'énoncés

Aucun. Aucune définition ni aucun énoncé existant n'est modifié. Aucune restriction de domaine
n'est introduite.

## 10. Prochain objectif (P1b, ouvert)

P1b, dans `IWS/AnnexG/ScalarInstance/` :
- l'alphabet `Episode` (`act g T` / `delay T`, `T : ℝ≥0`) et `epParams` ;
- les transitions `Phi`, l'indépendance du témoin `Phi_eq`, `Phi (act 0 T) = Phi (delay T)` et
  `Phi e = id` pour une durée nulle ;
- les chemins canoniques (prolongement constant comme convention de représentation) ;
- l'`ExecModel` à raccord effectif des états ;
- le raccord avec `IsExposure`.

Le palier 2 n'est pas engagé.
