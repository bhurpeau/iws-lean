# Programme H–K — HK2 : formalisation de l'annexe I

**Statut : validé** (message « Programme H–K — Validation de HK2, clôture de I et ouverture de HK3a »).
Branche `annexe-hijk/hk2`, issue de `1126257` (clôture documentaire de H).
Source : `Volume_I/Annexes/IWS_ANNEXE_I.tex` au tag `iws-notations-v1.0`.
Dossier de conception : `docs/HIJK/HK0_conception.md` § 3 (amendé par les arbitrages de HK0).

---

## 1. Résultats démontrés

### 1.1 Cadre, invariance, (A3), `Ω̂` — `IWS/AnnexI/Framework.lean`

| Déclaration | Manuscrit | Hypothèses utilisées |
|---|---|---|
| `IsAlignedInvariant Φ Mal := ∀ e, MapsTo (Φ e) Mal Mal` | (A2), par épisode | — |
| `histMap_mapsTo` | `lem:I-invariance-alignee`, par histoire | (A2) |
| `IsEquivariant σ Φ := ∀ e x, σ (Φ e x) = Φ e (σ x)` | forme structurelle de (A2) | — |
| `mapsTo_fixedPoints_of_equivariant : IsEquivariant σ Φ → IsAlignedInvariant Φ (fixedPoints σ)` | équivariance ⇒ préservation des points fixes | équivariance |
| `histMap_mapsTo_fixedPoints` | invariance par histoire de `Fix σ` | équivariance |
| `A3Resp R 𝔓 ι := ∀ Pr ∈ 𝔓, ∀ z c c', R (ι z c) Pr = R (ι z c') Pr` | (A3) littérale, `eq:annexe-I-inertie`, relative à `𝔓` | — |
| `SummaryAutonomous Φ κ Ψ := ∀ e x, κ (Φ e x) = Ψ e (κ x)`, `histMap_semiconj` | forme structurelle (N1) de (A3) | autonomie |
| `a3Resp_of_autonomous (h) (hι : ∀ z c c', κ (ι z c) = κ (ι z c')) (τ) (𝔓) : A3Resp (terminalResponse Φ (τ ∘ κ)) 𝔓 ι` | pont N1 → N3 | autonomie, `κ ∘ ι` indépendant de `c`, lecture factorisée par `κ` |
| `omegaHat R ι c₀ Pr z := R (ι z c₀) Pr` | `eq:annexe-I-definition-Omega`, référence `c₀` explicite | — |
| `omegaHat_indep : A3Resp R 𝔓 ι → Pr ∈ 𝔓 → omegaHat R ι c₀ Pr = omegaHat R ι c₁ Pr` | indépendance de la référence omise | (A3) |
| `response_eq_omegaHat : R (ι z c) Pr = omegaHat R ι c₀ Pr z` | `eq:annexe-I-proposition` | (A3), forme `ι z c` (A4) ; **ni (A2) ni le lemme d'invariance** |
| `obsEquiv_of_same_summary`, `a3Resp_iff_isSufficientSummary` | raccord avec G9 | (A3) |
| `IsAlignedRegraine Φ g Mal ι ζ ω := ∀ x ∈ Mal, Φ g x = ι (ζ x) (ω x)` | (A4) pour les histoires | — |
| `terminal_history_eq_omegaHat : terminalResponse Φ τ X₀ (A * of g * Pr) = omegaHat … c₀ Pr (ζ (histMap Φ A X₀))` | `prop:I-etat-lent-aligne`, notation `𝒜 · g · 𝒫` | (A2), (A4), (A3), `X₀ ∈ Mal`, `Pr ∈ 𝔓` |
| `omegaHat_unique_on_image : EqOn F G (ζ '' D)` | unicité sur le domaine atteint (PD-I2) | factorisations sur `D` |

La factorisation n'utilise pas (A2). Dans `terminal_history_eq_omegaHat`, (A2) sert uniquement à
maintenir les états atteints dans le domaine de (A4).

### 1.2 Raccord avec H et emboîtement — `IWS/AnnexI/Nesting.lean`

**Raccord.** Les deux annexes utilisent le même espace `Y × P × S × O` et la même réponse `R`.
L'égalité `Ω(s) = Ω̂(0,0,0,s)` n'est pas obtenue par définition. Elle est démontrée sous des
conditions explicites de cohérence :

```lean
theorem omegaH_eq_omegaHat_of_ref (hinj : ∀ s c, ι (j s) c = (y₀, 0, s, κ c))
    (href : κ c₀ = o₀) (Pr) (s) :
    IWS.AnnexH.omegaH R y₀ o₀ Pr s = omegaHat R ι c₀ Pr (j s)

theorem omegaH_eq_omegaHat (hE3 : IWS.AnnexH.E3Resp R 𝔓 y₀)
    (hinj : ∀ s c, ι (j s) c = (y₀, 0, s, κ c)) (o₀ c₀) (hPr : Pr ∈ 𝔓) (s) :
    IWS.AnnexH.omegaH R y₀ o₀ Pr s = omegaHat R ι c₀ Pr (j s)
```

Les conditions de cohérence sont :
- **injections** : `j : S → Z` et `κ : C → O`, liés par `hinj` ;
- **références** : soit `κ c₀ = o₀`, soit (E3) de H sur `𝔓` ;
- **lectures** : la même réponse `R` dans les deux annexes.

**Emboîtement** (`cor:I-emboitement-resumes`) :
- `factor_of_section` : coordonnées exactement éteintes, sous une section `e (π z) = z` sur `D` ;
- `isSufficientSummary_of_inert` : coordonnées comportementalement inertes. Sous (A3), `π ∘ z` est
  un résumé suffisant au sens de G9 ;
- `factor_trans` : composition des factorisations (chaîne `(p,χ,θ,s) → (θ,s) → s`).

### 1.3 Frontière, bascules, frontière relative — `IWS/AnnexI/Switches.lean`

- `historic_family_eqOn`. Pour une famille d'états initiaux alignés `X : α → 𝔛` et des histoires
  `𝒜 : α → FreeMonoid E`, la réponse à `𝒜 a · g · 𝒫` est `Ω̂ ∘ H` sur `I`, avec
  `H a = ζ (histMap Φ (𝒜 a) (X a))`. Hypothèses : (A2), (A4), (A3).
- **I6(a)** :
  ```lean
  theorem switch_mem_Sigma (hf : EqOn f (Ωh ∘ H) I) (hH : ContinuousWithinAt H I a)
      (h : IsSwitch I f a) : H a ∈ frontier (Ωh ⁻¹' {true})
  ```
  `historic_switch_mem_frontier` en est la forme historique.
- **CN-I6a, contre-exemple** : `switch_not_mem_frontier_of_discontinuous` (voir § 3).
- **I6(b)** :
  ```lean
  theorem exists_mem_frontier_of_ne
      (hloc : ∀ z ∉ Sig, ∀ᶠ w in 𝓝[Sigᶜ] z, Ωh w = Ωh z)
      (hS : IsPreconnected S) (hH : ContinuousOn H S) (ha : a ∈ S) (hb : b ∈ S)
      (hne : Ωh (H a) ≠ Ωh (H b)) : ∃ t ∈ S, H t ∈ Sig
  ```
  Les hypothèses conservées sont :
  - continuité de `H` sur le domaine ;
  - préconnexité du domaine ;
  - constance locale hors d'une frontière déclarée `Sig`.

  Spécialisations :
  - `eventually_eq_of_not_mem_frontier` : pour `Sig = ∂_Z A`, la constance locale est
    **automatique** ;
  - `exists_mem_Sigma_of_ne` : I6(b) avec `Sig = Σ` ;
  - `path_meets_Sigma` : I6(b) le long d'un chemin `[0,1] → Z`.
- **Frontière relative** :
  ```lean
  theorem frontier_preimage_val_eq_iff (D A : Set Z) :
      frontier ((↑) ⁻¹' A : Set D) = (↑) ⁻¹' frontier A ↔
        ∀ z : D, (z : Z) ∈ frontier A →
          z ∈ closure ((↑) ⁻¹' A : Set D) ∧ z ∈ closure ((↑) ⁻¹' Aᶜ : Set D)
  ```
  C'est une condition **nécessaire et suffisante** : l'accessibilité bilatérale relative. Pour la
  section éteinte, `frontier_restriction_eq_of_twoSided` en donne la forme
  `∂A^ext = Σ ∩ Z_ext`. On conserve :
  - l'inclusion générale ;
  - l'égalité sur un ouvert ;
  - la tangence (HK1a).

  Aucune transversalité différentielle n'est introduite.

### 1.4 Activité et ablation — `IWS/AnnexI/Activity.lean`

Le cadre est générique : `π : Z → Z'` oublie la coordonnée testée, `abl : Z → Z` est l'ablation
déclarée, avec `π (abl z) = π z`.

| Déclaration | Contenu |
|---|---|
| `IsActivePoint Ωh abl z := Ωh z ≠ Ωh (abl z)` | activité ponctuelle |
| `IsActiveGlobal Ωh π D := ∃ z ∈ D, ∃ z' ∈ D, π z = π z' ∧ Ωh z ≠ Ωh z'` | activité globale sur `D` |
| `IsActiveLocalLit Ωh π z := ∃ U ∈ 𝓝 z, ¬ ∃ F, ∀ w ∈ U, Ωh w = F (π w)` | locale, formulation 1 (littérale) |
| `IsActiveLocal Ωh π z := ∀ U ∈ 𝓝 z, IsActiveGlobal Ωh π U` | locale, formulation 2 (**retenue**) |
| `not_isActiveGlobal_iff_factor [Nonempty 𝒴]` | inactivité globale ⇔ factorisation, codomaine `Z'` |
| `not_isActiveGlobal_iff_factor_image` | même équivalence sur l'image `π '' D`, sans hypothèse |
| `not_factor_of_isActiveGlobal` | une paire séparatrice interdit la factorisation |
| `IsActivePoint.isActiveGlobal`, `not_factor_of_ablation` | ablation dans `D` ⇒ activité globale et non-factorisation |
| `IsActiveGlobal.mono`, `IsActiveLocal.isActiveGlobal` | monotonie ; locale ⇒ globale sur tout voisinage |
| `IsActiveLocal.isActiveLocalLit`, `isActiveLocalLit_iff` | formulation 2 ⇒ 1 ; la formulation 1 équivaut à l'activité globale sur `Z` |
| `activeLocalLit_not_activeLocal` | 1 ⇏ 2 (CN-I-act) |
| `activeLocal_not_activePoint` | locale sans activité ponctuelle (ablation au point fixe) |

### 1.5 Jouets — `IWS/AnnexI/Toy.lean`

Les jouets ne disent rien du modèle canonique.

**Modèle positif non dégénéré.** L'état est `(y, a, b, s, c) ∈ ℝ⁵`. Les épisodes sont
`drive u`, `relax` et `regr`. La symétrie `σ` échange `a` et `b`, `Mal = Fix σ`, la lecture est
`𝟏[1 ≤ s + a]` et `ι (p, s) c = (0, p, p, s, c)`.
- **(A2) structurelle** : `toy_equivariant`, `toy_alignedInvariant`.
- **(A3) structurelle sur toute classe** : `toy_autonomous`, `toy_A3`. Le résumé autonome
  `κ = (y, a, b, s)` oublie `c`.
- **(A4)** : `toy_regraine`.
- **Plusieurs réponses** : `toy_omegaHat_relax`, avec `Ω̂ = 𝟏[1 ≤ s + p/2]`, et
  `toy_omegaHat_values`.
- **Réduction effective** `ℝ⁵ → ℝ²` : les deux coordonnées restantes sont actives
  (`toy_both_coordinates_matter`).
- **Indépendance observationnelle vis-à-vis de `c`**, bien que `c` diffère :
  - `toy_omitted_differs_same_response` ;
  - `toy_history_indep` : pour toute histoire `𝒜` et toute sonde, les états initiaux `c = 0` et
    `c = 7` donnent la même réponse, égale à `Ω̂ (ζ (Φ_𝒜 X))`.

**Contre-exemple d'invariance sans suffisance** (conservé) : `toyBad_equivariant`,
`toyBad_alignedInvariant`, `toyBad_not_A3`. La variable omise est couplée aux canaux. (A2) est
préservée, mais (A3) échoue pour la sonde `drive 0`.

---

## 2. Fichiers créés ou modifiés

| Fichier | Nature |
|---|---|
| `IWS/AnnexI/Framework.lean` | créé (17 déclarations écrites) |
| `IWS/AnnexI/Nesting.lean` | créé (5) |
| `IWS/AnnexI/Switches.lean` | créé (10) |
| `IWS/AnnexI/Activity.lean` | créé (17) |
| `IWS/AnnexI/Toy.lean` | créé (28, structure et inductif compris) |
| `IWS.lean` | 5 imports ajoutés après ceux de `IWS.AnnexH` |
| `scripts/AuditHK2.lean` | créé (copie d'`AuditHK1b.lean`, liste de modules adaptée) |
| `docs/HIJK/HK2_rapport.md` | ce rapport |

Aucun module de G, de HK1a (`IWS/Analysis/*`) ou de H n'a été modifié. Aucune copie du
manuscrit ni `tex/` n'a été touchée. La modification locale préexistante de `lakefile.toml` reste
hors périmètre.

## 3. Changements d'hypothèses ou d'énoncés et divergences du manuscrit

**CN-I6a (correction nécessaire), `cor:I-localisation-bascules` (a).** Le manuscrit énonce
l'inclusion des bascules dans `H⁻¹(Σ)` « sous les hypothèses de la Proposition », sans
continuité de `H`. Cette affirmation est **fausse** sans continuité.
`switch_not_mem_frontier_of_discontinuous` le montre : avec `Ω̂ = 𝟏_{[0,∞)}` et `H` sautant de
`−1` à `1`, il y a une bascule en `0` alors que `H 0 = 1 ∉ Σ = {0}`.

La forme démontrée ajoute la continuité de `H` en `a`, relativement à `I`. La démonstration du
manuscrit (« tant que `H(a)` demeure dans une composante… ») utilise implicitement cette
continuité. Correction proposée : ajouter « si `H` est continue (relativement à `I`) au point
considéré » dans (a).

**CN-I-act (correction définitionnelle nécessaire ; qualifiée PD-I-act à la soumission), activité locale.** Les deux formulations reliées par
« Équivalemment » ne sont pas équivalentes :
- la formulation 1 (« il existe un voisinage `U ∋ z` sans factorisation ») est monotone en `U`.
  Comme `Z` est un voisinage de `z`, elle équivaut à l'activité globale sur `Z` et ne dépend pas
  de `z` (`isActiveLocalLit_iff`) ;
- la formulation 2 l'implique strictement (`activeLocalLit_not_activeLocal`, avec
  `Ωh(x,y) = 𝟏[1 ≤ x]` en `(0,0)`).

HK2 retient la formulation 2 comme définition. Correction proposée : remplacer la première phrase
par « s'il n'existe aucun voisinage de `z` sur lequel la carte se factorise », ce qui équivaut à
la formulation 2, ou supprimer « Équivalemment ».

**Précisions et renforcements (non correctifs)** :
- **I6(b)** : pour `Σ = ∂_Z A` tel que défini en `eq:annexe-I-Sigma`, l'hypothèse de constance
  locale est **automatiquement satisfaite**. La seule hypothèse effective est la continuité de `H`
  sur un domaine préconnexe. La version à frontière déclarée `Sig` quelconque est conservée.
- **PR-I3** : l'accessibilité bilatérale relative, proposée en HK0 comme condition suffisante, est
  en fait **nécessaire et suffisante** pour `∂_{Z_ext}(A ∩ Z_ext) = Σ ∩ Z_ext`.
- **PR-I1** : confirmé dans les signatures. La factorisation n'utilise ni (A2) ni le lemme
  d'invariance.
- **PD-I2** : confirmé. L'unicité ne vaut que sur l'image `ζ '' D` (image ≠ codomaine).
- **Distinctions maintenues** :
  - (A3) structurelle n'est ni nécessaire ni équivalente à (A3) littérale ; seul le sens
    structurel ⇒ littéral est démontré ;
  - invariance alignée ≠ suffisance observationnelle (`toyBad_*`).

Aucune définition ni aucun énoncé existant n'a été modifié.

## 4. Écarts par rapport à HK0

| HK0 | HK2 | Motif |
|---|---|---|
| `mapsTo_fixedPoints (h : ∀ x, σ (f x) = f (σ x))` par transition | `mapsTo_fixedPoints_of_equivariant : IsEquivariant σ Φ → IsAlignedInvariant Φ (fixedPoints σ)` | énoncé au niveau de la famille `Φ` |
| `factor_unique_on_range` | `omegaHat_unique_on_image`, via `factor_eqOn_image` de HK1a | réutilisation |
| I5 via `IsSufficientSummary.of_comp` | `isSufficientSummary_of_inert`, `factor_of_section`, `factor_trans` (preuves directes) | séparation « éteintes / inertes » demandée par le manuscrit |
| I6(a) sans mention de la continuité | continuité exigée, avec contre-exemple | **CN-I6a, nouveau** |
| I6(b) sur un intervalle, `IsLocallyConstant` | domaine préconnexe quelconque, constance locale relative à `Z ∖ Sig` | généralisation légitime ; `IsLocallyConstant` n'est pas utilisé |
| PR-I3 : condition suffisante | caractérisation exacte | renforcement |
| Activité : non détaillée | trois niveaux, deux formulations locales | **CN-I-act, nouveau** |
| `phiSwap` (prototype) | `toyBad_*`, sur le même espace que le modèle positif | jouet unique, contraste direct |

## 5. Obligations d'instanciation (inchangées dans leur principe)

- **OI-I1** : vérifier (A3) pour le modèle canonique, sur une classe de sondes déclarée. La voie
  structurelle (`a3Resp_of_autonomous`) est une condition suffisante, non nécessaire.
- **OI-I2** : passer du flot continu et des événements à l'équivariance des transitions
  (`IsEquivariant`).
- **Raccord H–I** : exhiber `j`, `κ` et vérifier `hinj`, ainsi que soit `κ c₀ = o₀`, soit (E3).
- **I6** :
  - continuité de la carte historique `H` (relative au domaine des paramètres) ;
  - préconnexité du domaine pour (b).
- **Frontière relative** : accessibilité bilatérale sur `Z_ext`.
- OI-H1..H4 et OI-G restent ouvertes. Aucune caractérisation globale de `Ω` ou de la frontière sur
  `Λ` n'est déduite.

## 6. Compilation et audits

| Contrôle | Résultat |
|---|---|
| `lake env lean` sur les 5 modules | sans erreur ni avertissement |
| `lake build` intégral | succès (6718 jobs) |
| `scripts/AuditHK2.lean` | 130 constantes : 75 théorèmes, 47 définitions, 8 autres (constructeurs et récurseurs) ; axiomes ⊆ {propext, Classical.choice, Quot.sound} ; aucun `sorryAx` |
| `scripts/AuditAxioms.lean` (global) | **1480** théorèmes IWS (1405 + 75) ; axiomes `[Quot.sound, Classical.choice, propext]` ; `sorryAx` : aucun |
| Non-régression HK1a | 28 constantes (25 théorèmes, 3 définitions), inchangé |
| Non-régression HK1b | 99 constantes (60 théorèmes, 33 définitions), inchangé |

Avertissements de build introduits : les deux imports Mathlib d'`Activity.lean` signalent le
« module system ». Ce même avertissement apparaît déjà dans l'ensemble du projet (562
occurrences) et n'est pas spécifique à HK2.

**Comptes** :
- HK2 : 77 déclarations écrites, 130 constantes auditées ;
- cumul HK provisoire : 86 + 77 = **163** déclarations écrites, 127 + 130 = **257** constantes.

## 7. Difficultés

- **Mathématiques** :
  - CN-I6a : la continuité manque dans le manuscrit ;
  - CN-I-act : la formulation 1 de l'activité locale n'est pas locale.

  Les deux sont résolues par une forme corrigée et un contre-exemple.
- **Techniques** (résolues) :
  - l'import `Mathlib.Dynamics.FixedPoints.Defs` est nécessaire pour `Function.fixedPoints` ;
  - `Mathlib.Data.Real.Basic` est déprécié au profit de `Mathlib.Basic.Real.Basic` ;
  - des instances `Decidable` différentes après `simp` ont été fermées par `congr`.
- **Restantes** : aucune.

## 8. Prochain objectif

Après validation :
1. commit et push de HK2 (hors `lakefile.toml`) ;
2. clôture documentaire de I (identifiants, comptes, report de CN-I6a et CN-I-act dans
   `HK0_propositions.md`) ;
3. ouverture de HK3 (annexe J) sur autorisation.

## 9. Arbitrages de validation

- **Validation** des cinq modules, des 77 déclarations écrites et des résultats rapportés ; aucune
  modification de preuve demandée.
- **CN-I6a** validée comme correction scientifique nécessaire ; contre-exemple discontinu conservé.
  Pour la localisation ponctuelle, la continuité **relative au point considéré** suffit ; aucune
  hypothèse de continuité globale n'est propagée aux résultats qui ne l'exigent pas.
- **PD-I-act requalifiée en CN-I-act** (correction définitionnelle nécessaire) : la seconde
  définition est retenue. Seule modification consécutive : les deux docstrings d'`Activity.lean`
  qui portaient l'étiquette « PD-I-act » portent désormais « CN-I-act » (commentaires seulement ;
  énoncés et preuves inchangés ; module recompilé). La première définition, avec un voisinage
  quelconque, revient à l'activité globale (`isActiveLocalLit_iff`). **Lien avec la
  factorisation**, conséquence directe sans déclaration nouvelle : par définition,
  `¬ IsActiveLocal Ωh π z ↔ ∃ U ∈ 𝓝 z, ¬ IsActiveGlobal Ωh π U`, et
  `not_isActiveGlobal_iff_factor_image` transforme le membre de droite en l'existence d'un
  voisinage `U` sur lequel la réponse se factorise par l'image `π '' U`.
- **Frontières relatives** : l'accessibilité des **deux régions de réponse** est nécessaire et
  suffisante ; elle est distincte de l'accessibilité des **deux signes stricts** (CN-J4 (3), plus
  forte) et n'est pas qualifiée de transversalité différentielle.
- Indépendance logique entre invariance alignée et suffisance observationnelle préservée ;
  obligations d'instanciation maintenues ouvertes ; aucune vérification du modèle canonique
  revendiquée.
