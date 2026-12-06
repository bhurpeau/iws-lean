# Annexe E — E3a.1 : matrice fondamentale et composition impulsive

## Cadre

- **Date** : 6 décembre 2026.
- **Branche** : `annexe-e/e3a1`, issue de `annexe-e/e2c` = `f757f3c` (E2c validé, poussé), dans
  l'arbre de travail séparé `iws-lean-e0`.
- **Statut** : **validé** (voir § 11), y compris l'écart CIRC du § 6.1, accepté explicitement.
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_E.tex`, tag `iws-notations-v1.0`,
  `annexe-r2-dynamique-lineaire` (l. 1140–1254 : `Φ_g`, `R_V`, `𝓜_g = R_V Φ_g(Δ)`). E3a.1 ne
  formalise que les **outils génériques** ; l'instanciation `A_g`, `R_V` relève de E3b.
- **Dossier de référence** : E0 amendé, § 6 (ligne E3a.1) et § 7, risque 1 (corrigé à
  l'arbitrage) ; ligne 128 de la table des réutilisations (`ODEExistence`).

**Fichiers créés ou modifiés (non commités).**

| Fichier | Nature |
|---|---|
| `IWS/Analysis/LinearImpulsive.lean` | **Créé** (447 lignes) : 6 définitions, 29 théorèmes, 3 lemmes privés |
| `IWS.lean` | **Modifié** : une ligne, `import IWS.Analysis.LinearImpulsive` |
| `scripts/AuditE3a1.lean` | **Créé** : audit ciblé, sur le modèle de `AuditE2c.lean` |
| `audits/AuditE3a1-lean-4.36.0.txt` | **Créé** : archive de l'audit ciblé |
| `docs/AnnexE/E3a1_rapport.md` | **Créé** : le présent rapport |

**Préservés.** Aucun manuscrit, module certifié, script historique, copie `tex/`, tag ni
dépendance n'est modifié. Dans l'arbre principal, `README.md` (CD0) et `lakefile.toml` sont
intacts.

**Dépendances.** `IWS.Analysis.ODEExistence` (G10a, certifié, réutilisé sans modification :
`clampR` et ses quatre lemmes, `norm_le_of_hasDerivWithinAt_Icc`), Mathlib
(`IsPicardLindelof`, `gronwallBound`, calcul fondamental, `Matrix.det_fin_two`,
`Matrix.trace_fin_two`). Rien de l'annexe E n'est importé : le module est indépendant de E2,
conformément à E0.

## 1. Hypothèses

- `A : ℝ → Matrix n n ℝ`, `n` fini (`[Fintype n]`, `[DecidableEq n]` pour `Φ`).
- **Seule hypothèse sur `A`** : `hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)`.
  Aucune lipschitzianité en temps, aucune continuité hors de `[0, Δ]`.
- `hΔ : 0 ≤ Δ` pour l'existence et tout ce qui en dépend (`Δ > 0` n'est jamais requis).
- Liouville et les énoncés sur `det` : `n = Fin 2`. Tout le reste est en dimension finie
  quelconque : la généralisation ne coûte rien (norme sup sur `n → ℝ`), et la dimension deux
  n'apporterait aucune simplification à l'existence.
- `R : Matrix n n ℝ` quelconque : **jamais supposée inversible**.

## 2. Méthode de construction de la matrice fondamentale

**Voie retenue : Picard–Lindelöf de Mathlib sur toute la période, avec troncature de l'état
seulement.** Elle n'utilise que la continuité de `A`, et elle n'est aucune des deux voies de
E0 § 7 telles qu'énoncées :

- elle n'autonomise pas le temps (pas de champ `(s, Φ) ↦ (1, …)`), donc **aucune hypothèse
  lipschitzienne en temps** : la correction de E0 (la continuité de `A` n'entraîne pas la
  lipschitzianité du champ autonomisé) est respectée ;
- elle n'utilise pas la théorie de Carathéodory vendorisée (`Vendor/Caratheodory/Global`), dont
  l'existence globale exige elle-même une existence locale sur des intervalles croissants et un
  recollement : le coût en aurait été nettement plus élevé.

Étapes (`exists_isLinSol`) :

1. **Borne des coefficients** (`exists_coeff_bound`) : `|A(t)ᵢⱼ| ≤ K` sur `[0, Δ]`, par
   compacité. Donc `‖A(t) v‖ ≤ (card n) K ‖v‖` (`norm_mulVec_le`) ; on pose `M = (card n) K + 1`.
2. **Troncature en l'état** `trunc R` (rabot coordonnée par coordonnée `clampR` de G10a) : elle
   est 1-lipschitzienne, bornée par `R`, n'augmente pas la norme, et vaut l'identité sur la boule
   de rayon `R`. Le champ `g(t, x) = A(t) · trunc_R(x)` est, sur `[0, Δ]` : continu en `t` pour
   chaque `x` (continuité de `A`), `M`-lipschitzien en `x` uniformément en `t`, et borné par `MR`.
3. **Picard–Lindelöf global sur `[0, Δ]`.** Ces trois propriétés donnent
   `IsPicardLindelof g 0 x₀ (a := MRΔ) (r := 0) (L := MR) (K := M)` : la condition de durée
   `L · Δ ≤ a − r` est satisfaite **par le choix du rayon de boule** `a = MRΔ`, ce qui est
   possible parce que `g` est globalement bornée. On obtient une solution sur **toute** la période
   en une seule application : **le passage du local au global est porté par la troncature**, sans
   recollement.
4. **Grönwall** (`norm_le_of_hasDerivWithinAt_Icc`, G10a) : `‖ẋ‖ ≤ M ‖trunc x‖ ≤ M ‖x‖`, donc
   `‖x(t)‖ ≤ ‖x₀‖ e^{MΔ}`. Avec `R = ‖x₀‖ e^{MΔ}`, la troncature est inactive sur toute la
   trajectoire : `x` résout `ẋ = A(t) x` sur `[0, Δ]`.
5. **Unicité** (`isLinSol_unique`) : Grönwall appliqué à la différence de deux solutions,
   d'écart initial nul.

**Pas de présupposé.** `linSol` est défini par choix sur la proposition d'existence, avec une
valeur par défaut en cas d'absence ; `linSol_spec` établit, sous `hA`, qu'il s'agit bien de la
solution. `fundamental A Δ t` est la matrice dont la colonne `j` est `linSol A Δ eⱼ t`. Aucune
propriété de `Φ` n'est supposée : toutes sont démontrées.

## 3. Formule de Liouville

- `hasDerivWithinAt_det_fin_two` (brique du prototype E0, généralisée aux dérivées relatives à un
  ensemble) : si `Φ' = BΦ` coefficient par coefficient, `(det Φ)' = tr B · det Φ`. Calcul direct
  sur `det_fin_two` ; **aucune inversibilité**.
- `det_fundamental` : `det Φ(t) = exp ∫₀ᵗ tr A(s) ds` pour `t ∈ [0, Δ]`. Preuve **sans
  inversibilité préalable** : `G(t) = det Φ(t) · e^{−F(t)}` a une dérivée nulle sur `[0, Δ]`, donc
  `G ≡ G(0) = 1` (`constant_of_has_deriv_right_zero`). Pour dériver `F(t) = ∫₀ᵗ tr A`, on prolonge
  `tr A` continûment à `ℝ` par `tr A ∘ projIcc 0 Δ` (égal à `tr A` sur `[0, Δ]`), ce qui évite de
  supposer `A` continue hors de la période ; les intégrales coïncident sur `[0, t] ⊂ [0, Δ]`.
- `det_fundamental_pos`, `isUnit_fundamental` : `det Φ(t) > 0`, et le propagateur continu est
  inversible sur toute la période.
- **Distinction** : `det_monodromy`, `det_monodromy_ne_zero_iff` montrent que
  `det M = det R · exp ∫₀^Δ tr A`, donc que `M` est inversible **si et seulement si** `R` l'est.
  L'inversibilité de `Φ(t)` est toujours acquise ; celle de la monodromie ne l'est pas (reset
  singulier).

## 4. Conventions impulsives

- **Ordre de composition, post-saut vers post-saut.** Depuis l'état post-saut `z(nΔ⁺)`, le flot
  donne l'état pré-saut `z((n+1)Δ⁻) = Φ(Δ) z(nΔ⁺)`, puis le reset donne
  `z((n+1)Δ⁺) = R Φ(Δ) z(nΔ⁺)`. D'où `M = R Φ(Δ)` (`monodromy`) : d'abord le flot, puis le saut.
- **Temps local.** Sur la période `n`, au temps local `s ∈ [0, Δ]`, l'état est
  `segment n s = Φ(s) Mⁿ z₀`, c'est-à-dire `z(nΔ + s)` pour `s ∈ (0, Δ)`. Le coefficient `A` est
  le même sur chaque période, en temps local.
- **Frontières.** `segment n 0 = Mⁿ z₀` est l'état **post-saut** `z(nΔ⁺)` (`segment_zero`) ;
  `segment n Δ = Φ(Δ) Mⁿ z₀` est l'état **pré-saut** `z((n+1)Δ⁻)` (`segment_period`) ; le saut
  `R · segment n Δ = segment (n+1) 0` (`jump_segment`).
- **Récurrence** (`postState_succ`) : `Mⁿ⁺¹ z₀ = M (Mⁿ z₀)`, donc `z(nΔ⁺) = Mⁿ z₀`.
- **Caractérisation** (`eq_segment_of_jumps`) : toute suite de solutions `x_k` sur la période,
  avec `x₀(0) = z₀` et `x_{k+1}(0) = R x_k(Δ)`, vérifie `x_k(s) = Φ(s) Mᵏ z₀` sur `[0, Δ]`.
  Aucune inversibilité de `R`. Aucune théorie générale des exécutions hybrides : seule cette
  description par segments est formalisée.
- **Borne uniforme** (`norm_segment_le`) : `‖Φ(s) Mᵏ z₀‖ ≤ C ‖Mᵏ z₀‖`, avec `C = e^{MΔ}`
  indépendant de `k` et de `s ∈ [0, Δ]`.

## 5. Résultats

| Théorème | Énoncé | Hypothèses |
|---|---|---|
| `norm_mulVec_le` | `‖B v‖ ≤ (card n) K ‖v‖` | `0 ≤ K`, `|Bᵢⱼ| ≤ K` |
| `exists_coeff_bound` | `∃ K ≥ 0, |A(t)ᵢⱼ| ≤ K` sur `[0, Δ]` | `hA` (`n` fini) |
| `norm_trunc_sub_le`, `norm_trunc_le_norm`, `norm_trunc_le`, `trunc_eq_self` | propriétés de la troncature | `0 ≤ R` (selon) |
| `exists_isLinSol` | existence sur `[0, Δ]` | `0 ≤ Δ`, `hA` |
| `isLinSol_unique` | unicité sur `[0, Δ]` | `hA` |
| `linSol_spec` | `linSol` est la solution issue de `x₀` | `0 ≤ Δ`, `hA` |
| `fundamental_zero` | `Φ(0) = I` | `0 ≤ Δ`, `hA` |
| `hasDerivWithinAt_fundamental` | `Φ' = AΦ` sur `[0, Δ]` | idem |
| `continuousOn_fundamental` | coefficients de `Φ` continus sur `[0, Δ]` | idem |
| `fundamental_unique` | toute `Ψ` avec `Ψ' = AΨ`, `Ψ(0) = I` vaut `Φ` | idem |
| `isLinSol_fundamental_mulVec` | `t ↦ Φ(t) x₀` est solution | idem |
| `eq_fundamental_mulVec` | toute solution vaut `Φ(t) x(0)` | idem |
| `norm_fundamental_mulVec_le` | `∃ C ≥ 0, ‖Φ(t) x‖ ≤ C ‖x‖` sur `[0, Δ]` | idem |
| `hasDerivWithinAt_det_fin_two` | `(det Φ)' = tr B det Φ` | `Φ' = BΦ` (dimension 2) |
| `det_fundamental` | `det Φ(t) = exp ∫₀ᵗ tr A` | `0 ≤ Δ`, `hA`, `t ∈ [0, Δ]` (dimension 2) |
| `det_fundamental_pos`, `isUnit_fundamental` | `det Φ(t) > 0`, `Φ(t)` inversible | idem |
| `det_monodromy` | `det M = det R · exp ∫₀^Δ tr A` | `0 ≤ Δ`, `hA` (dimension 2) |
| `det_monodromy_ne_zero_iff` | `det M ≠ 0 ↔ det R ≠ 0` | idem |
| `segment_zero`, `segment_period`, `jump_segment` | conventions post-saut, pré-saut, saut | `0 ≤ Δ`, `hA` (sauf `segment_period`) |
| `isLinSol_segment` | chaque segment résout le flot | `0 ≤ Δ`, `hA` |
| `postState_succ` | `Mⁿ⁺¹ z₀ = M (Mⁿ z₀)` | aucune |
| `eq_segment_of_jumps` | caractérisation de l'exécution impulsive | `0 ≤ Δ`, `hA` |
| `norm_segment_le` | borne uniforme du facteur de propagation | `0 ≤ Δ`, `hA` |

**Régularité.** Les coefficients de `Φ` sont continus sur `[0, Δ]` et dérivables relativement à
`[0, Δ]`, de dérivée `AΦ`. La continuité de cette dérivée (produit de fonctions continues sur
`[0, Δ]`) est une observation immédiate, **non énoncée en Lean** ; aucune régularité supérieure
n'est énoncée (elle n'est pas utile à E3b).

## 6. Écarts avec E0 et difficultés

- **Voie de construction différente des deux voies de E0 § 7** (§ 2) : plus économique que la
  voie (i) (Carathéodory) et **sans** l'hypothèse lipschitzienne en temps de la voie (ii). La règle
  de E0 (« les énoncés portent les hypothèses réellement utilisées ») est respectée : seule la
  continuité de `A` sur `[0, Δ]` est supposée.
- **Généralité** : dimension finie quelconque pour l'existence, la propagation et la composition
  impulsive ; dimension deux pour Liouville et `det`, comme prévu.
- **Ajouts** : `det_monodromy`, `det_monodromy_ne_zero_iff` (la distinction demandée entre
  inversibilité du propagateur et de la monodromie), `eq_segment_of_jumps`.
- **Aucune difficulté mathématique.**
- **Difficultés techniques** (résolues) : nom `continuousOn_finsetSum` ; coercitions `ℝ≥0` dans
  `IsPicardLindelof` ; prolongement par `projIcc` pour dériver `∫₀ᵗ tr A` sans supposer `A`
  continue sur `ℝ` ; linter d'hypothèse inutilisée (`[Finite n]` au lieu de `[Fintype n]` pour
  `exists_coeff_bound`) ; placement des `[DecidableEq n]` pour n'inclure l'instance que là où elle
  sert.

### 6.1 Écart nouveau dans un audit historique : à valider

Le rejeu de `AuditScalarCertification` (G11b) présente **une différence nouvelle** dans son
contrôle de non-circularité :

```
- CIRC | modules IWS extérieurs important un module scalaire : []
+ CIRC | modules IWS extérieurs important un module scalaire : [(IWS.Analysis.LinearImpulsive, IWS.Analysis.ODEExistence)]
```

- **Cause** : `LinearImpulsive` importe `IWS.Analysis.ODEExistence`, l'un des douze modules de
  G10a, pour réutiliser `clampR` (et ses lemmes) et le Grönwall `norm_le_of_hasDerivWithinAt_Icc`.
  Cette réutilisation était prévue par E0 (table des réutilisations, ligne 128).
- **Nature** : ce n'est **pas** un cycle d'imports (`ODEExistence` n'importe rien de E). Le
  contrôle constate seulement qu'un module extérieur à G10a dépend désormais d'un module G10a.
  C'est le même type d'écart que l'écart historique `CIRC L→K` de `AuditHKCertification`.
- **Alternative écartée** : recopier `clampR` et le Grönwall sur `[a, b]` dans `LinearImpulsive`
  supprimerait l'écart, mais au prix d'une duplication de démonstrations existantes, que
  CLAUDE.md (§ 3) proscrit pour contourner un problème d'interface.
- **Aucun module certifié ni script historique n'est modifié**. Le reste de l'inventaire de
  `AuditScalarCertification` est inchangé (même nombre de lignes, même contenu hors ligne CIRC).
- **Décision** : écart **accepté explicitement** à la validation de E3a.1 (voir § 11.2).

## 7. Compilation et audits

- **Vérification rapide** : `lake env lean IWS/Analysis/LinearImpulsive.lean` sans erreur ni
  avertissement.
- **Build intégral** : `lake build` réussi (6774 jobs). Le module ne produit que deux
  avertissements d'import du type habituel (« designed for use with the module system »).
- **Audit ciblé** `scripts/AuditE3a1.lean` → `audits/AuditE3a1-lean-4.36.0.txt` : **39
  constantes**, dont 33 objets `theorem` (29 théorèmes écrits, 3 lemmes `eq_1` pour
  `fundamental`, `monodromy`, `segment`, et 1 lemme engendré `fundamental.congr_simp`) et 6
  définitions. Toutes dépendent exactement de `[Classical.choice, Quot.sound, propext]`. Aucun
  `sorryAx`.
- **Comptes pour E4** : 38 déclarations écrites (6 définitions, 29 théorèmes, 3 lemmes privés) ;
  39 constantes ciblées ; contribution nette au compte global : **+33**.
- **Audit global** (`AuditAxioms`) : **2282 théorèmes**, soit 2249 + 33 ; axiomes
  `[Classical.choice, Quot.sound, propext]` ; aucun `sorryAx`.
- **Rejeu des 30 scripts** :
  - **16 identiques octet pour octet** : `AuditB1`, `AuditB2`, `AuditB3a`, `AuditB3b`, `AuditE1`,
    `AuditE1b`, `AuditE2a`, `AuditE2b`, `AuditE2c`, `AuditHK1a`, `AuditHK1b`, `AuditL1`,
    `AuditL2`, `AuditL3`, `AuditLeanForControl`, et `AuditE3a1` (nouveau) ;
  - **11 identiques en contenu** : `AuditAnnexG`, `AuditBCertification`, `AuditBEquations`,
    `AuditHK2`, `AuditHK3a`, `AuditHK3b`, `AuditHK4`, `AuditHKAttribution`, `AuditHKEquations`,
    `AuditLCertification`, `AuditScalarInstance` ;
  - **3 écarts historiques de B4** : `AuditAxioms` (ligne de synthèse seule), `AuditHKCertification`
    (CIRC L→K, sortie identique octet pour octet au rejeu E2c), `AuditScalarCertification`
    (format CHOICE) ;
  - **1 écart nouveau**, dans `AuditScalarCertification` : la ligne CIRC du § 6.1.

  Les trois premières catégories partitionnent les **30 scripts** (16 + 11 + 3). Les catégories
  d'**écarts** se recouvrent : `AuditScalarCertification` porte à la fois l'écart historique
  CHOICE et l'écart nouveau CIRC ; il n'y a donc pas de 31ᵉ script.

### Cumul provisoire de E

| Jalon | Déclarations écrites | Constantes ciblées | Contribution nette |
|---|---|---|---|
| E1 | 60 | 86 | +59 |
| E1b | 44 | 41 | +36 |
| E2a | 73 | 98 | +65 |
| E2b | 62 | 70 | +55 |
| E2c | 15 | 15 | +15 |
| E3a.1 | 38 | 39 | +33 |
| **Cumul E** | **292** | **349** | **+263** |

## 8. Périmètre

Non engagés : critère de Schur–Jury et décroissance des puissances (E3a.2) ; instanciation de la
monodromie de R2 (E3b) ; saltation du noyau complet ; stabilité non linéaire ; bifurcation ;
franchissement spectral en `g`.

## 9. Signatures exactes

Dans `namespace IWS.Analysis.LinearImpulsive`, `variable {n : Type*} [Fintype n]`, puis
`[DecidableEq n]` à partir de `fundamental`, et `{A : ℝ → Matrix n n ℝ} {Δ : ℝ}` à partir de
`fundamental_zero`.

```lean
theorem norm_mulVec_le {B : Matrix n n ℝ} {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ i j, |B i j| ≤ K)
    (x : n → ℝ) : ‖B *ᵥ x‖ ≤ Fintype.card n * K * ‖x‖

theorem exists_coeff_bound [Finite n] {A : ℝ → Matrix n n ℝ} {Δ : ℝ}
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) :
    ∃ K, 0 ≤ K ∧ ∀ t ∈ Icc 0 Δ, ∀ i j, |A t i j| ≤ K

noncomputable def trunc (R : ℝ) (x : n → ℝ) : n → ℝ

theorem norm_trunc_sub_le (R : ℝ) (x y : n → ℝ) : ‖trunc R x - trunc R y‖ ≤ ‖x - y‖

theorem norm_trunc_le_norm {R : ℝ} (hR : 0 ≤ R) (x : n → ℝ) : ‖trunc R x‖ ≤ ‖x‖

theorem norm_trunc_le {R : ℝ} (hR : 0 ≤ R) (x : n → ℝ) : ‖trunc R x‖ ≤ R

theorem trunc_eq_self {R : ℝ} {x : n → ℝ} (h : ‖x‖ ≤ R) : trunc R x = x

def IsLinSol (A : ℝ → Matrix n n ℝ) (Δ : ℝ) (x : ℝ → n → ℝ) : Prop

theorem exists_isLinSol {A : ℝ → Matrix n n ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) (x₀ : n → ℝ) :
    ∃ x : ℝ → n → ℝ, x 0 = x₀ ∧ IsLinSol A Δ x

theorem isLinSol_unique {A : ℝ → Matrix n n ℝ} {Δ : ℝ}
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) {x y : ℝ → n → ℝ}
    (hx : IsLinSol A Δ x) (hy : IsLinSol A Δ y) (h0 : x 0 = y 0) :
    ∀ t ∈ Icc 0 Δ, x t = y t

noncomputable def linSol (A : ℝ → Matrix n n ℝ) (Δ : ℝ) (x₀ : n → ℝ) : ℝ → n → ℝ

theorem linSol_spec {A : ℝ → Matrix n n ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) (x₀ : n → ℝ) :
    linSol A Δ x₀ 0 = x₀ ∧ IsLinSol A Δ (linSol A Δ x₀)

noncomputable def fundamental (A : ℝ → Matrix n n ℝ) (Δ t : ℝ) : Matrix n n ℝ

theorem fundamental_zero (hΔ : 0 ≤ Δ) (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) :
    fundamental A Δ 0 = 1

theorem hasDerivWithinAt_fundamental (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) {t : ℝ} (ht : t ∈ Icc 0 Δ)
    (i j : n) :
    HasDerivWithinAt (fun s => fundamental A Δ s i j) ((A t * fundamental A Δ t) i j)
      (Icc 0 Δ) t

theorem continuousOn_fundamental (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) (i j : n) :
    ContinuousOn (fun s => fundamental A Δ s i j) (Icc 0 Δ)

theorem isLinSol_fundamental_mulVec (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) (x₀ : n → ℝ) :
    IsLinSol A Δ (fun s => fundamental A Δ s *ᵥ x₀)

theorem eq_fundamental_mulVec (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) {x : ℝ → n → ℝ}
    (hx : IsLinSol A Δ x) : ∀ t ∈ Icc 0 Δ, x t = fundamental A Δ t *ᵥ x 0

theorem fundamental_unique (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) {Ψ : ℝ → Matrix n n ℝ}
    (hΨ : ∀ t ∈ Icc 0 Δ, ∀ i j, HasDerivWithinAt (fun s => Ψ s i j) ((A t * Ψ t) i j)
      (Icc 0 Δ) t) (h0 : Ψ 0 = 1) : ∀ t ∈ Icc 0 Δ, Ψ t = fundamental A Δ t

theorem norm_fundamental_mulVec_le (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 Δ, ∀ x : n → ℝ, ‖fundamental A Δ t *ᵥ x‖ ≤ C * ‖x‖

theorem hasDerivWithinAt_det_fin_two {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun u => Φ u i j) ((B * Φ t) i j) s t) :
    HasDerivWithinAt (fun u => (Φ u).det) (B.trace * (Φ t).det) s t

theorem det_fundamental {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) {t : ℝ} (ht : t ∈ Icc 0 Δ) :
    (fundamental A Δ t).det = Real.exp (∫ s in (0 : ℝ)..t, (A s).trace)

theorem det_fundamental_pos {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) {t : ℝ} (ht : t ∈ Icc 0 Δ) :
    0 < (fundamental A Δ t).det

theorem isUnit_fundamental {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) {t : ℝ} (ht : t ∈ Icc 0 Δ) :
    IsUnit (fundamental A Δ t)

noncomputable def monodromy (A : ℝ → Matrix n n ℝ) (Δ : ℝ) (R : Matrix n n ℝ) : Matrix n n ℝ

theorem det_monodromy {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) (R : Matrix (Fin 2) (Fin 2) ℝ) :
    (monodromy A Δ R).det = R.det * Real.exp (∫ s in (0 : ℝ)..Δ, (A s).trace)

theorem det_monodromy_ne_zero_iff {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) (R : Matrix (Fin 2) (Fin 2) ℝ) :
    (monodromy A Δ R).det ≠ 0 ↔ R.det ≠ 0

noncomputable def segment (A : ℝ → Matrix n n ℝ) (Δ : ℝ) (R : Matrix n n ℝ) (z₀ : n → ℝ)
    (k : ℕ) (s : ℝ) : n → ℝ

theorem segment_zero (hΔ : 0 ≤ Δ) (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ))
    (R : Matrix n n ℝ) (z₀ : n → ℝ) (k : ℕ) :
    segment A Δ R z₀ k 0 = monodromy A Δ R ^ k *ᵥ z₀

theorem segment_period (R : Matrix n n ℝ) (z₀ : n → ℝ) (k : ℕ) :
    segment A Δ R z₀ k Δ = fundamental A Δ Δ *ᵥ (monodromy A Δ R ^ k *ᵥ z₀)

theorem jump_segment (hΔ : 0 ≤ Δ) (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ))
    (R : Matrix n n ℝ) (z₀ : n → ℝ) (k : ℕ) :
    R *ᵥ segment A Δ R z₀ k Δ = segment A Δ R z₀ (k + 1) 0

theorem isLinSol_segment (hΔ : 0 ≤ Δ) (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ))
    (R : Matrix n n ℝ) (z₀ : n → ℝ) (k : ℕ) : IsLinSol A Δ (segment A Δ R z₀ k)

theorem postState_succ (R : Matrix n n ℝ) (z₀ : n → ℝ) (k : ℕ) :
    monodromy A Δ R ^ (k + 1) *ᵥ z₀ = monodromy A Δ R *ᵥ (monodromy A Δ R ^ k *ᵥ z₀)

theorem eq_segment_of_jumps (hΔ : 0 ≤ Δ)
    (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ)) (R : Matrix n n ℝ) (z₀ : n → ℝ)
    {x : ℕ → ℝ → n → ℝ} (hsol : ∀ k, IsLinSol A Δ (x k)) (h0 : x 0 0 = z₀)
    (hjump : ∀ k, x (k + 1) 0 = R *ᵥ x k Δ) :
    ∀ k, ∀ s ∈ Icc 0 Δ, x k s = segment A Δ R z₀ k s

theorem norm_segment_le (hΔ : 0 ≤ Δ) (hA : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 Δ))
    (R : Matrix n n ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (z₀ : n → ℝ) (k : ℕ), ∀ s ∈ Icc 0 Δ,
      ‖segment A Δ R z₀ k s‖ ≤ C * ‖monodromy A Δ R ^ k *ᵥ z₀‖
```

## 10. Prochain objectif

E3a.2 (critère de Schur–Jury en dimension deux, équivalence avec le critère spectral,
comportement des puissances), après validation de E3a.1 et décision sur l'écart du § 6.1.

## 11. Validation

E3a.1 est **validé** sans modification de preuve : `LinearImpulsive.lean`, ce rapport et les
éléments d'audit associés ; les 38 déclarations écrites et les résultats des § 1–5, notamment la
construction non autonome par troncature de l'état seulement, la continuité temporelle de `A`
comme hypothèse suffisante, Picard–Lindelöf sur toute la période, la désactivation de la
troncature par l'estimation a priori, l'existence-unicité en dimension finie quelconque, la
construction et l'unicité de `Φ`, la propagation, la borne uniforme du propagateur, Liouville
intégré en dimension deux sans inversibilité préalable, l'inversibilité du propagateur continu, le
déterminant de la monodromie, le traitement des resets singuliers, les conventions pré/post-saut,
la construction et l'unicité des segments impulsifs.

### 11.1 Comptes retenus (provisoires)

Ceux du § 7 : E3a.1 = 38 / 39 / +33 ; cumul E = 292 / 349 / +263 ; audit global IWS = **2282**
théorèmes. Décompte des rejeux : 30 **scripts** (16 octet + 11 contenu + 3 avec écarts) ; 4
**écarts** (3 historiques + 1 nouveau), portés par ces 3 scripts.

### 11.2 Arbitrage CIRC

L'écart

```
CIRC | modules IWS extérieurs important un module scalaire : [(IWS.Analysis.LinearImpulsive, IWS.Analysis.ODEExistence)]
```

est **accepté explicitement**. Il correspond à la réutilisation d'un module analytique générique
développé pendant G10a. Trois propriétés distinctes ont été vérifiées (script de contrôle hors
dépôt, environnement `import IWS`, sur cette branche) :

1. **Absence de cycle.** La fermeture transitive des imports `IWS.*` de `LinearImpulsive` est
   exactement `[IWS.Analysis.ODEExistence]`, et `ODEExistence` n'importe que Mathlib
   (`ODE.ExistUnique`, `ODE.Basic`, `ODE.Gronwall`, `InnerProductSpace.PiL2`,
   `MetricSpace.Lipschitz`).
2. **Absence de dépendance inverse.** Aucun des douze modules de G10a ne dépend, même
   transitivement, de `LinearImpulsive` ; seul le point d'entrée `IWS.lean` l'importe.
3. **Isolation architecturale.** Les constantes `IWS.*` extérieures effectivement utilisées
   (types et valeurs, preuves comprises) par `LinearImpulsive` sont exactement
   `clampR`, `abs_clampR_le`, `abs_clampR_le_abs`, `abs_clampR_sub_le`, `clampR_eq_self` et
   `norm_le_of_hasDerivWithinAt_Icc`, toutes génériques (`namespace IWS.Analysis`, section
   « Generic » et « CoordClamp » de `ODEExistence`). **Aucune** constante `IWS.AnnexG.*`, donc
   aucune construction propre à l'instanciation scalaire de G, n'est utilisée.

`clampR` et le Grönwall ne sont pas dupliqués ; aucun module de G10a, ni
`AuditScalarCertification`, ni son archive historique ne sont modifiés.

### 11.3 Écarts attendus pour E4 et les futures comparaisons

Les comparaisons de non-régression ultérieures (E3a.2, E3b, E4) acceptent **exactement** les
écarts suivants, chacun vérifié individuellement, sans neutraliser le contrôle CIRC pour d'autres
dépendances :

| Script | Écart | Origine | Statut |
|---|---|---|---|
| `AuditAxioms` | ligne de synthèse (compte global) | évolution attendue du compte | historique |
| `AuditHKCertification` | `CIRC` L→K | B4 | historique, validé |
| `AuditScalarCertification` | format `CHOICE` | B4 | historique, validé |
| `AuditScalarCertification` | `CIRC` = `[(IWS.Analysis.LinearImpulsive, IWS.Analysis.ODEExistence)]` | E3a.1 | **nouveau, validé** |

Toute autre paire dans la ligne CIRC de `AuditScalarCertification` constitue un écart nouveau à
signaler.
