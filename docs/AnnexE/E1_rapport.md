# Annexe E — E1 : interface R1 (perméabilité dynamique)

## Cadre

- **Date** : 5 décembre 2026.
- **Branche** : `annexe-e/e1`, issue de `annexe-e/e0-conception` = `6a313fa` (E0 arbitré, poussé),
  dans l'arbre de travail séparé `iws-lean-e0`.
- **Statut** : **validé** (message « Annexe E — Validation de E1 et ouverture de E1b »), sans
  modification de preuve. Voir § 10.
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_E.tex`, tag `iws-notations-v1.0` (`6ec4905`),
  l. 48–478 (`annexe-r1-modele` à `annexe-r1-absence-hysteresis`).
- **Hors E1** : `annexe-r1-duree` (l. 479 et suivantes, numérique), le transport dynamique
  (E1b) et toute valeur numérique.

**Fichiers créés ou modifiés.**

| Fichier | Nature |
|---|---|
| `IWS/AnnexE/Permeability.lean` | **Créé** : 482 lignes, 2 structures, 10 définitions, 48 théorèmes |
| `IWS.lean` | **Modifié** : une ligne, `import IWS.AnnexE.Permeability` après `IWS.AnnexD.RestStability` |
| `scripts/AuditE1.lean` | **Créé** : audit ciblé, sur le modèle de `AuditL1.lean` |
| `audits/AuditE1-lean-4.36.0.txt` | **Créé** : archive de l'audit ciblé |
| `docs/AnnexE/E1_rapport.md` | **Créé** : le présent rapport |

**Préservés.** Aucun manuscrit, module certifié, script historique, copie `tex/`, tag ni
dépendance n'est modifié. Dans l'arbre principal, `README.md` (CD0) et `lakefile.toml` sont
intacts ; l'empreinte du diff de `lakefile.toml` est inchangée (`6c154e3c…`).

## 1. Paramètres et hypothèses

```lean
structure R1Params where
  ρ : ℝ
  η : ℝ
  w : ℝ

structure R1Params.Hyp (P : R1Params) : Prop where
  ρ_pos : 0 < P.ρ
  η_pos : 0 < P.η
  w_pos : 0 < P.w
```

- `ρ > 0`, `η > 0` et `g ≥ 0` sont les hypothèses du manuscrit (l. 61–67).
- `w = tanh(x_A) > 0` vient du puits positif du système source.
- L'hypothèse `g ≥ 0` est portée **énoncé par énoncé**, car `g` est la variable de contrôle.
- Les identités purement algébriques (`field_eq`, `qSol_sub_qInf`, `excess_eq`, `gEffInf_eq`,
  …) ne portent **aucune** hypothèse.
- L'hypothèse `0 ≤ q₀ ≤ 1` (« On suppose généralement », l. 86–90) n'est **jamais** imposée
  globalement. Elle n'apparaît que là où elle sert :
  - `qSol_mem_Icc` utilise `q₀ ∈ [0, 1]` ;
  - `pos_of_qInf_lt` et `excess_pos` utilisent `q₀ ≤ 1`.

## 2. Définitions

| Lean | Manuscrit | Définition |
|---|---|---|
| `field P g q` | `q̇` (l. 52–58) | `ρ (1 - q) - η q g w` |
| `aR P g` | `a_R(g)` (l. 106–109) | `ρ + η g w` |
| `qInf P g` | `q∞(g)` (l. 126–134) | `ρ / a_R(g)` |
| `tR P g` | `t_R(g)` (l. 140–145) | `1 / a_R(g)` |
| `qSol P g q₀ t` | `q(t)` (l. 113–124) | `q∞ + (q₀ - q∞) e^{-a_R t}` |
| `gEff P g q₀ t` | `g_eff(t; g)` (l. 167–173) | `g · qSol` |
| `gEffInf P g` | `g_eff^∞(g)` (l. 175–186) | `g · q∞(g)` |
| `cap P` | `ρ/(η w)` (l. 199–208) | `ρ / (η w)` |
| `transported P gs` | `g⋆^{R1}` (l. 272–281) | `ρ g⋆⁰ / (ρ - η w g⋆⁰)` |
| `IsSolution P g q` | solution sur `[0, ∞)` | `∀ t ≥ 0, HasDerivWithinAt q (field g (q t)) (Ici 0) t` |

`IsSolution` utilise une dérivée **dans `[0, ∞)`** : en `t = 0`, c'est une dérivée à droite.
Aucune régularité de `q` sur les temps négatifs n'est requise.

## 3. Résultats démontrés : signatures exactes

Dans tout ce qui suit, `{P : R1Params}` est implicite et `hP : P.Hyp`.

### 3.1 Équation, solution exacte, existence et unicité (`annexe-r1-solution`)

```lean
theorem aR_pos (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : 0 < P.aR g
theorem tR_pos (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : 0 < P.tR g
theorem exp_neg_aR_mul (g t : ℝ) : exp (-P.aR g * t) = exp (-t / P.tR g)
theorem field_eq (g q : ℝ) : P.field g q = P.ρ - P.aR g * q
theorem field_sub_field (g q q' : ℝ) : P.field g q - P.field g q' = -P.aR g * (q - q')
theorem qSol_zero (g q₀ : ℝ) : P.qSol g q₀ 0 = q₀
theorem hasDerivAt_qSol (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) (q₀ t : ℝ) :
    HasDerivAt (P.qSol g q₀) (P.field g (P.qSol g q₀ t)) t
theorem isSolution_qSol (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) (q₀ : ℝ) :
    P.IsSolution g (P.qSol g q₀)
theorem eqOn_qSol_of_isSolution (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) {q : ℝ → ℝ}
    (hq : P.IsSolution g q) : EqOn q (P.qSol g (q 0)) (Ici 0)
```

**Unicité.** Pour toute solution `q`, la fonction `(q - qSol)·e^{a_R t}` a une dérivée à droite
nulle sur `[0, ∞)`. Elle est donc constante (`constant_of_has_deriv_right_zero`), et nulle en
`0`. La preuve est autonome : elle n'utilise ni `ODEUniqueness` ni Grönwall.

### 3.2 Invariance de `[0, 1]`

```lean
theorem qSol_eq_convex (g q₀ t : ℝ) :
    P.qSol g q₀ t = P.qInf g * (1 - exp (-P.aR g * t)) + q₀ * exp (-P.aR g * t)
theorem exp_neg_aR_mul_le_one (hP : P.Hyp) {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) :
    exp (-P.aR g * t) ≤ 1
theorem qSol_mem_Icc (hP : P.Hyp) {g q₀ t : ℝ} (hg : 0 ≤ g) (hq₀ : q₀ ∈ Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) : P.qSol g q₀ t ∈ Icc (0 : ℝ) 1
theorem mem_Icc_of_isSolution (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) {q : ℝ → ℝ}
    (hq : P.IsSolution g q) (hq₀ : q 0 ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    q t ∈ Icc (0 : ℝ) 1
```

**Divergence de méthode, sans divergence d'énoncé.** Le manuscrit argumente par le signe du
champ au bord (l. 150–162). La preuve Lean utilise la solution exacte :
- `q(t)` est une combinaison convexe de `q∞ ∈ (0, 1]` et de `q₀` ;
- le résultat s'étend à toute solution par l'unicité.

### 3.3 Équilibre unique et convergence exponentielle globale

```lean
theorem qInf_pos (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : 0 < P.qInf g
theorem qInf_le_one (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : P.qInf g ≤ 1
theorem qInf_zero (hP : P.Hyp) : P.qInf 0 = 1
theorem qInf_lt_one_iff (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : P.qInf g < 1 ↔ 0 < g
theorem field_eq_zero_iff (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) (q : ℝ) :
    P.field g q = 0 ↔ q = P.qInf g
theorem qSol_sub_qInf (g q₀ t : ℝ) :
    P.qSol g q₀ t - P.qInf g = (q₀ - P.qInf g) * exp (-P.aR g * t)
theorem abs_qSol_sub_qInf (g q₀ t : ℝ) :
    |P.qSol g q₀ t - P.qInf g| = |q₀ - P.qInf g| * exp (-P.aR g * t)
theorem tendsto_exp_neg_aR_mul (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) :
    Tendsto (fun t => exp (-P.aR g * t)) atTop (𝓝 0)
theorem tendsto_qSol (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) (q₀ : ℝ) :
    Tendsto (P.qSol g q₀) atTop (𝓝 (P.qInf g))
theorem abs_sub_qInf_of_isSolution (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) {q : ℝ → ℝ}
    (hq : P.IsSolution g q) {t : ℝ} (ht : 0 ≤ t) :
    |q t - P.qInf g| = |q 0 - P.qInf g| * exp (-P.aR g * t)
theorem tendsto_of_isSolution (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) {q : ℝ → ℝ}
    (hq : P.IsSolution g q) : Tendsto q atTop (𝓝 (P.qInf g))
```

La stabilité exponentielle globale (l. 137–141) est obtenue sous une forme **exacte** : une
égalité, et non une simple majoration. Le taux est `a_R = 1/t_R`, et la convergence vaut pour
tout `q₀` réel, sans restriction à `[0, 1]`.

### 3.4 Couplage effectif asymptotique (`annexe-r1-couplage-effectif`)

```lean
theorem gEffInf_eq (g : ℝ) : P.gEffInf g = P.ρ * g / (P.ρ + P.η * P.w * g)
theorem gEffInf_nonneg (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : 0 ≤ P.gEffInf g
theorem denom_pos (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : 0 < P.ρ + P.η * P.w * g
theorem hasDerivAt_gEffInf (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) :
    HasDerivAt P.gEffInf (P.ρ ^ 2 / (P.ρ + P.η * P.w * g) ^ 2) g
theorem strictMonoOn_gEffInf (hP : P.Hyp) : StrictMonoOn P.gEffInf (Ici 0)
theorem gEffInf_lt_cap (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : P.gEffInf g < P.cap
theorem tendsto_gEffInf_cap (hP : P.Hyp) : Tendsto P.gEffInf atTop (𝓝 P.cap)
```

Le plafond est **strict** : il n'est atteint pour aucun `g` fini, et il est approché à la limite.

### 3.5 Transport quasi-statique et inaccessibilité (`prop:E-transport-seuil-R1`)

```lean
theorem lt_cap_iff (hP : P.Hyp) (gs : ℝ) : gs < P.cap ↔ P.η * P.w * gs < P.ρ
theorem cap_le_iff (hP : P.Hyp) (gs : ℝ) : P.cap ≤ gs ↔ P.ρ ≤ P.η * P.w * gs
theorem transported_pos (hP : P.Hyp) {gs : ℝ} (hgs : 0 < gs) (hc : gs < P.cap) :
    0 < P.transported gs
theorem lt_transported (hP : P.Hyp) {gs : ℝ} (hgs : 0 < gs) (hc : gs < P.cap) :
    gs < P.transported gs
theorem gEffInf_transported (hP : P.Hyp) {gs : ℝ} (hgs : 0 < gs) (hc : gs < P.cap) :
    P.gEffInf (P.transported gs) = gs
theorem gEffInf_eq_iff_eq_transported (hP : P.Hyp) {gs g : ℝ} (hgs : 0 < gs)
    (hc : gs < P.cap) (hg : 0 ≤ g) : P.gEffInf g = gs ↔ g = P.transported gs
theorem gEffInf_lt_iff_lt_transported (hP : P.Hyp) {gs g : ℝ} (hgs : 0 < gs)
    (hc : gs < P.cap) (hg : 0 ≤ g) : P.gEffInf g < gs ↔ g < P.transported gs
theorem gEffInf_lt_of_cap_le (hP : P.Hyp) {gs g : ℝ} (hc : P.cap ≤ gs) (hg : 0 ≤ g) :
    P.gEffInf g < gs
theorem inaccessible_limit_case (hP : P.Hyp) {gs : ℝ} (hc : P.cap = gs) :
    (∀ g, 0 ≤ g → P.gEffInf g < gs) ∧ Tendsto P.gEffInf atTop (𝓝 gs)
theorem protection_resistant (hP : P.Hyp) {gc gH : ℝ} (hgc : 0 < gc) (h1 : gc < P.cap)
    (h2 : P.cap ≤ gH) :
    (∃! g, 0 ≤ g ∧ P.gEffInf g = gc) ∧ ∀ g, 0 ≤ g → P.gEffInf g < gH
```

**Lecture de la proposition.**
- **Cas accessible**, `ρ/(η w) > g⋆⁰ > 0` :
  - le seuil quasi-statique existe ;
  - il est **unique** sur `g ≥ 0` et donné par la formule du manuscrit ;
  - il est strictement supérieur à `g⋆⁰` ;
  - il sépare exactement `g_eff^∞ < g⋆⁰` et `g_eff^∞ ≥ g⋆⁰`.
- **Cas inaccessible**, `ρ/(η w) ≤ g⋆⁰` : pour tout `g ≥ 0`, on a `g_eff^∞(g) < g⋆⁰`.
  - L'inégalité est **stricte**, y compris dans le cas limite `ρ/(η w) = g⋆⁰`.
  - Dans ce cas limite, `g⋆⁰` n'est approché que pour `g → ∞`.
  - C'est la forme exacte de « ne l'atteint qu'à la limite `g → ∞` » (l. 297–299).
- **Protections** (`annexe-r1-protection`).
  - La protection du repos est `gEffInf_lt_of_cap_le` avec `gs = g_c⁰`.
  - La protection de la branche résistante est `protection_resistant`.
  - `g_c⁰` et `g_H⁰` y sont des paramètres réels quelconques. Leur identification aux seuils
    de D, et leurs valeurs, ne sont pas formalisées ici.

**Ce qui n'est pas affirmé.** Le transport est **quasi-statique** : il porte sur
l'équation `g_eff^∞(g) = g⋆⁰`. Il ne dit rien de la stabilité du repos du système couplé ; ce
point relève de E1b (PR-E-qs, V-E1, V-E2).

### 3.6 Fenêtre initiale d'ouverture (`annexe-r1-fenetre-initiale`)

```lean
theorem excess_eq (g q₀ t : ℝ) :
    P.gEff g q₀ t - P.gEffInf g = g * (q₀ - P.qInf g) * exp (-P.aR g * t)
theorem excess_pos_iff {g : ℝ} (hg : 0 ≤ g) (q₀ t : ℝ) :
    0 < P.gEff g q₀ t - P.gEffInf g ↔ 0 < g ∧ P.qInf g < q₀
theorem pos_of_qInf_lt (hP : P.Hyp) {g q₀ : ℝ} (hg : 0 ≤ g) (hq₀ : q₀ ≤ 1)
    (h : P.qInf g < q₀) : 0 < g
theorem excess_pos (hP : P.Hyp) {g q₀ : ℝ} (hg : 0 ≤ g) (hq₀ : q₀ ≤ 1) (h : P.qInf g < q₀)
    (t : ℝ) : P.gEffInf g < P.gEff g q₀ t
theorem integrableOn_excess (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) (q₀ : ℝ) :
    IntegrableOn (fun t => P.gEff g q₀ t - P.gEffInf g) (Ioi 0)
theorem integral_excess (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) (q₀ : ℝ) :
    ∫ t in Ioi 0, (P.gEff g q₀ t - P.gEffInf g) = g * (q₀ - P.qInf g) / P.aR g
```

**Conditions exactes de positivité.**
- `excess_pos_iff` donne la condition nécessaire et suffisante sous la seule hypothèse
  `g ≥ 0` : `g > 0` et `q₀ > q∞(g)`. Elle vaut en tout temps `t`, y compris négatif.
- `pos_of_qInf_lt` réalise l'arbitrage sur PD-E-g : sous `q₀ ≤ 1`, l'hypothèse du manuscrit
  `q₀ > q∞` **entraîne** `g > 0`.
- `excess_pos` est donc l'énoncé du manuscrit (l. 388–402), **sans** hypothèse
  supplémentaire sur `g`.

**Intégrale.** L'intégrabilité sur `(0, ∞)` est démontrée séparément, si bien que la valeur de
l'intégrale n'est pas la convention de Bochner pour une fonction non intégrable. La formule est
celle du manuscrit (l. 418–433) : E-E-int n'apporte que la forme Lean, avec ses hypothèses
explicites.

### 3.7 Absence d'hystérésis propre (`annexe-r1-absence-hysteresis`)

```lean
theorem noHysteresis (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) :
    ∃! qs : ℝ, P.field g qs = 0 ∧
      ∀ q : ℝ → ℝ, P.IsSolution g q → Tendsto q atTop (𝓝 qs)
```

**Portée (PR-E-hyst).** L'énoncé porte sur le **seul** sous-système `q`. Il ne dit rien des
équilibres du receveur forcé, qui peuvent coexister (branches de D). Les mécanismes
d'hystérésis évoqués par le manuscrit (l. 467–476) ne sont pas formalisés.

## 4. Correspondance avec le manuscrit

| Manuscrit | Lignes | Lean | Statut |
|---|---|---|---|
| Modèle, `ρ, η > 0`, `g ≥ 0` | 48–67 | `R1Params`, `R1Params.Hyp`, `field` | Conforme |
| `0 ≤ q(0) ≤ 1` (« généralement ») | 86–90 | hypothèse locale `q₀ ∈ [0, 1]` ou `q₀ ≤ 1` | Conforme |
| Solution exacte, `a_R`, `q∞` | 93–131 | `hasDerivAt_qSol`, `qSol_zero`, `isSolution_qSol`, `eqOn_qSol_of_isSolution` | Conforme ; existence et unicité **explicitées** |
| Stabilité exponentielle globale, `t_R` | 137–141 | `abs_sub_qInf_of_isSolution`, `tendsto_of_isSolution`, `exp_neg_aR_mul`, `tR_pos` | Conforme (égalité exacte) |
| Invariance de `[0, 1]` | 143–162 | `qSol_mem_Icc`, `mem_Icc_of_isSolution` | Conforme (autre preuve) |
| `g_eff^∞`, dérivée, croissance | 165–195 | `gEffInf_eq`, `hasDerivAt_gEffInf`, `strictMonoOn_gEffInf` | Conforme |
| Plafond `ρ/(η w)` | 197–210 | `gEffInf_lt_cap`, `tendsto_gEffInf_cap` | Conforme ; caractère **strict** explicité |
| Seuil quasi-statique, formule | 214–278 | `gEffInf_transported`, `gEffInf_eq_iff_eq_transported`, `lt_transported` | Conforme ; **unicité** explicitée |
| Inaccessibilité, cas limite | 280–298 | `gEffInf_lt_of_cap_le`, `cap_le_iff`, `inaccessible_limit_case` | Conforme |
| `prop:E-transport-seuil-R1` | 302–312 | §§ 3.5 ci-dessus | Conforme ; « quasi-statique » (PR-E-qs) |
| Protections | 315–379 | `gEffInf_lt_of_cap_le`, `protection_resistant` | Conforme ; valeurs numériques hors périmètre |
| Fenêtre initiale, excès | 382–416 | `excess_eq`, `excess_pos_iff`, `pos_of_qInf_lt`, `excess_pos` | Conforme ; PD-E-g retirée |
| Intégrale de l'excès | 418–431 | `integrableOn_excess`, `integral_excess` | Conforme (E-E-int : forme Lean) |
| `0,0913` / `0,0863` | 435–455 | — | Numérique, hors périmètre |
| Absence d'hystérésis | 458–476 | `noHysteresis` | Conforme, portée du sous-système `q` (PR-E-hyst) |

## 5. Changements d'hypothèses ou d'énoncés

- **Aucun.** Aucune définition, aucun énoncé ni aucune preuve existants n'ont été modifiés.
- **Nouveaux résultats**, au-delà de la lettre du manuscrit, tous conséquences directes de son
  texte :
  - unicité de la solution (`eqOn_qSol_of_isSolution`) ;
  - unicité du seuil transporté (`gEffInf_eq_iff_eq_transported`) ;
  - ordre quasi-statique (`gEffInf_lt_iff_lt_transported`) ;
  - `g⋆^{R1} > g⋆⁰` (`lt_transported`) ;
  - condition exacte de positivité de l'excès (`excess_pos_iff`) ;
  - intégrabilité de l'excès (`integrableOn_excess`).

## 6. Difficultés

- **Mathématiques.** Aucune nouvelle. Le réexamen de PD-E-g, déjà arbitré en E0, est réalisé
  par `pos_of_qInf_lt`.
- **Techniques**, toutes résolues :
  - normalisation de `ring` sous `Pi.sub` ;
  - forme `-(a·x)` et `-a·x` dans `Tendsto` ;
  - non-nullité du dénominateur pour `field_simp`, qui demandait une forme réordonnée.
- **Restant** : aucune. Aucun `maxHeartbeats` ni `maxRecDepth`.

## 7. Compilation et audits

**Compilation.**
- `lake env lean IWS/AnnexE/Permeability.lean` : aucune erreur, aucun avertissement.
- `lake build` intégral dans l'arbre E : **succès, 6762 jobs**.
  - L'arbre principal (B4) en comptait 6760. Les deux jobs supplémentaires sont la compilation
    de `IWS.AnnexE.Permeability` et ses artefacts.
  - Avertissements de `Permeability` : 3 avertissements d'import « module system », du même
    type que les 600 avertissements préexistants des autres modules. Aucun avertissement de
    preuve ni de style.
- **Méthode** : `.lake/packages` est un lien symbolique vers celui de l'arbre principal
  (manifeste et toolchain identiques, vérifiés par `cmp`). `.lake/build` est une **copie** du
  build de l'arbre principal. Aucun fichier de l'arbre principal n'est modifié.

**Audit ciblé** (`scripts/AuditE1.lean`, archive `audits/AuditE1-lean-4.36.0.txt`) :
voir § 8.

**Audit global et non-régression** : voir § 8.

## 8. Résultats d'audit

### 8.1 Audit ciblé E1

- **Commande** : `lake env lean scripts/AuditE1.lean`.
- **Archive** : `audits/AuditE1-lean-4.36.0.txt`.
- **Inventaire** : 86 constantes du module `IWS.AnnexE.Permeability`, réparties ainsi :
  - **59 théorèmes** :
    - 48 théorèmes écrits ;
    - 3 projections de `R1Params.Hyp` (`ρ_pos`, `η_pos`, `w_pos`) ;
    - 3 lemmes de structure engendrés (`mk.inj`, `mk.injEq`, `mk.sizeOf_spec`) ;
    - 5 équations de définition `eq_1` engendrées (`aR`, `cap`, `qInf`, `qSol`,
      `transported`) ;
  - **21 définitions** : les 10 définitions écrites, les 3 projections de `R1Params` et
    8 auxiliaires engendrés (`casesOn`, `recOn`, `noConfusion`, …) ;
  - **6 autres** : les deux structures, leurs constructeurs et leurs récurseurs.
- **Axiomes** : les 86 constantes dépendent au plus de `{propext, Classical.choice,
  Quot.sound}`.
- Aucun `sorryAx`. Aucun `sorry`, `admit`, `axiom`, `maxHeartbeats` ni `maxRecDepth` dans le
  source.

### 8.2 Audit global

`scripts/AuditAxioms.lean` donne **2078 théorèmes IWS audités**.
- Axiomes utilisés : `[Quot.sound, Classical.choice, propext]`.
- `sorryAx` : aucun.
- Écart : `2078 − 2019 = 59`, exactement les 59 théorèmes du module E1. Aucun autre théorème
  n'est apparu ni n'a disparu.

### 8.3 Non-régression : rejeu des 25 scripts d'audit

Les 25 scripts d'audit ont été rejoués sur l'état E1, puis comparés à leurs archives avec les
outils de B4 :
- `cmp` pour l'identité octet pour octet ;
- `compare_audit_inventory.py` ;
- `compare_abstract_audit.py` pour `AuditAnnexG`.

| Résultat | Scripts |
|---|---|
| Identiques octet pour octet | `AuditB1`, `AuditB2`, `AuditB3a`, `AuditB3b`, `AuditHK1a`, `AuditHK1b`, `AuditL1`, `AuditL2`, `AuditL3`, `AuditLeanForControl` (10) |
| Identiques en contenu | `AuditAnnexG`, `AuditBCertification`, `AuditBEquations`, `AuditHK2`, `AuditHK3a`, `AuditHK3b`, `AuditHK4`, `AuditHKAttribution`, `AuditHKEquations`, `AuditLCertification`, `AuditScalarInstance` (11) |
| Écarts **préexistants**, identiques à ceux de B4 | `AuditAxioms`, `AuditHKCertification`, `AuditScalarCertification` (3) |
| Nouveau | `AuditE1` (1) |

**Écarts préexistants**, vérifiés ligne à ligne identiques à ceux consignés dans
`audits/CompareB4-lean-4.36.0.txt` :
- **`AuditAxioms`** : l'archive conserve des sorties ciblées historiques, que le script courant
  ne produit plus. Seul le compte de résumé change, de 2019 à 2078, soit + 59 (§ 8.2).
- **`AuditHKCertification`** : la ligne `CIRC` enregistre l'import `AnnexL.Invariance →
  AnnexK.Presentations`, postérieur à HK5 et antérieur à E.
- **`AuditScalarCertification`** : la ligne `CHOICE (écrites)` diffère par sa mise en forme,
  une liste contre une phrase.

**Verdict.** E1 ne modifie l'inventaire ni les axiomes d'aucun résultat certifié antérieur.

### 8.4 Intégrité

- Dans l'arbre principal, `README.md` (CD0) et `lakefile.toml` sont toujours modifiés et non
  commités. L'empreinte du diff de `lakefile.toml` est inchangée.
- Les tags et le dépôt IWS sont inchangés (voir le message de soumission).

## 9. Prochain objectif

E1b, transport dynamique de `g_c` (E-E-R1dyn), sur la branche `annexe-e/e1b`.

## 10. Validation

**Décision.** `Permeability.lean`, le présent rapport et les éléments d'audit associés sont
validés. Aucune modification de preuve n'est demandée ni effectuée.

**Comptes retenus (provisoires, à confirmer par l'audit exhaustif E4).**

| Mesure | Valeur | Critère |
|---|---|---|
| Théorèmes écrits | 48 | déclarations `theorem` du source |
| Déclarations écrites | **60** | 2 structures (`R1Params`, `R1Params.Hyp`) + 10 définitions + 48 théorèmes |
| Constantes de l'audit ciblé | 86 | toutes les constantes du module, engendrées comprises |
| Objets `theorem` de l'audit ciblé | 59 | 48 écrits + 3 projections + 3 lemmes de structure + 5 `eq_1` |
| Contribution globale nette | + 59 | `AuditAxioms` : 2019 → 2078 |

Les 48 théorèmes écrits ne sont pas le nombre total de déclarations écrites. Les
10 définitions écrites sont : `field`, `aR`, `qInf`, `tR`, `qSol`, `gEff`, `gEffInf`, `cap`,
`transported`, `IsSolution`.

**Seuil nul et seuil strictement positif.** Les résultats de transport strict
(`transported_pos`, `lt_transported`, `gEffInf_transported`, `gEffInf_eq_iff_eq_transported`,
`gEffInf_lt_iff_lt_transported`, `protection_resistant`) supposent **exactement**
`0 < g⋆⁰` et `g⋆⁰ < ρ/(ηw)`. Ces hypothèses sont conservées.
- Pour `g⋆⁰ = 0`, la formule donne un seuil transporté nul, et l'on a `g_eff^∞(g) = 0` si et
  seulement si `g = 0` (sur `g ≥ 0`). Ce cas dégénéré n'est **pas** couvert par les énoncés de
  transport strict : `lt_transported` y serait faux.
- Les énoncés d'inaccessibilité (`gEffInf_lt_of_cap_le`, `inaccessible_limit_case`) ne
  supposent pas la positivité du seuil : elle découle de `ρ/(ηw) ≤ g⋆⁰`.

**Trace pour E4 (PD-E-g).** Le signalement PD-E-g (positivité de l'excès initial) a été
**examiné puis retiré** en E0 : sous `q₀ ≤ 1`, `q₀ > q∞(g)` entraîne `g > 0`
(`pos_of_qInf_lt`). Ce n'est **pas** une correction du manuscrit ; le bilan E4 le
consignera comme tel.

