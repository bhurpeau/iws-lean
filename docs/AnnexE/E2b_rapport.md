# Annexe E — E2b : cycle conditionnel de l'interface R2 et moyenne de la trace

## Cadre

- **Date** : 5 décembre 2026.
- **Branche** : `annexe-e/e2b`, issue de `annexe-e/e2a` = `236ce5d` (E2a validé, poussé), dans
  l'arbre de travail séparé `iws-lean-e0`.
- **Statut** : **validé** (voir § 12).
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_E.tex`, tag `iws-notations-v1.0` (`6ec4905`) :
  `annexe-r2-cycle-fixe` (867–964), `annexe-r2-retour-trace` (966–1032),
  `annexe-r2-moyenne-trace` (1034–1112, `prop:E-trace-moyenne-R2`), débit de
  `annexe-interfaces-comparaison` (1573–1580) ; modèle de la trace l. 549–581.
- **Dossier de référence** : E0 amendé (lignes 15, 16, 17 et 26 de la table de correspondance) ;
  E2a validé.

**Fichiers créés ou modifiés (non commités).**

| Fichier | Nature |
|---|---|
| `IWS/AnnexE/Cycle.lean` | **Créé** (≈ 520 lignes) : 15 définitions, 45 théorèmes, 2 lemmes privés |
| `IWS.lean` | **Modifié** : une ligne, `import IWS.AnnexE.Cycle` |
| `scripts/AuditE2b.lean` | **Créé** : audit ciblé, sur le modèle de `AuditE2a.lean` |
| `audits/AuditE2b-lean-4.36.0.txt` | **Créé** : archive de l'audit ciblé |
| `docs/AnnexE/E2b_rapport.md` | **Créé** : le présent rapport |

**Préservés.** Aucun manuscrit, module certifié, script historique, copie `tex/`, tag ni
dépendance n'est modifié. E1, E1b et E2a ne sont pas modifiés (aucune preuve, aucun énoncé).
Dans l'arbre principal, `README.md` (CD0) et `lakefile.toml` sont intacts.

**Dépendances.** `Cycle.lean` importe `IWS.AnnexE.EventInterface` (E2a) et deux modules de
Mathlib (calcul fondamental pour les intégrales d'intervalle, limites géométriques). Rien de A, B,
C ou D n'est utilisé.

## 1. Paramètres et hypothèses

- L'interface reprend `R2Params` et `R2Params.Hyp` de E2a **sans modification**.
- La trace a deux paramètres propres, `β` (taux d'oubli) et `κ_Q` (gain d'écriture). Ils sont
  passés comme arguments réels explicites des définitions de `R2Trace`, et non ajoutés à
  `R2Params` (qui est validé). Leurs hypothèses (`β > 0`, `κ_Q χ⁻ ≥ 0`) figurent dans les seuls
  énoncés qui les utilisent.
- Hypothèses sur les coefficients de saut, énoncé par énoncé :
  - `0 ≤ r_χ` suffit à la positivité du dénominateur, à l'existence et à l'unicité de la charge
    fixe, et à `χ*⁻ ∈ [0, χ∞]` ;
  - `r_χ ∈ [0, 1]` est requis pour `χ*⁺ ∈ [0, χ*⁻]`, donc pour le raccord au premier passage ;
  - `r_P < 1` est requis pour le raccord (il donne `r_P Θ < Θ`) ;
  - `r_χ < 1` n'est requis que pour `χ*⁺ > 0`.
- `g ≥ 0` est requis pour les bornes des charges et le raccord ; `g > 0` pour la positivité
  stricte de `χ*⁻`.

## 2. Définitions

| Lean | Manuscrit | Lignes (Lean) | Lignes (tex) |
|---|---|---|---|
| `R2Params.cycDen Δ = 1 - (1 - r_χ) e^{-λ_χΔ}` | dénominateur de `χ*⁻` | 72 | 919–931 |
| `R2Params.chiStarMinus g Δ` | `χ*⁻(Δ)` | 75 | 919–931 |
| `R2Params.chiStarPlus g Δ = (1 - r_χ) χ*⁻(Δ)` | `χ*⁺(Δ)` | 79 | 933–941 |
| `R2Params.IsChargeClosure g Δ χm` | fermeture `χ⁻ = χ∞ + ((1-r_χ)χ⁻ - χ∞)E_χ` | 83 | 884–902 |
| `R2Params.periodFun g Δ` | `Ψ_g(Δ) = p(Δ; χ*⁺(Δ), r_PΘ) - Θ` | 86 | 943–955 |
| `R2Params.IsCycle g Δ χm` | cycle événementiel de période `Δ` | 92 | 867–955 |
| `R2Trace.flow β θ₀ t = θ₀ e^{-βt}` | `θ(t) = θ_n⁺ e^{-βt}` | 286 | 578–581, 969–975 |
| `R2Trace.quantum κQ χm = κ_Q χm` | quantum `κ_Q χ*⁻` | 297 | 549–556, 985–989 |
| `R2Trace.step β κQ Δ χm θ = e^{-βΔ}θ + κ_Qχm` | carte de la trace | 301 | 991–1001 |
| `R2Trace.thetaPlus` | `θ∞⁺` | 319 | 1010–1018 |
| `R2Trace.thetaMinus = e^{-βΔ} θ∞⁺` | `θ∞⁻` | 322 | 1024–1031 |
| `R2Trace.profile` | `θ*(t) = θ∞⁺ e^{-βt}`, prolongé à `[0, Δ]` | 378 | 1037–1045 |
| `R2Trace.periodic` | trace périodique, `θ∞⁺ e^{-βΔ{t/Δ}}` | 409 | (convention, § 3) |
| `R2Trace.mean = (1/Δ) ∫₀^Δ periodic` | `θ̄` | 485 | 1047–1056 |
| `R2Trace.writeRate κQ Δ χm = κ_Q χm / Δ` | débit moyen d'écriture | 488 | 1090–1096, 1573–1580 |

`IsCycle g Δ χm` est défini **relationnellement** :
`IsFirstPassage g ((1 - r_χ) χm) (r_P Θ) Δ ∧ IsChargeClosure g Δ χm`. Le premier passage
contient `Δ > 0`. Un cycle est donc un premier passage **effectif** depuis l'état post-saut, et
non un simple zéro de `Ψ_g`.

## 3. Conventions temporelles

- **Période** : `Δ > 0`, toujours en hypothèse. Aucun énoncé ne porte sur `Δ = 0`.
- **Charges** : `χ⁻` (pré-saut) est l'argument de `IsCycle` et de la trace ; `χ⁺ = (1 - r_χ) χ⁻`.
- **Profil** `profile` : fonction continue sur `ℝ`, utilisée sur `[0, Δ]`. Elle vaut `θ*⁺`
  (post-saut) en `0` et `θ*⁻` (pré-saut) en `Δ`. C'est le profil continu demandé pour E3 (§ 7).
- **Trace périodique** `periodic` : continue à droite, de période `Δ`. Aux instants d'événement
  `kΔ` (`k ∈ ℤ`), elle prend la valeur **post-saut** `θ*⁺` (`periodic_int_mul`) ; sa limite à
  gauche est la valeur **pré-saut** `θ*⁻` (`tendsto_periodic_left`). Sur `[0, Δ)`, elle coïncide
  avec le profil (`periodic_eq_profile`), conformément au manuscrit (« `0 ≤ t < Δ` », l. 1044).
- **Moyenne** : définie avec la trace périodique ; son intégrale sur `[0, Δ]` égale celle du
  profil (`integral_periodic`), les deux ne différant qu'au point `Δ`.

## 4. Résultats

### 4.1 Cycle de l'interface à période donnée

| Théorème | Énoncé | Hypothèses |
|---|---|---|
| `isChargeClosure_iff_mul` | fermeture ⇔ `χ⁻ · cycDen Δ = χ∞ (1 - E_χ)` (forme éliminée) | aucune |
| `cycDen_pos` | `0 < 1 - (1 - r_χ) e^{-λ_χΔ}` | `Hyp`, `0 ≤ r_χ`, `Δ > 0` |
| `isChargeClosure_chiStarMinus` | `χ*⁻(Δ)` satisfait la fermeture | idem |
| `eq_chiStarMinus_of_isChargeClosure` | **réciproque** : toute charge fixe vaut `χ*⁻(Δ)` | idem |
| `isChargeClosure_iff` | fermeture ⇔ `χ⁻ = χ*⁻(Δ)` | idem |
| `chiStarMinus_eq_chiSol` | `χ*⁻(Δ) = χ(Δ; χ*⁺(Δ))` | idem |
| `chiStarMinus_mem_Icc` | `χ*⁻(Δ) ∈ [0, χ∞]` | `Hyp`, `0 ≤ r_χ`, `0 ≤ g`, `Δ > 0` |
| `chiStarPlus_le_chiStarMinus` | `0 ≤ χ*⁺ ≤ χ*⁻` | `Hyp`, `r_χ ∈ [0,1]`, `0 ≤ g`, `Δ > 0` |
| `chiStarPlus_mem_Icc` | `χ*⁺(Δ) ∈ [0, χ∞]` | idem |
| `chiStarMinus_pos` | `0 < χ*⁻(Δ)` | `Hyp`, `0 ≤ r_χ`, `0 < g`, `Δ > 0` |
| `chiStarPlus_pos` | `0 < χ*⁺(Δ)` | `Hyp`, `0 ≤ r_χ < 1`, `0 < g`, `Δ > 0` |
| `chiStarMinus_of_rχ_eq_zero`, `chiStarPlus_of_rχ_eq_zero` | `r_χ = 0` : `χ*⁻ = χ*⁺ = χ∞` | `Hyp`, `Δ > 0` |
| `chiStarMinus_of_rχ_eq_one`, `chiStarPlus_of_rχ_eq_one` | `r_χ = 1` : `χ*⁻ = χ∞(1 - E_χ)`, `χ*⁺ = 0` | aucune |

### 4.2 Équation de la période et raccord au premier passage

| Théorème | Énoncé | Hypothèses |
|---|---|---|
| `isFirstPassage_iff_of_le` | `IsFirstPassage g χ₀ p₀ Δ ⇔ Δ > 0 ∧ p(Δ) = Θ` | `Hyp`, `χ₀ ≤ χ∞`, `p₀ < Θ` |
| `isCycle_iff` | `IsCycle g Δ χm ⇔ Δ > 0 ∧ χm = χ*⁻(Δ) ∧ Ψ_g(Δ) = 0` | `Hyp`, `r_χ ∈ [0,1]`, `r_P < 1`, `0 ≤ g` |
| `isCycle_charge_unique` | deux cycles de même période ont la même charge | `Hyp`, `0 ≤ r_χ` |
| `returnMap_of_isCycle` | un cycle donne un point fixe `𝓡_g(χ⁺) = χ⁺` | aucune |
| `exists_isCycle_of_returnMap_eq` | un point fixe de `𝓡_g` est la charge post-saut d'un cycle | aucune |

`isFirstPassage_iff_of_le` est le **raccord** demandé : grâce à l'unimodalité de E2a
(`monotoneOn_weightedSlope`), sous `χ₀ ≤ χ∞` et `p₀ < Θ`, *tout* zéro positif de `p - Θ` est
le premier passage. Appliqué à `χ₀ = χ*⁺(Δ) ≤ χ∞` et `p₀ = r_P Θ < Θ`, il identifie les zéros
positifs de `Ψ_g` aux périodes de cycles effectifs (`isCycle_iff`). La preuve réutilise E2a par
un lemme privé `pSol_lt_of_lt` : si `p(0) < p(t)` avec `t > 0`, le théorème des accroissements
finis donne un instant `a ∈ (0, t)` où `ṗ(a) > 0`, puis la croissance de `e^{κ₃s}ṗ(s)` rend `p`
strictement croissante sur `[a, ∞)`.

**Deux unicités distinctes.**
- *Unicité de la charge fixe à période donnée* : établie (`eq_chiStarMinus_of_isChargeClosure`,
  `isCycle_charge_unique`).
- *Unicité du cycle événementiel* (de la période, c'est-à-dire du zéro de `Ψ_g`) : **non
  établie** et non affirmée. `Ψ_g` peut a priori avoir plusieurs zéros positifs ; chacun
  donnerait un cycle distinct.

### 4.3 Trace périodique

| Théorème | Énoncé | Hypothèses |
|---|---|---|
| `flow_zero`, `hasDerivAt_flow` | `θ(0) = θ₀`, `θ̇ = -βθ` | aucune |
| `step_eq` | carte = flot pendant `Δ`, puis saut `+ κ_Q χ⁻` | aucune |
| `factor_mem_Ioo` | `e^{-βΔ} ∈ (0, 1)` | `β > 0`, `Δ > 0` |
| `dist_step` | `|T θ - T θ'| = e^{-βΔ} |θ - θ'|` | aucune |
| `step_thetaPlus` | `T(θ*⁺) = θ*⁺` | `β > 0`, `Δ > 0` |
| `eq_thetaPlus_of_step_eq` | point fixe unique | `β > 0`, `Δ > 0` |
| `thetaPlus_eq_jump` | `θ*⁺ = θ*⁻ + κ_Q χ⁻` | `β > 0`, `Δ > 0` |
| `step_iterate` | `Tⁿθ = θ*⁺ + e^{-βΔn}(θ - θ*⁺)` | `β > 0`, `Δ > 0` |
| `tendsto_step_iterate` | `Tⁿθ → θ*⁺` | `β > 0`, `Δ > 0` |
| `continuous_profile`, `hasDerivAt_profile` | profil continu, `θ̇* = -βθ*` | aucune |
| `profile_zero`, `profile_period` | `θ*(0) = θ*⁺`, `θ*(Δ) = θ*⁻` | aucune |
| `profile_mem_Icc` | `θ*(t) ∈ [θ*⁻, θ*⁺]` sur `[0, Δ]` | `β > 0`, `Δ > 0`, `κ_Qχ⁻ ≥ 0` |
| `periodic_periodic` | `periodic` est `Δ`-périodique | `Δ > 0` |
| `periodic_eq_profile` | `periodic = profile` sur `[0, Δ)` | `Δ > 0` |
| `periodic_int_mul` | `periodic(kΔ) = θ*⁺` | `Δ > 0` |
| `tendsto_periodic_left` | `periodic(t) → θ*⁻` quand `t → kΔ⁻` | `Δ > 0` |
| `integral_profile` | `∫₀^Δ θ* = θ*⁺ (1 - e^{-βΔ})/β` | `β ≠ 0` |
| `integral_periodic` | même intégrale pour la trace périodique | `Δ > 0` |
| `balance` | **bilan** `β ∫₀^Δ θ* = κ_Q χ⁻` | `β > 0`, `Δ > 0` |
| `mean_eq` | `θ̄ = κ_Q χ⁻ / (βΔ)` | `β > 0`, `Δ > 0` |
| `mean_eq_writeRate` | `θ̄ = (κ_Q χ⁻/Δ) / β` | `β > 0`, `Δ > 0` |
| `R2Params.trace_mean_R2` | **`prop:E-trace-moyenne-R2`** : sur un cycle, `θ̄ = κ_Q χ*⁻(Δ)/(βΔ)` | `Hyp`, `0 ≤ r_χ`, `β > 0`, `IsCycle g Δ χm` |

**Portée de la contraction.** `dist_step`, `step_iterate` et `tendsto_step_iterate` portent sur
la carte de la trace **à cycle `(Δ, χ⁻)` fixé**. Ils ne disent rien :
- de l'attractivité du cycle de l'interface `(χ, p)`, qui n'est pas établie ;
- de la convergence de la trace pour une suite arbitraire de périodes et de charges
  `(Δ_n, χ_n⁻)`, par exemple celle de `exists_eventSequence` (E2a), qui n'est pas déduite.

**Moyenne et cycle.** `mean_eq` est vraie pour toute donnée `(Δ, χ⁻)` avec `Δ > 0`, `β > 0` :
« exacte une fois `Δ` connu » (l. 1112). La proposition du manuscrit, qui parle du « cycle
événementiel stationnaire », est `trace_mean_R2` : elle suppose un cycle `IsCycle g Δ χm` et en
déduit `χm = χ*⁻(Δ)`. L'existence d'un tel cycle n'est **pas** démontrée ici (E2c).

## 5. Méthode

- **Fermeture** : la forme éliminée est linéaire en `χ⁻` ; la positivité du dénominateur
  (`0 ≤ r_χ` et `0 < e^{-λ_χΔ} < 1`, par disjonction sur le signe de `1 - r_χ`) donne existence et
  unicité par division.
- **Raccord** : accroissements finis et monotonie de la pente pondérée de E2a (§ 4.2).
- **Itérés** : forme close par récurrence (`Function.iterate_succ_apply'`), puis
  `tendsto_pow_atTop_nhds_zero_of_lt_one`.
- **Trace périodique** : `Int.fract`. La limite à gauche en `kΔ` se ramène, sur `((k-1)Δ, kΔ)`, au
  profil translaté `t ↦ θ*(t - (k-1)Δ)`, continu, via `Function.Periodic.sub_int_mul_eq`.
- **Intégrale** : `intervalIntegral.integral_eq_sub_of_hasDerivAt` avec la primitive
  `-(θ*⁺/β) e^{-βt}` ; l'égalité des intégrales du profil et de la trace périodique par
  `intervalIntegral.integral_congr_ae` et `Measure.ae_ne`.

## 6. Préparation de E2c et E3

- **E2c** : `periodFun` (`Ψ_g`), `chiStarPlus`, `isCycle_iff` et `isFirstPassage_iff_of_le` sont
  les objets de la future démonstration d'existence (E-E-cyc) : il restera à montrer la continuité
  de `Ψ_g` sur `(0, ∞)`, un signe négatif près de `0⁺` et un signe positif pour `Δ` grand lorsque
  `g > g_K`, puis à appliquer les valeurs intermédiaires. **Rien de cela n'est engagé.**
- **Cas dégénérés** : `r_χ = 0` (cycle au plateau, `χ*⁻ = χ*⁺ = χ∞` pour tout `Δ > 0`) et
  `r_χ = 1` (`χ*⁺ = 0`) sont couverts par les définitions générales et les quatre théorèmes
  explicites. Aucun cas n'exclut `r_χ = 0`. Pour E2c, `r_χ = 0` mérite attention : `χ*⁺` ne
  tend pas vers `0` quand `Δ → 0⁺`, et l'analyse du signe de `Ψ_g` près de `0` en dépend.
- **E3** : `profile` est continu sur `ℝ`, vaut `θ*⁺` en `0` et `θ*⁻` en `Δ`, est dérivable
  (`hasDerivAt_profile`) et borné entre `θ*⁻` et `θ*⁺` sur `[0, Δ]` (`profile_mem_Icc`). Il servira
  de coefficient continu pour la matrice fondamentale. **Monodromie et Floquet ne sont pas
  engagés.**

## 7. Correspondance avec le manuscrit

| Manuscrit | Lean | Statut |
|---|---|---|
| l. 884–902, relations pré/post et flot | `IsChargeClosure` | définition |
| l. 904–917, forme éliminée | `isChargeClosure_iff_mul` | démontré |
| l. 919–931, `χ*⁻(Δ)` encadré | `chiStarMinus`, `isChargeClosure_chiStarMinus`, `eq_chiStarMinus_of_isChargeClosure` | démontré (+ réciproque, + `cycDen_pos`) |
| l. 933–941, `χ*⁺(Δ)` encadré | `chiStarPlus` | définition |
| l. 943–955, équation de la période | `periodFun`, `isCycle_iff` | démontré, conditionnellement à `Δ` |
| l. 957–964, cycle attractif numérique | — | **non formalisé** (numérique ; unicité et attractivité non démontrées dans le manuscrit) |
| l. 969–981, flot et valeur pré-saut | `flow`, `hasDerivAt_flow`, `profile_period` | démontré |
| l. 985–1001, carte de la trace | `quantum`, `step`, `step_eq` | définition |
| l. 1003–1008, contraction | `factor_mem_Ioo`, `dist_step` | démontré |
| l. 1010–1018, `θ∞⁺` | `thetaPlus`, `step_thetaPlus`, `eq_thetaPlus_of_step_eq` | démontré (+ unicité) |
| l. 1024–1031, `θ∞⁻` | `thetaMinus`, `thetaPlus_eq_jump` | démontré |
| l. 1037–1045, profil | `profile`, `periodic`, `periodic_eq_profile` | définition et démontré |
| l. 1047–1069, intégrale | `integral_profile`, `integral_periodic` | démontré |
| l. 1071–1083, `θ̄ = κ_Qχ*⁻/(βΔ)` | `mean_eq`, `trace_mean_R2` | démontré |
| l. 1090–1096, débit / oubli | `writeRate`, `mean_eq_writeRate` | démontré |
| l. 1099–1112, `prop:E-trace-moyenne-R2` | `trace_mean_R2` | démontré, sous `IsCycle` |
| l. 1114–1138, vérification numérique | — | **non formalisé** (numérique) |
| l. 1573–1580, débit moyen | `writeRate` | définition |

**Résultats nouveaux (enrichissements analytiques, non présents dans le manuscrit).**
- `eq_chiStarMinus_of_isChargeClosure` : réciproque (unicité de la charge fixe).
- `isFirstPassage_iff_of_le` : tout zéro positif de `p - Θ` est le premier passage, sous
  `χ₀ ≤ χ∞` et `p₀ < Θ`.
- `isCycle_iff`, `returnMap_of_isCycle`, `exists_isCycle_of_returnMap_eq` : équivalence entre
  cycles, zéros positifs de `Ψ_g` (avec `χ⁻ = χ*⁻`) et points fixes de `𝓡_g`.
- `step_iterate`, `tendsto_step_iterate` : convergence des itérés de la carte de trace (le
  manuscrit dit seulement « contractante »).
- `balance` : identité de bilan `β ∫₀^Δ θ* = κ_Q χ*⁻`, immédiate.
- `periodic_int_mul`, `tendsto_periodic_left` : conventions pré-saut et post-saut explicites.
- `profile_mem_Icc` et cas dégénérés `r_χ ∈ {0, 1}`.

## 8. Écarts avec E0 et difficultés

- **Aucune difficulté mathématique nouvelle.** Aucun énoncé du manuscrit n'est modifié ni
  affaibli.
- **Cycle défini relationnellement.** Le manuscrit définit le cycle par « période constante »
  et l'équation `p(Δ; χ*⁺(Δ), r_PΘ) = Θ`. Lean exige en plus que `Δ` soit un **premier** passage ;
  `isCycle_iff` montre que c'est automatique sous `r_χ ∈ [0, 1]`, `r_P < 1`, `g ≥ 0`. Ce n'est pas
  une divergence avec le manuscrit, mais une précision : sans le raccord, un zéro de `Ψ_g` pourrait
  être un passage non effectif.
- **`β`, `κ_Q` hors de `R2Params`.** Choix d'interface pour ne pas modifier la structure validée.
  E3 devra relier `β` au paramètre de D si le receveur est réintroduit.
- **Définition de la moyenne.** Elle utilise la trace périodique (continue à droite) et non le
  profil ; les intégrales coïncident (`integral_periodic`).
- **Écart avec la ligne 16 de E0.** Hypothèses `β > 0`, `Δ > 0` : conformes. La convergence des
  itérés est démontrée, comme prévu.
- **Difficultés techniques** (résolues) : nom `Real.exp_lt_one_iff` ; normalisation `-(β*Δ)` par
  `field_simp` (contournée par `generalize`) ; suppression d'un auxiliaire `match_1_1` engendré
  par un filtrage dans une lambda, pour garder l'inventaire minimal.

## 9. Compilation et audits

- **Vérification rapide** : `lake env lean IWS/AnnexE/Cycle.lean` sans erreur ni avertissement.
- **Build intégral** : `lake build` réussi (6770 jobs). Le module produit seulement deux
  avertissements d'import du type habituel (« designed for use with the module system »), aucun
  avertissement de preuve.
- **Audit ciblé** `scripts/AuditE2b.lean` → `audits/AuditE2b-lean-4.36.0.txt` : **70 constantes**,
  dont 55 objets `theorem` (45 théorèmes écrits + 10 lemmes `eq_1`) et 15 définitions. Toutes
  dépendent exactement de `[Classical.choice, Quot.sound, propext]`. Aucun `sorryAx`.
- **Comptes pour E4** : 62 déclarations écrites (15 définitions, 45 théorèmes, 2 lemmes
  privés) ; 70 constantes ciblées ; contribution nette au compte global : **+55**.
- **Audit global et non-régression** : voir § 9.1.

### 9.1 Rejeu

Les 28 scripts de `scripts/` ont été rejoués sur l'arbre E2b et comparés aux archives
(`compare_audit_inventory.py`, `compare_abstract_audit.py` pour `AuditAnnexG`) :

- **14 identiques octet pour octet** : `AuditB1`, `AuditB2`, `AuditB3a`, `AuditB3b`, `AuditE1`,
  `AuditE1b`, `AuditE2a`, `AuditHK1a`, `AuditHK1b`, `AuditL1`, `AuditL2`, `AuditL3`,
  `AuditLeanForControl`, ainsi que `AuditE2b` (nouveau, reproduit à l'identique de son archive) ;
- **11 identiques en contenu** : `AuditAnnexG`, `AuditBCertification`, `AuditBEquations`,
  `AuditHK2`, `AuditHK3a`, `AuditHK3b`, `AuditHK4`, `AuditHKAttribution`, `AuditHKEquations`,
  `AuditLCertification`, `AuditScalarInstance` ;
- **3 écarts historiques de B4, inchangés** : `AuditAxioms` (ligne de synthèse seule),
  `AuditHKCertification` (CIRC L→K), `AuditScalarCertification` (format CHOICE) ;
- **aucun écart nouveau.**

**Audit global** (`AuditAxioms`) : **2234 théorèmes** IWS audités, soit 2179 + 55 ; axiomes
utilisés `[Classical.choice, Quot.sound, propext]` ; aucun `sorryAx`.

### 9.2 Cumul provisoire de E

| Jalon | Déclarations écrites | Constantes ciblées | Contribution nette |
|---|---|---|---|
| E1 | 60 | 86 | +59 |
| E1b | 44 | 41 | +36 |
| E2a | 73 | 98 | +65 |
| E2b | 62 | 70 | +55 |
| **Cumul E** | **239** | **295** | **+215** |

Les lemmes `eq_1` engendrés en E2b (`cycDen`, `chiStarMinus`, `chiStarPlus`, `periodFun`, `flow`,
`quantum`, `step`, `thetaPlus`, `mean`, `writeRate`) sont des matérialisations ordinaires, à
réconcilier en E4.

## 10. Signatures exactes

Dans `namespace IWS.AnnexE.R2Params` (variable `P : R2Params`), puis `namespace
IWS.AnnexE.R2Trace`, puis de nouveau `R2Params` pour `trace_mean_R2`.

```lean
noncomputable def cycDen (Δ : ℝ) : ℝ

noncomputable def chiStarMinus (g Δ : ℝ) : ℝ

noncomputable def chiStarPlus (g Δ : ℝ) : ℝ

def IsChargeClosure (g Δ χm : ℝ) : Prop

noncomputable def periodFun (g Δ : ℝ) : ℝ

def IsCycle (g Δ χm : ℝ) : Prop

theorem isChargeClosure_iff_mul {g Δ χm : ℝ} :
    P.IsChargeClosure g Δ χm ↔ χm * P.cycDen Δ = P.chiInf g * (1 - exp (-P.lc * Δ))

theorem cycDen_pos (hP : P.Hyp) (hr : 0 ≤ P.rχ) {Δ : ℝ} (hΔ : 0 < Δ) : 0 < P.cycDen Δ

theorem isChargeClosure_chiStarMinus (hP : P.Hyp) (hr : 0 ≤ P.rχ) (g : ℝ) {Δ : ℝ}
    (hΔ : 0 < Δ) : P.IsChargeClosure g Δ (P.chiStarMinus g Δ)

theorem eq_chiStarMinus_of_isChargeClosure (hP : P.Hyp) (hr : 0 ≤ P.rχ) {g Δ χm : ℝ}
    (hΔ : 0 < Δ) (h : P.IsChargeClosure g Δ χm) : χm = P.chiStarMinus g Δ

theorem isChargeClosure_iff (hP : P.Hyp) (hr : 0 ≤ P.rχ) {g Δ χm : ℝ} (hΔ : 0 < Δ) :
    P.IsChargeClosure g Δ χm ↔ χm = P.chiStarMinus g Δ

theorem chiStarMinus_eq_chiSol (hP : P.Hyp) (hr : 0 ≤ P.rχ) (g : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    P.chiStarMinus g Δ = P.chiSol g (P.chiStarPlus g Δ) Δ

theorem chiStarMinus_mem_Icc (hP : P.Hyp) (hr : 0 ≤ P.rχ) {g Δ : ℝ} (hg : 0 ≤ g)
    (hΔ : 0 < Δ) : P.chiStarMinus g Δ ∈ Icc 0 (P.chiInf g)

theorem chiStarPlus_le_chiStarMinus (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) {g Δ : ℝ}
    (hg : 0 ≤ g) (hΔ : 0 < Δ) :
    0 ≤ P.chiStarPlus g Δ ∧ P.chiStarPlus g Δ ≤ P.chiStarMinus g Δ

theorem chiStarPlus_mem_Icc (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) {g Δ : ℝ} (hg : 0 ≤ g)
    (hΔ : 0 < Δ) : P.chiStarPlus g Δ ∈ Icc 0 (P.chiInf g)

theorem chiStarMinus_pos (hP : P.Hyp) (hr : 0 ≤ P.rχ) {g Δ : ℝ} (hg : 0 < g) (hΔ : 0 < Δ) :
    0 < P.chiStarMinus g Δ

theorem chiStarPlus_pos (hP : P.Hyp) (hr : 0 ≤ P.rχ) (hr1 : P.rχ < 1) {g Δ : ℝ} (hg : 0 < g)
    (hΔ : 0 < Δ) : 0 < P.chiStarPlus g Δ

theorem chiStarMinus_of_rχ_eq_zero (hP : P.Hyp) (hr : P.rχ = 0) (g : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    P.chiStarMinus g Δ = P.chiInf g

theorem chiStarPlus_of_rχ_eq_zero (hP : P.Hyp) (hr : P.rχ = 0) (g : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    P.chiStarPlus g Δ = P.chiInf g

theorem chiStarMinus_of_rχ_eq_one (hr : P.rχ = 1) (g Δ : ℝ) :
    P.chiStarMinus g Δ = P.chiInf g * (1 - exp (-P.lc * Δ))

theorem chiStarPlus_of_rχ_eq_one (hr : P.rχ = 1) (g Δ : ℝ) : P.chiStarPlus g Δ = 0

theorem isFirstPassage_iff_of_le (hP : P.Hyp) {g χ₀ p₀ Δ : ℝ} (hχ₀ : χ₀ ≤ P.chiInf g)
    (hp₀ : p₀ < P.Θ) : P.IsFirstPassage g χ₀ p₀ Δ ↔ 0 < Δ ∧ P.pSol g χ₀ p₀ Δ = P.Θ

theorem isCycle_iff (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) (hrP : P.rP < 1) {g Δ χm : ℝ}
    (hg : 0 ≤ g) :
    P.IsCycle g Δ χm ↔ 0 < Δ ∧ χm = P.chiStarMinus g Δ ∧ P.periodFun g Δ = 0

theorem isCycle_charge_unique (hP : P.Hyp) (hr : 0 ≤ P.rχ) {g Δ χ₁ χ₂ : ℝ}
    (h₁ : P.IsCycle g Δ χ₁) (h₂ : P.IsCycle g Δ χ₂) : χ₁ = χ₂

theorem returnMap_of_isCycle {g Δ χm : ℝ} (h : P.IsCycle g Δ χm) :
    P.returnMap g ((1 - P.rχ) * χm) = some ((1 - P.rχ) * χm)

theorem exists_isCycle_of_returnMap_eq {g χp : ℝ} (h : P.returnMap g χp = some χp) :
    ∃ Δ, P.IsCycle g Δ (P.chiSol g χp Δ) ∧ χp = (1 - P.rχ) * P.chiSol g χp Δ

noncomputable def flow (β θ₀ t : ℝ) : ℝ

theorem flow_zero (β θ₀ : ℝ) : flow β θ₀ 0 = θ₀

theorem hasDerivAt_flow (β θ₀ t : ℝ) : HasDerivAt (flow β θ₀) (-β * flow β θ₀ t) t

def quantum (κQ χm : ℝ) : ℝ

noncomputable def step (β κQ Δ χm θ : ℝ) : ℝ

theorem step_eq (β κQ Δ χm θ : ℝ) : step β κQ Δ χm θ = flow β θ Δ + quantum κQ χm

theorem factor_mem_Ioo {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) : exp (-β * Δ) ∈ Ioo 0 1

theorem dist_step (β κQ Δ χm θ θ' : ℝ) :
    dist (step β κQ Δ χm θ) (step β κQ Δ χm θ') = exp (-β * Δ) * dist θ θ'

noncomputable def thetaPlus (β κQ Δ χm : ℝ) : ℝ

noncomputable def thetaMinus (β κQ Δ χm : ℝ) : ℝ

theorem step_thetaPlus {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (κQ χm : ℝ) :
    step β κQ Δ χm (thetaPlus β κQ Δ χm) = thetaPlus β κQ Δ χm

theorem eq_thetaPlus_of_step_eq {β Δ κQ χm θ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ)
    (h : step β κQ Δ χm θ = θ) : θ = thetaPlus β κQ Δ χm

theorem thetaPlus_eq_jump {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (κQ χm : ℝ) :
    thetaPlus β κQ Δ χm = thetaMinus β κQ Δ χm + quantum κQ χm

theorem step_iterate {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (κQ χm θ : ℝ) (n : ℕ) :
    (step β κQ Δ χm)^[n] θ =
      thetaPlus β κQ Δ χm + exp (-β * Δ) ^ n * (θ - thetaPlus β κQ Δ χm)

theorem tendsto_step_iterate {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (κQ χm θ : ℝ) :
    Tendsto (fun n : ℕ => (step β κQ Δ χm)^[n] θ) atTop (𝓝 (thetaPlus β κQ Δ χm))

noncomputable def profile (β κQ Δ χm t : ℝ) : ℝ

theorem continuous_profile (β κQ Δ χm : ℝ) : Continuous (profile β κQ Δ χm)

theorem hasDerivAt_profile (β κQ Δ χm t : ℝ) :
    HasDerivAt (profile β κQ Δ χm) (-β * profile β κQ Δ χm t) t

theorem profile_zero (β κQ Δ χm : ℝ) : profile β κQ Δ χm 0 = thetaPlus β κQ Δ χm

theorem profile_period (β κQ Δ χm : ℝ) : profile β κQ Δ χm Δ = thetaMinus β κQ Δ χm

theorem profile_mem_Icc {β Δ κQ χm t : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ)
    (hq : 0 ≤ quantum κQ χm) (ht : t ∈ Icc 0 Δ) :
    profile β κQ Δ χm t ∈ Icc (thetaMinus β κQ Δ χm) (thetaPlus β κQ Δ χm)

noncomputable def periodic (β κQ Δ χm t : ℝ) : ℝ

theorem periodic_periodic {Δ : ℝ} (hΔ : 0 < Δ) (β κQ χm : ℝ) :
    Function.Periodic (periodic β κQ Δ χm) Δ

theorem periodic_eq_profile {Δ : ℝ} (hΔ : 0 < Δ) (β κQ χm : ℝ) {t : ℝ} (ht : t ∈ Ico 0 Δ) :
    periodic β κQ Δ χm t = profile β κQ Δ χm t

theorem periodic_int_mul {Δ : ℝ} (hΔ : 0 < Δ) (β κQ χm : ℝ) (k : ℤ) :
    periodic β κQ Δ χm (k * Δ) = thetaPlus β κQ Δ χm

theorem tendsto_periodic_left {Δ : ℝ} (hΔ : 0 < Δ) (β κQ χm : ℝ) (k : ℤ) :
    Tendsto (periodic β κQ Δ χm) (𝓝[<] (k * Δ)) (𝓝 (thetaMinus β κQ Δ χm))

theorem integral_profile {β : ℝ} (hβ : β ≠ 0) (κQ Δ χm : ℝ) :
    ∫ t in (0 : ℝ)..Δ, profile β κQ Δ χm t =
      thetaPlus β κQ Δ χm * (1 - exp (-β * Δ)) / β

theorem integral_periodic {Δ : ℝ} (hΔ : 0 < Δ) (β κQ χm : ℝ) :
    ∫ t in (0 : ℝ)..Δ, periodic β κQ Δ χm t = ∫ t in (0 : ℝ)..Δ, profile β κQ Δ χm t

theorem balance {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (κQ χm : ℝ) :
    β * ∫ t in (0 : ℝ)..Δ, profile β κQ Δ χm t = quantum κQ χm

noncomputable def mean (β κQ Δ χm : ℝ) : ℝ

noncomputable def writeRate (κQ Δ χm : ℝ) : ℝ

theorem mean_eq {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (κQ χm : ℝ) :
    mean β κQ Δ χm = quantum κQ χm / (β * Δ)

theorem mean_eq_writeRate {β Δ : ℝ} (hβ : 0 < β) (hΔ : 0 < Δ) (κQ χm : ℝ) :
    mean β κQ Δ χm = writeRate κQ Δ χm / β

theorem trace_mean_R2 (hP : P.Hyp) (hr : 0 ≤ P.rχ) {β : ℝ} (hβ : 0 < β) (κQ : ℝ) {g Δ χm : ℝ}
    (h : P.IsCycle g Δ χm) :
    R2Trace.mean β κQ Δ χm = κQ * P.chiStarMinus g Δ / (β * Δ)
```

## 11. Prochain objectif

E2c (existence d'un cycle pour `g > g_K` par l'équation de la période, E-E-cyc), après
validation de E2b. Unicité et attractivité du cycle restent exclues.

## 12. Validation

E2b est validé sans modification de preuve. Sont validés : `Cycle.lean`, le présent rapport,
`scripts/AuditE2b.lean`, `audits/AuditE2b-lean-4.36.0.txt` et les 62 déclarations écrites
(15 définitions, 45 théorèmes, 2 lemmes privés). Sont notamment validés : la relation de
fermeture de la charge ; les expressions exactes de `χ*⁻` et `χ*⁺` ; la réciproque et l'unicité à
période donnée ; les bornes et les cas dégénérés ; `isFirstPassage_iff_of_le` ; `isCycle_iff` ; la
correspondance avec les points fixes de l'application de retour ; la contraction de la carte de
trace, l'existence et l'unicité de son point fixe, la convergence des itérés à cycle fixé ; les
profils continu et périodique et les conventions pré-saut et post-saut ; `trace_mean_R2` et
l'identité de bilan.

- Le maintien de `β` et `κ_Q` comme arguments explicites (hors de `R2Params`) est validé.
- **E-E-bilan** (`R2Trace.balance`, `β ∫₀^Δ θ* = κ_Q χ⁻`) est recensé comme *conséquence
  analytique* de la proposition sur la moyenne de la trace (`prop:E-trace-moyenne-R2`).

**Comptes retenus provisoirement.**

| Jalon | Déclarations écrites | Constantes ciblées | Contribution nette |
|---|---|---|---|
| E1 | 60 | 86 | +59 |
| E1b | 44 | 41 | +36 |
| E2a | 73 | 98 | +65 |
| E2b | 62 | 70 | +55 |
| **Cumul E** | **239** | **295** | **+215** |

Audit global IWS : 2234 théorèmes. Les inventaires ciblés sont conservés pour la réconciliation
exhaustive de E4.
