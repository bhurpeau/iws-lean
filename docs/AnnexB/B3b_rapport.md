# Annexe B — B3b : bornitude hybride conditionnelle (`Boundedness.lean`)

- **Statut** : **validé** (message « Annexe B — Validation de B3b et ouverture de B4 »), commité
  sur `annexe-b/b3b` (issue de `70973b4`, B3a). Les 48 déclarations écrites, les résultats
  rapportés, le placement des témoins dans `Boundedness.lean` et les éléments d'audit sont validés.
  Aucune preuve n'est à refaire. **PR-B-franch est levé** comme point de vigilance (§ 4.1) ; le
  témoin est validé dans sa portée exacte (§ 1.8).
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_B.tex` au tag `iws-notations-v1.0` (`6ec4905`) :
  - `annexe-energie-combinaison` (combinaison flot/sauts, enveloppe `R̂`, premier franchissement) ;
  - `prop:B-bornitude-conditionnelle` (proposition encadrée) ;
  - `annexe-energie-limites` (forme `(Z_R^♯)`).
- **Dossiers** : `B0_conception.md` (V-B7, V-B11), `B0_propositions.md` (PR-B-A, PR-B-franch,
  E-B-nonvac, CN-B-ZR, CN-B-ζ, PD-B-ν), `B1_rapport.md`, `B2_rapport.md`, `B3a_rapport.md`.
- **Aucun manuscrit** n'est modifié, ni aucun module validé, script historique ou copie `tex/`.

B3b établit la **bornitude** de l'énergie `ℒ` le long de toute exécution hybride de Carathéodory
de A, sous les hypothèses corrigées (CN-B-ZR, CN-B-ζ). Il ne revendique **ni convergence, ni
stabilité, ni attracteur**, et **rien** pour le régime principal `λ = 2`.

## 1. Résultats démontrés

Module : `IWS/AnnexB/Boundedness.lean`, 741 lignes, espace `IWS.AnnexB`, importe
`IWS.AnnexB.Dwell` et `IWS.Core.Hybrid.Existence`.

**48 déclarations écrites** : 42 théorèmes, 5 définitions et 1 structure (`Prop`).

### 1.1 Majorant de flot `F_T` (section `FlowBound`)

`flowBound P T x := e^{-2aT} x + R_∞ (1 - e^{-2aT})`, `R_∞ = b/(2a)` (forme exacte de B2,
`flowBound_eq` par `rfl`).

| Nom | Énoncé |
|---|---|
| `flowBound_zero` | `F_0(x) = x` |
| `flowBound_comp` | `F_{T₁}(F_{T₂}(x)) = F_{T₁+T₂}(x)` (composition) |
| `flowBound_mono` | `x ≤ y ⇒ F_T(x) ≤ F_T(y)` (monotonie) |
| `exp_neg_two_a_le_one` | `T ≥ 0 ⇒ e^{-2aT} ≤ 1` |
| `flowBound_le_max` | `T ≥ 0 ⇒ F_T(x) ≤ max(x, R_∞)` |
| `flowBound_mul_le` | `T ≥ 0`, `J ≥ 1` ⇒ `F_T(Jx) ≤ J F_T(x)` |
| `flowBound_nonneg` | `T ≥ 0`, `x ≥ 0` ⇒ `F_T(x) ≥ 0` |
| `flowBound_le_self` | `R_∞ ≤ x ⇒ F_T(x) ≤ x` |
| `flowBound_le_weak` | `F_T(x) ≤ e^{-2aT}x + b/(2a)` (forme du manuscrit) |
| `pow_one_add_q_le_rJ` | `c ≤ N ⇒ (1+q)^c ≤ r_J` |
| `one_le_pow_one_add_q` | `1 ≤ (1+q)^c` |
| `flowBound_eq` | dépliage `F_T(x) = e^{-2aT}x + b/(2a)(1-e^{-2aT})` |

### 1.2 Fenêtres semi-ouvertes (section `Windows`)

`winStart t₀ T t := t₀ + ⌊(t - t₀)/T⌋₊ · T` : début de la fenêtre `[t₀+nT, t₀+(n+1)T)`
contenant `t`.

| Nom | Énoncé |
|---|---|
| `winStart_eq` | `t₀+nT ≤ t < t₀+(n+1)T ⇒ w(t) = t₀+nT` |
| `winStart_le` | `t₀ ≤ t ⇒ w(t) ≤ t` |
| `lt_winStart_add` | `t < w(t) + T` |
| `le_winStart` | `t₀ ≤ w(t)` |
| `winStart_eq_of_le` | `w(t) ≤ a ≤ t ⇒ w(a) = w(t)` (même fenêtre) |

### 1.3 Fenêtres à l'intérieur d'un segment (section `SegmentWindows`)

| Nom | Énoncé |
|---|---|
| `pow_mul_flowBound_le` | `c ≤ N`, `r_J e^{-2aT} ≤ 1/2`, `2r_J R_∞ ≤ R` ⇒ `(1+q)^c F_T(R) ≤ R` (retour sous `R` en fin de fenêtre, via `window_step` de B1) |
| `segment_window` | sur un segment `[a,b]` où `ℒ(t₂) ≤ F_{t₂-t₁}(ℒ(t₁))` et `ℒ(a) ≤ (1+q)^c F_{a-w(a)}(R)`, `c ≤ N` : pour tout `t ∈ [a,b]`, `ℒ(t) ≤ (1+q)^{c'} F_{t-w(t)}(R)` avec `c' = c` si `t` est dans la fenêtre de `a`, `c' = 0` sinon |

### 1.4 Hypothèses regroupées

`BoundednessHyp P κ₃ r_V u x₀ R : Prop` regroupe :
- `energy : EnergyHyp P` (contient `EpsAdm`, donc `(S)`) ;
- `hzeta : 0 ≤ ζ` (**CN-B-ζ**) ;
- `flow : FlowHyp …` (A : entrée mesurable bornée par `u_max`, signes des paramètres) ;
- paramètres de saut de A : `hTheta : 0 < Θ`, `hrP0 : 0 ≤ r_P`, `hrP1 : r_P < 1`,
  `hrV0 : 0 ≤ r_V`, `hrV1 : r_V ≤ 1` ;
- état initial : `hP0 : 0 ≤ P_i(x₀)`, `htau0 : ‖τ_i(x₀)‖ ≤ τ̄`, `htaubar : α√d/β ≤ τ̄`,
  `hL0 : ℒ(x₀) ≤ R`.

`ZRwin R T` (**CN-B-ZR**, PD-B-ν) est un argument **séparé** `hZ` :
`0 < T`, `T·ν(R̂) ≤ (1-r_P)Θ`, `r_J e^{-2aT} ≤ 1/2`, `2r_J R_∞ ≤ R`.
`ν = 0` n'est **pas** exclu. Le lemme `BoundednessHyp.R_nonneg` donne `0 ≤ R`.

### 1.5 Invariant d'enveloppe (section `Invariant`)

- `jumpsInWindow e T j t` : nombre d'indices `m < j` tels que `w(t) ≤ segStart(m+1)`, c'est-à-dire
  de sauts **déjà effectués** dans la fenêtre courante au point hybride `(t,j)`.
- `EnvInv e R T j t` :
  `ℒ(t,j) ≤ (1+q)^{jumpsInWindow} · F_{t-w(t)}(R)` **et** `jumpsInWindow ≤ N`.

| Nom | Énoncé |
|---|---|
| `t0_le_segStart` | `t₀ ≤ segStart j` |
| `EnvInv.le_Rhat` | `EnvInv ⇒ ℒ ≤ R̂ = r_J(R + R_∞)` |
| `envInv_start` | invariant en `(t₀, 0)` |
| `envInv_after_jump` | invariant sur les segments `≤ j` (et pas `≤ j`) ⇒ invariant en `(segStart(j+1), j+1)` |
| `envInv_segment` | invariant en `segStart j` + estimation de flot ⇒ invariant sur `[segStart j, b]` |
| `envInv_steps` | récurrence : pas `≤ k` ⇒ invariant sur tous les segments `≤ k` |
| `envInv_segStart` | invariant en tout début de segment précédé de pas |
| `envInv_of_mem` | **invariant en tout point du domaine hybride** (pas et flot final) |

### 1.6 Proposition finale et corollaires (section `Final`)

Énoncés exacts (variables : `e : HybridExecution G0 λ γ₀ γ₁ α β ζ κ₁ κ₂ κ₃ u Θ r_P r_V t₀ x₀`,
`[NeZero N]`) :

```lean
theorem lyapL_le_Rhat (H : BoundednessHyp P kappa3 rV u x0 R) (hZ : P.ZRwin R T)
    {p : ℝ × ℕ} (hpD : p ∈ hybridDomain e) :
    lyapL P.lam P.eps (stateVecToContinuousState (e.state p.2 p.1)) ≤ P.Rhat R

theorem norm_H_le_of_mem (H …) (hZ …) (hpD …) (i : Fin N) :
    ‖(stateVecToContinuousState (e.state p.2 p.1)).H i‖ ≤ √(2 * P.Rhat R / (P.cminus * P.m0))

theorem norm_V_le_of_mem (H …) (hZ …) (hpD …) (i : Fin N) :
    ‖(stateVecToContinuousState (e.state p.2 p.1)).V i‖ ≤ √(2 * P.Rhat R / P.cminus)

theorem lyapL_le_R_at_window_start (H …) (hZ …) (hpD : p ∈ hybridDomain e) (n : ℕ)
    (ht : p.1 = t0 + n * T) (hfirst : ∀ m < p.2, e.segStart (m + 1) < p.1) :
    lyapL … (e.state p.2 p.1) ≤ R

theorem lyapL_le_Rhat_of_ZRsharp (H …) (hnu : 0 < P.nu (P.Rhat R)) (hZ : P.ZRsharp R)
    (hpD …) : lyapL … ≤ P.Rhat R

theorem lyapL_le_prefix (h : EnergyHyp P) (hzeta : 0 ≤ P.zeta) (hp : FlowHyp …)
    (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1) (h0 : ∀ i, ‖τ_i(x₀)‖ ≤ τ̄) (hα : α√d/β ≤ τ̄)
    (h1 : (t1, j1) ∈ hybridDomain e) (hj : j1 ≤ j2) :
    ∀ t2, (t2, j2) ∈ hybridDomain e → t1 ≤ t2 →
      ℒ(t2, j2) ≤ (1 + P.q) ^ (j2 - j1) * flowBound P (t2 - t1) (ℒ(t1, j1))

theorem exists_execution_lyapL_le_Rhat (H …) (hZ …) (G0 : Graph N) (t0 : ℝ)
    (hx0 : ∀ i, P_i(x₀) ≤ Θ) :
    ∃ e, IsCaratheodoryExecution e ∧ (∀ t ≥ t0, ∃ j, (t, j) ∈ hybridDomain e)
      ∧ ∀ p ∈ hybridDomain e, ℒ(e.state p.2 p.1) ≤ P.Rhat R
```

Autres déclarations : `t0_le_of_mem`, `not_step_and_finalFlow` (un indice n'est pas à la fois
un pas et le flot final), `lyapL_le_flow_of_mem` (estimation de flot entre deux points d'un même
indice), `lyapL_le_prefix_weak` (forme du manuscrit
`ℒ_fin ≤ (1+q)^k [e^{-2aT}ℒ_début + b/(2a)]`).

- `lyapL_le_Rhat` est la **proposition `prop:B-bornitude-conditionnelle`**, sous sa forme
  corrigée. Elle vaut en **tout** point du domaine hybride de **toute** exécution, puisque
  l'appartenance au domaine encode déjà l'admissibilité de Carathéodory de tous les pas qui
  précèdent (`IsCaratheodoryStep`) et du segment courant (pas ou flot final).
- `lyapL_le_prefix` est la **combinaison** `annexe-energie-combinaison` à **facteur exact** :
  `t₂ - t₁` est la durée cumulée de flot (les sauts sont instantanés), `j₂ - j₁` le nombre de
  sauts.
- `exists_execution_lyapL_le_Rhat` combine la proposition avec l'existence et l'unicité de A
  (`exists_unique_caratheodoryExecution`) : pour un état initial admissible de A
  (`0 ≤ P_i(x₀) ≤ Θ`), l'unique exécution existe pour tout `t ≥ t₀` et reste bornée.

### 1.7 Témoin conjoint de non-vacuité (section `Witness`, E-B-nonvac)

- `witnessParams N d Θ` : `λ = 0`, `γ₀ = 1`, `γ₁ = 0`, `α = β = 1`, **`ζ = 0`, `u_max = 0`**
  (sans forçage), `κ₁ = κ₂ = 1`, seuil `Θ`, `r_P = 1/2`, `τ̄ = √d`, `ε = 1/8`.
- `witness_energyHyp Θ : EnergyHyp (witnessParams N d Θ)`, donc `(S)` : `μ = 0`, `m₀ = 1`,
  `Γ̄ = 1`, `0 < 1/8` admissible.
- `witness_Rinf Θ : R_∞ = 0` (`B = 0`, donc `b = 0`).
- `exists_witness [NeZero N] G0 t0 x0 (hτ : τ(x₀) = 0) (hP : 0 ≤ P_i(x₀))` : il existe
  `P, R, T` avec
  - `λ = 0`, `ζ = 0`, `u_max = 0`, `κ₁ > 0`, `κ₂ > 0`, `R > 0`, **`ν(R̂) > 0`** ;
  - `BoundednessHyp P 1 (1/2) 0 x₀ R` (entrée nulle, `κ₃ = 1`, `r_V = 1/2`) ;
  - `ZRwin R T` ;
  - `P_i(x₀) ≤ Θ` (admissibilité initiale de A) ;
  - une exécution de Carathéodory de A issue de `x₀`, définie pour tout `t ≥ t₀`, avec
    `ℒ ≤ R̂` sur tout son domaine.

  Construction : `R = ℒ(x₀) + 1`, `T = log(2r_J)/(2a)` (donc `r_J e^{-2aT} = 1/2`),
  `Θ = 2Tν(R̂) + ∑ P_i(x₀) + 1`. `H` et `V` initiaux sont **quelconques**.

Toutes les hypothèses sont vérifiées effectivement : énergie (`EnergyHyp`), séjour
(`T·ν(R̂) ≤ (1-r_P)Θ`), contraction (`r_J e^{-2aT} ≤ 1/2`), `2r_J R_∞ ≤ R`, borne initiale
`ℒ(x₀) ≤ R`, trace initiale, admissibilité de A.

**Portée** : un seul régime, `λ = 0` et `B = 0`. Rien n'est revendiqué pour `λ = 2`, ni pour
`B > 0`.

### 1.8 Portée validée du témoin

- **Hypothèses exactes conservées** : paramètres `witnessParams N d Θ` (avec `Θ` construit),
  `κ₃ = 1`, `r_V = 1/2`, entrée nulle ; **trace initiale nulle** (`hτ`) ; pressions initiales
  positives (`hP`) ; borne énergétique initiale `ℒ(x₀) ≤ R` assurée par le choix `R = ℒ(x₀) + 1`.
- **Liberté de `H` et `V` initiaux** : elle s'entend **sous les conditions du témoin** (trace nulle,
  pressions positives, paramètres ci-dessus), et parce que `R`, puis `T` et `Θ`, sont choisis
  **après** `x₀`. Ce n'est pas une uniformité en `x₀` à paramètres fixés.
- **Trois choses distinctes** :
  1. la **satisfaction des hypothèses** de la proposition finale (non-vacuité) ;
  2. l'**existence d'une exécution bornée** (par A et la proposition) ;
  3. l'**occurrence effective** de sauts (Kairos) : **non établie**. Le témoin n'affirme pas qu'un
     saut a lieu ; une exécution sans saut satisfait la conclusion.
- Rien n'est revendiqué pour `B > 0` ni pour `λ = 2`. Aucun témoin supplémentaire.

## 2. Conventions hybrides

- **Domaine** : celui de A, `hybridDomain e`. Un point `(t,j)` y appartient si tous les indices
  `< j` sont des pas de Carathéodory et si `t` est dans le segment `j` (pas `[segStart j,
  segStart(j+1)]`, ou flot final `[segStart j, ∞)`).
- **Fenêtres** : semi-ouvertes `[t₀+nT, t₀+(n+1)T)`, issues de `t₀` (`winStart`).
- **Sauts** : le saut d'indice `m` a lieu au temps `segStart(m+1)`. Il appartient à la fenêtre
  courante de `(t,j)` si et seulement si `m < j` et `w(t) ≤ segStart(m+1)`. Un saut exactement à
  une frontière `t₀+nT` appartient à la fenêtre qui **commence** en ce point (semi-ouverture).
  Comme `segStart(m+1) ≤ t` pour `m < j`, aucun saut n'est compté dans deux fenêtres, ni omis.
- **Cascades** : plusieurs indices au même temps. Chaque indice est un point distinct du domaine,
  et l'invariant est établi en chacun, y compris les états intermédiaires.
- **Segments de durée nulle** : traités comme les autres par `envInv_segment` (intervalle
  `[a,a]`).
- **Segment coupé par une fenêtre** : `segment_window` découpe aux frontières `t₀+nT` intérieures
  au segment. À chaque frontière, le compteur repasse à `0` et la borne repasse sous `R` par
  `pow_mul_flowBound_le`.
- **État de référence à une frontière** : l'état **pré-saut** au temps `t₀+nT`, c'est-à-dire
  l'état d'indice `j` tel qu'aucun saut d'indice `< j` n'a lieu à cet instant (`hfirst` dans
  `lyapL_le_R_at_window_start`). C'est en cet état que `ℒ ≤ R`.
- **Flot final** : traité dans `envInv_of_mem` par `envInv_segment` sur `[segStart j, t]`, avec
  `lyapL_le_finalFlow` (B2).

## 3. Structure de la preuve

1. **Initialisation** (`envInv_start`) : en `(t₀,0)`, `w = t₀`, aucun saut compté,
   `F_0(R) = R ≥ ℒ(x₀)`.
2. **Flot** (`envInv_segment`) : sur un segment, l'estimation de B2
   (`lyapL_le_step` / `lyapL_le_finalFlow`) et `segment_window` propagent l'invariant.
   - Dans la fenêtre de départ, le compteur ne change pas et `F` se compose.
   - Après une frontière, on repart de `ℒ ≤ R` avec un compteur nul.
3. **Saut** (`envInv_after_jump`).
   1. **Comptage d'abord** : l'ensemble `S` des sauts d'indices `≤ j` dans la fenêtre courante,
      **y compris le saut `j` lui-même**, est de cardinal `≤ N` par `card_jumps_window_le` (B3a).
      L'hypothèse énergétique de B3a n'est requise que sur les segments `m ≤ j`, c'est-à-dire
      sur des états **pré-saut** couverts par l'hypothèse de récurrence. L'état post-saut n'est
      **pas** utilisé.
   2. **Borne de saut** ensuite : `ℒ⁺ ≤ (1+q)ℒ⁻` (B1, `lyapL_fullJumpStep_le`), appliquée à
      l'état pré-saut, et le compteur augmente de un.
4. **Récurrence sur l'indice hybride** (`envInv_steps`) : de `k` à `k+1`, on applique le pas 3
   puis le pas 2.
5. **Tout point du domaine** (`envInv_of_mem`), puis **enveloppe** (`EnvInv.le_Rhat`) :
   `(1+q)^c F(R) ≤ r_J max(R, R_∞) ≤ r_J(R + R_∞) = R̂`.

## 4. Non-circularité (PR-B-franch, V-B7)

L'objection de V-B7 est que « tant que `ℒ ≤ R̂`, une fenêtre contient au plus `N` sauts » serait
circulaire. La formalisation l'évite ainsi :

- l'invariant porté par la récurrence est **plus fort** que `ℒ ≤ R̂` : il contient le compteur
  exact et le facteur `(1+q)^c F_{t-w}(R)` ;
- pour prolonger l'invariant au-delà du saut `j`, on ne fait appel qu'à :
  - l'invariant sur les segments `0..j`, d'où `ℒ ≤ R̂` sur ces segments, ce qui suffit à B3a
    pour compter **tous** les sauts d'indices `≤ j` de la fenêtre, **y compris le saut
    critique `j`** ;
  - la borne de saut, qui ne lit que l'état pré-saut ;
- aucune propriété de l'état post-saut n'intervient avant d'être établie. La récurrence est bien
  fondée sur `ℕ`, l'indice hybride.

Les **quatre exigences** de V-B7 sont satisfaites :
1. saut critique inclus dans le comptage, sans borne post-saut ;
2. cascades traitées, puisque chaque indice est un pas de la récurrence ;
3. convention semi-ouverte fixée (§ 2) ;
4. conclusion sur **tous** les états du domaine hybride, états intermédiaires de cascade compris.

### 4.1 Clôture de PR-B-franch (validée)

Le **point de vigilance scientifique** PR-B-franch est **levé**. PR-B-franch est **conservé** comme
**précision** relative à la démonstration du manuscrit (`annexe-energie-combinaison`), dont
l'« argument de premier franchissement » reste une esquisse. La démonstration certifiée est la
suivante :

- **Récurrence sur les indices hybrides** (`envInv_steps`, `envInv_segStart`, `envInv_of_mem`) :
  la propriété `D(k)` = « l'invariant vaut sur tous les segments d'indices `≤ k` » est établie par
  récurrence sur `k ∈ ℕ`, et non sur un « premier instant de franchissement » réel.
- **Suivi exact du nombre de sauts** : l'invariant `EnvInv` porte le compteur
  `jumpsInWindow e T j t` (sauts d'indices `< j` dans la fenêtre courante), la borne
  `(1+q)^c F_{t-w(t)}(R)` et `c ≤ N`.
- **Conventions aux frontières** : fenêtres semi-ouvertes `[t₀+nT, t₀+(n+1)T)` ; un saut au temps
  `t₀+nT` appartient à la fenêtre qui commence en ce point ; l'état de référence est l'état
  pré-saut (§ 2).
- **Aucune hypothèse énergétique sur l'état résultant du saut critique** : le comptage de B3a
  (`card_jumps_window_le`) n'exige l'enveloppe que sur les segments `m ≤ j`, états pré-saut ; la
  borne de saut ne lit que l'état pré-saut.
- **Non-circularité** : l'énoncé prolongé (invariant en `(segStart(j+1), j+1)`) n'est utilisé
  qu'après avoir été établi à partir de `D(j)` seulement ; la récurrence est bien fondée sur `ℕ`.

**Non-Zénonicité.** Elle n'intervient **pas** dans la preuve de bornitude elle-même
(`lyapL_le_Rhat`) : chaque point du domaine a un indice fini. Elle n'intervient que dans le
corollaire d'existence (couverture de `[t₀, ∞)`), par le résultat de A. **Aucune généralisation aux
exécutions zénoniques n'en est déduite** : le domaine considéré est celui de `HybridExecution` de A,
et rien n'est affirmé sur le comportement à un éventuel temps d'accumulation.

**Non-Zeno** : **non utilisé**. Tout point du domaine a un indice fini `j`, et la récurrence porte
sur `j`. La couverture `∀ t ≥ t₀, ∃ j` du corollaire d'existence provient de A
(`exists_unique_caratheodoryExecution`) et non d'un argument de B.

## 5. Écarts par rapport à B0 et au manuscrit

| Point | Manuscrit / B0 | B3b | Nature |
|---|---|---|---|
| Condition de fenêtre | `(Z_R^♯)` | `ZRwin` principale ; `(Z_R^♯)` en corollaire si `ν(R̂) > 0` | CN-B-ZR, PD-B-ν (déjà validés) |
| `ζ` | implicite | `0 ≤ ζ` explicite | CN-B-ζ (déjà validé) |
| `ν = 0` | — | non exclu par `ZRwin` | conforme à la consigne |
| Premier franchissement | esquisse | récurrence sur l'indice hybride avec invariant compté | PR-B-franch : précision de rédaction |
| Portée | « pour tout `t` » | tout point `(t,j)` du domaine hybride, `t ≥ t₀`, toute exécution de Carathéodory | PR-B-A (déjà validé) |
| Combinaison | `ℒ_fin ≤ (1+q)^k[e^{-2aT}ℒ_début + b/(2a)]` | facteur exact `(1+q)^{j₂-j₁}F_{t₂-t₁}` et forme faible du manuscrit | renforcement, sans changement d'énoncé |
| Témoins | `Witness.lean` optionnel (B0, § 6) | section `Witness` de `Boundedness.lean` | choix d'architecture : pas de module supplémentaire |
| Hypothèse d'état initial | `ℒ(0) ≤ R` | `ℒ(x₀) ≤ R`, trace `‖τ_i(x₀)‖ ≤ τ̄`, `α√d/β ≤ τ̄`, `P_i(x₀) ≥ 0` | héritées de B2 (borne de trace) et de A |

Aucun énoncé ni aucune définition antérieurs ne sont modifiés.

## 6. Difficultés

**Mathématiques.**
1. **Circularité** du premier franchissement : levée par l'invariant compté (§ 4).
2. **Segment coupé par une frontière** : la borne doit redescendre sous `R` au milieu d'un
   segment de flot. `segment_window` procède par récurrence sur les frontières `t₀+nT`
   intérieures et utilise la composition de `F`.
3. **Témoin** : `T` et `R` sont calculés avec `Θ = 1`, puis `Θ` est choisi assez grand.
   `a`, `r_J`, `R̂` et `ν` ne dépendent pas de `Θ` ; Lean le vérifie par réduction définitionnelle
   entre `witnessParams N d 1` et `witnessParams N d Θ`.
4. **Hypothèse de trace nulle du témoin** (`hτ`) : elle est imposée pour vérifier `‖τ_i(x₀)‖ ≤ τ̄`
   simplement. Elle ne restreint ni `H` ni `V`.

**Techniques.**
1. `card_jumps_window_le` : arguments implicites `e` et `s` non synthétisables, passés
   explicitement.
2. `rw` provoque une erreur de motif sur `segStart` : remplacé par une transitivité.
3. `if_pos` et `ite_cond_eq_*` dépréciés ou inadaptés : remplacés par `split_ifs`.
4. `push_neg` déprécié : remplacé par `rw [not_le]`.
5. Témoin : le type de l'entrée nulle `fun (_ : ℝ) (_ : Fin N) => 0` doit être annoté pour
   inférer `N`.
6. `ZRwin` est d'abord placé dans `BoundednessHyp`, puis sorti en argument séparé pour permettre
   le corollaire `(Z_R^♯)`.
7. Aucune augmentation de `maxHeartbeats` ou de `maxRecDepth`.

## 7. Compilation et audits

**Compilation.**
- `lake env lean IWS/AnnexB/Boundedness.lean` : aucun avertissement, aucune erreur.
- `lake build` : **succès, 6760 jobs**. Seuls subsistent les avertissements préexistants de
  `AnnexL/Geometry.lean`.
- `IWS.lean` : une ligne ajoutée, `import IWS.AnnexB.Boundedness`.
- Aucun `sorry`, `admit` ou `axiom` dans le module.

**Audit ciblé** (`scripts/AuditB3b.lean`, archive `audits/AuditB3b-lean-4.36.0.txt`) :
**76** constantes non internes, soit 65 théorèmes, 8 définitions et 3 autres.

| Catégorie | Nombre | Détail |
|---|---|---|
| Écrites | 48 | 42 théorèmes, 5 définitions, 1 structure |
| Engendrées : projections de `BoundednessHyp` | 12 | `energy … hL0`, théorèmes |
| Engendrées : constructeur et récurseurs | 4 | `mk`, `rec`, `casesOn`, `recOn` |
| Engendrées : `match` | 1 | `envInv_segStart.match_1_1` |
| Engendrées : lemmes d'équation de B3b | 3 | `flowBound.eq_1`, `jumpsInWindow.eq_1`, `witnessParams.eq_1` |
| Engendrées : lemmes d'équation de B1 | 8 | `EnergyParams.{B,EpsAdm,Gbar,Rinf,b,m0,mu}.eq_1`, `IWS.L_M.eq_1` |

- Les 8 lemmes d'équation de définitions de B1 sont engendrés **pour la première fois** par les
  `simp` du témoin. Ce **ne sont pas des déplacements** :
  - `AuditB1` est identique octet pour octet ;
  - l'audit global augmente exactement du nombre de théorèmes attribués à B3b.
- Toutes les constantes dépendent de `[Classical.choice, Quot.sound, propext]`. Aucun axiome
  hors liste.

**Audit global** : **2019** théorèmes (+65 = les 65 théorèmes ciblés), aucun `sorryAx`,
**aucun déplacement d'attribution**.

**Non-régression.**
- 25 lignes historiques `#print axioms` identiques.
- Identiques octet pour octet : `AuditB1`, `AuditB2`, `AuditB3a`, L1–L3, HK1a/b,
  LeanForControl.
- Identiques en contenu (`compare_audit_inventory.py`, `compare_abstract_audit.py`) :
  LCertification, HK2–HK4, HKAttribution, HKEquations, ScalarInstance, AnnexG.
- Seuls écarts : `CIRC` (HK5) et `CHOICE` (G11b), déjà validés.

**Intégrité.**
- `lakefile.toml` : changement local préservé (SHA-1 du diff `6c154e3c…`).
- Inchangés : `tex/`, toolchain, manifeste, tags, `main` ; dépôt IWS propre.

**Comptes provisoires cumulés.**

| Jalon | Déclarations écrites | Constantes ciblées | Théorèmes globaux |
|---|---|---|---|
| B1 | 145 | 183 | +123 |
| B2 | 32 | 42 | +35 |
| B3a | 27 | 28 | +26 |
| B3b | 48 | 76 | +65 |
| **Cumul B** | **252** | **329** | **+249** (audit global 2019) |

Trois déplacements d'attribution restent à réconcilier en B4 : `F_A_H.eq_1`,
`jumpNode.congr_simp`, `Mmat_apply.eq_1`. B3b n'en ajoute aucun.

**Fichiers.**
- Créés :
  - `IWS/AnnexB/Boundedness.lean` ;
  - `scripts/AuditB3b.lean` ;
  - `audits/AuditB3b-lean-4.36.0.txt` ;
  - `docs/AnnexB/B3b_rapport.md`.
- Modifié : `IWS.lean`.

## 8. Périmètre et prochain objectif

- **Revendiqué** : la **bornitude** conditionnelle (`ℒ ≤ R̂`, bornes sur `H_i` et `V_i`) sur tout
  le domaine hybride de toute exécution de Carathéodory de A, sous `BoundednessHyp` et `ZRwin`
  (ou `(Z_R^♯)` si `ν(R̂) > 0`), et un témoin conjoint (`λ = 0`, `B = 0`).
- **Non revendiqué** :
  - ni convergence, ni stabilité, ni attracteur ;
  - rien pour `λ = 2` (question ouverte préservée) ni pour `B > 0` ;
  - rien de numérique.
- Points ouverts inchangés : K3, OI-K1, OI-K2, R-G0-17, S1/N5.
- Après validation : commit de B3b, sans `lakefile.toml`, push sur `annexe-b/b3b`, puis
  ouverture de B4 (certification) sur `annexe-b/b4`.

**Comptes provisoires retenus à la validation** : B1 145/183, B2 32/42, B3a 27/28, B3b 48/76 ;
cumul B 252 déclarations écrites, 329 constantes ciblées ; contribution globale B 249 théorèmes ;
audit global IWS 2019.
