# Annexe E — E2c : existence du cycle de l'interface R2 (E-E-cyc)

## Cadre

- **Date** : 6 décembre 2026.
- **Branche** : `annexe-e/e2c`, issue de `annexe-e/e2b` = `8d88968` (E2b validé, poussé), dans
  l'arbre de travail séparé `iws-lean-e0`.
- **Statut** : **validé** (voir § 11). E3a.1, E3a.2 et E3b ne sont pas
  engagés.
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_E.tex`, tag `iws-notations-v1.0` (`6ec4905`),
  `annexe-r2-cycle-fixe`, l. 943–964 (équation de la période ; cycle « attractif » constaté
  numériquement ; « l'unicité et l'attractivité globales du cycle […] ne sont pas démontrées »).
- **Dossier de référence** : E0 amendé, proposition **E-E-cyc** (retenue) ; E2a et E2b validés.

**Fichiers créés ou modifiés (non commités).**

| Fichier | Nature |
|---|---|
| `IWS/AnnexE/CycleExistence.lean` | **Créé** (218 lignes) : 15 théorèmes, aucune définition, aucun lemme privé |
| `IWS.lean` | **Modifié** : une ligne, `import IWS.AnnexE.CycleExistence` |
| `scripts/AuditE2c.lean` | **Créé** : audit ciblé, sur le modèle de `AuditE2b.lean` |
| `audits/AuditE2c-lean-4.36.0.txt` | **Créé** : archive de l'audit ciblé |
| `docs/AnnexE/E2c_rapport.md` | **Créé** : le présent rapport |

**Préservés.** Aucun manuscrit, module certifié, script historique, copie `tex/`, tag ni
dépendance n'est modifié. `EventInterface.lean` (E2a) et `Cycle.lean` (E2b) ne sont pas modifiés.
Dans l'arbre principal, `README.md` (CD0) et `lakefile.toml` sont intacts.

**Choix d'architecture.** Module **séparé et additif** `CycleExistence.lean`, qui importe
seulement `IWS.AnnexE.Cycle`. Raisons : `Cycle.lean` est validé et reste inchangé octet pour
octet ; l'existence est un résultat nouveau (E-E-cyc) qu'il est utile d'isoler pour E4 ; le
module n'introduit aucune définition — il ne fait qu'établir des propriétés de `periodFun`,
`IsCycle` et `returnMap` déjà définis. Aucune théorie générale de la continuité des temps de
premier passage n'est développée, et aucune seconde preuve par continuité de `𝓡_g`.

## 1. Hypothèses

Les hypothèses du résultat principal sont exactement :

- `hP : P.Hyp` — `λ_χ, κ_χ, κ₃, Θ, w > 0` (E2a, inchangé) ;
- `hr : P.rχ ∈ Icc 0 1` — **y compris `r_χ = 0` et `r_χ = 1`** ;
- `hrP : P.rP < 1` — **aucune hypothèse `r_P ≥ 0`** n'est nécessaire ;
- `hg : P.gK < g`.

`g ≥ 0` en découle (`g_K > 0`). Pour la caractérisation du seuil, le **domaine admissible** est
`g ≥ 0`, `r_χ ∈ [0, 1]`, `r_P < 1` (§ 4.4).

## 2. Structure de la démonstration

| Étape | Théorème | Méthode | Réutilise |
|---|---|---|---|
| Encadrement | `le_pSol`, `pSol_chiStarPlus_mem_Icc` | `p` affine en `p₀` ; `p(·; χ₀, 0) ≥ 0` | `pSol_nonneg`, `pSol_le_bound` (E2a) ; `chiStarPlus_mem_Icc` (E2b) |
| Continuité | `continuousOn_periodFun` | décomposition `periodFun_eq` ; `cycDen > 0` | `hasDerivAt_kern` (E2a) ; `cycDen_pos` (E2b) |
| Limite en `0⁺` | `tendsto_periodFun_zero` | gendarmes entre deux fonctions continues valant `r_PΘ - Θ` en `0` | encadrement |
| Limite en `+∞` | `tendsto_periodFun_atTop` | `|χ*⁺ - χ∞| ≤ χ∞`, `kern → 0`, `e^{-κ₃Δ} → 0` | `tendsto_kern` (E2a, deux cas) ; `chiStarPlus_mem_Icc` (E2b) |
| Zéro | `exists_periodFun_eq_zero` | valeurs intermédiaires sur `[a, b] ⊂ (0, ∞)` | `Theta_lt_pInf_iff`, `gK_pos` (E2a) |
| Cycle | `exists_isCycle` | | `isCycle_iff` (E2b), donc l'unimodalité de E2a |
| Point fixe | `exists_returnMap_fixed` | | `returnMap_of_isCycle` (E2b) |
| Seuil | `exists_isCycle_iff`, `exists_returnMap_fixed_iff` | | `not_isFirstPassage_of_le_gK` (E2a), `exists_isCycle_of_returnMap_eq` (E2b) |
| Non-vacuité | `exists_trace_mean` | | `trace_mean_R2` (E2b) |

Aucun résultat de premier passage ni d'unimodalité n'est redémontré : le passage de « zéro de
`Ψ_g` » à « cycle effectif » est entièrement porté par `isCycle_iff` (E2b).

## 3. Les deux limites

### 3.1 Limite en `0⁺` (uniforme en `r_χ`)

Pour `Δ > 0`, `r_χ ∈ [0, 1]` et `g ≥ 0`, la borne `0 ≤ χ*⁺(Δ) ≤ χ∞` de E2b place la charge
initiale dans le domaine invariant, d'où

  `r_P Θ e^{-κ₃Δ} ≤ p(Δ; χ*⁺(Δ), r_PΘ) ≤ r_P Θ e^{-κ₃Δ} + p∞ (1 - e^{-κ₃Δ})`.

Les deux bornes sont continues en `Δ` et valent `r_PΘ` en `0` ; par encadrement,
`Ψ_g(Δ) → -(1 - r_P)Θ` quand `Δ → 0⁺`. La limite de `χ*⁺(Δ)` n'est **pas** étudiée : elle
dépend de `r_χ` (elle vaut `χ∞` si `r_χ = 0`, `0` si `r_χ > 0`), mais l'argument n'en a pas
besoin. Les cas dégénérés `r_χ = 0` et `r_χ = 1` sont donc couverts sans traitement séparé.

### 3.2 Limite en `+∞`

Par `periodFun_eq`,

  `Ψ_g(Δ) = [r_PΘ e^{-κ₃Δ} + p∞(1 - e^{-κ₃Δ}) - Θ] + c_χ (χ*⁺(Δ) - χ∞) kern(Δ)`.

Le premier terme tend vers `p∞ - Θ`. Le second est majoré en valeur absolue par
`c_χ χ∞ |kern(Δ)|`, qui tend vers `0` (`tendsto_kern`, qui traite déjà `κ₃ ≠ λ_χ` et
`κ₃ = λ_χ`). Aucune convergence de `χ*⁺(Δ)` n'est supposée ni démontrée : la borne uniforme
suffit. Sous `g > g_K`, `p∞ - Θ > 0` (`Theta_lt_pInf_iff`).

## 4. Résultats

### 4.1 Encadrement et continuité

| Théorème | Énoncé | Hypothèses |
|---|---|---|
| `pSol_eq_add` | `p(t; χ₀, p₀) = p₀ e^{-κ₃t} + p(t; χ₀, 0)` | aucune |
| `le_pSol` | `p₀ e^{-κ₃t} ≤ p(t; χ₀, p₀)` | `Hyp`, `χ₀ ∈ [0, χ∞]`, `t ≥ 0` |
| `pSol_chiStarPlus_mem_Icc` | encadrement du § 3.1 | `Hyp`, `r_χ ∈ [0,1]`, `g ≥ 0`, `Δ > 0` |
| `periodFun_eq` | décomposition du § 3.2 | aucune |
| `continuous_kern` | `kern` continue | aucune |
| `continuousOn_chiStarPlus` | `χ*⁺` continue sur `(0, ∞)` | `Hyp`, `0 ≤ r_χ` |
| `continuousOn_periodFun` | `Ψ_g` continue sur `(0, ∞)` | `Hyp`, `0 ≤ r_χ` |

### 4.2 Limites

| Théorème | Énoncé | Hypothèses |
|---|---|---|
| `tendsto_periodFun_zero` | `Ψ_g → -(1 - r_P)Θ` en `0⁺` | `Hyp`, `r_χ ∈ [0,1]`, `g ≥ 0` |
| `tendsto_periodFun_atTop` | `Ψ_g → p∞ - Θ` en `+∞` | `Hyp`, `r_χ ∈ [0,1]`, `g ≥ 0` |

Les signes viennent ensuite : `-(1 - r_P)Θ < 0` sous `r_P < 1` ; `p∞ - Θ > 0` sous `g > g_K`.

### 4.3 Existence

| Théorème | Énoncé | Hypothèses |
|---|---|---|
| `exists_periodFun_eq_zero` | `∃ Δ > 0, Ψ_g(Δ) = 0` | `Hyp`, `r_χ ∈ [0,1]`, `r_P < 1`, `g > g_K` |
| `exists_isCycle` | **E-E-cyc** : `∃ Δ > 0, IsCycle g Δ (χ*⁻(Δ))` | idem |
| `exists_returnMap_fixed` | `∃ χ⁺, 𝓡_g(χ⁺) = some χ⁺` | idem |

### 4.4 Caractérisation du seuil et non-vacuité

| Théorème | Énoncé | Hypothèses |
|---|---|---|
| `exists_isCycle_iff` | `(∃ Δ χm, IsCycle g Δ χm) ↔ g > g_K` | `Hyp`, `r_χ ∈ [0,1]`, `r_P < 1`, `g ≥ 0` |
| `exists_returnMap_fixed_iff` | `(∃ χ⁺, 𝓡_g(χ⁺) = some χ⁺) ↔ g > g_K` | idem |
| `exists_trace_mean` | `∃ Δ χm, Δ > 0 ∧ IsCycle g Δ χm ∧ θ̄ = κ_Q χ*⁻(Δ)/(βΔ)` | `Hyp`, `r_χ ∈ [0,1]`, `r_P < 1`, `g > g_K`, `β > 0` |

**Domaine admissible de la caractérisation.** `g ≥ 0`, `r_χ ∈ [0, 1]`, `r_P < 1`. Un « cycle »
est un `IsCycle` (premier passage effectif depuis `((1 - r_χ)χ⁻, r_PΘ)` et fermeture de la
charge) ; aucune restriction supplémentaire sur `χ⁻` n'est imposée, car sous ces hypothèses
`χ⁻ = χ*⁻(Δ) ∈ [0, χ∞]` est automatique (`isCycle_iff`, `chiStarMinus_mem_Icc`).
- Sens direct : pour `g ≤ g_K`, l'état post-saut `χ*⁺(Δ) ≤ χ∞`, `r_PΘ < Θ` n'a pas de premier
  passage (`not_isFirstPassage_of_le_gK`, E2a, sur le domaine de PD-E-χ).
- Le cas `g < 0` est **exclu** du domaine : `χ*⁺ ≤ χ∞` y est faux (`χ∞ < 0`), et la
  non-existence demanderait un argument distinct, non engagé. Il n'a pas de sens dans le modèle
  (intensité de couplage).

**Non-vacuité.** `exists_trace_mean` montre que, pour `g > g_K`, les hypothèses de
`trace_mean_R2` (E2b) sont satisfaites par au moins un cycle : `prop:E-trace-moyenne-R2` n'est
pas vide dans ce régime.

## 5. Portée et limites

- **E-E-cyc** est un **enrichissement analytique** : le manuscrit (l. 957–964) constate le cycle
  numériquement et précise que son existence générale n'est pas démontrée.
- **Ni unicité ni attractivité.** `Ψ_g` peut avoir plusieurs zéros ; l'existence d'un cycle ne
  dit rien de sa stabilité, ni de la convergence de la suite `exists_eventSequence` (E2a) ou
  d'une suite arbitraire d'événements vers lui.
- **Pas de Floquet.** L'existence du cycle de l'interface `(χ, p)` n'est pas la stabilité du
  receveur sur ce cycle (E3).
- **Pas d'appropriation.** Rien n'est conclu sur l'appropriation effective.
- Aucune valeur numérique (`g_K = 0,03608`, valeurs de `Δ(g)`, …) n'est formalisée.

## 6. Cas dégénérés

- **`r_χ = 0`** : `χ*⁻ = χ*⁺ = χ∞` (E2b). La limite en `0⁺` reste `-(1 - r_P)Θ` (encadrement
  uniforme) ; l'existence et la caractérisation s'appliquent.
- **`r_χ = 1`** : `χ*⁺ = 0` (E2b). Même conclusion.
- **`r_P ≤ 0`** : autorisé par les énoncés (seul `r_P < 1` est utilisé) ; le domaine physique
  `0 ≤ r_P < 1` de E0 y est contenu.

## 7. Écarts avec E0

- **Conforme à E-E-cyc** : zéro de `Ψ_g` par valeurs intermédiaires, puis identification au
  premier passage effectif par l'unimodalité. L'unimodalité intervient via `isCycle_iff` (E2b).
- **Plus général que prévu** : pas d'hypothèse `r_P ≥ 0` ; aucune hypothèse de convergence de la
  charge ; `r_χ = 0` traité sans cas particulier (le rapport E2b, § 6, signalait que `χ*⁺` ne
  tend pas vers `0` dans ce cas : l'encadrement contourne la difficulté).
- **Ajouts** : caractérisation `↔ g > g_K` (cycles et points fixes de `𝓡_g`) et non-vacuité de
  `trace_mean_R2`, demandées par la consigne de E2c.
- **Aucune difficulté mathématique nouvelle**, aucun énoncé validé modifié.
- **Difficultés techniques** (résolues) : `fun_prop` échouait sur `pSol` déplié (passage par la
  décomposition `periodFun_eq`) ; sens des lemmes `lt_mem_nhds` / `gt_mem_nhds` ; suppression de
  trois auxiliaires `match_*` engendrés par des filtrages dans des lambdas.

## 8. Compilation et audits

- **Vérification rapide** : `lake env lean IWS/AnnexE/CycleExistence.lean` sans erreur ni
  avertissement (le module n'importe que `IWS.AnnexE.Cycle` : aucun avertissement d'import).
- **Build intégral** : `lake build` réussi (6772 jobs).
- **Audit ciblé** `scripts/AuditE2c.lean` → `audits/AuditE2c-lean-4.36.0.txt` : **15 constantes**,
  toutes des théorèmes écrits (aucune définition, donc aucun lemme `eq_1`). Toutes dépendent
  exactement de `[Classical.choice, Quot.sound, propext]`. Aucun `sorryAx`.
- **Comptes pour E4** : 15 déclarations écrites ; 15 constantes ciblées ; contribution nette
  **+15**.
- **Audit global** (`AuditAxioms`) : **2249 théorèmes**, soit 2234 + 15 ; axiomes
  `[Classical.choice, Quot.sound, propext]` ; aucun `sorryAx`.
- **Rejeu des 29 scripts** :
  - **15 identiques octet pour octet** : `AuditB1`, `AuditB2`, `AuditB3a`, `AuditB3b`, `AuditE1`,
    `AuditE1b`, `AuditE2a`, `AuditE2b`, `AuditHK1a`, `AuditHK1b`, `AuditL1`, `AuditL2`, `AuditL3`,
    `AuditLeanForControl`, et `AuditE2c` (nouveau) ;
  - **11 identiques en contenu** : `AuditAnnexG`, `AuditBCertification`, `AuditBEquations`,
    `AuditHK2`, `AuditHK3a`, `AuditHK3b`, `AuditHK4`, `AuditHKAttribution`, `AuditHKEquations`,
    `AuditLCertification`, `AuditScalarInstance` ;
  - **3 écarts historiques de B4, inchangés** : `AuditAxioms` (ligne de synthèse seule),
    `AuditHKCertification` et `AuditScalarCertification` (sorties identiques octet pour octet à
    celles du rejeu E2b) ;
  - **aucun écart nouveau.**

### Cumul provisoire de E

| Jalon | Déclarations écrites | Constantes ciblées | Contribution nette |
|---|---|---|---|
| E1 | 60 | 86 | +59 |
| E1b | 44 | 41 | +36 |
| E2a | 73 | 98 | +65 |
| E2b | 62 | 70 | +55 |
| E2c | 15 | 15 | +15 |
| **Cumul E** | **254** | **310** | **+230** |

## 9. Signatures exactes

Dans `namespace IWS.AnnexE.R2Params`, variable `P : R2Params`.

```lean
theorem pSol_eq_add (g χ₀ p₀ t : ℝ) :
    P.pSol g χ₀ p₀ t = p₀ * exp (-P.κ₃ * t) + P.pSol g χ₀ 0 t

theorem le_pSol (hP : P.Hyp) {g χ₀ : ℝ} (hχ : χ₀ ∈ Icc 0 (P.chiInf g)) (p₀ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : p₀ * exp (-P.κ₃ * t) ≤ P.pSol g χ₀ p₀ t

theorem pSol_chiStarPlus_mem_Icc (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) {g Δ : ℝ}
    (hg : 0 ≤ g) (hΔ : 0 < Δ) :
    P.pSol g (P.chiStarPlus g Δ) (P.rP * P.Θ) Δ ∈
      Icc (P.rP * P.Θ * exp (-P.κ₃ * Δ))
        (P.rP * P.Θ * exp (-P.κ₃ * Δ) + P.pInf g * (1 - exp (-P.κ₃ * Δ)))

theorem periodFun_eq (g : ℝ) : P.periodFun g = fun Δ =>
    (P.rP * P.Θ * exp (-P.κ₃ * Δ) + P.pInf g * (1 - exp (-P.κ₃ * Δ)) - P.Θ) +
      P.cχ * (P.chiStarPlus g Δ - P.chiInf g) * P.kern Δ

theorem continuous_kern : Continuous P.kern

theorem continuousOn_chiStarPlus (hP : P.Hyp) (hr : 0 ≤ P.rχ) (g : ℝ) :
    ContinuousOn (P.chiStarPlus g) (Ioi 0)

theorem continuousOn_periodFun (hP : P.Hyp) (hr : 0 ≤ P.rχ) (g : ℝ) :
    ContinuousOn (P.periodFun g) (Ioi 0)

theorem tendsto_periodFun_zero (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) {g : ℝ} (hg : 0 ≤ g) :
    Tendsto (P.periodFun g) (𝓝[>] 0) (𝓝 (-((1 - P.rP) * P.Θ)))

theorem tendsto_periodFun_atTop (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) {g : ℝ} (hg : 0 ≤ g) :
    Tendsto (P.periodFun g) atTop (𝓝 (P.pInf g - P.Θ))

theorem exists_periodFun_eq_zero (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) (hrP : P.rP < 1)
    {g : ℝ} (hg : P.gK < g) : ∃ Δ, 0 < Δ ∧ P.periodFun g Δ = 0

theorem exists_isCycle (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) (hrP : P.rP < 1) {g : ℝ}
    (hg : P.gK < g) : ∃ Δ, 0 < Δ ∧ P.IsCycle g Δ (P.chiStarMinus g Δ)

theorem exists_returnMap_fixed (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) (hrP : P.rP < 1)
    {g : ℝ} (hg : P.gK < g) : ∃ χp, P.returnMap g χp = some χp

theorem exists_isCycle_iff (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) (hrP : P.rP < 1) {g : ℝ}
    (hg : 0 ≤ g) : (∃ Δ χm, P.IsCycle g Δ χm) ↔ P.gK < g

theorem exists_returnMap_fixed_iff (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) (hrP : P.rP < 1)
    {g : ℝ} (hg : 0 ≤ g) : (∃ χp, P.returnMap g χp = some χp) ↔ P.gK < g

theorem exists_trace_mean (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1) (hrP : P.rP < 1) {g : ℝ}
    (hg : P.gK < g) {β : ℝ} (hβ : 0 < β) (κQ : ℝ) :
    ∃ Δ χm, 0 < Δ ∧ P.IsCycle g Δ χm ∧
      R2Trace.mean β κQ Δ χm = κQ * P.chiStarMinus g Δ / (β * Δ)
```

## 10. Prochain objectif

E3a.1 (générique : matrice fondamentale, existence, unicité, propagation, Liouville intégré,
composition impulsive ; dossier E0, ligne E3a.1), après validation de E2c. Le profil continu
`R2Trace.profile` (E2b) et le cycle de E2c serviront à partir de E3b.

## 11. Validation

E2c est validé sans modification de preuve. Sont validés : `CycleExistence.lean`, le présent
rapport, `scripts/AuditE2c.lean`, `audits/AuditE2c-lean-4.36.0.txt` et les 15 théorèmes écrits,
notamment : la continuité de `periodFun` ; les limites en `0⁺` et en `+∞` ; l'encadrement uniforme
en `r_χ` ; le traitement des cas dégénérés ; l'existence d'un zéro strictement positif, d'un cycle
effectif et d'un point fixe de `returnMap` ; `exists_isCycle_iff` ; `exists_trace_mean`. Le choix
d'un module séparé, sans nouvelle définition et sans modification de `Cycle` ni de
`EventInterface`, est validé. **E-E-cyc est démontré dans le périmètre exact des théorèmes.**

**Portée scientifique, à mettre en évidence en E4 : trois caractérisations analytiques de `g_K`.**

| Caractérisation | Énoncés | Hypothèses exactes |
|---|---|---|
| Seuil asymptotique de pression | `pInf_eq_Theta_iff`, `Theta_lt_pInf_iff`, `pInf_le_Theta_iff` (E2a) | `Hyp` |
| Seuil d'activité événementielle soutenue sur le domaine invariant | `exists_isFirstPassage`, `not_isFirstPassage_of_le_gK`, `returnMap_isSome`, `returnMap_eq_none`, `exists_eventSequence` (E2a) | `Hyp`, `p₀ < Θ` ; absence : `χ₀ ≤ χ∞` ; répétition : `0 ≤ r_P < 1`, `r_χ ∈ [0,1]`, `χ₀ ∈ [0, χ∞]` |
| Seuil exact d'existence d'un cycle admissible | `exists_isCycle_iff`, `exists_returnMap_fixed_iff` (E2c) | `Hyp`, `r_χ ∈ [0,1]`, `r_P < 1`, `g ≥ 0` |

- `r_P ≥ 0` n'est pas nécessaire au résultat d'existence rapporté. Le domaine physique des
  paramètres du manuscrit (`0 ≤ r_P < 1`) n'est pas modifié pour autant.
- Les distinctions entre existence, unicité, attractivité du cycle, stabilité de Floquet et
  appropriation sont préservées : seule l'existence est démontrée.
- Rien n'est affirmé pour `g < 0`.

**Comptes retenus provisoirement** : E1 60/86/+59, E1b 44/41/+36, E2a 73/98/+65, E2b 62/70/+55,
E2c 15/15/+15 ; cumul E **254 / 310 / +230**. Audit global IWS : 2249 théorèmes.
