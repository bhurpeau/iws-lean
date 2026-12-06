# Annexe E — E3b : monodromie du repos périodique réduit de R2

## Cadre

- **Date** : 6 décembre 2026.
- **Branche** : `annexe-e/e3b`, issue de `annexe-e/e3a2` = `e8365ea` (E3a.2 validé, poussé),
  dans l'arbre de travail séparé `iws-lean-e0`.
- **Statut** : **validé** (voir § 12).
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_E.tex`, tag `iws-notations-v1.0` :
  `annexe-r2-dynamique-lineaire` (l. 1140–1254 : `τ = (θ*, θ*)`, `r* = √2 θ*`, `A_g(t)`, `Φ_g`,
  `R_V`, `𝓜_g = R_V Φ_g(Δ(g))`, critère `ρ_sp(𝓜_g) < 1`) et `annexe-r2-portee-monodromie`
  (l. 1256–1280 : horaire fixé par `(χ, p)`, `(x, v)` linéaires, relaxation par `R_V`, saltation
  du noyau complet hors périmètre). `annexe-r2-gf` (`g_F = 0,0763`) n'est **pas** formalisé.
- **Dossier de référence** : E0 amendé, V-E8 (PD-E-tri), V-E9 (E-E-det), V-E10, § 5 (ligne
  `Monodromy.lean`), § 6 (ligne E3b).

**Fichiers créés ou modifiés (non commités).**

| Fichier | Nature |
|---|---|
| `IWS/AnnexE/Monodromy.lean` | **Créé** (447 lignes) : 7 définitions, 1 structure `Hyp`, 32 théorèmes, 1 lemme privé |
| `IWS.lean` | **Modifié** : une ligne, `import IWS.AnnexE.Monodromy` |
| `scripts/AuditE3b.lean` | **Créé** : audit ciblé du module |
| `audits/AuditE3b-lean-4.36.0.txt` | **Créé** : sortie de l'audit ciblé |
| `docs/AnnexE/E3b_rapport.md` | **Créé** : ce rapport |

Aucun module existant n'est modifié (`LinearImpulsive`, `Schur2`, `Cycle`, `CycleExistence`, C,
D inchangés).

**Outils réutilisés.**
- **E2b `Cycle`** : `R2Trace.profile`, `continuous_profile`, `hasDerivAt_profile`,
  `factor_mem_Ioo`, `balance` (E-E-bilan), `IsCycle`, `eq_chiStarMinus_of_isChargeClosure`,
  `chiStarMinus_mem_Icc`.
- **E2c `CycleExistence`** : `exists_isCycle`.
- **E3a.1 `LinearImpulsive`** : `fundamental`, `monodromy`, `segment`, `IsLinSol`,
  `fundamental_zero`, `hasDerivWithinAt_fundamental`, `det_monodromy` (Liouville intégré),
  `norm_segment_le`, `segment_zero`, `eq_segment_of_jumps`.
- **E3a.2 `Schur2`** : `isSchur_iff_abs`, `isSchur_iff_jury`,
  `exists_norm_pow_mulVec_le_of_jury`, `exists_not_bddAbove_of_root`, `exists_eigenpair_iff` ;
  `LinearSystems.IsSchur` (LeanForControl).
- **C `ScalarSystem`** : `ScalarParams`, `mpar`, `contDiff_mpar`, `field`, `jac`.
- **D** : aucun résultat de D n'est nécessaire. Les résultats de D portent sur le système forcé
  autonome (`u = gw`) et sur la stabilité du repos ; le repos périodique de R2 a une écriture
  **impulsive** (quanta `κ_Q χ⁻` aux événements, `u = 0` entre eux), décrite par le profil de E2b.
- Mathlib : `Real.hasDerivAt_tanh`, `intervalIntegral.integral_mono_on`, `integral_add`,
  `integral_const_mul`, `Real.log_neg`, `Real.exp_log`.

## 1. Constructions et dépendance envers le cycle

- **Profil de trace** `theta p κQ Δ χm t = R2Trace.profile p.β κQ Δ χm t = θ*⁺ e^{−βt}`,
  continu sur `ℝ`, valant `θ*⁺` en `0` (post-saut) et `θ*⁻` en `Δ` (pré-saut).
- **Frottement** `friction p θ = γ₀ + γ₁ (c|θ|)`, exactement celui du champ de C.
- **Bloc gelé** `linBlock p θ = [[0, 1], [ζ − m(cθ), −Γ(c|θ|)]]`, puis
  **`A_g(t)`** `Amat p κQ Δ χm t = linBlock p (θ*(t))`.
- **Reset** `resetV rV = diag(1, r_V)`.
- **Matrice fondamentale** `fund = LinearImpulsive.fundamental (Amat …) Δ` et **monodromie**
  `mono p rV κQ Δ χm = LinearImpulsive.monodromy (Amat …) Δ (resetV rV) = R_V Φ_g(Δ)`
  (`mono_eq`), ordre post-saut → post-saut.

**Dépendance explicite envers le cycle.** Toutes les définitions prennent la **période `Δ`**, la
**charge pré-événement `χ⁻`** et `κ_Q` en arguments ; `g` n'y figure pas. Les énoncés « sur un
cycle » prennent `P.IsCycle g Δ χm` en hypothèse. L'existence (`exists_isCycle_det_mem_Ico`) est
**existentielle** : elle fournit **une** période, sans unicité. Aucune famille `g ↦ 𝓜_g` n'est
introduite et aucune continuité en `g` d'une sélection de cycles n'est revendiquée. *Précision
documentaire pour E4* : la notation `𝓜_g` du manuscrit présuppose implicitement un cycle par
`g` ; la formalisation lit `𝓜_g` comme `𝓜(Δ, χ*⁻(Δ))` pour un cycle `(Δ, χ*⁻(Δ))` de paramètre
`g` choisi.

## 2. Raccords et réduction

**Paramètres de trace ↔ paramètres du receveur.** Le taux d'oubli du profil est le `β` du
receveur (`p.β`), par définition de `theta`. `hasDerivAt_theta` : si `u = 0` (pas d'écriture
continue, R2 n'écrit que par quanta aux événements), le profil résout l'équation de la trace de
C au repos `x = 0`, `ϑ̇ = α tanh 0 + u − βϑ = −βϑ`, entre deux événements. Le facteur `c` est
celui de C ; `c = √2` (diagonale, `r* = √2 θ*`) n'est imposé que pour la forme exacte E-E-det-
exact sur un cycle. `κ_Q` reste un argument explicite (comme en E2b).

**Linéarisation du bloc `(x, v)`** (`field_eq_linBlock`) : à trace gelée `θ`, les composantes
`(x, v)` du champ de C valent **exactement** `linBlock p θ · (x, v)` plus le reste
`ζ (tanh x − x)` sur la vitesse, d'ordre supérieur (`hasDerivAt_tanh_sub_self` : dérivée nulle
en `0`). C'est la linéarisation de `(x, v)` le long d'une trace **donnée** ; elle est valable
pour tout signe de `θ` (le champ contient `Γ(c|ϑ|)` et `m(cϑ)`, `m` étant pair).

**Réduction au bloc `(x, v)`** (PD-E-tri, V-E8) :
- `field_rest` : au repos `x = v = 0`, les composantes `(x, v)` du champ sont nulles **pour
  toute** trace ; le bloc `(x, v)` ne reçoit donc rien de `δϑ` au premier ordre ;
- `jac_rest_col` : la colonne `ϑ` de la jacobienne `jac` de C est nulle sur les lignes `(x, v)`
  au repos ; `jac_rest_block` : pour `θ ≥ 0`, le bloc `(x, v)` de `jac` est `linBlock p θ`.
- L'horaire des événements est celui du cycle `(Δ, χ⁻)` choisi, fixé par `(χ, p)`
  indépendamment de `(x, v)` (l. 1264–1266) ; c'est une **hypothèse de modèle** (modèle réduit
  à horaire fixé), non un théorème.
- **Non revendiqué** : la linéarisation du noyau hybride complet, où la pression dépend de
  `‖x‖`, `‖v‖` (non différentiables au repos), et toute analyse de saltation.

**Continuité des coefficients** (`continuous_Amat`, `continuousOn_Amat`) : le profil est continu,
`mpar` est `C^∞` (`contDiff_mpar`, sous `λ ≥ 0`), `|·|` est continue ; les quatre coefficients
sont continus sur `ℝ`, donc sur `[0, Δ]`. C'est la seule hypothèse de `LinearImpulsive`.
`fund_spec` : `Φ_g(0) = I`, `Φ_g' = A_g Φ_g` sur `[0, Δ]`.

## 3. Déterminant (E-E-det, E-E-det-exact)

- **E-E-det** `det_monodromy` (sous `λ ≥ 0`, `Δ ≥ 0` seulement) :
  `det 𝓜 = r_V · exp(−∫₀^Δ Γ(c|θ*(t)|) dt)`, par Liouville intégré (`det_monodromy` de
  `LinearImpulsive`), `tr A_g = −Γ` (`trace_linBlock`) et `det R_V = r_V` (`det_resetV`).
- **Positivité du frottement** `friction_ge` : `Γ(c|θ|) ≥ γ₀` pour `γ₁ ≥ 0`, `c ≥ 0`, **quel
  que soit le signe** de `θ` ; d'où `γ₀Δ ≤ ∫₀^Δ Γ` (`integral_friction_ge`).
- **Borne** `det_monodromy_le` : `det 𝓜 ≤ r_V e^{−γ₀Δ}` ; `det_monodromy_mem_Ico` :
  `0 ≤ det 𝓜 < 1` sous `Hyp p rV` (`λ ≥ 0`, `γ₀ > 0`, `γ₁ ≥ 0`, `c ≥ 0`, `r_V ∈ [0, 1]`) et
  `Δ > 0`. **Aucune hypothèse de signe de la trace n'est nécessaire** pour cette borne, grâce à
  `|θ|`.
- **Cas `r_V = 0`** préservé : `det_monodromy_of_rV_eq_zero` (`det 𝓜 = 0`, monodromie singulière) ;
  il est couvert par toutes les bornes et par le critère de Floquet.
- **E-E-det-exact** `det_monodromy_exact` : pour `β > 0`, `Δ > 0` et **`κ_Q χ⁻ ≥ 0`**,
  `det 𝓜 = r_V exp(−γ₀Δ − c γ₁ κ_Q χ⁻ / β)`. Preuve : `θ* ≥ 0` (`theta_nonneg`), donc
  `Γ(c|θ*|) = γ₀ + γ₁cθ*`, et `∫₀^Δ θ* = κ_Q χ⁻/β` par E-E-bilan (`balance`)
  (`integral_friction_eq`).
- **Sur un cycle** `det_monodromy_exact_of_isCycle` : avec `c = √2`, `κ_Q ≥ 0`, `g ≥ 0` et
  `P.IsCycle g Δ χm`, `det 𝓜 = r_V exp(−γ₀Δ − √2 γ₁ κ_Q χ*⁻(Δ) / β)` (`χ⁻ = χ*⁻(Δ) ≥ 0` par
  E2b).
- **Trace signée** : la forme exacte n'est **pas** généralisée. Pour `κ_Q χ⁻ < 0`, le profil est
  négatif, `|θ*| = −θ*`, et l'exposant serait `−γ₀Δ + c γ₁ κ_Q χ⁻/β` ; ce cas n'est ni énoncé ni
  physiquement visé (`θ ≥ 0` dans R2).

## 4. Critère de Floquet

- `isSchur_monodromy_iff` : sous `Hyp` et `Δ > 0`,
  `IsSchur 𝓜 ↔ |tr 𝓜| < 1 + det 𝓜` (`Schur2.isSchur_iff_abs`, la condition `|det 𝓜| < 1`
  étant acquise par E-E-det).
- `exists_decay` : si `IsSchur 𝓜` (sous `λ ≥ 0`, `Δ > 0` seulement), il existe `C > 0`, `ω > 0`
  avec, pour tout `z₀`, tout `k` et tout `s ∈ [0, Δ]`,
  `‖Φ_g(s) 𝓜ᵏ z₀‖ ≤ C e^{−ω(kΔ + s)} ‖z₀‖`. Majoration **en temps physique** `t = kΔ + s` :
  `s = 0` donne l'état **post-saut** en `kΔ`, `s = Δ` l'état **pré-saut** en `(k+1)Δ` ; les deux
  conventions sont couvertes par le même énoncé. Construction : `‖𝓜ᵏ z₀‖ ≤ C_p rᵏ‖z₀‖`
  (Schur2, `r ∈ ]0,1[`), `‖Φ_g(s) y‖ ≤ C_s‖y‖` (`norm_segment_le`), `ω = −log r / Δ`,
  `C = (C_s + 1) C_p / r` ; on utilise `rᵏ · r ≤ e^{−ω(kΔ+s)}` pour `s ≤ Δ`.
- `decay_of_jumps` : **toute** exécution impulsive linéaire réduite (suite de solutions de
  `ẏ = A_g y` sur `[0, Δ]`, recollées par `y_{k+1}(0) = R_V y_k(Δ)`) vérifie la même majoration,
  par `eq_segment_of_jumps`.
- `exists_unbounded` : si une racine `μ` de `z² − tr 𝓜 z + det 𝓜` vérifie `‖μ‖ > 1`, il existe
  `z₀` **réel** dont les états post-saut `𝓜ᵏ z₀` sont non bornés.
- Aucune hypothèse de diagonalisabilité ni d'inversibilité de `R_V`.

## 5. Multiplicateurs critiques

Un **multiplicateur** est une valeur propre `μ` de `𝓜_ℂ` (`∃ v ≠ 0, 𝓜_ℂ v = μ v`).
- `norm_lt_one_of_im_ne_zero` : sous `Hyp` et `Δ > 0`, tout multiplicateur **non réel** vérifie
  `‖μ‖ < 1`, car `‖μ‖² = det 𝓜 < 1` (lemme privé `sq_norm_of_im_ne_zero` : `Re μ = tr/2`, puis
  `‖μ‖² = det`).
- `eq_one_or_neg_one_of_norm_eq_one` : un multiplicateur de module un vaut `+1` ou `−1`.
- `exists_pm_one_of_critical` : **conséquence ponctuelle au rayon spectral un**, formulée avec
  les outils existants (pas de `spectralRadius` matriciel réel) : si `¬ IsSchur 𝓜` et si tous
  les multiplicateurs sont de module `≤ 1` (soit `ρ_sp(𝓜) = 1`), alors `+1` ou `−1` est un
  multiplicateur.
- **Non déduit** : l'existence, l'unicité ou la localisation d'une transition en `g` ; le signe
  `±1` ; toute bifurcation non linéaire.

## 6. Portée scientifique

Distinctions préservées :
- **existence du cycle de l'interface** (E2c, `exists_isCycle`, réutilisé existentiellement) ;
- **attractivité du cycle de l'interface** : non démontrée ;
- **stabilité de Floquet du repos périodique réduit** (ce jalon, `IsSchur 𝓜`, pour un cycle
  donné) ;
- **appropriation effective** : non abordée.

Ni unicité ni attractivité du cycle ; aucune valeur numérique (`g_F = 0,0763` non formalisé) ;
ni monotonie de `ρ_sp` en `g`, ni ordre analytique des quatre seuils (`g_K < g_F` non établi) ;
pas de saltation ; pas de théorie générale des systèmes impulsifs (seul `LinearImpulsive`, déjà
validé, est mobilisé).

## 7. Correspondance avec le manuscrit

| Manuscrit | Lean | Statut |
|---|---|---|
| `τ = (θ*, θ*)`, `r* = √2 θ*` (l. 1146–1160) | `theta`, facteur `p.c`, `hc : p.c = √2` | fidèle (trace `≥ 0`) |
| `A_g(t)` encadré (l. 1180–1190) | `Amat`, `linBlock` | fidèle, avec `Γ(c|θ|)` comme le champ de C |
| `A_g` périodique de période `Δ(g)` | profil sur `[0, Δ]` ; périodicité par `R2Trace.periodic` (E2b) | `[0, Δ]` suffit à `Φ_g(Δ)` |
| `Φ̇_g = A_gΦ_g`, `Φ_g(0) = I` | `fund`, `fund_spec` | fidèle |
| `δx⁺ = δx⁻`, `δv⁺ = r_V δv⁻`, `R_V` (l. 1206–1222) | `resetV` | fidèle |
| `𝓜_g = R_V Φ_g(Δ(g))` (l. 1228–1236) | `mono`, `mono_eq` | fidèle ; dépendance au cycle explicitée |
| `ρ_sp(𝓜_g) < 1` | `IsSchur (mono …)`, `isSchur_monodromy_iff` | fidèle |
| `ρ_sp(𝓜_{g_F}) = 1` | `exists_pm_one_of_critical` (ponctuel) | partiel : aucun franchissement en `g` |
| Portée (l. 1256–1280) | `field_eq_linBlock`, `field_rest`, `jac_rest_*` | réduction justifiée, saltation exclue |
| `g_F = 0,0763`, `g_K < g_F` (l. 1282–1305) | — | numérique, non formalisé |
| E-E-det (V-E9) | `det_monodromy`, `det_monodromy_mem_Ico` | enrichissement retenu, démontré |
| E-E-det-exact | `det_monodromy_exact`, `…_of_isCycle` | enrichissement démontré (trace `≥ 0`) |

## 8. Écarts avec E0 et difficultés

- **Frottement avec `|θ|`** : E0 (V-E9) écrivait `tr A_g = −Γ(√2θ*)` et déduisait `Γ ≥ γ₀` de
  `θ* ≥ 0`. La formalisation reprend `Γ(c|θ|)` du champ de C ; la borne `det 𝓜 ∈ [0, 1)`
  n'exige alors plus `κ_Q χ⁻ ≥ 0`. Le signe de la trace n'intervient que dans la forme exacte.
  C'est une **généralisation** sans modification d'énoncé du manuscrit.
- **Raccord par la partie linéaire exacte** plutôt qu'une `HasFDerivAt` sur `ℝ²` : l'identité
  `field = linBlock · (x, v) + ζ(tanh x − x)` est plus forte (exacte) et évite les coercitions
  `EuclideanSpace` ; l'accord avec la jacobienne certifiée de C est donné en complément
  (`jac_rest_block`, `jac_rest_col`).
- **Structure `Hyp`** : regroupe les cinq hypothèses répétées (déterminant, Floquet,
  multiplicateurs critiques) ; elle engendre 5 projections et 4 constantes de récurseur.
- **D non réutilisé** (voir Cadre), contrairement à la mention générique de la consigne.
- **Aucune difficulté mathématique.**
- **Difficultés techniques** (résolues) : `simp` sur des fonctions `Pi` (passage par
  `Continuous.congr`) ; instance de mesure à préciser pour `intervalIntegrable_const` ;
  identité `‖μ‖² = det` par `linear_combination` (non trouvée par `nlinarith`).

## 9. Compilation et audits

- **Vérification rapide** : `lake env lean IWS/AnnexE/Monodromy.lean` sans erreur ni
  avertissement de preuve.
- **Build intégral** : `lake build` réussi (6780 jobs) ; seuls les avertissements d'import
  habituels (« designed for use with the module system »).
- **Audit ciblé** `scripts/AuditE3b.lean` → `audits/AuditE3b-lean-4.36.0.txt` : **57
  constantes**, dont 45 objets `theorem` et 9 définitions (plus `Hyp`, `Hyp.mk`, `Hyp.rec`,
  classés « autre »). Détail des 45 : 32 théorèmes écrits, 5 projections de `Hyp`, 6 lemmes
  `eq_1` (`theta`, `friction`, `linBlock`, `Amat`, `resetV`, `mono`), 2 lemmes engendrés
  `LinearImpulsive.monodromy.congr_simp` et `LinearImpulsive.segment.congr_simp` (engendrés
  **dans** `Monodromy`, attribués à ce module malgré leur préfixe). Toutes les constantes
  dépendent exactement de `[Classical.choice, Quot.sound, propext]`. Aucun `sorryAx`.
- **Comptes pour E4** : 41 déclarations écrites (7 définitions, 1 structure, 32 théorèmes, 1
  lemme privé) ; 57 constantes ciblées ; contribution nette au compte global : **+45**.
- **Audit global** (`AuditAxioms`) : **2337 théorèmes**, soit 2292 + 45 ; axiomes
  `[Classical.choice, Quot.sound, propext]` ; aucun `sorryAx`.
- **Rejeu des 32 scripts** (31 + `AuditE3b`) :
  - **18 identiques octet pour octet** : `AuditB1`, `AuditB2`, `AuditB3a`, `AuditB3b`,
    `AuditE1`, `AuditE1b`, `AuditE2a`, `AuditE2b`, `AuditE2c`, `AuditE3a1`, `AuditE3a2`,
    `AuditHK1a`, `AuditHK1b`, `AuditL1`, `AuditL2`, `AuditL3`, `AuditLeanForControl`, et
    `AuditE3b` (archive produite à ce jalon : reproductibilité seulement) ;
  - **11 identiques en contenu** : `AuditAnnexG`, `AuditBCertification`, `AuditBEquations`,
    `AuditHK2`, `AuditHK3a`, `AuditHK3b`, `AuditHK4`, `AuditHKAttribution`, `AuditHKEquations`,
    `AuditLCertification`, `AuditScalarInstance` ;
  - **3 scripts avec écarts**, tous attendus et vérifiés individuellement :
    - `AuditAxioms` : ligne de synthèse seule, 2292 → 2337 ;
    - `AuditHKCertification` : CIRC L→K historique ; sortie identique octet pour octet au rejeu
      E3a.2 ;
    - `AuditScalarCertification` : CHOICE historique et CIRC validé en E3a.1, ligne CIRC
      exactement `[(IWS.Analysis.LinearImpulsive, IWS.Analysis.ODEExistence)]` ; sortie
      identique octet pour octet au rejeu E3a.2. `Monodromy` importe `LinearImpulsive` et C,
      pas directement un module G10a : aucune nouvelle paire.
  - **Aucun écart nouveau.** Scripts : 18 + 11 + 3 = 32 ; écarts : 4 (3 historiques, 1 validé
    en E3a.1), portés par 3 scripts.
- **Intégrité** : `main` = `47cdf68`, tags inchangés (8 locaux, 7 distants), `lakefile.toml` et
  `README.md` de CD0 non modifiés, dépôt IWS propre.

### Cumul provisoire de E

| Jalon | Déclarations écrites | Constantes ciblées | Contribution nette |
|---|---:|---:|---:|
| E1 | 60 | 86 | +59 |
| E1b | 44 | 41 | +36 |
| E2a | 73 | 98 | +65 |
| E2b | 62 | 70 | +55 |
| E2c | 15 | 15 | +15 |
| E3a.1 | 38 | 39 | +33 |
| E3a.2 | 13 | 11 | +10 |
| E3b | 41 | 57 | +45 |
| **Cumul E** | **346** | **417** | **+318** |

Les 4 `example` de E3a.2 restent recensés séparément.

## 10. Signatures exactes

Dans `namespace IWS.AnnexE.R2Monodromy`, `variable {rV : ℝ}`, avec
`open IWS.AnnexC (ScalarParams mpar field jac)` et
`open IWS.Analysis.LinearImpulsive (fundamental monodromy segment IsLinSol)`.

```lean
noncomputable def theta (p : ScalarParams) (κQ Δ χm t : ℝ) : ℝ := R2Trace.profile p.β κQ Δ χm t

noncomputable def friction (p : ScalarParams) (θ : ℝ) : ℝ := p.γ₀ + p.γ₁ * (p.c * |θ|)

noncomputable def linBlock (p : ScalarParams) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; p.ζ - mpar p.lam (p.c * θ), -friction p θ]

noncomputable def Amat (p : ScalarParams) (κQ Δ χm t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  linBlock p (theta p κQ Δ χm t)

def resetV (rV : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, rV]

noncomputable def fund (p : ScalarParams) (κQ Δ χm t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fundamental (Amat p κQ Δ χm) Δ t

noncomputable def mono (p : ScalarParams) (rV κQ Δ χm : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  monodromy (Amat p κQ Δ χm) Δ (resetV rV)

theorem mono_eq (p : ScalarParams) (rV κQ Δ χm : ℝ) :
    mono p rV κQ Δ χm = resetV rV * fund p κQ Δ χm Δ

structure Hyp (p : ScalarParams) (rV : ℝ) : Prop where
  lam_nonneg : 0 ≤ p.lam
  γ₀_pos : 0 < p.γ₀
  γ₁_nonneg : 0 ≤ p.γ₁
  c_nonneg : 0 ≤ p.c
  rV_mem : rV ∈ Icc (0 : ℝ) 1

theorem continuous_theta (p : ScalarParams) (κQ Δ χm : ℝ) : Continuous (theta p κQ Δ χm)

theorem hasDerivAt_theta (p : ScalarParams) (hu : p.u = 0) (κQ Δ χm v t : ℝ) :
    HasDerivAt (theta p κQ Δ χm)
      (field p (!₂[0, v, theta p κQ Δ χm t] : EuclideanSpace ℝ (Fin 3)) 2) t

theorem theta_nonneg (p : ScalarParams) (hβ : 0 < p.β) {κQ Δ χm : ℝ} (hΔ : 0 < Δ)
    (hq : 0 ≤ κQ * χm) (t : ℝ) : 0 ≤ theta p κQ Δ χm t

theorem hasDerivAt_tanh_sub_self : HasDerivAt (fun x => tanh x - x) 0 0

theorem field_eq_linBlock (p : ScalarParams) (x v θ : ℝ) :
    field p (!₂[x, v, θ] : EuclideanSpace ℝ (Fin 3)) 0 = (linBlock p θ *ᵥ ![x, v]) 0 ∧
      field p (!₂[x, v, θ] : EuclideanSpace ℝ (Fin 3)) 1 =
        (linBlock p θ *ᵥ ![x, v]) 1 + p.ζ * (tanh x - x)

theorem field_rest (p : ScalarParams) (θ : ℝ) :
    field p (!₂[0, 0, θ] : EuclideanSpace ℝ (Fin 3)) 0 = 0 ∧
      field p (!₂[0, 0, θ] : EuclideanSpace ℝ (Fin 3)) 1 = 0

theorem jac_rest_block (p : ScalarParams) {θ : ℝ} (hθ : 0 ≤ θ) (i j : Fin 2) :
    jac p (!₂[0, 0, θ] : EuclideanSpace ℝ (Fin 3)) i.castSucc j.castSucc = linBlock p θ i j

theorem jac_rest_col (p : ScalarParams) (θ : ℝ) :
    jac p (!₂[0, 0, θ] : EuclideanSpace ℝ (Fin 3)) 0 2 = 0 ∧
      jac p (!₂[0, 0, θ] : EuclideanSpace ℝ (Fin 3)) 1 2 = 0

theorem continuous_friction_theta (p : ScalarParams) (κQ Δ χm : ℝ) :
    Continuous fun t => friction p (theta p κQ Δ χm t)

theorem continuous_Amat (p : ScalarParams) (hlam : 0 ≤ p.lam) (κQ Δ χm : ℝ) (i j : Fin 2) :
    Continuous fun t => Amat p κQ Δ χm t i j

theorem continuousOn_Amat (p : ScalarParams) (hlam : 0 ≤ p.lam) (κQ Δ χm : ℝ) :
    ∀ i j, ContinuousOn (fun t => Amat p κQ Δ χm t i j) (Icc 0 Δ)

theorem fund_spec (p : ScalarParams) (hlam : 0 ≤ p.lam) {κQ Δ χm : ℝ} (hΔ : 0 ≤ Δ) :
    fund p κQ Δ χm 0 = 1 ∧ ∀ t ∈ Icc 0 Δ, ∀ i j,
      HasDerivWithinAt (fun s => fund p κQ Δ χm s i j)
        ((Amat p κQ Δ χm t * fund p κQ Δ χm t) i j) (Icc 0 Δ) t

theorem trace_linBlock (p : ScalarParams) (θ : ℝ) : (linBlock p θ).trace = -friction p θ

theorem det_resetV (rV : ℝ) : (resetV rV).det = rV

theorem det_monodromy (p : ScalarParams) (hlam : 0 ≤ p.lam) (rV κQ : ℝ) {Δ χm : ℝ}
    (hΔ : 0 ≤ Δ) :
    (mono p rV κQ Δ χm).det =
      rV * exp (-∫ t in (0 : ℝ)..Δ, friction p (theta p κQ Δ χm t))

theorem friction_ge (p : ScalarParams) (hγ₁ : 0 ≤ p.γ₁) (hc : 0 ≤ p.c) (θ : ℝ) :
    p.γ₀ ≤ friction p θ

theorem integral_friction_ge (p : ScalarParams) (hγ₁ : 0 ≤ p.γ₁) (hc : 0 ≤ p.c)
    (κQ : ℝ) {Δ χm : ℝ} (hΔ : 0 ≤ Δ) :
    p.γ₀ * Δ ≤ ∫ t in (0 : ℝ)..Δ, friction p (theta p κQ Δ χm t)

theorem det_monodromy_le (p : ScalarParams) (h : Hyp p rV) (κQ : ℝ) {Δ χm : ℝ} (hΔ : 0 ≤ Δ) :
    (mono p rV κQ Δ χm).det ≤ rV * exp (-(p.γ₀ * Δ))

theorem det_monodromy_mem_Ico (p : ScalarParams) (h : Hyp p rV) (κQ : ℝ) {Δ χm : ℝ}
    (hΔ : 0 < Δ) : (mono p rV κQ Δ χm).det ∈ Ico (0 : ℝ) 1

theorem det_monodromy_of_rV_eq_zero (p : ScalarParams) (hlam : 0 ≤ p.lam) (κQ : ℝ)
    {Δ χm : ℝ} (hΔ : 0 ≤ Δ) : (mono p 0 κQ Δ χm).det = 0

theorem integral_friction_eq (p : ScalarParams) (hβ : 0 < p.β) {κQ Δ χm : ℝ} (hΔ : 0 < Δ)
    (hq : 0 ≤ κQ * χm) :
    ∫ t in (0 : ℝ)..Δ, friction p (theta p κQ Δ χm t) =
      p.γ₀ * Δ + p.c * p.γ₁ * κQ * χm / p.β

theorem det_monodromy_exact (p : ScalarParams) (hlam : 0 ≤ p.lam) (hβ : 0 < p.β) (rV : ℝ)
    {κQ Δ χm : ℝ} (hΔ : 0 < Δ) (hq : 0 ≤ κQ * χm) :
    (mono p rV κQ Δ χm).det = rV * exp (-p.γ₀ * Δ - p.c * p.γ₁ * κQ * χm / p.β)

theorem det_monodromy_exact_of_isCycle (P : R2Params) (hP : P.Hyp) (hr : 0 ≤ P.rχ)
    (p : ScalarParams) (hlam : 0 ≤ p.lam) (hβ : 0 < p.β) (hc : p.c = √2) (rV : ℝ)
    {κQ : ℝ} (hκ : 0 ≤ κQ) {g Δ χm : ℝ} (hg : 0 ≤ g) (hcyc : P.IsCycle g Δ χm) :
    (mono p rV κQ Δ χm).det =
      rV * exp (-p.γ₀ * Δ - √2 * p.γ₁ * κQ * P.chiStarMinus g Δ / p.β)

theorem exists_isCycle_det_mem_Ico (P : R2Params) (hP : P.Hyp) (hr : P.rχ ∈ Icc (0 : ℝ) 1)
    (hrP : P.rP < 1) {g : ℝ} (hg : P.gK < g) (p : ScalarParams) (h : Hyp p rV) (κQ : ℝ) :
    ∃ Δ, 0 < Δ ∧ P.IsCycle g Δ (P.chiStarMinus g Δ) ∧
      (mono p rV κQ Δ (P.chiStarMinus g Δ)).det ∈ Ico (0 : ℝ) 1

theorem isSchur_monodromy_iff (p : ScalarParams) (h : Hyp p rV) (κQ : ℝ) {Δ χm : ℝ}
    (hΔ : 0 < Δ) :
    LinearSystems.IsSchur (mono p rV κQ Δ χm) ↔
      |(mono p rV κQ Δ χm).trace| < 1 + (mono p rV κQ Δ χm).det

theorem exists_decay (p : ScalarParams) (hlam : 0 ≤ p.lam) (rV κQ : ℝ) {Δ χm : ℝ}
    (hΔ : 0 < Δ) (hS : LinearSystems.IsSchur (mono p rV κQ Δ χm)) :
    ∃ C > (0 : ℝ), ∃ ω > (0 : ℝ), ∀ (z₀ : Fin 2 → ℝ) (k : ℕ), ∀ s ∈ Icc 0 Δ,
      ‖segment (Amat p κQ Δ χm) Δ (resetV rV) z₀ k s‖ ≤ C * exp (-ω * (k * Δ + s)) * ‖z₀‖

theorem decay_of_jumps (p : ScalarParams) (hlam : 0 ≤ p.lam) (rV κQ : ℝ) {Δ χm : ℝ}
    (hΔ : 0 < Δ) (hS : LinearSystems.IsSchur (mono p rV κQ Δ χm)) :
    ∃ C > (0 : ℝ), ∃ ω > (0 : ℝ), ∀ {y : ℕ → ℝ → Fin 2 → ℝ},
      (∀ k, IsLinSol (Amat p κQ Δ χm) Δ (y k)) → (∀ k, y (k + 1) 0 = resetV rV *ᵥ y k Δ) →
      ∀ k, ∀ s ∈ Icc 0 Δ, ‖y k s‖ ≤ C * exp (-ω * (k * Δ + s)) * ‖y 0 0‖

theorem exists_unbounded (p : ScalarParams) (hlam : 0 ≤ p.lam) (rV κQ : ℝ) {Δ χm : ℝ}
    (hΔ : 0 ≤ Δ) {μ : ℂ}
    (hμ : μ ^ 2 - ((mono p rV κQ Δ χm).trace : ℂ) * μ + ((mono p rV κQ Δ χm).det : ℂ) = 0)
    (h1 : 1 < ‖μ‖) :
    ∃ z₀ : Fin 2 → ℝ,
      ¬ BddAbove (Set.range fun k : ℕ => ‖segment (Amat p κQ Δ χm) Δ (resetV rV) z₀ k 0‖)

private lemma sq_norm_of_im_ne_zero {t d : ℝ} {μ : ℂ} (hμ : μ ^ 2 - t * μ + d = 0)
    (him : μ.im ≠ 0) : ‖μ‖ ^ 2 = d

theorem norm_lt_one_of_im_ne_zero (p : ScalarParams) (h : Hyp p rV) (κQ : ℝ) {Δ χm : ℝ}
    (hΔ : 0 < Δ) {μ : ℂ} (hμ : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (mono p rV κQ Δ χm).complexify *ᵥ v = μ • v) (him : μ.im ≠ 0) : ‖μ‖ < 1

theorem eq_one_or_neg_one_of_norm_eq_one (p : ScalarParams) (h : Hyp p rV) (κQ : ℝ)
    {Δ χm : ℝ} (hΔ : 0 < Δ) {μ : ℂ} (hμ : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (mono p rV κQ Δ χm).complexify *ᵥ v = μ • v) (h1 : ‖μ‖ = 1) : μ = 1 ∨ μ = -1

theorem exists_pm_one_of_critical (p : ScalarParams) (h : Hyp p rV) (κQ : ℝ) {Δ χm : ℝ}
    (hΔ : 0 < Δ) (hnS : ¬ LinearSystems.IsSchur (mono p rV κQ Δ χm))
    (hle : ∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      (mono p rV κQ Δ χm).complexify *ᵥ v = μ • v → ‖μ‖ ≤ 1) :
    ∃ μ : ℂ, (μ = 1 ∨ μ = -1) ∧ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (mono p rV κQ Δ χm).complexify *ᵥ v = μ • v
```

## 11. Prochain objectif

E4 : clôture de l'annexe E (audit exhaustif, réconciliation des comptes, table de
correspondance, écarts attendus CIRC/CHOICE, audit complémentaire des résultats de
LeanForControl `Discrete.Schur` mobilisés, précisions documentaires dont la dépendance de `𝓜`
envers le cycle), après validation de E3b.

## 12. Validation

E3b est **validé** sans modification de preuve : `Monodromy.lean`, ce rapport et les éléments
d'audit associés ; les 41 déclarations écrites et les résultats des § 1–5 (profil de trace et
raccord au `β` du receveur ; raccord avec le champ de C ; réduction au bloc `(x, v)` à horaire
événementiel fixé ; continuité des coefficients ; matrice fondamentale et monodromie ;
dépendance explicite envers la période et la charge ; E-E-det ; E-E-det-exact ; critère de Jury
réduit ; décroissance exponentielle en temps physique, états pré-saut et post-saut ; instabilité
avec état initial réel ; caractérisation ponctuelle des multiplicateurs critiques ; resets
singuliers).

- **`Γ(c|θ|)`** est validé, conforme au champ de C.
- **Hypothèses distinguées** :
  - borne générale `0 ≤ det 𝓜 < 1` : `Hyp p rV` (`λ ≥ 0`, `γ₀ > 0`, `γ₁ ≥ 0`, `c ≥ 0`,
    `r_V ∈ [0, 1]`) et `Δ > 0`, **sans** hypothèse de signe de la trace ;
  - formule exacte : `λ ≥ 0`, `β > 0`, `Δ > 0` et **`κ_Q χ⁻ ≥ 0`** (trace `≥ 0`) ; sur un cycle,
    en plus `c = √2`, `κ_Q ≥ 0`, `g ≥ 0`, `P.Hyp`, `0 ≤ r_χ`.
- **Absence de dépendance envers D** validée.
- Comptes retenus (provisoires) : E3b 41 / 57 / +45 ; cumul E 346 / 417 / +318 ; audit global
  2337.
