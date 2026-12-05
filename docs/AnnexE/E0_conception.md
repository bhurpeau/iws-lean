# Annexe E — E0 : dossier de conception et d'audit scientifique

**Cadre de la phase.**
- **Date** : 5 décembre 2026.
- **Branche** : `annexe-e/e0-conception`, issue de `main` = `47cdf68` (clôture de B), dans
  l'arbre de travail séparé `iws-lean-e0`.
- **Statut** : **validé sous réserve d'amendements** (message « Annexe E — Arbitrages E0 et
  ouverture de E1 »).
  - Les amendements et les arbitrages sont intégrés dans le corps du dossier et récapitulés au
    § 11.
  - Aucun module définitif n'est écrit, et le prototype n'a aucun statut de certification.
  - Rien d'autre n'est modifié : ni manuscrit, ni copie `tex/`, ni module certifié, ni script
    historique, ni `lakefile.toml`.
  - Aucun tag n'est créé ni déplacé.

**Sources et références.**
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_E.tex` du dépôt IWS, au tag `iws-notations-v1.0`
  (`6ec4905`).
  - Ce fichier compte 1686 lignes et il est identique au `HEAD` `a129eb6`.
  - Les numéros de ligne cités ci-dessous sont ceux de ce fichier.
- **Chapitre du manuscrit** : `annexe-interfaces-r1-r2` (`main.tex`, l. 298), « Interfaces R1 et
  R2 : filtrage et écriture événementielle ».
- **Énoncés recensés** : `TABLE_ENONCES.tex` en classe deux, `[PROP]` toutes deux :
  - `prop:E-transport-seuil-R1` ;
  - `prop:E-trace-moyenne-R2`.
- **Renvois externes** :
  - Tome II, chapitres `t2-r2-ecriture-aux-kairos`, `t2-application-de-retour-du-cycle-evenementiel`
    et `t2-les-seuils-de-r2` (`IWS_PART_II.tex`, l. 1016 et suivantes) ;
  - annexe numérique F.
- **Copie `tex/`** : `tex/IWS_ANNEXE_E.tex` est l'instantané historique en anglais, de même
  structure. Elle n'est ni modifiée ni prise pour référence.
- **Prototype** : [`prototype/E0Proto.lean.txt`](prototype/E0Proto.lean.txt). Il est hors build
  et n'est pas importé par `IWS.lean`.
- **Propositions pour le manuscrit** : [`E0_propositions.md`](E0_propositions.md).

**Objet de l'annexe.** L'annexe calcule les deux premières interfaces du Tome II, chacune sur la
réduction diagonale du système receveur, avec `w = tanh(x_A) > 0` :
- **R1 (amplitude)** : une perméabilité dynamique `q` filtre l'écriture continue `gw` en
  `q(t) g w` ;
- **R2 (temporalité)** : l'influence s'accumule dans une variable d'interface `χ`, puis entre
  dans la trace par quanta, aux Kairos déclenchés par une pression `p`.

**Différence de nature avec A à D.**
- R1 est un système **continu en cascade** : le sous-système `q` est autonome et alimente le
  système réduit forcé de D.
- R2 est un **nouveau modèle hybride**, différent du noyau de A :
  - le reset agit sur la trace (`θ⁺ = θ⁻ + κ_Q χ⁻`), alors que dans A un saut ne modifie ni `H`
    ni `τ` ;
  - la pression obéit à une loi propre, `ṗ = κ_χ √2 χ − κ₃ p` au repos.
- Les résultats d'exécution de A et de B ne s'appliquent donc **pas** directement à R2.
- L'annexe ne formalise R2 qu'**au repos exact**, `x = v = 0`, et dans la linéarisation de
  `(x, v)` le long du cycle. Le noyau complet, avec une pression dépendant de `‖x‖` et `‖v‖`, est
  explicitement hors de son périmètre (l. 1272–1276).

## 1. Discipline

- **Validité.**
  - La validité mathématique prime sur la compilation.
  - Aucun `sorry`, `admit` ni `axiom`.
  - Axiomes admis : `propext`, `Classical.choice`, `Quot.sound`.
- **Statut des résultats.**
  - Aucun résultat numérique ou approché n'est transformé en théorème exact.
  - Les valeurs `g_F = 0,0763`, `g_F^{qs} = 0,0760`, `Δ(g)`, `g_app^{R2} = 0,1632` et
    `g_H^{R2} > 0,30`, ainsi que les tableaux de `T*` et de `θ̄`, restent **numériques**.
- **Trois notions de stabilité à distinguer**, qui ne sont jamais identifiées l'une à l'autre :
  - **stabilité du cycle de l'interface** : attractivité du cycle `(χ, p)` sous l'application de
    retour `𝓡_g` ;
  - **stabilité du repos périodique** : spectre de la monodromie de `(x, v)` le long de ce cycle
    (Floquet) ;
  - **appropriation effective** : franchissement de bassin, puis persistance après découplage.
- **Vocabulaire du Tome II.** Le Tome II dit « le cycle réduit perd sa stabilité » pour la
  deuxième notion. Ce dossier dit toujours « stabilité de Floquet du repos périodique » (§ 4,
  V-E7).

## 2. Inventaire du manuscrit

**Natures** :
- **AE** : analytique exact ;
- **AP** : analytique, à préciser ;
- **DEF** : définition ou construction ;
- **NUM** : numérique ;
- **APP** : approximation ;
- **BAS** : bassin ou protocole ;
- **INT** : interprétatif ;
- **REN** : renvoi.

| # | Lieu (label, lignes) | Contenu | Nature | Formalisation proposée | Jalon |
|---|---|---|---|---|---|
| 1 | `annexe-interfaces-objet`, 1–43 | Objectifs ; réduction diagonale, `w = tanh(x_A) > 0` | INT | Hypothèse `0 < w` | — |
| 2 | `annexe-r1-modele`, 47–90 | `q̇ = ρ(1−q) − ηqgw`, `ρ, η > 0`, `g ≥ 0` ; écriture `q g w` ; `0 ≤ q(0) ≤ 1` | DEF | Champ de `q` ; champ couplé | E1 |
| 3 | `annexe-r1-solution`, 92–162 | Solution exacte, `q∞`, `t_R`, stabilité exponentielle globale, invariance de `[0,1]` | AE | Solution explicite, unicité, invariance, convergence exponentielle | E1 |
| 4 | `annexe-r1-couplage-effectif`, 164–211 | `g_eff^∞`, monotonie stricte, plafond `ρ/(ηw)` | AE | Explicite | E1 |
| 5 | `annexe-r1-transport-seuil`, 213–312, `prop:E-transport-seuil-R1` | Seuil **quasi-statique** `g⋆^{R1} = ρg⋆⁰/(ρ − ηwg⋆⁰)` ; inaccessibilité si `ρ/(ηw) ≤ g⋆⁰` | AE, AP (PR-E-qs) | Équivalence algébrique et inaccessibilité stricte | E1 |
| 6 | `annexe-r1-protection`, 314–379 | Protection du repos, puis de la branche résistante ; valeurs `ρ = 0,05`, `η = 1`, `ρ/(ηw) = 0,0510`, `g_c⁰ = 0,0327`, `g_H⁰ = 0,1285` | AE (implications) ; NUM (valeurs) | Corollaires de 5, avec `g_c⁰` et `g_H⁰` en données ; enrichissement dynamique possible pour `g_c` (E-E-R1dyn) | E1, E1b |
| 7 | `annexe-r1-fenetre-initiale`, 381–455 | Excès `g(q₀ − q∞)e^{−a_R t} > 0` ; intégrale `g(q₀ − q∞)/(ρ + ηgw)` ; `0,0913` contre `0,0863` | AE (sous `q₀ ≤ 1`, l'hypothèse `q₀ > q∞` force `g > 0` : V-E4) ; NUM (valeurs) ; INT (explication) | Positivité stricte de l'excès ; intégrale sur `Ioi 0` (E-E-int) | E1 |
| 8 | `annexe-r1-absence-hysteresis`, 457–476 | Équilibre unique et globalement stable à `g` fixé : pas d'hystérésis **propre** | AE ; INT (mécanismes alternatifs) | Unicité et attractivité de `q∞` ; la portée se limite au sous-système `q` (V-E3) | E1 |
| 9 | `annexe-r1-duree`, 478–504 | Tableau de `T*` sous R0 et R1 | NUM | Numérique, hors périmètre | — |
| 10 | `annexe-r2-modele`, 508–600 | `χ̇ = gw − λ_χχ` ; `ṗ = κ_χ√2 χ − κ₃p` au repos ; Kairos à `p⁻ = Θ` ; resets `θ`, `χ`, `p` ; `θ̇ = −βθ` ; valeurs de référence | DEF ; NUM (valeurs) | Modèle réduit au repos, hybride à temps d'événement par premier passage | E2a |
| 11 | `annexe-r2-solution-chi`, 602–629 | `χ(t)` explicite | AE | Explicite ; unicité | E2a |
| 12 | `annexe-r2-solution-pression`, 631–730 | `p(t)` explicite (cas `κ₃ ≠ λ_χ`, puis cas limite `t e^{−κ₃t}`) ; `Δ` = plus petit zéro positif de `p − Θ` ; équation transcendante | AE ; DEF (`Δ`) ; AP (`Δ ∈ (0, ∞]`) | Les deux cas ; premier passage par `sInf` | E2a |
| 13 | `annexe-r2-gk`, 732–804 | `p∞`, `g_K = Θκ₃λ_χ/(κ_χ√2 w)` ; `0,03608` ; à `g = g_K`, seuil atteint asymptotiquement ; pour `g > g_K`, franchissement après chaque relaxation | AE ; AP (PD-E-χ) ; NUM (valeur) | `p∞ > Θ ⇔ g > g_K` ; existence d'un premier passage pour `g > g_K` (tout `χ₀`) ; majoration `p(t) ≤ e^{−κ₃t}p₀ + p∞(1 − e^{−κ₃t})` sous `0 ≤ χ ≤ χ∞`, d'où l'absence de passage fini si `p₀ < Θ` et `p∞ ≤ Θ` (V-E5) | E2a |
| 14 | `annexe-r2-retour-chi`, 806–865 | Application de retour `𝓡_g` | DEF | `𝓡_g` sur `[0, χ∞]`, à temps de premier passage | E2a |
| 15 | `annexe-r2-cycle-fixe`, 867–964 | `χ*⁻(Δ)`, `χ*⁺(Δ)` ; équation de la période ; cycle attractif **numérique** ; unicité et attractivité non démontrées | AE (formules) ; NUM (attractivité) | Formules de cycle (E2b) ; existence d'un cycle pour `g > g_K` par l'équation de période `Ψ_g` (E-E-cyc, retenu) ; unicité et attractivité non établies, hors du programme | E2b, E2c |
| 16 | `annexe-r2-retour-trace`, 966–1032 | Carte affine contractante de `θ` ; point fixe `θ∞⁺`, `θ∞⁻` | AE ; AP (`β > 0`, `Δ > 0`) | Explicite ; contraction ; convergence des itérés | E2b |
| 17 | `annexe-r2-moyenne-trace`, 1034–1112, `prop:E-trace-moyenne-R2` | `θ̄ = κ_Q χ*⁻/(βΔ)`, « exacte une fois `Δ` connu » | AE | Énoncé paramétré par un cycle donné `(Δ, χ*⁻)` | E2b |
| 18 | `annexe-r2-verification-moyenne`, 1114–1138 | Tableau prédit et mesuré ; exigence de reproductibilité | NUM | Numérique, hors périmètre ; relève de l'annexe F | — |
| 19 | `annexe-r2-dynamique-lineaire`, 1140–1254 | `A_g(t)` ; `Φ_g` ; `R_V` ; `𝓜_g = R_V Φ_g(Δ)` ; critère `ρ_sp < 1` ; définition de `g_F` par `ρ_sp = 1` | DEF ; AE (critère) ; AP (PD-E-tri, PR-E-gF) ; NUM (`Φ_g`, `Δ`) | Monodromie, critère de stabilité linéaire, déterminant, nature réelle du multiplicateur critique (E-E-det) | E3a, E3b |
| 20 | `annexe-r2-portee-monodromie`, 1256–1280 | Portée : horaire fixé par `(χ, p)` ; `(x, v)` linéaires ; saltation du noyau complet non traitée | INT (portée) | Conforme ; aucune stabilité non linéaire revendiquée | E3b |
| 21 | `annexe-r2-gf`, 1282–1309 | `g_F = 0,0763` ; `g_K < g_F` ; régime `g_K < g < g_F` | NUM | Valeurs numériques, hors périmètre ; seul le prédicat de stabilité est formalisé | — |
| 22 | `annexe-r2-quasi-statique`, 1311–1363 | `θ_ign = τ_ign/√2` ; `g_F^{qs} = 0,0760` ; écart de 0,4 % ; séparation des échelles | APP ; NUM | Seule l'identité `θ_ign = τ_ign/√2` est retenue (réutilisation de C) ; le reste est numérique ou approché, hors périmètre | (E2b) |
| 23 | `annexe-r2-validation-appropriation`, 1365–1438 | Trois événements logiques ; `g_app^{R2} = 0,1632` ; 271 Kairos sans appropriation | INT ; BAS ; NUM | Fait de bassin et de protocole, hors périmètre ; distinction documentaire (§ 4, V-E7) | — |
| 24 | `annexe-r2-resistance-pulsee`, 1440–1478 | `g_H^{R2} > 0,30`, borne expérimentale | NUM ; BAS | Borne expérimentale, hors périmètre | — |
| 25 | `annexe-r2-hierarchie`, 1480–1540 | `g_K < g_F < g_app^{R2} < g_H^{R2}` ; tableau des natures | NUM ; AP (PR-E-hier) | Ordre numérique, hors périmètre ; précision rédactionnelle proposée | — |
| 26 | `annexe-interfaces-comparaison`, 1542–1596 | R1 : amplitude ; R2 : temporalité ; débit `κ_Q χ*⁻/Δ` | INT ; AE (débit) | Le débit est une définition | (E2b) |
| 27 | `annexe-interfaces-limites`, 1598–1686 | Bilan : analytique, complété numériquement, bassin ou protocole, renvois à F | INT | Sert de contrôle de portée en E4 | E4 |

## 3. Acquis réutilisés (sans modification)

| Acquis | Origine | Usage dans E |
|---|---|---|
| `IWS.AnnexC.ScalarParams`, `field`, `mpar` (et sa dérivée, `contDiff_mpar`), `Γ(r) = γ₀ + γ₁r` | C (`ScalarSystem`) | `A_g(t)` de la monodromie ; système receveur de R1 |
| `tauIgn`, `mpar_tauIgn` | C (`Equilibria`, `FrozenTrace`) | `θ_ign = τ_ign/√2` (approximation quasi-statique, non certifiée comme seuil) |
| `forcedParams`, `restPoint`, `gCrit`, `locallyExponentiallyStable_rest_of_lt_gc`, `unstable_rest_of_gc_lt` | D (`ForcedSystem`, `RestStability`) | Transport dynamique de `g_c` par R1 (E1b, enrichissement retenu) |
| `hopf_spectral_condition` | `Analysis/HopfSpectral` | Transport du seul énoncé spectral de Hopf (E1b, retenu) |
| `restTrace`, `eq_restState_of_isTrajectoryOn` | D (`RestInvariance`) | Forme de `θ` au repos entre événements |
| `IsHurwitz`, `isHurwitz_fromBlocks_zero_iff`, `HasEigenvalueRePos.fromBlocks_*` | `Analysis/BlockDiagonalization` | Structure triangulaire du système couplé R1 (E1b) |
| `locallyExponentiallyStable_of_hasFDerivAt_of_isHurwitz`, `unstable_of_hasFDerivAt_of_hasEigenvalueRePos` | `Analysis/LocalLinearization`, `LocalChetaev` | E1b |
| `exists_isIntegralCurveOn_Icc_of_lipschitzWith`, `norm_le_of_hasDerivWithinAt_Icc`, `coordClamp` | `Analysis/ODEExistence` | Existence de la matrice fondamentale par la technique de troncature de G10a (E3a) |
| `eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz` | `Analysis/ODEUniqueness` | Unicité des solutions de `q`, `χ`, `p` et de `Φ` |
| Contraintes `0 < Θ`, `0 ≤ r_P < 1`, `0 ≤ r_V ≤ 1`, `γ₀ > 0`, `γ₁ ≥ 0` | A (`Hybrid/Existence`), D | Hypothèses des paramètres de E |
| Mathlib : `integral_exp_mul_Ioi`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `Matrix.det_fin_two`, `Matrix.trace_fin_two`, rayon spectral et formule de Gelfand (`Analysis/Normed/Algebra/Spectrum`) | — | E1, E2b, E3a |

**Non réutilisables tels quels.**
- **Exécutions de A et bornitude de B.** `HybridExecution`, `IsCaratheodoryExecution` et les
  résultats de B portent sur le noyau de A. Or le reset de R2 agit sur la trace et sa loi de
  pression est différente.
- **Appropriation de D.** `IsAppropriated` et `minExposure` sont définis pour des protocoles du
  système continu forcé. L'appropriation sous R2, qui est hybride, n'en relève pas directement.
  Elle n'est d'ailleurs pas formalisée en E (BAS).
- **Instanciation de G.** Les épisodes de G10a supposent un forçage constant par épisode et ne
  modélisent pas de Kairos.

## 4. Points de vigilance

### V-E1 — R1 : statut « quasi-statique » du seuil transporté

- La proposition transporte le seuil **quasi-statique**, défini par `g_eff^∞(g) = g⋆⁰` : le
  système receveur y est soumis au couplage asymptotique.
- Le texte qui précède le dit (l. 225). L'énoncé encadré, lui, omet le qualificatif (PR-E-qs).
- Le prototype vérifie :
  - l'équivalence `g_eff^∞(g) = g⋆ ⇔ g = ρg⋆/(ρ − ηwg⋆)` sous `ηwg⋆ < ρ` et `g ≥ 0` ;
  - l'inaccessibilité **stricte** `g_eff^∞(g) < g⋆` pour tout `g ≥ 0` lorsque `ρ/(ηw) ≤ g⋆`.
    Elle couvre le cas limite d'égalité : le plafond n'est pas atteint.

### V-E2 — R1 : transport dynamique de `g_c` (E-E-R1dyn, retenu en E1b)

**Constat.** Le système couplé `(q, x, v, θ)` est une cascade : `q` est autonome et n'est pas
influencé par le receveur. Son repos vaut `(q∞, 0, 0, q∞gw/β)` : c'est le repos de D, pris en
`u = g_eff^∞(g) w`. Le jacobien en ce point est triangulaire par blocs, de spectre
`{−a_R(g)} ∪ spec J_D(g_eff^∞(g))`.

**Conditions d'application.**
- Les énoncés de E1b reprennent **exactement** les hypothèses de
  `locallyExponentiallyStable_rest_of_lt_gc` et de `unstable_rest_of_gc_lt` (D2) :
  `1/(1+λ) < ζ < 1`, `β, w > 0`, `γ₀ > 0`, `γ₁ ≥ 0`. Le paramètre `g` de D y est remplacé par
  `g_eff^∞(g)`.
- La structure triangulaire est traitée explicitement, par `isHurwitz_fromBlocks_zero_iff` et
  `HasEigenvalueRePos.fromBlocks_*`.
- **Différentiabilité au repos.** Pour `g > 0`, la trace au repos est `q∞gw/β > 0` et le champ
  est différentiable au sens de Fréchet. Le cas `g = 0` est examiné à part : la trace au repos
  y est nulle, et le terme `γ₁‖θ‖v` n'est pas `C¹` en `θ = 0`. D traite ce cas par la branche
  stable sous différentiabilité ponctuelle, et E1b fera de même ou exclura explicitement
  `g = 0`.

**Portée.**
- Le repos couplé est localement exponentiellement stable pour `g < g_c^{R1}`, et instable pour
  `g > g_c^{R1}` dans le cas accessible. Dans le cas protégé, il est stable pour tout `g ≥ 0`.
- **Rien n'est revendiqué au seuil critique `g = g_c^{R1}` lui-même**, faute de résultat
  spécifique dans D.
- Cet énoncé est **plus fort** que le texte, qui ne revendique que le transport quasi-statique.
  Les deux transports, quasi-statique et dynamique, restent distingués.
- Pour `g_H`, seule la portée **spectrale** de D7 se transporte.
- Rien n'est revendiqué sur les bassins, les allumages transitoires ou l'appropriation. La
  valeur `0,0863` sous mise en contact brutale reste un fait de protocole (NUM, BAS).

### V-E3 — R1 : portée de l'absence d'hystérésis

L'unicité et la stabilité globale de `q∞(g)` portent sur le **sous-système `q`**. Le receveur
forcé de D peut lui-même présenter des équilibres coexistants, le repos et la branche
résistante. Le texte dit « hystérésis **propre** » : formuler l'énoncé Lean au niveau de `q`
seulement, et ne rien revendiquer pour le système couplé.

### V-E4 — R1 : fenêtre initiale (amendé)

- L'excès vaut `g_eff(t) − g_eff^∞ = g(q₀ − q∞)e^{−a_R t}`.
- **Réexamen de l'hypothèse `g > 0`.** Le modèle pose `g ≥ 0` (l. 67) et
  `0 ≤ q(0) ≤ 1` (l. 86–90). Or, avec `ρ, η, w > 0`, `q∞(g) < 1` équivaut à `g > 0`. Sous
  `q₀ ≤ 1`, l'hypothèse `q₀ > q∞(g)` du texte (l. 390) **entraîne** donc `g > 0`. L'énoncé du
  manuscrit est exact sous ses hypothèses : le cas `g = 0` n'y satisfait pas `q₀ > q∞`.
- **Reclassement.** Ni correction nécessaire, ni précision définitionnelle : PD-E-g est retirée.
  Le théorème Lean prendra `q₀ ≤ 1` et `q∞ < q₀`, et en déduira `g > 0`. La remarque est
  conservée dans [`E0_propositions.md`](E0_propositions.md), § 2.
- L'intégrale sur `[0, ∞)` est exacte. La formule appartient déjà au manuscrit (E-E-int
  n'apporte que la forme Lean).
- La comparaison `0,0913 / 0,0863` et son explication relèvent de NUM et INT.

### V-E5 — R2 : `g_K`, premier passage et activité soutenue (amendé)

**Correction de la version initiale de E0.** La version soumise affirmait que `χ₀ ≤ χ∞`
entraîne `p(t) < p∞`. **C'est faux sans hypothèse sur `p₀`.** Contre-exemple : `g = 0`,
`χ₀ = 0`, `r_P > 0`. Alors `p∞ = 0`, mais `p₀ = r_PΘ > 0`.

**Argument retenu : variation de la constante.** Si `0 ≤ χ(s) ≤ χ∞` sur `[0, t]`, avec
`c_χ ≥ 0` et `κ₃ > 0`, alors

`p(t) = e^{−κ₃t}p₀ + c_χ ∫₀^t e^{−κ₃(t−s)} χ(s) ds ≤ e^{−κ₃t}p₀ + p∞(1 − e^{−κ₃t})`.

- Le membre de droite est une combinaison convexe à poids strictement positifs de `p₀` et
  `p∞`.
- Si `p₀ < Θ` et `p∞ ≤ Θ`, alors `p(t) < Θ` pour tout `t ≥ 0` : il n'y a **aucun passage
  fini**.
- Après un événement, `p₀ = r_PΘ < Θ`, car `r_P < 1` et `Θ > 0`. La condition `p∞ ≤ Θ`
  équivaut à `g ≤ g_K`.
- La borne `χ ≤ χ∞` est assurée par l'invariance de `{0 ≤ χ ≤ χ∞}` sous le flot et sous les
  sauts (prototype : `chiSol_le`, `jump_chi_le`).
- À `g = g_K`, on obtient « seuil non atteint en temps fini », et `p → p∞ = Θ` : c'est la forme
  exacte de « atteint seulement asymptotiquement » (l. 798–799).

**Pour `g > g_K`.** La pression, partant de `p₀ < Θ`, tend vers `p∞ > Θ`. Un premier passage
existe donc, quel que soit `χ₀`.

**Trois notions distinctes.**
- **Premier passage** depuis un état post-événement donné.
- **Répétition** des événements : succession de premiers passages.
- **Activité soutenue** : une infinité d'événements dont les instants divergent.

Une succession de premiers passages ne suffit pas à exclure Zénon.
- **Sur le domaine invariant**, il existe un temps de séjour **uniforme**. Si `p ≥ 0` et
  `0 ≤ χ ≤ χ∞`, alors `ṗ ≤ c_χχ∞`. Le temps de montée de `r_PΘ` à `Θ` est donc au moins
  `(1 − r_P)Θ/(c_χχ∞)` pour `g > 0`. C'est l'analogue de `δ(K)` en B.
- E2a établira cette borne si un énoncé d'exécution infinie est retenu.
- **Aucune affirmation n'est faite pour `χ₀ > χ∞`.** En particulier, rien n'est dit de la
  finitude du nombre d'événements.

### V-E6 — R2 : premier passage et existence du cycle (E-E-cyc, retenu en E2c)

**Premier passage.**
- Représentation : un temps éventuellement **absent**, par une `Option`, un temps étendu
  `WithTop ℝ` ou `ℝ≥0∞`, ou une construction dépendante.
- **L'infimum d'un ensemble vide n'est jamais converti en un temps physique nul.**
- Lorsqu'il existe, on démontre son atteinte, sa positivité stricte (car `p₀ < Θ`) et sa
  minimalité.

**Voie prioritaire : l'équation de période.** On pose

`Ψ_g(Δ) = p(Δ; χ*⁺(Δ), r_PΘ) − Θ`, pour `Δ > 0`.

1. **Continuité sur `Δ > 0`.**
   - `χ*⁺(Δ) = (1 − r_χ)χ*⁻(Δ)`, et le dénominateur `1 − (1 − r_χ)e^{−λ_χΔ}` est `> 0`.
   - Cas dégénérés : pour `r_χ = 0` (si le manuscrit l'autorise ; il ne fixe que la valeur de
     référence `0,8`), `χ*⁻ ≡ χ∞`. Pour `r_χ = 1`, `χ*⁺ = 0`. Les deux cas restent continus.
2. **Limite en `0⁺`.** `χ*⁺(Δ)` reste dans `[0, χ∞]`, et `p(Δ; χ₀, p₀) → p₀` uniformément en
   `χ₀ ∈ [0, χ∞]`. D'où `Ψ_g(Δ) → r_PΘ − Θ < 0`.
3. **Limite en `+∞`.** `χ*⁺(Δ) → (1 − r_χ)χ∞`, et `p(Δ; ·) → p∞`. D'où
   `Ψ_g(Δ) → p∞ − Θ > 0` pour `g > g_K`.
4. **Valeurs intermédiaires.** Il existe `Δ* > 0` tel que `Ψ_g(Δ*) = 0`.
5. **Premier passage effectif.** Pour `χ₀ ∈ [0, χ∞]`, la fonction `t ↦ p(t; χ₀, r_PΘ)` est
   d'abord décroissante, puis croissante.
   - Pour `χ₀ < χ∞`, `ṗ` vérifie `d/dt ṗ = c_χχ̇ − κ₃ṗ`, avec `χ̇ > 0`. En un zéro de `ṗ`, on a
     donc `d/dt ṗ > 0`, et `ṗ` ne peut repasser sous zéro. Pour `χ₀ = χ∞`, `ṗ` garde un signe
     constant.
   - Comme `p₀ < Θ`, la fonction `p − Θ` a **au plus un zéro** sur `(0, ∞)`.
   - Le zéro `Δ*` est donc le premier passage depuis `χ*⁺(Δ*)`, et le cycle est un véritable
     cycle d'événements.

**Alternative**, conservée sans être développée : la continuité du temps de premier passage
par transversalité, puis un point fixe de `𝓡_g` sur `[0, χ∞]`. Une seule des deux approches
sera menée.

**Exclu du programme** : l'unicité et l'attractivité du cycle.

### V-E7 — Trois stabilités distinctes

| Notion | Objet | Statut dans E |
|---|---|---|
| Cycle de l'interface | point fixe de `𝓡_g` et son attractivité | existence : E-E-cyc (retenu, E2c) ; unicité et attractivité : non établies, NUM |
| Repos périodique (Floquet) | `ρ_sp(𝓜_g) < 1`, monodromie de `(x, v)` le long du cycle | critère (Jury et spectral) et structure : E3a.2, E3b ; `g_F` : numérique ; franchissement unique : non établi |
| Appropriation | franchissement de séparatrice et persistance après découplage | BAS, NUM ; hors périmètre |

Aucun énoncé Lean ne doit les relier sans hypothèse explicite. En particulier, `g > g_K`
n'entraîne pas l'instabilité du repos, et l'instabilité de Floquet n'entraîne pas
l'appropriation. Le manuscrit le dit lui-même : 271 Kairos sans appropriation à `g = 0,10`.

### V-E8 — Monodromie : justification de la réduction à `(x, v)` (PD-E-tri)

**Le manuscrit linéarise seulement `(x, v)`.** Au repos, cette réduction est exacte au premier
ordre pour deux raisons :
1. Dans `v̇ = −Γ(√2θ)v − m(√2θ)x + ζ tanh x`, les dérivées par rapport à `θ` sont multipliées par
   `x` ou par `v`, donc nulles en `x = v = 0`. Le bloc `(x, v)` ne reçoit rien de `δθ` : la
   linéarisation est triangulaire.
2. Dans le modèle réduit, l'horaire des événements est fixé par `(χ, p)`, indépendamment de
   `(x, v)` (l. 1264–1266).

**Ce que la réduction écarte.** La variable `δθ` contribue au multiplicateur `e^{−βΔ} < 1`, et
`(χ, p)` contribue celui du cycle de l'interface. Ce dernier n'est connu que numériquement ; il
relève de la première notion de V-E7, et non de `g_F`.

**Proposition.** Expliciter cette structure dans la formalisation, à titre de précision. Ne pas
en tirer d'énoncé sur le noyau complet, dont la saltation est non différentiable au repos
(l. 1272–1276).

### V-E9 — Monodromie : déterminant et multiplicateur critique (E-E-det, retenu)

**Liouville intégré.** On démontre la formule **intégrée**
`det Φ_g(t) = exp(∫₀^t tr A_g)`, et pas seulement l'identité différentielle.
- La preuve passe par la dérivée nulle de `det Φ_g · exp(−∫ tr A_g)`.
- Le prototype n'établit que l'identité différentielle (`hasDerivAt_det_fin_two`).

**Signe de `Γ` sur le profil.** On a `tr A_g(t) = −Γ(√2 θ*(t))`.
- Sur le cycle, `θ*(t) = θ∞⁺e^{−βt} ≥ 0`, car `θ∞⁺ = κ_Qχ*⁻/(1 − e^{−βΔ}) ≥ 0` dès que
  `κ_Q ≥ 0` et `χ*⁻ ≥ 0`.
- Avec `γ₀ > 0` et `γ₁ ≥ 0`, on obtient `Γ ≥ γ₀` sur `[0, Δ]`. Le champ de C utilise d'ailleurs
  `Γ(c|ϑ|)`.

**Conséquences, à démontrer dans cet ordre.**
1. `det 𝓜_g = r_V · exp(−∫₀^Δ Γ(√2θ*)) ∈ [0, e^{−γ₀Δ}] ⊂ [0, 1)`, puisque `0 ≤ r_V ≤ 1`.
2. Tout multiplicateur **non réel** vérifie `|μ|² = det 𝓜_g < 1` : il est strictement intérieur
   au disque unité (prototype : `normSq_root_of_im_ne`).
3. **Conséquence critique, ponctuelle** : si `ρ_sp(𝓜_g) = 1`, un multiplicateur **réel** vaut
   `+1` ou `−1`.

**Ce qui n'en est pas déduit.**
- Ni l'existence ni l'unicité d'un franchissement en `g`.
- Aucune bifurcation non linéaire.
- La détermination du signe `±1`, qui relève du calcul numérique.

### V-E10 — Monodromie : portée exacte de la stabilité de Floquet (amendé)

**Établi en E3.**
- **Équivalence en dimension deux.** Les conditions de Jury, `|det M| < 1` et
  `|tr M| < 1 + det M`, équivalent au critère spectral : tout multiplicateur complexe est de
  module `< 1`. Les deux formulations sont retenues.
- **Régime strictement stable.**
  - Les puissances de la monodromie obéissent à une **majoration exponentielle**,
    `‖𝓜_g^n‖ ≤ C q^n` avec `q < 1`.
  - Les temps intermédiaires sont contrôlés par le propagateur sur une période,
    `sup_{t ∈ [0, Δ]} ‖Φ_g(t)‖`. Toute solution du système linéaire impulsif réduit décroît
    alors exponentiellement.
- **Régime spectral strictement instable.** Si un multiplicateur est de module `> 1`, il existe
  une **solution réelle** non bornée, construite sur le vecteur propre réel ou sur la partie
  réelle d'un vecteur propre complexe.
- **Convention.** La monodromie va d'un instant post-événement au suivant :
  `𝓜_g = R_V Φ_g(Δ)`. La convention est conservée pour `r_V = 0`, où `𝓜_g` est singulière et
  `det 𝓜_g = 0`.

**Statuts de ce qui n'est pas établi.**
- **Numérique** : la valeur de `g_F`.
- **Non établi** (PR-E-gF) : l'existence d'un franchissement **unique** en `g` et la monotonie de
  `ρ_sp(𝓜_g)` en `g`.
- **Hors périmètre** : la stabilité **non linéaire** du repos périodique (linéarisation des
  systèmes impulsifs, saltation) et tout énoncé sur le noyau complet.

**Bloc réduit.** Il est justifié par PD-E-tri (V-E8), sans revendiquer d'analyse de la
saltation du noyau complet.

### V-E11 — Hiérarchie des quatre seuils (PR-E-hier)

**Formulation.** La chaîne `g_K < g_F < g_app^{R2} < g_H^{R2}` (l. 1486–1494) compare des objets
de natures différentes :
- `g_H^{R2}` n'est qu'une **borne inférieure** expérimentale ;
- son existence n'est pas établie (l. 1466–1478).

Précision rédactionnelle proposée : « `g_K < g_F < g_app^{R2}(x₀; 𝒫) < 0,30 < g_H^{R2}`, si ce
dernier seuil existe ».

**Statut.** L'ordre est **numérique** et dépend des paramètres et du protocole. Seule la
**distinction conceptuelle** des quatre objets est documentée ; aucune inégalité n'est
formalisée.

### V-E12 — Valeurs numériques : contrôle de cohérence (non certifié)

**Recalcul.** Avec `ρ = 0,05`, `η = 1` et `ρ/(ηw) = 0,0510`, on obtient `w ≈ 0,980`. La formule
de transport donne alors `g_c^{R1} ≈ 0,091` à partir de `g_c⁰ = 0,0327`, conforme à `0,0913` à
l'arrondi de `w` près.

**Statut.** Ce contrôle est informel et n'est pas certifié. Les valeurs `g_c⁰ = 0,0327` et
`g_H⁰ = 0,1285` coïncident avec celles de l'annexe D, où elles sont `[PROP-NUM]`.

### V-E13 — Points vérifiés conformes

Les vérifications sont faites à la main et, pour les points 1 à 5, par le prototype.
1. Solution de `q`, `q∞`, invariance de `[0,1]`, plafond, monotonie.
2. Formule de `p(t)` : vérification de l'équation différentielle et de la condition initiale.
   Le cas limite `t e^{−κ₃t}` est la bonne limite.
3. `g_K`, équivalent à `p∞ > Θ`.
4. `χ*⁻(Δ)` résout la relation de cycle ; le dénominateur est `> 0` dès que `0 ≤ r_χ ≤ 1`,
   `λ_χ > 0` et `Δ > 0`.
5. Point fixe de la carte de la trace ; moyenne `κ_Q χ*⁻/(βΔ)`.
6. `R_V = diag(1, r_V)`, et `𝓜_g = R_V Φ_g(Δ)` dans l'ordre « post-événement → post-événement ».
7. `A_g` coïncide avec la linéarisation de `field` de C en `x = v = 0`, avec `c = √2`.

Aucune **correction nécessaire** du manuscrit n'a été identifiée : aucun énoncé n'est faux sous
ses hypothèses manifestes. Les points relevés sont des précisions et des enrichissements.

**Erreurs propres à la version initiale de E0**, corrigées à l'arbitrage (§ 11) :
- l'implication « `χ₀ ≤ χ∞` ⇒ `p(t) < p∞` » (V-E5) ;
- la mention d'un nombre fini d'événements pour `χ₀ > χ∞` (V-E5) ;
- le caractère globalement lipschitzien, sous la seule continuité de `A`, du champ autonomisé
  tronqué (§ 7, risque 1) ;
- la précision PD-E-g, devenue sans objet sous `q₀ ≤ 1` (V-E4).

## 5. Architecture (validée)

| Module | Contenu | Dépendances |
|---|---|---|
| `IWS/AnnexE/Permeability.lean` | R1 : `q`, `q∞`, `a_R`, `g_eff`, plafond, transport quasi-statique, inaccessibilité, fenêtre initiale, absence d'hystérésis propre (sous-système `q`) | Mathlib |
| `IWS/AnnexE/R1Coupled.lean` (E1b, retenu) | Champ couplé `(q, x, v, θ)`, repos couplé, jacobien triangulaire, transport dynamique de `g_c` ; transport spectral de Hopf | `Permeability`, D (`RestStability`), `Analysis/BlockDiagonalization`, `LocalLinearization`, `LocalChetaev`, `HopfSpectral` |
| `IWS/AnnexE/EventInterface.lean` | R2 au repos : `χ`, `p` (deux cas), `p∞`, `g_K`, domaine invariant, borne de pression, premier passage (éventuellement absent), temps de séjour uniforme, application `𝓡_g` | Mathlib |
| `IWS/AnnexE/Cycle.lean` | Formules du cycle, équation de la période `Ψ_g`, carte de la trace, point fixe, moyenne exacte ; existence du cycle (E2c) | `EventInterface` |
| `IWS/Analysis/LinearImpulsive.lean` | Générique, **limité aux besoins de E** : matrice fondamentale d'un système linéaire sur `[0, Δ]`, unicité, propagation, Liouville intégré (`n = 2`), composition avec un saut linéaire | Mathlib ; selon la voie retenue (§ 7), `Core/CaratheodoryPicardLindelof`, `Core/CaratheodoryContinuation`, `Vendor/Caratheodory/Global`, ou `Analysis/ODEExistence` |
| `IWS/Analysis/Schur2.lean` | Générique : critère de Jury `2 × 2` ⇔ critère spectral ; majoration exponentielle des puissances ; solution réelle non bornée si un multiplicateur est de module `> 1` | Mathlib |
| `IWS/AnnexE/Monodromy.lean` | `A_g(t)` sur le cycle (via `IWS.AnnexC.mpar`), `𝓜_g`, `det 𝓜_g ∈ [0, 1)`, nature réelle du multiplicateur critique, critère de stabilité de Floquet du repos périodique réduit | `Cycle`, `LinearImpulsive`, `Schur2`, C (`ScalarSystem`) |

- **Isolement.** Aucun module certifié n'importe E. E n'importe ni G, ni H–K, ni L, ni B.
- **Non-réutilisation.** Les théorèmes d'exécution et de bornitude de A et de B ne sont **pas**
  réutilisés directement pour R2, dont le reset et la loi de pression diffèrent. Les arguments
  analogues (temps de séjour, invariance) sont redémontrés pour R2.
- **Espace de noms.** `IWS.AnnexE`.
- **Paramètres.** Une structure `R1Params` pour `ρ`, `η`, `w`, et une structure `R2Params` pour
  `λ_χ`, `κ_χ`, `κ₃`, `κ_Q`, `r_χ`, `r_P`, `r_V`, `Θ`, `β`, `w`. Leurs hypothèses sont regroupées
  dans un prédicat, sur le modèle de `EnergyHyp` en B.

## 6. Jalons (validés)

| Jalon | Contenu | Risque technique |
|---|---|---|
| **E1** | R1 complet (inventaire 2 à 8) | Faible : explicite. L'intégrale impropre se fait par `integral_exp_mul_Ioi` |
| **E1b** (retenu) | Transport dynamique de `g_c` (E-E-R1dyn), sous les hypothèses exactes de D ; jacobien triangulaire ; cas `g = 0` ; rien au seuil critique ; transport spectral de Hopf | Moyen : différentiabilité du champ couplé au repos (`θ > 0` pour `g > 0`) ; adaptation des énoncés de D à un champ en dimension 4 |
| **E2a** | Interface R2 au repos : solutions, `g_K`, invariance, borne de pression, absence de passage fini pour `g ≤ g_K`, premier passage (éventuellement absent) pour `g > g_K`, temps de séjour uniforme, `𝓡_g` | Moyen : représentation du premier passage (`Option`, temps étendu ou construction dépendante, jamais `inf ∅ = 0`) ; cas `κ₃ = λ_χ` |
| **E2b** | Cycle : formules, carte de la trace, `prop:E-trace-moyenne-R2` | Faible |
| **E2c** (retenu) | Existence du cycle (E-E-cyc) par `Ψ_g` : continuité, limites, cas dégénérés, valeurs intermédiaires, unimodalité de `p` | Moyen à élevé : limites uniformes en `χ₀` ; unimodalité |
| **E3a.1** | Générique : matrice fondamentale, existence, unicité, propagation, Liouville intégré, composition impulsive | **Élevé** : voir § 7, risque 1 |
| **E3a.2** | Générique : critère de Schur–Jury en dimension 2, équivalence avec le critère spectral, comportement des puissances (majoration exponentielle, croissance non bornée) | Moyen : Cayley–Hamilton `2 × 2` |
| **E3b** | Monodromie de R2 : `A_g`, `det 𝓜_g` (E-E-det), multiplicateur critique réel, critère de Floquet du repos périodique réduit, décroissance exponentielle et solution non bornée | Moyen : régularité de `t ↦ A_g(t)` sur `[0, Δ]`, intégrale de `Γ` |
| **E4** | Certification : audit exhaustif, correspondance, propositions, clôture | Faible : méthodologie HK5/L4/B4 |

**Ordre.** E1 → E1b → E2a → E2b → E2c → E3a.1 → E3a.2 → E3b → E4.
- E3a.1 et E3a.2 sont indépendants de E2.
- Chaque jalon est soumis à validation avant son commit et avant l'ouverture du suivant.

## 7. Risques techniques détaillés

1. **Matrice fondamentale (E3a.1)** — *corrigé à l'arbitrage.*
   - **Correction.** La version initiale affirmait que le champ autonomisé tronqué
     `(s, Φ) ↦ (1, A(clamp s) · coordClamp_R Φ)` est globalement lipschitzien. **C'est faux
     sous la seule continuité de `A`** : la variable `s` entre dans le champ, et le caractère
     lipschitzien en `s` exige que `A` soit lipschitzienne en temps.
   - **Deux voies, à distinguer.**
     - **(i) Existence et unicité non autonomes**, pour `A` continue.
       - `A` continue est mesurable et bornée sur `[0, Δ]`. Le champ `(t, Φ) ↦ A(t)Φ` est donc
         de Carathéodory et lipschitzien en `Φ`, de constante `sup ‖A‖`.
       - Outils du dépôt : `isCaratheodoryLipschitz_linear` et
         `exists_unique_caratheodory_solution_global` (`IWS/Vendor/Caratheodory/Global.lean`),
         `IsCaratheodoryPicardLindelof` (`IWS/Core/CaratheodoryPicardLindelof.lean`),
         `IsCaratheodorySolutionOn.glue` (`IWS/Core/CaratheodoryContinuation.lean`).
       - Le passage de la solution de Carathéodory (absolument continue, équation presque
         partout) à une solution classique `C¹` se fait par la continuité de l'intégrande.
       - Mathlib n'offre, de son côté, que Picard–Lindelöf local (`IsPicardLindelof`).
     - **(ii) Existence par autonomisation**, pour `A` lipschitzienne en temps sur `[0, Δ]`.
       - Elle passe par `exists_isIntegralCurveOn_Icc_of_lipschitzWith`, puis par Grönwall
         (`norm_le_of_hasDerivWithinAt_Icc`) pour montrer que la troncature est inactive.
       - `A_g` satisfait cette hypothèse : elle est `C^∞` en `t` (composition de `mpar`, `C^∞`,
         et d'une exponentielle ; `Γ` est affine).
   - **Règle.** Les énoncés de E3a.1 portent les hypothèses réellement utilisées par la preuve
     retenue. Aucun résultat n'est annoncé pour `A` continue avec une preuve qui exige le
     caractère lipschitzien. La voie (i) est préférée si son coût reste raisonnable ; sinon, la
     voie (ii) est retenue avec l'hypothèse lipschitzienne explicite, suffisante pour E3b.
   - **Périmètre.** Les constructions génériques sont limitées aux besoins de E.
2. **Rayon spectral (E3a.2).**
   - La formule de Gelfand de Mathlib porte sur les algèbres de Banach complexes. Les normes de
     matrices y sont des instances locales.
   - Voie retenue : définir la stabilité par les valeurs propres complexes, dans le style du
     dépôt, puis démontrer l'équivalence avec Jury et la majoration exponentielle des puissances
     en dimension 2, par Cayley–Hamilton (`M² = (tr M)M − (det M)I`).
3. **Premier passage (E2a, E2c).**
   - Représentation éventuellement absente ; atteinte, positivité et minimalité quand il existe.
   - E2c évite la continuité du temps de premier passage en `χ₀` : la voie `Ψ_g` n'utilise que
     la continuité de `p` en `(Δ, χ₀)` et l'unimodalité (V-E6).
4. **Profil de trace sur le cycle (E3b).** `A_g` est continue sur `[0, Δ]` si l'on utilise le
   profil `θ∞⁺ e^{−βt}`, qui prolonge la valeur pré-événement en `Δ`. La périodicité n'intervient
   qu'au travers de la monodromie.

## 8. Arbitrages demandés à la soumission (rendus)

Les huit questions posées à la soumission de E0 sont conservées ici pour la traçabilité. Les
réponses sont au § 11.
1. Périmètre : R2 au repos et dans la réduction linéaire seulement.
2. E1b : engager E-E-R1dyn ?
3. E2c : engager E-E-cyc ?
4. E-E-det : l'intégrer en E3b ?
5. Forme du critère de Floquet : spectral ou Jury ?
6. Domaine de `g_K` (PD-E-χ).
7. Placement de `LinearImpulsive` et `Schur2`.
8. Liste des propositions pour le manuscrit.

## 9. Prototype

**Fichier.** [`prototype/E0Proto.lean.txt`](prototype/E0Proto.lean.txt) : 290 lignes, espace de
noms `IWS.AnnexE.Proto`, importe `IWS.AnnexC.ScalarSystem`.

**Vérification.**
- Commande : `lake env lean` sur une copie `.lean` hors du dépôt, depuis l'arbre principal
  construit.
- Résultat : aucune erreur, 10 avertissements de style (variables inutilisées).

**Audit `#print axioms`.** 22 déclarations, toutes à `{propext, Classical.choice, Quot.sound}`.
Aucun `sorry`, `admit` ni `axiom`.

**Après arbitrage.** Seules les docstrings de `excess_pos` et de `chiSol_le` ont été mises à jour
(PD-E-g retirée, PD-E-χ réécrite). Le prototype a été recompilé et réaudité : aucune erreur,
mêmes 22 déclarations, mêmes axiomes.

| Bloc | Déclarations |
|---|---|
| R1 | `aR_pos`, `hasDerivAt_qSol`, `qSol_mem_Icc`, `gEffInf_lt_cap`, `strictMonoOn_gEffInf`, `tendsto_gEffInf`, `gEffInf_eq_iff`, `gEffInf_lt_of_cap_le`, `excess_pos` |
| R2 | `hasDerivAt_pSol`, `lt_pInf_iff`, `chiSol_le`, `jump_chi_le`, `chiMinus_cycle`, `trace_fixed`, `integral_arc`, `mean_trace` |
| Monodromie | `trace_Amat`, `hasDerivAt_det_fin_two`, `det_monodromy`, `normSq_root_of_im_ne` |
| Auxiliaire | `exp_neg_mul_lt_one` |

**Non testé dans le prototype**, et identifié comme risque :
- matrice fondamentale ;
- `M^n → 0` ;
- premier passage ;
- existence du cycle ;
- transport dynamique (E1b).

## 10. Hors périmètre

- **Valeurs et tableaux numériques** : `g_K = 0,03608`, `g_F`, `g_F^{qs}`, `Δ(g)`, tableaux de
  `T*` et de `θ̄`, `g_app^{R2}`, `g_H^{R2}`, 271 Kairos.
- **Ordre des quatre seuils.**
- **Questions renvoyées à F** (l. 1668–1686).
- **Noyau complet de R2** : pression dépendant de `‖x‖` et `‖v‖`, saltation.
- **Stabilité non linéaire** du repos périodique.
- **Cycle de l'interface** : unicité et attractivité.
- **Appropriation sous R2** et résistance pulsée.
- **Autres programmes et volumes** : volume II, G10b, B5, réserves de recherche.
- **Formalisation des valeurs numériques des seuils.**

## 11. Arbitrages intégrés

**Cadre.**
- E0 est validé sous réserve des amendements ci-dessous, tous intégrés au présent dossier, à
  [`E0_propositions.md`](E0_propositions.md) et au prototype.
- CD0 reste suspendu. Le `README.md` non commité, sa branche `documentation/consolidation` et sa
  sauvegarde sont préservés.
- L'arbre de travail séparé est conservé. Référence : `iws-notations-v1.0`.
- **Tag provisoire** prévu en fin d'annexe : `annex-e-reduced-interfaces-certified-v4.36.0`. Il
  n'est pas créé à ce stade.

**Arbitrages.**

| Question | Décision | Lieu |
|---|---|---|
| Périmètre réduit | Validé : R2 au repos et dans la réduction linéaire | § 1, § 10 |
| E1b (E-E-R1dyn) | Retenu | V-E2, § 6 |
| E2c (E-E-cyc) | Retenu, par `Ψ_g` ; alternative non développée | V-E6, § 6 |
| E-E-det | Retenu, avec Liouville intégré et signe de `Γ` | V-E9 |
| Critère de Floquet | Formulations spectrale **et** de Jury, avec preuve d'équivalence en dimension 2 | V-E10, § 6 (E3a.2) |
| `LinearImpulsive`, `Schur2` | Dans `IWS/Analysis/` | § 5 |
| Résultats de A et B pour R2 | Pas de réutilisation directe des théorèmes d'exécution et de bornitude | § 5 |

**Amendements scientifiques.**
- **R1, transports.** Quasi-statique et dynamique sont distincts. E1b reprend les hypothèses
  exactes de D, traite le jacobien triangulaire, examine `g = 0` et la différentiabilité au repos,
  ne revendique rien au seuil critique, et limite `g_H` à sa portée spectrale. Rien sur les
  bassins, les allumages transitoires ou l'appropriation (V-E2).
- **Seuil événementiel.** Correction de l'implication erronée sur `p∞`, et remplacement par la
  borne de variation de la constante. Distinction du premier passage, de la répétition et de
  l'activité soutenue. Temps de séjour uniforme sur le domaine invariant. Rien pour `χ₀ > χ∞`
  (V-E5).
- **Premier passage et cycle.** Premier passage éventuellement absent, jamais `inf ∅ = 0`.
  Existence du cycle par `Ψ_g`, avec preuve que le zéro est le premier passage effectif. Ni
  unicité, ni attractivité (V-E6).
- **Matrice fondamentale.** Correction de l'assertion lipschitzienne ; distinction entre
  existence non autonome et existence par autonomisation ; hypothèses réellement nécessaires ;
  découpage E3a.1 / E3a.2 (§ 6, § 7).
- **Monodromie.** Liouville intégré, signe de `Γ`, `det 𝓜_g ∈ [0, 1)`, multiplicateurs non
  réels intérieurs, multiplicateur réel `±1` si `ρ_sp = 1`. Majoration exponentielle vraie des
  puissances, avec contrôle des temps intermédiaires ; solution réelle non bornée dans le régime
  instable. Convention post-événement → post-événement, y compris pour `r_V = 0`. Ni
  franchissement en `g`, ni bifurcation non linéaire, ni saltation (V-E9, V-E10).
- **Propositions.** PD-E-g retirée (V-E4). PD-E-χ réécrite selon la borne. E-E-int conservé,
  avec la mention que la formule est déjà dans le manuscrit. Les mentions « non formalisable »
  sont remplacées par des statuts précis : non établi, numérique, hors périmètre.
- **Préservé** : les quatre seuils et les trois notions dynamiques distinctes (V-E7, V-E11).

**Ouverture de E1.** Autorisée après clôture de E0, sur le périmètre de l'inventaire 2 à 8.
E1 est soumis à validation avant son commit et avant l'ouverture de E1b.
