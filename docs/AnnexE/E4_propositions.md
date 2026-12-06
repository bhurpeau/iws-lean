# Annexe E — E4 : dossier consolidé des propositions

## Cadre

- **Date** : 6 décembre 2026.
- **Statut** : **validé** (message « Annexe E — Validation définitive de E4 et publication »),
  avec l'arbitrage de l'entrée 22 (§ 7) et les ajustements de formulation de PD-E-𝓜, PR-E-gF et
  des questions ouvertes.
- **Origine** : `E0_propositions.md` (arbitré, amendé), puis validations de E1 à E3b. Le présent
  dossier **consolide** ces propositions ; il n'en introduit aucune nouvelle, à l'exception de
  la précision documentaire PD-E-𝓜 (§ 2.5), demandée par la validation de E3b, et de
  l'arbitrage du § 7.
- **Aucun manuscrit n'est modifié**, ni aucune copie `tex/`. Toutes les propositions sont
  **documentaires** : elles décrivent ce que la formalisation établit et suggèrent, le cas
  échéant, une rédaction plus précise du manuscrit, sans l'appliquer.
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_E.tex`, tag `iws-notations-v1.0`.
- **Éléments préservés, distincts et inchangés** :
  - les dossiers de propositions antérieurs (S1/N5, G11a, G11b, HK5, L4, B0/B4) ;
  - les **corrections du manuscrit déjà identifiées**, en attente d'intégration éditoriale
    (S1/N5, corrections nécessaires de B telles que CN-B-ZR et CN-B-ζ) : elles ne sont pas des
    obligations mathématiques ouvertes ;
  - les **obligations mathématiques véritablement ouvertes** : K3, OI-K1, OI-K2, R-G0-17, et la
    bornitude dans le régime `λ = 2` (B) ;
  - la suspension de CD0.

## 1. Corrections nécessaires

**Aucune.** Sous leurs hypothèses manifestes, aucun énoncé, aucune formule et aucune proposition
de l'annexe E ne s'est révélé faux, ni à l'audit de conception ni à la formalisation.

## 2. Précisions définitionnelles (PD)

### 2.1 PD-E-g — Positivité de l'excès initial : **examinée puis retirée** (trace)

- **Lieu** : `annexe-r1-fenetre-initiale`, l. 388–402.
- **Signalement initial (E0)** : la conclusion `g_eff(t; g) > g_eff^∞(g)` semblait exiger
  `g > 0`.
- **Réexamen (E0, V-E4)** : le modèle suppose `0 ≤ q(0) ≤ 1` (l. 86–90). Sous `q₀ ≤ 1`,
  l'hypothèse `q₀ > q∞(g)` du texte entraîne `g > 0`, puisque `q∞(g) < 1 ⇔ g > 0`.
- **Certification (E1)** : `qInf_lt_one_iff`, `pos_of_qInf_lt` (`q₀ ≤ 1`, `q∞(g) < q₀` ⇒
  `0 < g`), `excess_pos`.
- **Statut** : **retirée**. Ce n'est ni une correction ni une précision : l'énoncé du manuscrit
  est exact. Le signalement est conservé ici à titre de trace.
- **Remarque, sans proposition** : le texte écrit « On suppose généralement » (l. 88). Si l'on
  admettait `q₀ > 1`, le cas `g = 0` redeviendrait possible et l'excès y serait nul.

### 2.2 PD-E-χ — Domaine de validité de la caractérisation de `g_K` (amendée)

- **Lieu** : `annexe-r2-gk`, l. 798–804.
- **Version initiale, corrigée en E0** : elle affirmait que `χ₀ ≤ χ∞` entraîne `p(t) < p∞`, ce
  qui est faux (`g = 0`, `χ₀ = 0`, `r_P > 0` : `p∞ = 0 < p₀ = r_PΘ`).
- **Formulation amendée et certifiée (E2a)** :
  - majoration `p(t) ≤ e^{−κ₃t}p₀ + p∞(1 − e^{−κ₃t})` sous `χ₀ ≤ χ∞` (`pSol_le_bound`) ;
  - absence de premier passage pour `g ≤ g_K`, `χ₀ ≤ χ∞`, `p₀ < Θ`
    (`not_isFirstPassage_of_le_gK`) ; obtenue **sans** `χ₀ ≥ 0`, un peu plus généralement que le
    domaine `{0 ≤ χ ≤ χ∞}` ;
  - existence d'un premier passage pour `g > g_K` depuis tout `p₀ < Θ`, **quel que soit** `χ₀`
    (`exists_isFirstPassage`) ;
  - invariance de `[0, χ∞]` par le flot et les sauts (`chiSol_mem_Icc`, `jump_mem_Icc`) ;
  - hors de ce domaine (`χ₀ > χ∞`), **rien** n'est affirmé sur le nombre ni la finitude des
    événements.
- **Proposition** : énoncer la caractérisation de `g_K` sur le domaine
  `{0 ≤ χ ≤ χ∞, p < Θ}`, et préciser que l'activité **soutenue** s'entend comme une infinité
  d'événements à instants divergents (E-E-seq, § 4.2), distincte de la simple succession de
  premiers passages.

### 2.3 PD-E-Δ — Statut du temps de premier passage

- **Lieu** : `annexe-r2-solution-pression`, l. 722–727, et `annexe-r2-retour-chi`.
- **Constat** : le « plus petit temps positif tel que `p(Δ) = Θ` » peut ne pas exister.
- **Certification (E2a)** : relation `IsFirstPassage` (unicité `isFirstPassage_unique`), puis
  représentation `firstPassage : Option ℝ` (`firstPassage_eq_some_iff`,
  `firstPassage_eq_none_iff`) ; `returnMap` n'est défini (`some`) que là où `Δ` existe.
- **Proposition** : poser `Δ ∈ (0, ∞]` ; l'application de retour n'est définie que là où `Δ` est
  fini. Un temps absent n'est jamais assimilé à un temps nul.

### 2.4 PD-E-tri — Réduction `(x, v)` et portée du modèle linéaire impulsif

- **Lieu** : `annexe-r2-dynamique-lineaire`, `annexe-r2-portee-monodromie` (l. 1256–1280).
- **Certifié (E3b)** :
  - au repos `x = v = 0`, les composantes `(x, v)` du champ de C sont nulles pour **toute**
    trace (`field_rest`) ; la colonne `ϑ` de la jacobienne de C est nulle sur les lignes
    `(x, v)` (`jac_rest_col`) : le bloc `(x, v)` ne reçoit rien de `δϑ` au premier ordre ;
  - à trace gelée, les composantes `(x, v)` du champ valent **exactement**
    `linBlock θ · (x, v) + (0, ζ(tanh x − x))`, de reste d'ordre supérieur
    (`field_eq_linBlock`, `hasDerivAt_tanh_sub_self`) ; pour `θ ≥ 0`, le bloc coïncide avec la
    jacobienne certifiée de C (`jac_rest_block`).
- **Hypothèse de modèle, non théorème** : l'horaire des événements est celui du cycle `(Δ, χ⁻)`
  choisi, fixé par `(χ, p)` indépendamment de `(x, v)` (l. 1264–1266). Le modèle linéaire
  impulsif réduit est `ẏ = A_g(t) y` sur `[0, Δ]`, recollé par `y⁺ = R_V y⁻` aux instants `kΔ`.
- **Hors portée** : la linéarisation du noyau hybride complet, où la pression dépend de `‖x‖`,
  `‖v‖` (non différentiables au repos) ; toute analyse de **saltation** ; le multiplicateur de
  `(χ, p)`, qui relève de l'attractivité du cycle de l'interface (non démontrée) ; aucune théorie
  générale des systèmes impulsifs n'est engagée (seul `LinearImpulsive` est mobilisé).
- **Proposition** : ajouter une phrase explicitant la structure triangulaire et le caractère
  d'hypothèse de modèle de l'horaire fixé.

### 2.5 PD-E-𝓜 — Dépendance de la monodromie envers le cycle choisi (documentaire)

- **Lieu** : `annexe-r2-dynamique-lineaire`, l. 1228–1250 (`𝓜_g = R_V Φ_g(Δ(g))`,
  `ρ_sp(𝓜_{g_F}) = 1`).
- **Constat** : la notation `𝓜_g` présuppose **un cycle par `g`**, donc une sélection
  `g ↦ (Δ(g), χ*⁻(Δ(g)))`. Or seule l'**existence** d'un cycle est démontrée pour `g > g_K`
  (E-E-cyc) ; son unicité ne l'est pas : l'éventuelle multiplicité des zéros de l'équation de
  période `Ψ_g` n'est pas exclue par les résultats démontrés (ce qui n'est pas une preuve de
  multiplicité).
- **Formalisation (E3b)** : toutes les constructions (`theta`, `Amat`, `fund`, `mono`) sont
  indexées par la **période `Δ`** et la **charge pré-événement `χ⁻`** (et `κ_Q`), non par `g`.
  Les énoncés « sur un cycle » prennent `P.IsCycle g Δ χm` en hypothèse ;
  `exists_isCycle_det_mem_Ico` fournit **une** période, existentiellement.
- **Non revendiqué** : aucune sélection **canonique** de cycle, aucune famille `g ↦ 𝓜_g`, aucune
  **continuité** en `g` d'une sélection, aucune monotonie du rayon spectral en `g`.
- **Proposition** : lire `𝓜_g` comme `𝓜(Δ, χ*⁻(Δ))` pour un cycle `(Δ, χ*⁻(Δ))` de paramètre `g`
  donné, et le signaler dans le texte.

## 3. Précisions rédactionnelles (PR)

| Code | Lieu | Proposition | Appui Lean |
|---|---|---|---|
| **PR-E-qs** | `prop:E-transport-seuil-R1`, l. 302–312 | écrire « R1 transporte le seuil **quasi-statique** associé à `g⋆⁰` » ; inaccessibilité **stricte**, y compris à l'égalité | `gEffInf_eq_iff_eq_transported`, `gEffInf_lt_of_cap_le`, `inaccessible_limit_case` |
| **PR-E-hyst** | `annexe-r1-absence-hysteresis` | conserver « hystérésis **propre** » et préciser « de l'interface » : l'unicité et l'attractivité portent sur le sous-système `q` ; le receveur forcé peut avoir des équilibres coexistants | `noHysteresis` ; `coupledField_eq_zero_iff` |
| **PR-E-gF** | l. 1243–1250, 1379–1386 | ajouter « Pour les paramètres et le domaine de couplage explorés numériquement, un seul franchissement du cercle unité a été observé. » Cette observation n'est **ni** une preuve d'unicité globale **ni** une preuve de monotonie | `exists_pm_one_of_critical` (ponctuel seulement) |
| **PR-E-stab** | `annexe-r2-cycle-fixe`, `annexe-r2-dynamique-lineaire`, Tome II | réserver « cycle de l'interface » à `(χ, p)` et « repos périodique » à la stabilité de Floquet en `(x, v)` ; Tome II non modifié | — |
| **PR-E-hier** | `annexe-r2-hierarchie`, l. 1486–1494 | écrire « `g_K < g_F < g_app^{R2}(x₀; 𝒫) < 0,30 < g_H^{R2}`, si ce dernier seuil existe » ; chaîne **numérique** | — |

## 4. Enrichissements, consolidés séparément

Chaque enrichissement va au-delà de la lettre du manuscrit ; aucun ne modifie une proposition
existante. Les hypothèses indiquées sont celles des théorèmes, exactement.

### 4.1 E-E-R1dyn — Transport dynamique local de `g_c` par R1 (E1b, retenu)

- **Énoncés** : `locallyExponentiallyStable_coupledRest` (`g_eff^∞(g) < g_c⁰`),
  `unstable_coupledRest` (`g_c⁰ < g_eff^∞(g)`) ; corollaires
  `…_of_lt_transported`, `unstable_coupledRest_of_transported_lt`, `…_of_cap_le` (cas protégé,
  pour tout `g ≥ 0`), `…_zero` (`g = 0`) ; transport **spectral** de Hopf
  `hopf_spectral_coupled_equilibrium`.
- **Hypothèses** : celles de D2, ni affaiblies ni renforcées (`λ ≥ 0`, `1 < ζ(1+λ)`, `ζ < 1`,
  `β > 0` ; stabilité : `γ₀ > 0`, `γ₁ ≥ 0`), avec `g ↦ g_eff^∞(g)` ; en plus `P.Hyp` et `g ≥ 0`
  (modèle R1).
- **Non revendiqué** : rien au seuil critique ; Hopf spectral seulement, sans bifurcation ;
  rien sur les bassins, les allumages transitoires, l'appropriation, ni l'absence d'hystérésis
  du système couplé. La stabilité locale asymptotique n'exclut pas les effets transitoires de
  la fenêtre initiale (`excess_pos`).

### 4.2 E-E-seq — Suite infinie de premiers passages à instants divergents (E2a, recensé)

- **Énoncé** : `exists_eventSequence` : suites `χs`, `Δs` avec `χs 0 = χ₀`, `χs n ∈ [0, χ∞]`,
  chaque `Δs n` premier passage depuis `(χs n, r_PΘ)`, `χs (n+1) = (1 − r_χ) χ(Δs n)`, temps de
  séjour uniforme `(1 − r_P)Θ/(c_χ χ∞) ≤ Δs n`, et `∑ Δs → +∞`.
- **Hypothèses** : `P.Hyp`, `0 ≤ r_P < 1`, `r_χ ∈ [0, 1]`, `g > g_K`, `χ₀ ∈ [0, χ∞]`.
- **Non revendiqué** : aucune exécution hybride recollée ; aucun bien-posé général de R2 ; la
  divergence est démontrée spécifiquement (temps de séjour), non déduite d'une théorie générale.

### 4.3 E-E-cyc — Existence d'un cycle de l'interface pour `g > g_K` (E2c, retenu)

- **Énoncés** : `exists_isCycle` (`∃ Δ > 0, IsCycle g Δ (χ*⁻(Δ))`), `exists_returnMap_fixed`,
  et les caractérisations `exists_isCycle_iff`, `exists_returnMap_fixed_iff`
  (`∃ cycle ⇔ g > g_K`, sous `g ≥ 0`).
- **Hypothèses** : `P.Hyp`, `r_χ ∈ [0, 1]`, `r_P < 1` (sans `r_P ≥ 0`), `g > g_K`.
- **Méthode** : valeurs intermédiaires sur `Ψ_g`, encadrement uniforme en `r_χ`, puis
  identification au premier passage effectif par l'unimodalité (`isCycle_iff`).
- **Non revendiqué** : **ni unicité ni attractivité** ; existence n'est pas sélection
  dynamique ; aucune convergence de `exists_eventSequence` vers un cycle.

### 4.4 E-E-bilan — Identité de bilan de la trace (E2b, recensé)

- **Énoncé** : `R2Trace.balance` : `β ∫₀^Δ θ* = κ_Q χ⁻`.
- **Hypothèses** : `β > 0`, `Δ > 0` ; aucune hypothèse de cycle.
- **Statut** : conséquence analytique immédiate de `prop:E-trace-moyenne-R2` ; elle sert à la
  forme exacte E-E-det-exact.

### 4.5 E-E-det — Déterminant de la monodromie (E3b, retenu)

- **Énoncés** : `det_monodromy` : `det 𝓜 = r_V exp(−∫₀^Δ Γ(c|θ*|))` (sous `λ ≥ 0`, `Δ ≥ 0`) ;
  `det_monodromy_le` : `det 𝓜 ≤ r_V e^{−γ₀Δ}` ; `det_monodromy_mem_Ico` : `0 ≤ det 𝓜 < 1` ;
  `det_monodromy_of_rV_eq_zero` (`r_V = 0` : monodromie singulière) ;
  `norm_lt_one_of_im_ne_zero` (multiplicateurs non réels strictement intérieurs au disque) ;
  `eq_one_or_neg_one_of_norm_eq_one`, `exists_pm_one_of_critical` (au rayon spectral un, `+1` ou
  `−1` est multiplicateur) ; `exists_isCycle_det_mem_Ico` (non-vacuité sur un cycle).
- **Hypothèses** : `Hyp p rV` (`λ ≥ 0`, `γ₀ > 0`, `γ₁ ≥ 0`, `c ≥ 0`, `r_V ∈ [0, 1]`), `Δ > 0`,
  **sans** hypothèse de signe de la trace (le frottement est `Γ(c|θ|)`, comme dans C).
- **Non revendiqué** : **la contraction du déterminant n'est pas une preuve de stabilité**
  (`det 𝓜 < 1` n'entraîne pas `ρ_sp(𝓜) < 1`) ; la caractérisation des multiplicateurs critiques
  est **ponctuelle** et **n'est pas un théorème de bifurcation** ; ni signe `±1`, ni
  franchissement en `g`.

### 4.6 E-E-det-exact — Forme exacte du déterminant (E3b, recensé)

- **Énoncés** : `det_monodromy_exact` : `det 𝓜 = r_V exp(−γ₀Δ − cγ₁κ_Qχ⁻/β)` ;
  `det_monodromy_exact_of_isCycle` : sur un cycle, avec `χ⁻ = χ*⁻(Δ)` et `c = √2`.
- **Hypothèses** : `λ ≥ 0`, `β > 0`, `Δ > 0`, **`κ_Q χ⁻ ≥ 0`** (trace `≥ 0`) ; sur un cycle, en
  plus `c = √2`, `κ_Q ≥ 0`, `g ≥ 0`, `P.Hyp`, `0 ≤ r_χ`.
- **Non généralisé** : la trace signée (`κ_Q χ⁻ < 0`) n'est ni énoncée ni physiquement visée.
- **Appui** : E-E-bilan (`integral_friction_eq`).

### 4.7 E-E-int — Certification d'un résultat déjà présent dans le manuscrit (E1)

- **Énoncés** : `integrableOn_excess`, `integral_excess` :
  `∫_{(0,∞)} (g_eff(t) − g_eff^∞) dt = g(q₀ − q∞(g))/a_R(g)` ; `tendsto_of_isSolution`,
  `abs_sub_qInf_of_isSolution` (convergence exponentielle globale, égalité exacte).
- **Hypothèses** : `P.Hyp`, `g ≥ 0`.
- **Statut** : le manuscrit énonce déjà la formule (l. 418–431) ; l'apport est **seulement** la
  forme Lean, avec hypothèses explicites. Ce n'est pas un enrichissement mathématique ; les
  valeurs `0,0913` / `0,0863` restent numériques.

### 4.8 Enrichissements mineurs (sans code)

Unicité des solutions (`eqOn_qSol_of_isSolution`, `eqOn_sol_of_isSolution`) ; unicité du seuil
transporté ; condition exacte de positivité de l'excès (`excess_pos_iff`) ; réciproque de la
fermeture de charge (`eq_chiStarMinus_of_isChargeClosure`) ; équivalence cycles ↔ zéros de `Ψ_g`
↔ points fixes de `𝓡_g` ; convergence des itérés de la carte de trace
(`tendsto_step_iterate`). Ils sont recensés dans les rapports de jalon, sans code propre.

## 5. Points mis en évidence

### 5.1 Trois caractérisations analytiques de `g_K`

| Caractérisation | Énoncés | Hypothèses exactes |
|---|---|---|
| Seuil asymptotique de pression | `pInf_eq_Theta_iff`, `Theta_lt_pInf_iff`, `pInf_le_Theta_iff` (E2a) | `Hyp` |
| Seuil d'activité événementielle soutenue sur le domaine invariant | `exists_isFirstPassage`, `not_isFirstPassage_of_le_gK`, `returnMap_isSome`, `returnMap_eq_none`, `exists_eventSequence` (E2a) | `Hyp`, `p₀ < Θ` ; absence : `χ₀ ≤ χ∞` ; répétition : `0 ≤ r_P < 1`, `r_χ ∈ [0, 1]`, `χ₀ ∈ [0, χ∞]` |
| Seuil exact d'existence d'un cycle admissible | `exists_isCycle_iff`, `exists_returnMap_fixed_iff` (E2c) | `Hyp`, `r_χ ∈ [0, 1]`, `r_P < 1`, `g ≥ 0` |

Le manuscrit définit `g_K` algébriquement et l'interprète comme seuil d'activité ; les trois
caractérisations sont **démontrées**, chacune sous ses hypothèses. Rien n'est affirmé pour
`g < 0`, ni pour `χ₀ > χ∞` au-delà de l'existence du premier passage. La valeur `0,03608` n'est
pas formalisée.

### 5.2 Décroissance en temps physique, états pré-saut et post-saut

- `exists_decay` : si `IsSchur 𝓜` (sous `λ ≥ 0`, `Δ > 0` seulement), il existe `C > 0`, `ω > 0`
  tels que, pour tout `z₀`, tout `k` et tout `s ∈ [0, Δ]`,
  `‖segment … z₀ k s‖ ≤ C e^{−ω(kΔ + s)} ‖z₀‖`, avec `ω = −log r/Δ`.
- **Temps physique** `t = kΔ + s` : `s = 0` donne l'état **post-saut** en `kΔ`, `s = Δ` l'état
  **pré-saut** en `(k+1)Δ` ; les deux conventions sont couvertes par le **même** énoncé.
- `decay_of_jumps` : la même majoration vaut pour **toute** exécution impulsive linéaire réduite.
- `exists_unbounded` : instabilité avec **état initial réel**, dès qu'une racine du polynôme
  caractéristique est de module `> 1`.
- Critère de Jury réduit : `isSchur_monodromy_iff` (`IsSchur 𝓜 ↔ |tr 𝓜| < 1 + det 𝓜`, sous
  `Hyp`, `Δ > 0`). Aucune hypothèse de diagonalisabilité ni d'inversibilité de `R_V`.

## 6. Questions ouvertes et limites (préservées)

| Question | Statut |
|---|---|
| Unicité du cycle de l'interface | **ouverte** ; l'éventuelle multiplicité des zéros de `Ψ_g` n'est pas exclue par les résultats démontrés |
| Attractivité du cycle de l'interface | **ouverte** ; constatée numériquement (l. 957–964) |
| Stabilité **non linéaire** du repos périodique | **ouverte** ; seul le prédicat linéaire `IsSchur 𝓜` est traité |
| Noyau hybride complet et **saltation** | **hors périmètre** |
| Existence, unicité, localisation d'un **franchissement spectral** en `g` | **ouvertes** ; `g_F = 0,0763` numérique |
| **Monotonie** du rayon spectral en `g` | **ouverte** ; aucune sélection continue de cycle |
| **Appropriation** effective | **hors périmètre** ; aucun lien formel avec l'activité ou l'instabilité de Floquet |
| **Ordre analytique** des quatre seuils `g_K < g_F < g_app^{R2} < g_H^{R2}` | **ouvert** ; chaîne numérique (PR-E-hier) |
| Résultats **numériques** (tableaux, `T*`, `θ̄` mesuré, `g_F^{qs}`, `0,0913`, …) | **non formalisés** |

**Distinctions maintenues.**
- La **contraction du déterminant** (`det 𝓜 < 1`) n'est pas une preuve de stabilité.
- La caractérisation des **multiplicateurs critiques** n'est pas un théorème de bifurcation.
- L'**existence** d'un cycle n'est pas sa **sélection dynamique** (ni attractivité, ni
  convergence des suites d'événements).
- Les trois **transports** de R1 (quasi-statique, dynamique local, spectral) restent distincts.
- Existence du cycle de l'interface, attractivité de ce cycle, stabilité de Floquet du repos
  périodique réduit et appropriation sont quatre notions distinctes.

## 7. Arbitrage : entrée 22

**Entrée 22 de l'inventaire E0 (`annexe-r2-quasi-statique`).** E0 retenait l'identité
`θ_ign = τ_ign/√2` « par réutilisation de C ». Aucune déclaration de E ne l'énonce.
- **Changement de variable exact.** L'identité découle de la réduction diagonale `r* = √2 θ*` :
  ce **n'est pas une approximation**. Elle est portée par la **paramétrisation** : le frottement
  et la raideur sont évalués en `c θ` (`friction`, `linBlock`), et `c = √2` est l'hypothèse
  `hc` de `det_monodromy_exact_of_isCycle`.
- **Utilisation approchée.** Son emploi dans l'**approximation quasi-statique** du seuil de
  Floquet (`g_F^{qs} = 0,0760`, comparé à `g_F = 0,0763`), objet de la section, relève de
  l'approximation et du numérique.
- **Arbitrage (validation de E4)** : l'entrée 22 est reclassée **hors périmètre** de la
  certification E. Aucun théorème supplémentaire n'est créé (`E4_correspondance.md`, § 4,
  point 1).

## 8. Ce qui n'est pas proposé

- Aucune valeur numérique promue en théorème (`g_K = 0,03608`, `g_F = 0,0763`, `g_F^{qs}`,
  `Δ(g)`, `g_app^{R2}`, `g_H^{R2}`, tableaux de `T*` et de `θ̄`).
- Aucun énoncé d'unicité ou d'attractivité du cycle ; aucun énoncé non linéaire.
- Aucune affirmation pour `χ₀ > χ∞` au-delà de l'existence du premier passage.
- Aucun lien formel entre activité événementielle, instabilité de Floquet et appropriation.
- Aucune question de l'annexe F (l. 1668–1686).
- Aucune factorisation de D (suggestion E1b, non engagée), aucune modification de D, C, G10a.
