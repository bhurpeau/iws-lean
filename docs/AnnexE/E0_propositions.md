# Annexe E — E0 : corrections, précisions et enrichissements candidats

## Cadre

- **Statut** : **arbitré** (message « Annexe E — Arbitrages E0 et ouverture de E1 »). Les
  propositions sont validées avec les réserves indiquées ; PD-E-g est retirée et PD-E-χ est
  réécrite.
  - Les appuis Lean sont **préparatoires** : ils viennent du prototype
    [`prototype/E0Proto.lean.txt`](prototype/E0Proto.lean.txt).
  - Aucun jalon de E ne les a encore certifiés.
- **Aucun manuscrit n'est modifié**, ni aucune copie `tex/`.
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_E.tex` au tag `iws-notations-v1.0` (`6ec4905`). Les
  numéros de ligne renvoient à ce fichier.
- **Dossier de conception** : [`E0_conception.md`](E0_conception.md).

**Éléments préservés, distincts et inchangés :**
- les dossiers de propositions antérieurs : S1/N5, G11a, G11b, HK5, L4, B0/B4 ;
- les obligations ouvertes K3, OI-K1, OI-K2 et R-G0-17 ;
- la question ouverte de bornitude pour `λ = 2`.

La consolidation scientifique et éditoriale du volume I est une opération distincte.

## 1. Corrections nécessaires

**Aucune.** Sous leurs hypothèses manifestes, aucun énoncé, aucune formule et aucune
proposition de l'annexe E ne s'est révélé faux à l'audit de conception.

## 2. Précisions définitionnelles (PD)

### PD-E-g — Positivité de l'excès initial : **retirée**

- **Lieu** : `annexe-r1-fenetre-initiale`, l. 388–402.
- **Constat initial** : la conclusion `g_eff(t; g) > g_eff^∞(g)` semblait exiger `g > 0`.
- **Réexamen.** Le modèle suppose `0 ≤ q(0) ≤ 1` (l. 86–90). Avec `ρ, η, w > 0`, on a
  `q∞(g) < 1` si et seulement si `g > 0`. Sous `q₀ ≤ 1`, l'hypothèse `q₀ > q∞(g)` du texte
  entraîne donc `g > 0` : l'énoncé du manuscrit est **exact**.
- **Décision** : ni correction ni précision. La formalisation prend `q₀ ≤ 1` et `q∞ < q₀`, et
  déduit `g > 0`.
- **Remarque, sans proposition** : le texte écrit « On suppose généralement » (l. 88). Si l'on
  admettait `q₀ > 1`, le cas `g = 0` redeviendrait possible et l'excès y serait nul.

### PD-E-χ — Domaine de validité de la caractérisation de `g_K` (réécrite)

- **Lieu** : `annexe-r2-gk`, l. 798–804.
- **Correction de la version initiale** : celle-ci affirmait que `χ₀ ≤ χ∞` entraîne
  `p(t) < p∞`. C'est faux : pour `g = 0`, `χ₀ = 0` et `r_P > 0`, on a `p∞ = 0 < p₀ = r_PΘ`.
- **Constat** :
  - Par variation de la constante, si `0 ≤ χ ≤ χ∞` sur `[0, t]`, alors
    `p(t) ≤ e^{−κ₃t}p₀ + p∞(1 − e^{−κ₃t})`.
  - Si `p₀ < Θ` et `p∞ ≤ Θ`, c'est-à-dire `g ≤ g_K`, cette combinaison convexe reste `< Θ` :
    **aucun passage fini**.
  - Le domaine `{0 ≤ χ ≤ χ∞}` est invariant par le flot et par les sauts. Après un événement,
    `p₀ = r_PΘ < Θ`.
  - Hors de ce domaine (`χ₀ > χ∞`), un dépassement transitoire de `Θ` n'est pas exclu, et
    **rien** n'est affirmé, ni sur le passage ni sur le nombre d'événements.
  - Pour `g > g_K`, un premier passage existe depuis tout état avec `p₀ < Θ`, quel que soit
    `χ₀`.
- **Proposition** : énoncer la caractérisation de `g_K` sur le domaine
  `{0 ≤ χ ≤ χ∞, p < Θ}`. Préciser que l'activité **soutenue** s'entend comme une infinité
  d'événements à instants divergents, distincte de la simple succession de premiers passages.
- **Appuis** : `lt_pInf_iff`, `chiSol_le`, `jump_chi_le` (prototype) ; la borne de pression et
  le temps de séjour uniforme `(1 − r_P)Θ/(c_χχ∞)` seront établis en E2a.

### PD-E-Δ — Statut du temps de premier passage

- **Lieu** : `annexe-r2-solution-pression`, l. 722–727, et `annexe-r2-retour-chi`.
- **Constat** : le « plus petit temps positif tel que `p(Δ) = Θ` » peut ne pas exister,
  notamment pour `g ≤ g_K` sur le domaine de PD-E-χ.
- **Proposition** : poser `Δ ∈ (0, ∞]`. L'application de retour n'est définie que là où `Δ` est
  fini. Un temps absent n'est jamais assimilé à un temps nul.

### PD-E-tri — Justification de la monodromie réduite `2 × 2`

- **Lieu** : `annexe-r2-dynamique-lineaire`, `annexe-r2-portee-monodromie`.
- **Constat** : au repos, la linéarisation est triangulaire.
  - Les termes de `v̇` en `θ` sont multipliés par `x` ou `v`.
  - L'horaire des événements ne dépend pas de `(x, v)` dans le modèle réduit.
  - Le bloc `(x, v)` est donc exact au premier ordre.
  - La variable `δθ` apporte le multiplicateur `e^{−βΔ} < 1`. Celui de `(χ, p)` relève de la
    stabilité du cycle de l'interface, distincte de `g_F`.
- **Proposition** : ajouter une phrase qui explicite cette structure.

## 3. Précisions rédactionnelles (PR)

### PR-E-qs — Qualificatif « quasi-statique » dans `prop:E-transport-seuil-R1`

- **Lieu** : l. 302–312.
- **Constat** : la formule transporte le seuil **quasi-statique**, défini l. 225–234. L'énoncé
  encadré ne le rappelle pas.
- **Proposition** : écrire « R1 transporte le seuil quasi-statique associé à `g⋆⁰` ».
- **Appuis** : `gEffInf_eq_iff`, `gEffInf_lt_of_cap_le`.
- **Remarque** : l'inaccessibilité est **stricte**. Le plafond n'est atteint pour aucun `g`
  fini, y compris dans le cas d'égalité `ρ/(ηw) = g⋆⁰`.

### PR-E-hyst — Portée de l'absence d'hystérésis

- **Lieu** : `annexe-r1-absence-hysteresis`.
- **Constat** : l'unicité et la stabilité globale de `q∞(g)` portent sur le sous-système `q`.
  Le receveur forcé peut lui-même avoir des équilibres coexistants.
- **Proposition** : conserver « hystérésis **propre** » et préciser « de l'interface ».

### PR-E-gF — Définition de `g_F`

- **Lieu** : l. 1243–1250 et 1379–1386.
- **Constat** : définir `g_F` par `ρ_sp(𝓜_{g_F}) = 1`, et lire « `g > g_F` » comme
  « instabilité », présuppose un franchissement **unique** et monotone en `g`. Ce fait est
  numérique, pour les paramètres étudiés.
- **Proposition** : ajouter « pour les paramètres étudiés, le multiplicateur dominant traverse
  une seule fois le cercle unité ».

### PR-E-stab — Vocabulaire des trois stabilités

- **Lieux** :
  - `annexe-r2-cycle-fixe` : « cycle attractif de l'interface » ;
  - `annexe-r2-dynamique-lineaire` : « repos périodique » ;
  - Tome II, `t2-stabilite-du-repos` : « le cycle réduit perd sa stabilité ».
- **Constat** : un même mot, « stabilité du cycle », désigne tantôt l'attractivité du cycle de
  `(χ, p)`, tantôt la stabilité de Floquet du repos périodique en `(x, v)`.
- **Proposition** : réserver « cycle de l'interface » à la première notion et « repos
  périodique » à la seconde. Cette précision est documentaire ; le Tome II n'est pas modifié ici.

### PR-E-hier — Chaîne des quatre seuils

- **Lieu** : `annexe-r2-hierarchie`, l. 1486–1494.
- **Constat** : `g_H^{R2}` n'est qu'une borne inférieure expérimentale, et son existence n'est
  pas établie (l. 1466–1478).
- **Proposition** : écrire « `g_K < g_F < g_app^{R2}(x₀; 𝒫) < 0,30 < g_H^{R2}`, si ce dernier
  seuil existe ». La chaîne reste **numérique**.

## 4. Enrichissements candidats (E, conservés séparément)

Ces énoncés vont **au-delà** du manuscrit. Ils ne seront intégrés qu'après arbitrage et ne
modifient aucune proposition existante.

| Code | Énoncé | Jalon | Risque |
|---|---|---|---|
| **E-E-R1dyn** (retenu) | Transport **dynamique** de `g_c`, sous les hypothèses exactes de D : le repos du système couplé `(q, x, v, θ)` est localement exponentiellement stable pour `g < g_c^{R1}`, instable pour `g > g_c^{R1}` ; il est stable pour tout `g` dans le cas protégé. Rien au seuil critique. Pour `g_H`, seule la condition spectrale se transporte. Rien n'est dit des bassins, des allumages transitoires ni de l'appropriation | E1b | Moyen |
| **E-E-cyc** (retenu) | Existence d'un cycle périodique de l'interface pour tout `g > g_K` : zéro de `Ψ_g(Δ) = p(Δ; χ*⁺(Δ), r_PΘ) − Θ` par valeurs intermédiaires, puis unimodalité de `p` pour identifier ce zéro au premier passage effectif. Unicité et attractivité **exclues** | E2c | Moyen à élevé |
| **E-E-det** (retenu) | Liouville intégré ; `Γ ≥ γ₀ > 0` sur le profil ; `det 𝓜_g = r_V exp(−∫₀^Δ Γ) ∈ [0, 1)`. Les multiplicateurs non réels sont strictement intérieurs au disque ; si `ρ_sp(𝓜_g) = 1`, un multiplicateur réel vaut `±1`. Ni franchissement en `g`, ni bifurcation | E3b | Moyen |
| **E-E-int** (retenu) | Intégrale exacte de l'excès initial sur `[0, ∞)` et convergence exponentielle globale de `q`. Le manuscrit énonce déjà la formule ; l'apport est seulement la forme Lean, avec hypothèses explicites | E1 | Faible |

Les appuis du prototype sont les suivants :
- E-E-det : `hasDerivAt_det_fin_two`, `trace_Amat`, `det_monodromy`, `normSq_root_of_im_ne` ;
- E-E-int : `hasDerivAt_qSol`, `qSol_mem_Icc` ;
- E-E-R1dyn et E-E-cyc ne sont pas prototypés.

## 5. Ce qui n'est pas proposé

- **Valeurs numériques.** Aucune n'est promue en théorème : `g_K = 0,03608` comme valeur,
  `g_F`, `g_F^{qs}`, `Δ(g)`, `g_app^{R2}`, `g_H^{R2}`, ni les tableaux de `T*` et de `θ̄`.
- **Approximation quasi-statique.** `g_F^{qs}` n'est traitée ni comme théorème ni comme seuil.
- **Cycle de l'interface.** Aucun énoncé d'unicité ou d'attractivité.
- **Stabilités.** Aucun énoncé non linéaire sur le repos périodique, et aucun sur le noyau
  complet de R2 (hors périmètre).
- **Franchissement de `g_F`.** Son unicité et la monotonie du rayon spectral en `g` ne sont pas
  établies ; la valeur de `g_F` est numérique.
- **Événements pour `χ₀ > χ∞`.** Rien n'est affirmé, en particulier aucune finitude.
- **Appropriation.** Aucun lien formel entre activité événementielle, instabilité de Floquet et
  appropriation.
- **Questions de l'annexe F** (l. 1668–1686) : aucune n'est reprise.
