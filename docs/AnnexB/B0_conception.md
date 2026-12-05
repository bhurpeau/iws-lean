# Annexe B — B0 : dossier de conception et d'audit scientifique

- **Date** : 5 décembre 2026.
- **Branche** : `annexe-b/b0-conception`, issue de `main` = `7fe0ea1` (clôture de L).
- **Statut** : **validé** (message « Annexe B — Validation de B0 et ouverture de B1 »), avec les
  arbitrages intégrés au § 11. Le prototype n'a aucun statut de certification. Aucun
  module définitif n'est écrit. Ne sont modifiés ni un manuscrit, ni une copie `tex/`, ni un
  module certifié, ni un script historique, ni `lakefile.toml`. Aucun tag n'est créé ou déplacé.
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_B.tex` du dépôt IWS au tag `iws-notations-v1.0`
  (`6ec4905`), identique au `HEAD` `a129eb6`.
- **Copie `tex/`** : `tex/IWS_ANNEXE_B.tex` est l'instantané historique en anglais (commit
  `4bebae9`). Il n'est **pas** identique au manuscrit de référence : même structure et mêmes
  labels, langue différente. Conformément à la note du README sur les copies `tex/`, il n'est ni
  modifié ni pris pour référence.
- **Prototype** (hors build, non importé par `IWS.lean`) :
  `docs/AnnexB/prototype/B0Proto.lean.txt`.

**Objet de l'annexe.** Contrôle global de `H` et `V` dans le noyau hybride de l'annexe A, par
combinaison de deux fonctionnelles :
- l'énergie `E`, qui ne croît pas aux sauts ;
- `ℒ = E + ε Σ H_i·V_i`, qui décroît le long du flot.

Le résultat (`prop:B-bornitude-conditionnelle`) est **conditionnel** : il vaut sous les
conditions suffisantes `(S)` et `(Z_R^♯)`. L'annexe déclare elle-même qu'il **ne couvre pas** le
régime principal (`λ = 2`).

**Différence de nature avec L.** B porte sur le **modèle concret** du noyau hybride, et non sur
une couche abstraite. Elle s'appuie directement sur les objets certifiés de l'annexe A :
`ContinuousState`, `F_A_*`, `Mmat`, `Gamma`, `HybridExecution`, `jumpStep`, `jumpStepV`.

## 1. Discipline

- Les objets de A sont **réutilisés sans modification**, y compris les hypothèses `FlowHyp`,
  `Θ > 0`, `0 ≤ r_P < 1`, `0 ≤ r_V ≤ 1` et l'admissibilité initiale.
- Les conditions `(S)` et `(Z_R^♯)` restent des **hypothèses**. Elles ne sont ni renforcées ni
  remplacées par des conditions plus commodes.
- Les évaluations numériques de `annexe-energie-limites` (facteurs `5,5·10³`, `2,2·10³`,
  `1,027`, `1,12`) sont des résultats **numériques** `[PROP-NUM]`. Elles ne sont pas
  formalisées.
- La **bornitude dans le régime principal** reste une **question ouverte**. Aucun énoncé Lean ne
  la suggère.
- Les écarts de rédaction sont signalés (§ 4). Les énoncés ne sont pas corrigés en silence.

## 2. Inventaire du manuscrit

| Lieu (label) | Contenu | Nature | Cible Lean | Statut prévu |
|---|---|---|---|---|
| `annexe-energie-but` | deux fonctionnelles ; condition suffisante ; ne couvre pas `λ = 2` | portée | — | interprétatif ; portée respectée |
| `annexe-energie-hypotheses` | dynamique de flot ; `f_i = ζ tanh((ÃH)_i) + u_i` | rappel de A | `F_A_H`, `F_A_V` | réutilisé |
| idem | `‖f_i‖ ≤ B := ζ√d + u_max` | lemme | `norm_blockTanh_le_sqrt` (A) ; `FlowHyp.hu_umax` | B1 |
| idem | `m₀ I ⪯ M(τ) ⪯ I`, `m₀ = 1/(1+λ)` | rappel de A | `Mmat_loewner_bounds`, `Mmat_isSymm` | réutilisé (vaut pour **tout** `τ`, V-B9) |
| idem | `γ₀ ≤ Γ(τ_i) ≤ Γ̄ = γ₀ + γ₁τ̄` ; `τ̄` | lemme | `Gamma`, `norm_tau_le_max` (A) ; propagation aux segments | B2 |
| idem | `‖Ṁ(τ_i)‖ ≤ μ = L_M(λ)(α√d + βτ̄)` | lemme | `DMmat_mulVec_norm_le`, `hasDerivAt_Mmat_entry_eq_DMmat`, `L_M` (A) | B2 |
| `annexe-energie-deux-fonctionnelles` | `E`, `ℒ = E + ε Σ H_i·V_i` | définitions | `energyE`, `lyapL` sur `ContinuousState` | B1 |
| `annexe-energie-equivalence` | `c⁻E ≤ ℒ ≤ c⁺E`, `c± = 1 ± 2ε/√m₀`, si `0 < ε < √m₀/2` | proposition | `equiv_bounds` | **prototypé** |
| `annexe-energie-derivee-flot` | expression de `ℒ̇` (termes mixtes annulés) | calcul | dérivée le long d'un segment (symétrie de `M`) | B2 |
| `annexe-energie-partie-quadratique` | `ℒ̇ ≤ -A_V‖V‖² - A_H‖H‖² + …` ; intervalle de `ε` ; condition `(S)` ; `A_V ≥ γ₀/2` | proposition | `quadratic_part`, `exists_eps_of_S`, `eps_lt_sqrt` | **prototypé** (forme scalaire) |
| `annexe-energie-entree-bornee` | Young par nœud ; `ℒ̇ ≤ -2aℒ + b` ; estimation de flot `ℒ(t+T) ≤ e^{-2aT}ℒ(t) + b/(2a)(1 - e^{-2aT})` | proposition | `young_node`, `to_linear_form` ; Grönwall le long d'un segment | **prototypé** (algèbre) ; B2 (flot) |
| `annexe-energie-effet-saut` | `E⁺ ≤ E⁻` (exact) ; `ℒ⁺ ≤ (1+q)ℒ⁻`, `q = ε²/(c⁻m₀)` | proposition | `jump_increment`, `jump_mult` ; `jumpStepV` (A) | **prototypé** (scalaire) ; B1 (état) |
| idem | « la borne plus précise conserve `(1-r_V)/(1+r_V)` » | remarque | `jump_increment` (étape intermédiaire) | B1, enrichissement possible |
| `annexe-energie-temps-sejour` | `ℒ ≤ K ⇒ ‖H_i‖, ‖V_i‖` bornés ; `Ṗ_i ≤ ν(K)` ; `δ(K) = (1-r_P)Θ/ν(K)` ; au plus un saut par nœud dans `[t, t+δ)` | proposition | pression `F_A_P`, `jumpStep` (A) | B3a (V-B5, V-B6) |
| `annexe-energie-combinaison` | `ℒ_fin ≤ (1+q)^k[e^{-2aT}ℒ_début + b/(2a)]` | proposition | `flow_then_jump`, itération | **prototypé** (un pas) ; B3b |
| idem | enveloppe `R̂ = r_J(R + R_∞)` ; premier franchissement ; `r_J e^{-2aδ(R̂)} ≤ 1/2` ; `(Z_R^♯)` : `R ≥ 2r_J C = r_J b/a` | proposition | `window_step` ; argument de franchissement | **prototypé** (pas de fenêtre) ; B3b (V-B1, V-B2, V-B7) |
| `prop:B-bornitude-conditionnelle` | `(S)`, `ε`, `ℒ(0) ≤ R`, `(Z_R^♯)` ⇒ `ℒ(t) ≤ R̂` pour tout `t` ; bornes sur `H_i`, `V_i` | **proposition encadrée** | énoncé sur l'exécution de Carathéodory de A | B3b (V-B1, V-B12) |
| `annexe-energie-correction-formulation` | `R̂` et non `R` est la borne globale | correction interne | conforme à l'énoncé | par construction |
| `annexe-energie-limites` | conservatisme ; `(S)` non satisfaite pour `λ = 2` ; déficits numériques ; simulations bornées ; **question ouverte** | portée, numérique | — | `[PROP-NUM]`, non formalisé |

## 3. Acquis réutilisés (sans modification)

**Annexe A** (`IWS/Core/`, certifié, tag `annex-a-certified-v4.33.1`, recompilé en v4.36.0) :
- **état et flot** : `ContinuousState`, `F_A_H`, `F_A_V`, `F_A_tau`, `F_A_P`, `FlowHyp` ;
- **préconditionneur** : `Mmat`, `Mmat_apply`, `Mmat_isSymm`, `Mmat_loewner_bounds`, la
  non-expansivité de `M`, `DMmat`, `hasDerivAt_Mmat_entry_eq_DMmat`, `DMmat_mulVec_norm_le`,
  `L_M`, `Gamma` ;
- **entrée et trace** : `norm_blockTanh_le_sqrt`, `norm_tau_le_max`,
  `hasDerivAt_H_of_volterra`, `hasDerivAt_tau_of_volterra` ;
- **dérivées de Dini** : `DiniBounds.lean`, `MaxEnergyAndPressure.lean`. Ce sont les modèles de
  la technique de flot : bornes de pente supérieures à partir de la forme intégrale ;
- **exécutions** : `HybridExecution`, `IsCaratheodoryExecution`, `hybridDomain`,
  `IsNonZeno`, `exists_unique_caratheodoryExecution`, `FlowAdmissible` (`0 ≤ P_i ≤ Θ`) ;
- **sauts** : `jumpStep` (seul `P_{i*}` est réinitialisé à `r_P Θ`), `jumpStepV` (seul
  `V_{i*}` est multiplié par `r_V`), `jumpNode`, recâblage du graphe. Vérifié : un saut ne
  modifie **ni** `H`, **ni** `τ`, **ni** la pression des autres nœuds.

**Mathlib** :
- `inner_mul_le_norm_mul_norm`, `real_inner_self_eq_norm_sq` ;
- `Matrix.PosSemidef` ;
- Grönwall (`le_gronwallBound_of_liminf_deriv_right_le`) ou les lemmes d'image par pentes de
  Dini (`image_le_of_liminf_slope_right_le_deriv_boundary`) ;
- `Real.exp`.

## 4. Points de vigilance

### V-B1 — Hypothèses de `prop:B-bornitude-conditionnelle`

L'argument de combinaison utilise **deux** conditions encadrées :
1. `r_J e^{-2aδ(R̂)} ≤ 1/2` (contraction sur une fenêtre) ;
2. `R ≥ 2r_J C = r_J b/a`, seule à porter l'étiquette `(Z_R^♯)`.

La proposition et `annexe-energie-limites` ne citent que `(S)` et `(Z_R^♯)`. Lue littéralement,
la proposition **omet** la condition 1, dont la preuve a pourtant besoin (`window_step` :
sans elle, la borne de fin de fenêtre ne redonne pas `R`). Rien ne montre que la proposition
reste vraie sans elle.
- *Correction candidate* **CN-B-ZR** : `(Z_R^♯)` désigne la **conjonction** des deux conditions
  encadrées, ou bien la condition 1 est ajoutée explicitement aux hypothèses.
- **Arbitrage A-B2** : **CN-B-ZR retenue**. La condition corrigée `(Z_R^♯)` est la conjonction
  de `r_J e^{-2aδ(R̂)} ≤ 1/2` et de `R ≥ 2r_J R_∞`, avec `R_∞ = b/(2a)`. Ces conditions sont
  **suffisantes** pour la démonstration retenue. Il n'est **pas** prétendu que la bornitude soit
  impossible sans elles.

La formalisation prendra les **deux** conditions en hypothèse.

### V-B2 — Notation `C` (résidu d'harmonisation)

Au tag `6ec4905`, la section de combinaison pose `R_∞ = b/(2a)`, mais l'encadré `(Z_R^♯)` et la
ligne suivante écrivent encore `2r_J C` et `r_J C`. Il en va de même dans
`Volume_I/IWS_PART_I.tex`, aux lignes 1153 et 1165 environ.
- L'instantané historique `tex/IWS_ANNEXE_B.tex`, en anglais, définit explicitement
  `C = b/(2a)` dans la même section.
- `C` est donc l'ancien nom de `R_∞`, conservé par erreur à deux endroits lors de
  l'harmonisation. Ce n'est **pas** une constante mathématiquement non définie.
- *Harmonisation de notation candidate* **PD-B-C** : remplacer `C` par `R_∞`. Le constat de
  « constante non définie » est **retiré**.

### V-B3 — Contrainte `ε < √m₀/2` redondante

Sous `0 < γ₀ ≤ Γ̄`, la borne supérieure de l'intervalle de `ε` implique `ε < √m₀/2`
(prototype `eps_lt_sqrt`, par l'inégalité arithmético-géométrique `2γ₀√m₀ ≤ m₀ + γ₀²`). La
clause de la proposition est donc **conforme mais redondante**.
- *Enrichissement candidat* **E-B-ε** : la compatibilité est automatique. Le manuscrit n'a pas
  besoin d'être modifié.

### V-B4 — Conservatisme de l'équivalence

`2√m₀‖H‖‖V‖ ≤ m₀‖H‖² + ‖V‖² ≤ 2E` donne `|Σ H_i·V_i| ≤ E/√m₀`, et non `2E/√m₀` : les
constantes `c± = 1 ± ε/√m₀` suffisent (prototype `equiv_bounds_sharp`). Le manuscrit est exact
mais perd un facteur 2.
- *Enrichissement optionnel* **E-B-c±**. Il ne change pas la structure de la preuve. Il n'est
  **pas** proposé de modifier les constantes du manuscrit, qui restent valides et seront
  formalisées telles quelles.

### V-B5 — Temps de séjour et cas `ν(K) = 0`

`δ(K) = (1-r_P)Θ/ν(K)` suppose `ν(K) > 0`. Or `FlowHyp` admet `κ₁ = κ₂ = 0`, et `K = 0` donne
aussi `ν = 0`.

**Arbitrage A-B4 (amendé)** : ne **pas** exclure `ν(K) = 0`. Le lemme de temps de séjour et de
comptage portera sur une longueur de fenêtre **réelle finie** `T > 0` telle que
`T·ν(K) ≤ (1-r_P)Θ` :
- si `ν(K) > 0`, on retrouve la formulation du manuscrit avec `T = δ(K)` ;
- si `ν(K) = 0`, aucun nœud ne peut ressauter tant que l'enveloppe énergétique est respectée,
  quelle que soit `T` ;
- la contraction se traite avec une fenêtre finie suffisamment longue.

Aucun temps continu infini n'est introduit dans les exécutions.
- *Précision candidate* **PD-B-ν** : énoncer le temps de séjour sous la forme
  `T·ν(K) ≤ (1-r_P)Θ`, qui couvre `ν(K) = 0`.

### V-B6 — Temps de séjour : hypothèses utilisées

Pour majorer `Ṗ_i` par `ν(K)`, il faut supprimer `-κ₃P_i`, ce qui exige `P_i ≥ 0`. Le
déclenchement au seuil exact est aussi utilisé. Ces deux points sont fournis par l'admissibilité
de A (`0 ≤ P_i ≤ Θ` sur tout le domaine hybride ; garde `P_i = Θ`).

Ont été vérifiés :
- un saut ne modifie pas la pression des **autres** nœuds (`jumpStep`) ;
- en cascade, un même nœud ne peut pas ressauter au même instant (`r_P < 1`).

Le **premier** saut de chaque nœud n'est pas contraint, mais la conclusion « au plus un saut par
nœud dans toute fenêtre semi-ouverte de longueur `δ` » reste exacte. Conforme.

### V-B7 — Argument de premier franchissement (point de vigilance maintenu jusqu'à B3b)

« Tant que `ℒ ≤ R̂`, une fenêtre contient au plus `N` sauts » est circulaire si on le lit tel
quel.

**Arbitrage (amendé)** : l'absence de Zénon n'est **pas** suffisante à elle seule. L'argument
rigoureux procède par **induction sur les segments et les sauts des préfixes** d'une fenêtre. Il
traite explicitement les franchissements potentiels par **flot** et par **saut**, et doit
satisfaire quatre exigences :
- le nombre de sauts est contrôlé **en incluant** le saut susceptible de provoquer un premier
  franchissement, sans supposer la borne après ce saut. La borne de saut `ℒ⁺ ≤ (1+q)ℒ⁻` n'utilise
  que l'état **avant** le saut, et le temps de séjour du nœud sauteur n'utilise que l'intervalle
  qui précède le saut ;
- les cascades (plusieurs indices hybrides au même instant) sont traitées ;
- la convention aux extrémités des fenêtres semi-ouvertes est fixée ;
- la conclusion porte sur **tous** les états du domaine hybride, y compris les états
  intermédiaires des cascades.

Les fenêtres partent de `t₀`. **PR-B-franch** reste un point de vigilance scientifique jusqu'à
la validation de B3b.

### V-B8 — Estimation de flot avec entrée seulement mesurable

`u` est seulement mesurable et bornée, donc `V` n'est dérivable que presque partout. `ℒ̇` n'existe
donc pas partout. La technique retenue est celle de A (`DiniBounds.lean`) :
- par la forme intégrale, la pente `(ℒ(t+h) - ℒ(t))/h` s'écrit à l'aide de la **moyenne** de
  `f` sur `[t, t+h]`, qui est de norme `≤ B` ;
- la majoration quadratique et l'absorption de Young valent pour **tout** vecteur de norme
  `≤ B`.

On en déduit `D⁺ℒ ≤ -2aℒ + b` en **tout** point, puis le lemme d'image de Mathlib. C'est une
difficulté **technique** principale, mais pas mathématique.

### V-B9 — Origine des bornes

Les bornes de Loewner `m₀I ⪯ M ⪯ I` valent pour **tout** `τ` (`Mmat_loewner_bounds`) ; seules
`Γ̄` et `μ` dépendent de la borne de trace `τ̄`. Il faut aussi propager la borne de trace sur
**toute** l'exécution hybride, ce qui est possible puisque `τ` est inchangé aux sauts et que
`max(max(a,c),c) = max(a,c)`.
- *Précision rédactionnelle* **PR-B-trace**, mineure.

### V-B10 — Résultats numériques

La non-satisfaction de `(S)` pour `λ = 2`, les déficits `5,5·10³`, `2,2·10³`, `1,027` et `1,12`,
et le comportement simulé sont des résultats **numériques** `[PROP-NUM]`. Ils ne sont **pas**
formalisés. La phrase « question ouverte dans le régime principal » est **préservée**.

### V-B11 — Non-vacuité

Le manuscrit ne revendique pas la non-vacuité des conditions. Le prototype et l'inventaire
suggèrent toutefois des **témoins**, inclus en B3b (A-B6) :
- **`(S)` est satisfiable** : `λ = 0` donne `L_M(0) = 0`, donc `μ = 0`, et `(S)` équivaut à
  `γ₀ > 0` ;
- **`(Z_R^♯)` complète est satisfiable quand `B = 0`** (`ζ = 0`, `u = 0`) : `b = 0`, et
  `δ(R̂) → +∞` quand `R → 0⁺`.

La non-vacuité pour `B > 0` n'est **pas** établie et ne sera pas revendiquée.
- *Enrichissement* **E-B-nonvac**, inclus en B3b. Il établira au moins **un témoin conjoint**
  de satisfaction de toutes les hypothèses finales, avec des paramètres admissibles dans A. Rien
  ne sera revendiqué pour `B > 0` sans témoin.

### V-B12 — Cadre d'énonciation de la proposition

« Pour tout temps continu `t` » présuppose l'exécution globale de A. La proposition sera énoncée
sur **toute** exécution de Carathéodory de A (unique par `exists_unique_caratheodoryExecution`),
pour `(t, j)` dans le domaine hybride, avec `ℒ(t₀) ≤ R`. Les hypothèses de A (`FlowHyp`,
`Θ > 0`, `0 ≤ r_P < 1`, `0 ≤ r_V ≤ 1`, admissibilité initiale), implicites dans B, seront
**explicites**.
- *Précision de portée candidate* **PR-B-A**.

### V-B13 — Points vérifiés conformes

Le prototype vérifie les points suivants, sous forme scalaire :
- **équivalence** `c⁻E ≤ ℒ ≤ c⁺E` (`equiv_bounds`) ;
- **partie quadratique** : expression de `A_V` et `A_H`, inégalité de Young du terme croisé
  (`quadratic_part`) ;
- **choix de `ε`** : l'intervalle est non vide sous `(S)` (`exists_eps_of_S`), et
  `A_V ≥ γ₀/2` grâce au facteur `1/2` ;
- **absorption de Young** et constante `b` (`young_node`) ;
- **forme `-2aℒ + b`**, avec `a = d₀/(2c⁺)` (`to_linear_form`) ;
- **saut** : `E⁺ = E⁻ - ½(1-r_V²)‖V_{i*}‖²` ; `Δℒ ≤ ε²‖H‖²/2` et `ℒ⁺ ≤ (1+q)ℒ⁻`
  (`jump_increment`, `jump_mult`), sous `0 ≤ r_V ≤ 1` ;
- **combinaison** : la borne `(1+q)^k[e^{-2aT}ℒ_début + b/(2a)]` est même valide avec le facteur
  `(1 - e^{-2aT})` (`flow_then_jump`) ;
- **pas de fenêtre** : `R/2 + r_J R_∞ ≤ R` sous les deux conditions (`window_step`).

**Aucun calcul du manuscrit n'est faux.** Les écarts portent sur :
- l'énoncé de la proposition, qui omet une hypothèse (V-B1, candidate CN-B-ZR) ;
- une constante non définie (V-B2) ;
- une division sans garde (V-B5) ;
- des points de rédaction et de portée (V-B7, V-B9, V-B12).

## 5. Architecture proposée

Espace de noms `IWS.AnnexB`, dossier `IWS/AnnexB/` :

| Module | Contenu | Imports |
|---|---|---|
| `Constants.lean` | constantes `m₀, Γ̄, μ, B, c±, A_V, A_H, b, a, q, r_J, R_∞, R̂, ν, δ` ; conditions `(S)`, `(Z_R^♯)` (deux clauses) ; lemmes scalaires (prototype) | Mathlib ; `IWS.Core.Preconditioner` |
| `Functionals.lean` | `energyE`, `lyapL` sur `ContinuousState` ; bornes `‖H‖`, `‖V‖` par `E` ; équivalence ; effet exact d'un saut (`jumpStepV`, `jumpStep`) sur `E` et `ℒ` ; majoration ponctuelle de la « dérivée formelle » pour toute entrée de norme `≤ B` | `Constants`, `IWS.Core.NonExplosion.JumpMechanics`, `IWS.Core.VectorField` |
| `FlowEstimate.lean` | borne de trace sur toute l'exécution ; `Γ ≤ Γ̄`, `‖Ṁ‖ ≤ μ` ; pente de Dini de `ℒ` le long d'un segment ; estimation `ℒ(t+T) ≤ e^{-2aT}ℒ(t) + b/(2a)(1 - e^{-2aT})` | `Functionals`, `IWS.Core.NonExplosion.DiniBounds`, `IWS.Core.Hybrid.WellPosedness` |
| `Dwell.lean` | temps de séjour `δ(K)` ; au plus un saut par nœud et par fenêtre ; au plus `N` sauts | `FlowEstimate` |
| `Boundedness.lean` | combinaison, fenêtres, premier franchissement ; `prop:B-bornitude-conditionnelle` ; bornes sur `H_i`, `V_i` | `Dwell`, `IWS.Core.Hybrid.Existence` |
| `Witness.lean` (optionnel) | témoins de non-vacuité (V-B11) | `Boundedness` |

Ce découpage n'introduit aucune dépendance circulaire. Aucun module de A n'est modifié. Aucun
module de C, D, G, H–K ou L n'est concerné.

## 6. Jalons proposés

| Jalon | Contenu | Branche |
|---|---|---|
| **B1** | `Constants.lean`, `Functionals.lean` : algèbre, équivalence, sauts, majoration ponctuelle | `annexe-b/b1` |
| **B2** | `FlowEstimate.lean` : propagation de la trace, `Γ̄`, `μ`, estimation de flot par Dini/Grönwall | `annexe-b/b2` |
| **B3a** | `Dwell.lean` : pression, temps de séjour (forme `T·ν(K) ≤ (1-r_P)Θ`), comptage des sauts | `annexe-b/b3a` |
| **B3b** | `Boundedness.lean` (et témoins E-B-nonvac) : combinaison, fenêtres, premier franchissement, bornitude conditionnelle | `annexe-b/b3b` |
| **B4** | certification : build intégral, audits, correspondance exhaustive, propositions, fusion en avance rapide, tag | `annexe-b/b4` |

**Risque technique principal** : B2, l'estimation de flot avec entrée mesurable (V-B8), puis
B3b, l'argument de franchissement sur les exécutions hybrides (V-B7).

## 7. Corrections et précisions candidates

Le détail est dans `docs/AnnexB/B0_propositions.md`.

| # | Lieu | Nature | Appui prévu |
|---|---|---|---|
| **CN-B-ZR** | `prop:B-bornitude-conditionnelle`, `annexe-energie-combinaison`, `annexe-energie-limites` | correction nécessaire de l'énoncé (retenue) | `window_step` ; proposition finale (B3b) |
| PD-B-C | `annexe-energie-combinaison` (et `IWS_PART_I.tex`) | harmonisation de notation (`C` → `R_∞`) | `window_step` |
| PD-B-ν | `annexe-energie-temps-sejour` | forme `T·ν(K) ≤ (1-r_P)Θ`, couvrant `ν(K) = 0` | `Dwell.lean` (B3a) |
| PR-B-A | `prop:B-bornitude-conditionnelle` | portée : hypothèses de A explicites, domaine hybride, `t ≥ t₀` | B3b |
| PR-B-franch | `annexe-energie-combinaison` | rédaction ; vigilance maintenue jusqu'à B3b | B3b |
| PR-B-trace | `annexe-energie-hypotheses` | rédaction | B2 |
| E-B-ε, E-B-c±, E-B-nonvac | — | enrichissements | `eps_lt_sqrt`, `equiv_bounds_sharp`, témoins |

## 8. Arbitrages (proposés en B0 ; décisions au § 11)

| # | Question | Proposition |
|---|---|---|
| A-B1 | Référence du manuscrit | tag `iws-notations-v1.0` (`6ec4905`) ; `tex/IWS_ANNEXE_B.tex` (anglais) ni modifié ni pris pour référence |
| A-B2 | Classement de V-B1 | **CN-B-ZR**, avec formalisation sous les deux conditions ; à défaut, PD |
| A-B3 | Constantes | celles du manuscrit (`c± = 1 ± 2ε/√m₀`) ; l'amélioration E-B-c± comme enrichissement seulement |
| A-B4 | `ν(K) = 0` | hypothèse `0 < ν(K)` dans l'énoncé (PD-B-ν), plutôt qu'un traitement séparé de `δ = +∞` |
| A-B5 | Cadre de la proposition | toute exécution de Carathéodory de A, domaine hybride, hypothèses de A explicites (PR-B-A) |
| A-B6 | Témoins de non-vacuité | à inclure en B3 (optionnel), sans revendication pour `B > 0` |
| A-B7 | Jalons | B1 à B4 comme au § 6, avec possible scission de B3 |
| A-B8 | Tag final | provisoirement `annex-b-certified-v4.36.0` |

## 9. Prototype

`docs/AnnexB/prototype/B0Proto.lean.txt` : **11 théorèmes** scalaires, compilés avec
`lake env lean` sur une copie `.lean` placée hors du dépôt.
- Le fichier ne contient aucun `sorry`, `admit`, `axiom` ou `native_decide`, et la compilation ne
  produit aucun avertissement.
- Les axiomes (`#print axioms`, 11 sur 11) sont `[propext, Classical.choice, Quot.sound]`.

| Théorème | Contenu |
|---|---|
| `equiv_bounds` | `c⁻E ≤ ℒ ≤ c⁺E` (constantes du manuscrit) |
| `equiv_bounds_sharp` | même encadrement avec `1 ± ε/√m₀` (E-B-c±) |
| `exists_eps_of_S` | `(S)` ⇒ l'intervalle de `ε` est non vide |
| `eps_lt_sqrt` | la borne supérieure implique `ε < √m₀/2` (E-B-ε) |
| `quadratic_part` | majoration de la partie quadratique par `A_V`, `A_H` |
| `young_node` | absorption de Young par nœud |
| `to_linear_form` | passage à `-2aℒ + b` |
| `jump_increment`, `jump_mult` | effet d'un saut sur `ℒ`, `0 ≤ r_V ≤ 1` |
| `flow_then_jump` | un pas de combinaison flot puis saut |
| `window_step` | pas de fenêtre sous les **deux** conditions (V-B1) |

Ces énoncés sont **préparatoires**. Ils seront réécrits sur `ContinuousState` aux jalons B1 à
B3, et leurs signatures pourront changer après arbitrage.

## 10. Hors périmètre

- La bornitude dans le régime principal (`λ = 2`), qui reste une question ouverte. Toute fonction
  de Lyapunov améliorée.
- Les évaluations numériques de `annexe-energie-limites` et les simulations.
- G10b, l'instanciation hybride canonique au sens de G, le volume II et les réserves de
  recherche.
- Toute modification des manuscrits, des copies `tex/`, des modules certifiés (dont A), des
  scripts historiques ou de `lakefile.toml`.

## 11. Arbitrages intégrés (message « Annexe B — Validation de B0 et ouverture de B1 »)

| # | Décision |
|---|---|
| A-B1 | **Validé** : référence au tag `iws-notations-v1.0` (`6ec4905`) ; `tex/IWS_ANNEXE_B.tex` ni modifié ni pris pour référence |
| A-B2 | **CN-B-ZR retenue** : `(Z_R^♯)` est la conjonction `r_J e^{-2aδ(R̂)} ≤ 1/2` ∧ `R ≥ 2r_J R_∞`, `R_∞ = b/(2a)` ; conditions suffisantes ; aucune affirmation d'impossibilité sans elles |
| A-B3 | **Validé** : constantes du manuscrit formalisées telles quelles ; améliorations séparées, sans recalcul de la chaîne énergétique |
| A-B4 | **Amendé** : `ν(K) = 0` n'est pas exclu ; temps de séjour et comptage sur une fenêtre réelle finie `T > 0` avec `T·ν(K) ≤ (1-r_P)Θ` ; formulation du manuscrit retrouvée si `ν(K) > 0` ; aucun ressaut si `ν(K) = 0` tant que l'enveloppe est respectée ; contraction avec une fenêtre finie assez longue ; aucun temps infini |
| A-B5 | **Validé** : toute exécution de Carathéodory de A, domaine hybride, hypothèses de A explicites |
| A-B6 | **Amendé** : E-B-nonvac inclus en B3b, avec au moins un témoin conjoint de toutes les hypothèses finales, à paramètres admissibles dans A ; rien pour `B > 0` sans témoin |
| A-B7 | **Amendé** : jalons B1, B2, B3a (`Dwell.lean`), B3b (`Boundedness.lean`), B4 |
| A-B8 | **Validé** : tag provisoire `annex-b-certified-v4.36.0` |

Compléments :
- **PD-B-C** est vérifiée au tag : `C` y est un **résidu d'harmonisation** (ancien nom de `R_∞`,
  défini dans l'instantané anglais `tex/`), et non une constante non définie. Seule une
  harmonisation de notation est proposée.
- **Premier franchissement** : induction sur les segments et les sauts des préfixes de fenêtre ;
  franchissements par flot et par saut ; saut critique inclus dans le comptage ; cascades ;
  extrémités semi-ouvertes ; conclusion sur tous les états du domaine hybride. PR-B-franch reste
  un point de vigilance jusqu'à la validation de B3b.
- **Estimation de flot** (B2) : les hypothèses de Carathéodory et l'entrée mesurable bornée sont
  préservées. Ni continuité de l'entrée, ni dérivabilité classique de `V` en tout point ne sont
  supposées. La méthode réutilise les estimations intégrales et les résultats de Dini de A, ou
  passe par l'absolue continuité. Aucun module de A n'est modifié.
- **Enrichissements** E-B-ε, E-B-c±, E-B-saut et E-B-comb : validés, conservés séparément.
- **Périmètre** : aucune nouvelle fonctionnelle de Lyapunov ; `(S)` n'est pas affaibli ; rien de
  numérique n'est formalisé ; la **bornitude dans le régime principal `λ = 2` reste une question
  ouverte**. B reste une certification **conditionnelle** du noyau hybride concret.
- **B1** ouvert sur `annexe-b/b1` (`Constants.lean`, `Functionals.lean`), après le commit de B0.
