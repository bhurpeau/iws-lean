# Annexe B — B0 : corrections et précisions candidates

- **Statut** : **validé en conception** (message « Annexe B — Validation de B0 et ouverture de
  B1 »), arbitrages intégrés. Les appuis Lean sont **préparatoires**
  (prototype `docs/AnnexB/prototype/B0Proto.lean.txt`) tant que les jalons B1 à B3b ne les ont pas
  certifiés.
- **Aucun manuscrit n'est modifié**, ni aucune copie `tex/`.
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_B.tex` au tag `iws-notations-v1.0` (`6ec4905`).

Sont préservés, distincts et inchangés :
- les dossiers de propositions antérieurs (S1/N5, G11a, G11b, HK5, L4) ;
- les obligations ouvertes K3, OI-K1, OI-K2 et R-G0-17.

La consolidation scientifique et éditoriale du volume I est une opération distincte.

## 1. Correction nécessaire

### CN-B-ZR

- **Lieux** :
  - `prop:B-bornitude-conditionnelle` ;
  - `annexe-energie-combinaison` ;
  - `annexe-energie-limites` (« deux conditions suffisantes : `(S)` et `(Z_R^♯)` »).
- **Constat** : l'argument de combinaison impose **deux** conditions encadrées :
  1. `r_J e^{-2aδ(R̂)} ≤ 1/2` ;
  2. `R ≥ 2r_J C = r_J b/a`, seule à porter l'étiquette `(Z_R^♯)`.

  La proposition ne cite que `(S)` et `(Z_R^♯)`. Lue littéralement, elle omet la condition 1, que
  la preuve utilise pour retrouver `R` en fin de fenêtre.
- **Correction proposée** : faire de `(Z_R^♯)` la **conjonction** des deux conditions, ou bien
  ajouter explicitement la condition 1 aux hypothèses de la proposition et à la liste de
  `annexe-energie-limites`.
- **Appui** : prototype `window_step`. Les deux hypothèses y figurent, et aucune n'est superflue
  pour l'inégalité de fin de fenêtre.
- **Classement** : **correction nécessaire retenue** (arbitrage A-B2). La condition corrigée est
  `(Z_R^♯) := [r_J e^{-2aδ(R̂)} ≤ 1/2] ∧ [R ≥ 2r_J R_∞]`, avec `R_∞ = b/(2a)`.
- **Portée** : ces conditions sont **suffisantes** pour la démonstration retenue. Il n'est pas
  prétendu que la bornitude soit impossible sans elles.

### CN-B-ζ

- **Lieux** :
  - `annexe-energie-hypotheses` (`B := ζ√d + u_max`) ;
  - `IWS_PART_I.tex` (définition de `B`).
- **Constat** : la majoration `‖f_i‖ ≤ B` suppose `ζ ≥ 0`. Ni le manuscrit ni les hypothèses de A
  (`FlowHyp`) ne l'imposent. Si `ζ < 0`, `B` peut être inférieur à `‖f_i‖`.
- **Corrections possibles** :
  1. ajouter l'hypothèse `ζ ≥ 0` ;
  2. remplacer `ζ` par `|ζ|` dans la définition de `B`.
- **Préférence pour la révision scientifique future** : la seconde, qui préserve le domaine des
  paramètres de A.
- **Appui** :
  - `EnergyParams.norm_forcing_le`, sous `ζ ≥ 0` (forme du manuscrit, retenue dans le programme
    actuel) ;
  - `norm_forcing_le_abs` (forme générale, sans hypothèse de signe).
- **Classement** : **correction nécessaire** (arbitrage du message « Annexe B — Validation de B1
  et ouverture de B2 »). Aucun manuscrit n'est modifié, et la chaîne des constantes n'est pas
  recalculée.

## 2. Précisions

| # | Lieu | Nature | Précision | Appui |
|---|---|---|---|---|
| **PD-B-C** | `annexe-energie-combinaison`, `(Z_R^♯)` ; `IWS_PART_I.tex` | harmonisation de notation | Au tag, la section pose `R_∞ = b/(2a)` mais écrit encore `2r_J C` et `r_J C`. `C` est l'ancien nom de `R_∞`, explicitement défini dans l'instantané anglais `tex/IWS_ANNEXE_B.tex`. Ce n'est pas une constante non définie. Remplacer `C` par `R_∞` | `window_step` ; **vérifiée au tag** : `R_∞ = b/(2a)` défini (annexe B l. 815) ; `C` sans définition, employé l. 883 et 897 (annexe B) et l. 1153 et 1165 (`IWS_PART_I.tex`) ; `C = b/(2a)` seulement dans `tex/IWS_ANNEXE_B.tex` (l. 812) |
| **PD-B-ν** | `annexe-energie-temps-sejour` | forme du temps de séjour | `δ(K) = (1-r_P)Θ/ν(K)` suppose `ν(K) > 0`. Les hypothèses de A admettent `κ₁ = κ₂ = 0`, et `K = 0` donne `ν = 0`. Formulation proposée : pour toute fenêtre réelle finie `T > 0` avec `T·ν(K) ≤ (1-r_P)Θ`, au plus un saut par nœud. On retrouve `δ(K)` si `ν(K) > 0` ; si `ν(K) = 0`, aucun ressaut tant que l'enveloppe est respectée | B3a |
| **PR-B-A** | `prop:B-bornitude-conditionnelle` | portée (validée) | Expliciter le cadre : exécution hybride de Carathéodory de l'annexe A (existence et unicité certifiées), hypothèses de A (`Θ > 0`, `0 ≤ r_P < 1`, `0 ≤ r_V ≤ 1`, signes des paramètres, entrée mesurable bornée, admissibilité initiale `0 ≤ P_i ≤ Θ`), temps `t ≥ t₀` dans le domaine hybride, `ℒ(t₀) ≤ R` | B3b |
| **PR-B-franch** | `annexe-energie-combinaison` | rédaction ; **point de vigilance maintenu jusqu'à B3b** | L'« argument de premier franchissement » est esquissé. Sa version rigoureuse procède par induction sur les segments et les sauts des préfixes de fenêtre, traite les franchissements par flot et par saut, inclut le saut critique dans le comptage, et couvre les cascades et les extrémités semi-ouvertes. L'absence de Zénon seule ne suffit pas | B3b |
| **PR-B-trace** | `annexe-energie-hypotheses` | rédaction | Les bornes `m₀I ⪯ M ⪯ I` valent pour **tout** `τ` ; seules `Γ̄` et `μ` dépendent de la borne de trace, qui se propage à toute l'exécution car `τ` est inchangé aux sauts | `Mmat_loewner_bounds` (A) ; B2 |

## 3. Enrichissements (validés, conservés séparément)

| # | Contenu | Appui | Limite |
|---|---|---|---|
| **E-B-ε** | La contrainte `ε < √m₀/2` est **impliquée** par `ε < γ₀/(2(1+Γ̄²/m₀))` dès que `0 < γ₀ ≤ Γ̄` | prototype `eps_lt_sqrt` | La clause du manuscrit est redondante, mais correcte |
| **E-B-c±** | `\|Σ H_i·V_i\| ≤ E/√m₀`, d'où `c± = 1 ± ε/√m₀` | prototype `equiv_bounds_sharp` | Les constantes du manuscrit restent valides et sont formalisées telles quelles |
| **E-B-saut** | Borne de saut non uniforme `Δℒ ≤ (1-r_V)ε²‖H‖²/(2(1+r_V))`, que le manuscrit mentionne | étape de `jump_increment` | Rien de plus que la remarque du manuscrit |
| **E-B-comb** | La borne de combinaison vaut avec le facteur `(1 - e^{-2aT})` devant `b/(2a)` | `flow_then_jump` | — |
| **E-B-S** | `(S)` équivaut à l'existence d'un `ε` admissible, sous `m₀ > 0` | `exists_eps_of_S`, `S_of_eps` (B1) | `(S)` n'est **pas** présentée comme nécessaire à la bornitude ni à toute estimation dissipative ; question ouverte de `λ = 2` préservée |
| **E-B-nonvac** | Témoins de non-vacuité : `(S)` est satisfiable (`λ = 0` ⇒ `μ = 0`) ; les deux conditions de combinaison le sont quand `B = 0` | B3b : au moins un témoin **conjoint** de toutes les hypothèses finales, à paramètres admissibles dans A | Rien n'est revendiqué pour `B > 0` sans témoin |

## 4. Ce qui n'est pas proposé

- Aucune modification des calculs du manuscrit : ils sont exacts sous leurs hypothèses.
- Rien sur le régime principal (`λ = 2`). La « question ouverte dans le régime principal » est
  préservée.
- Aucune formalisation des déficits numériques (`5,5·10³`, `2,2·10³`, `1,027`, `1,12`) ni des
  simulations (`[PROP-NUM]`).
- Aucune nouvelle fonction de Lyapunov, aucun affaiblissement de `(S)`.
- Aucune modification de l'annexe A ou de ses modules certifiés.
