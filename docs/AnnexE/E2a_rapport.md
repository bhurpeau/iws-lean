# Annexe E — E2a : interface événementielle R2 au repos

## Cadre

- **Date** : 5 décembre 2026.
- **Branche** : `annexe-e/e2a`, issue de `annexe-e/e1b` = `745328d` (E1b validé, poussé), dans
  l'arbre de travail séparé `iws-lean-e0`.
- **Statut** : **soumis à validation**. Rien n'est commité. E2b, E2c et E3 ne sont pas engagés.
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_E.tex`, tag `iws-notations-v1.0` (`6ec4905`),
  l. 506–865 : `annexe-r2-modele` (508–600), `annexe-r2-solution-chi` (602–629),
  `annexe-r2-solution-pression` (631–730), `annexe-r2-gk` (732–804), `annexe-r2-retour-chi`
  (806–865).
- **Dossier de référence** : E0 amendé, V-E5 et V-E6 ; PD-E-χ et PD-E-Δ.

**Fichiers créés ou modifiés (non commités).**

| Fichier | Nature |
|---|---|
| `IWS/AnnexE/EventInterface.lean` | **Créé** : 2 structures, 12 définitions, 52 théorèmes, 7 lemmes privés |
| `IWS.lean` | **Modifié** : une ligne, `import IWS.AnnexE.EventInterface` |
| `scripts/AuditE2a.lean` | **Créé** : audit ciblé, sur le modèle de `AuditE1.lean` |
| `audits/AuditE2a-lean-4.36.0.txt` | **Créé** : archive de l'audit ciblé |
| `docs/AnnexE/E2a_rapport.md` | **Créé** : le présent rapport |

**Préservés.** Aucun manuscrit, module certifié, script historique, copie `tex/`, tag ni
dépendance n'est modifié. E1 et E1b ne sont pas modifiés. Dans l'arbre principal, `README.md`
(CD0) et `lakefile.toml` sont intacts.

**Indépendance vis-à-vis de A et B.** Le module n'importe que Mathlib. Aucun résultat
d'exécution ou de bornitude de A ou de B n'est utilisé.

## 1. Paramètres et hypothèses

```lean
structure R2Params where
  lc κχ κ₃ Θ rP rχ w : ℝ          -- λ_χ, κ_χ, κ₃, Θ, r_P, r_χ, w

structure R2Params.Hyp (P : R2Params) : Prop where
  lc_pos : 0 < P.lc
  κχ_pos : 0 < P.κχ
  κ₃_pos : 0 < P.κ₃
  Θ_pos : 0 < P.Θ
  w_pos : 0 < P.w
```

- Les contraintes `0 ≤ r_P < 1` et `0 ≤ r_χ ≤ 1` (E0, § 2) ne sont **pas** dans `Hyp`. Elles
  sont des hypothèses explicites des seuls énoncés qui les utilisent (`dwell_bound_post`,
  `le_dwell`, `returnMap_*`, `jump_mem_Icc`, `exists_eventSequence`).
- `g` n'est pas supposé positif globalement. Les énoncés qui en ont besoin l'obtiennent de leurs
  hypothèses (`χ₀ ∈ [0, χ∞]` force `χ∞ ≥ 0`, donc `g ≥ 0` ; `g > g_K` force `g > 0`).
- `κ_Q`, `β` et la trace `θ` ne sont pas utilisés : ils relèvent de E2b.

## 2. Définitions

| Lean | Manuscrit | Lignes |
|---|---|---|
| `cχ = κχ √2` | `c_χ` | 635–640 |
| `chiInf g = g w / λ_χ` | `χ∞(g)` | 605–612 |
| `pInf g = c_χ χ∞(g) / κ₃` | `p∞` | 742–760 |
| `gK = Θ κ₃ λ_χ / (κ_χ √2 w)` | `g_K` | 773–790 |
| `kern t` : `(e^{−λ_χt} − e^{−κ₃t})/(κ₃ − λ_χ)` si `κ₃ ≠ λ_χ`, `t e^{−κ₃t}` sinon | quotient de la formule de `p` et sa limite | 669–715 |
| `chiSol g χ₀ t` | `χ(t)` | 612–620 |
| `pSol g χ₀ p₀ t` | `p(t)` | 645–705 |
| `IsSolution g χ p` | système `(χ̇, ṗ)` sur `[0, ∞)` | 512–546 |
| `IsFirstPassage g χ₀ p₀ Δ` | « plus petit temps positif tel que `p(Δ) = Θ` » | 719–730 |
| `firstPassage g χ₀ p₀ : Option ℝ` | idem, forme fonctionnelle | — |
| `weightedSlope g χ₀ p₀ t = e^{κ₃t} ṗ(t)` | outil d'analyse (V-E6) | — |
| `returnMap g χ₀ : Option ℝ` | `𝓡_g` | 806–865 |

**Les deux cas en une définition.** `pSol` est écrite avec `kern`, qui vaut le quotient
générique si `κ₃ ≠ λ_χ` et sa limite `t e^{−κ₃t}` si `κ₃ = λ_χ`. Les deux formes du manuscrit
sont des théorèmes (`pSol_of_ne`, `pSol_of_eq`). L'identité `kern' = e^{−λ_χt} − κ₃ kern`, vraie
dans les deux cas (`hasDerivAt_kern`), donne une seule preuve de l'équation différentielle.

## 3. Conventions de premier passage

- **Relationnelle** (`IsFirstPassage`) : `0 < Δ`, `p(Δ) = Θ`, et `p(t) < Θ` pour tout
  `t ∈ [0, Δ)`.
- **Fonctionnelle** (`firstPassage`) : `some Δ` si un premier passage existe, `none` sinon.
  `none` représente l'**absence d'événement** ; il n'est jamais un temps, et aucun infimum vide
  n'est converti en `0`. La construction utilise `Classical.choice`, justifiée par l'unicité.
- **Aucune continuité** du premier passage par rapport aux paramètres n'est établie ni
  supposée.

## 4. Résultats démontrés : signatures exactes

Les signatures complètes sont reproduites en annexe (§ 10). Synthèse par thème :

| Thème | Théorèmes | Hypothèses principales |
|---|---|---|
| Solutions explicites, deux cas | `chiSol_zero`, `pSol_zero`, `hasDerivAt_kern`, `hasDerivAt_chiSol`, `hasDerivAt_pSol`, `pSol_of_ne`, `pSol_of_eq`, `kern_of_ne`, `kern_of_eq`, `kern_zero` | `hP` |
| Existence, unicité | `isSolution_sol`, `eqOn_sol_of_isSolution` | `hP` |
| Limites | `tendsto_kern`, `tendsto_chiSol`, `tendsto_pSol` | `hP` |
| Positivité, invariance de `[0, χ∞]` | `chiSol_eq_convex`, `chiSol_le`, `chiSol_mem_Icc`, `chiSol_nonneg`, `jump_mem_Icc`, `pSol_nonneg` | `χ₀ ∈ [0, χ∞]`, `p₀ ≥ 0` ; `r_χ ∈ [0, 1]` pour le saut |
| Majoration sous la borne de charge | `pSol_le_bound` : `p(t) ≤ e^{−κ₃t}p₀ + p∞(1 − e^{−κ₃t})` | `χ₀ ≤ χ∞`, `t ≥ 0` |
| `g_K` | `gK_pos`, `pInf_eq`, `pInf_eq_Theta_iff`, `Theta_lt_pInf_iff`, `pInf_le_Theta_iff` | `hP` |
| Premier passage | `isFirstPassage_unique`, `exists_isFirstPassage`, `pSol_lt_Theta_of_le_gK`, `not_isFirstPassage_of_le_gK`, `firstPassage_eq_some_iff`, `firstPassage_eq_none_iff`, `continuous_pSol` | existence : `g > g_K`, `p₀ < Θ`, **tout** `χ₀` ; absence : `g ≤ g_K`, `χ₀ ≤ χ∞`, `p₀ < Θ` |
| Unimodalité, transversalité | `hasDerivAt_weightedSlope`, `monotoneOn_weightedSlope`, `exists_strictMonoOn_of_isFirstPassage`, `deriv_pos_of_isFirstPassage`, `Theta_lt_pSol_of_isFirstPassage`, `eq_of_pSol_eq_Theta` | `χ₀ ≤ χ∞` |
| Temps de séjour | `pSol_le_add`, `dwell_bound`, `dwell_bound_post`, `le_dwell` | `χ₀ ∈ [0, χ∞]`, `p₀ ≥ 0` ; `r_P ≥ 0` ; forme divisée sous `c_χχ∞ > 0` |
| Application de retour | `returnMap_eq_some`, `returnMap_isSome`, `returnMap_eq_none`, `returnMap_mem_Icc` | `r_P < 1` ; `r_χ ∈ [0, 1]` |
| Répétition | `chiInf_pos`, `exists_eventSequence` | `g > g_K`, `0 ≤ r_P < 1`, `r_χ ∈ [0, 1]`, `χ₀ ∈ [0, χ∞]` |

Énoncés clés :

```lean
theorem pSol_le_bound (hP : P.Hyp) {g χ₀ : ℝ} (hχ₀ : χ₀ ≤ P.chiInf g) (p₀ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    P.pSol g χ₀ p₀ t ≤ exp (-P.κ₃ * t) * p₀ + P.pInf g * (1 - exp (-P.κ₃ * t))
theorem exists_isFirstPassage (hP : P.Hyp) {g : ℝ} (hg : P.gK < g) (χ₀ : ℝ) {p₀ : ℝ}
    (hp₀ : p₀ < P.Θ) : ∃ Δ, P.IsFirstPassage g χ₀ p₀ Δ
theorem not_isFirstPassage_of_le_gK (hP : P.Hyp) {g χ₀ p₀ : ℝ} (hg : g ≤ P.gK)
    (hχ₀ : χ₀ ≤ P.chiInf g) (hp₀ : p₀ < P.Θ) : ¬ ∃ Δ, P.IsFirstPassage g χ₀ p₀ Δ
theorem Theta_lt_pSol_of_isFirstPassage (hP : P.Hyp) {g χ₀ p₀ Δ : ℝ} (hχ₀ : χ₀ ≤ P.chiInf g)
    (h : P.IsFirstPassage g χ₀ p₀ Δ) {t : ℝ} (ht : Δ < t) : P.Θ < P.pSol g χ₀ p₀ t
theorem dwell_bound (hP : P.Hyp) {g χ₀ p₀ Δ : ℝ} (hχ : χ₀ ∈ Icc 0 (P.chiInf g)) (hp₀ : 0 ≤ p₀)
    (h : P.IsFirstPassage g χ₀ p₀ Δ) : P.Θ - p₀ ≤ P.cχ * P.chiInf g * Δ
```

## 5. Méthode analytique

- **Sans intégrale.** La variation de la constante est remplacée par des fonctions pondérées
  monotones, dont on calcule la dérivée :
  - `(p(t) − p∞) e^{κ₃t}` a pour dérivée `c_χ e^{κ₃t}(χ(t) − χ∞) ≤ 0` sous `χ ≤ χ∞` : d'où
    `pSol_le_bound` ;
  - `p(t) e^{κ₃t}` a pour dérivée `c_χ e^{κ₃t} χ(t) ≥ 0` sous `χ ≥ 0` : d'où `pSol_nonneg` ;
  - `p₀ + c_χχ∞t − p(t)` a pour dérivée `c_χ(χ∞ − χ) + κ₃p ≥ 0` sur le domaine invariant :
    d'où `pSol_le_add` et le temps de séjour.
- **Unicité** : un lemme privé générique sur `ḋ = −a d`, `d(0) = 0`, appliqué à `χ`, puis à `p`.
- **Premier passage** : `Δ = inf {t ≥ 0 | p(t) ≥ Θ}`, ensemble **non vide** (car `p → p∞ > Θ`),
  fermé et minoré ; atteinte par fermeture, `p(Δ) = Θ` par continuité à gauche, minimalité par
  construction, `Δ > 0` car `p(0) = p₀ < Θ`.
- **Unimodalité** (consigne § 8) : l'identité `(e^{κ₃t} ṗ(t))' = c_χ e^{κ₃t} χ̇(t)`
  (`hasDerivAt_weightedSlope`), avec `χ̇ ≥ 0` sous `χ₀ ≤ χ∞`, rend `e^{κ₃t}ṗ` croissante. Au
  premier passage, le théorème des accroissements finis donne `s ∈ (0, Δ)` avec `ṗ(s) > 0`. Donc
  `ṗ > 0` sur `[s, ∞)` : passage **transverse** (`ṗ(Δ) > 0`) et `p > Θ` après `Δ` tant qu'aucun
  saut n'intervient. `Δ` est le **seul** instant `t ≥ 0` où `p(t) = Θ`.
- **Divergence des instants** : par le seul temps de séjour uniforme, `Δₙ ≥ δ > 0`, donc
  `Σ Δₖ ≥ nδ → ∞`.

## 6. Premier passage, répétition, activité soutenue

| Notion | Statut en E2a |
|---|---|
| **Premier passage** depuis `(χ₀, p₀)` | Existence (`g > g_K`, `p₀ < Θ`, tout `χ₀`), unicité, atteinte, minimalité ; absence (`g ≤ g_K`, `χ₀ ≤ χ∞`, `p₀ < Θ`) |
| **Répétition** : premiers passages successifs le long des sauts | `exists_eventSequence` (`g > g_K`, domaine invariant) |
| **Divergence des instants** | `exists_eventSequence`, justifiée **spécifiquement** par le temps de séjour uniforme |
| **Exécution hybride** de R2 | **Non construite** : aucune trajectoire recollée, aucune théorie générale |
| `χ₀ > χ∞` | **Rien** n'est affirmé sur le nombre ni la finitude des événements |

L'existence successive de premiers passages n'est pas assimilée à une exécution non
zénonique : la divergence est démontrée à part. Le cas de charge asymptotique nulle n'est pas
exclu : la forme sans division `(1 − r_P)Θ ≤ c_χχ∞Δ` vaut pour tout `g` ; si `χ∞ = 0`, elle
montre qu'aucun premier passage n'existe depuis `p₀ = r_PΘ`, `r_P < 1`.

## 7. Correspondance avec le manuscrit

| Manuscrit | Lignes | Lean | Statut |
|---|---|---|---|
| `χ̇ = gw − λ_χχ`, `ṗ = κ_χ√2χ − κ₃p` au repos | 512–546 | `IsSolution` | Définition fidèle |
| Sauts `χ⁺ = (1 − r_χ)χ⁻`, `p⁺ = r_PΘ` | 548–568 | `jump_mem_Icc`, `returnMap` (`p₀ = r_PΘ`) | Fidèle |
| `χ(t)` explicite | 606–629 | `chiSol`, `hasDerivAt_chiSol`, `eqOn_sol_of_isSolution` | Démontré |
| `p(t)`, cas `κ₃ ≠ λ_χ` | 645–705 | `pSol_of_ne`, `hasDerivAt_pSol` | Démontré |
| `p(t)`, cas limite `κ₃ = λ_χ` | 705–715 | `pSol_of_eq` | Démontré |
| « plus petit temps positif tel que `p(Δ) = Θ` » | 719–730 | `IsFirstPassage`, `firstPassage` | Précisé (PD-E-Δ) : `Δ` peut être absent |
| `p∞`, `g_K` | 742–790 | `pInf_eq`, `gK`, `pInf_eq_Theta_iff`, `Theta_lt_pInf_iff` | Démontré (algébrique) |
| « activité possible lorsque `p∞ > Θ` » ; « pour `g > g_K`, franchissement après chaque relaxation » | 762–800 | `exists_isFirstPassage`, `exists_eventSequence` | Démontré, avec divergence des instants |
| « à `g = g_K`, seuil atteint asymptotiquement » | 798–799 | `not_isFirstPassage_of_le_gK`, `tendsto_pSol`, `pInf_eq_Theta_iff` | Démontré sous `χ₀ ≤ χ∞`, `p₀ < Θ` (PD-E-χ) |
| `g_K = 0,03608` | 794 | — | Numérique, non formalisé |
| `𝓡_g` | 806–865 | `returnMap`, `returnMap_eq_some` | Démontré sur son domaine effectif |

## 8. Écarts avec E0 et points à signaler

- **Aucune difficulté mathématique nouvelle.** Les corrections de E0 (borne de pression,
  domaine `χ ≤ χ∞`, `Δ` éventuellement absent) suffisent.
- **Représentation du premier passage.** E0 évoquait `Option`, temps étendu ou construction
  dépendante. Retenu : relation `IsFirstPassage` d'abord, puis `Option ℝ`, conformément à la
  consigne § 7.
- **Unimodalité.** E0 (V-E6, point 5) raisonnait sur les zéros de `ṗ`. Retenu : l'argument
  minimal par `e^{κ₃t}ṗ` croissante, demandé au § 8 de la consigne. Il ne requiert que
  `χ₀ ≤ χ∞` (ni `χ₀ ≥ 0`, ni `p₀ = r_PΘ`) et prépare l'équation de période de E2c. L'existence
  du cycle n'est **pas** engagée.
- **Absence de premier passage** : obtenue sous `χ₀ ≤ χ∞`, sans `χ₀ ≥ 0`, ce qui est un peu plus
  général que le domaine `{0 ≤ χ ≤ χ∞}` de PD-E-χ.
- **Temps de séjour** : forme sans division (`dwell_bound`), comme demandé ; E0 donnait la forme
  divisée pour `g > 0`, conservée en `le_dwell` sous `c_χχ∞ > 0`.

## 9. Compilation et audits

**Compilation.**
- `lake env lean IWS/AnnexE/EventInterface.lean` : aucune erreur, aucun avertissement de
  preuve ni de style.
- `lake build` intégral dans l'arbre E : **succès, 6768 jobs** (6766 en E1b).
- Avertissements du module : 3 avertissements d'import « module system » (imports Mathlib),
  du même type que ceux des autres modules.
- Aucun `sorry`, `admit`, `axiom`, `maxHeartbeats` ni `maxRecDepth`.

**Audit ciblé** (`lake env lean scripts/AuditE2a.lean`, archive
`audits/AuditE2a-lean-4.36.0.txt`) : **98 constantes**.
- **65 objets `theorem`** : 52 théorèmes écrits ; 5 projections de `R2Params.Hyp` ;
  3 lemmes de structure engendrés (`mk.inj`, `mk.injEq`, `mk.sizeOf_spec`) ; 5 équations `eq_1`
  engendrées (`chiSol`, `gK`, `kern`, `pSol`, `returnMap`).
- **27 définitions** : 12 écrites, 7 projections de `R2Params`, 8 auxiliaires engendrés.
- **6 autres** : les deux structures, leurs constructeurs et leurs récurseurs.
- Les 7 lemmes privés sont exclus de l'inventaire, comme dans les audits antérieurs.
- **Axiomes** : les 98 constantes dépendent au plus de `{propext, Classical.choice,
  Quot.sound}`. Aucun `sorryAx`.

**Déclarations écrites** (pour E4) : **73** = 2 structures + 12 définitions + 52 théorèmes +
7 lemmes privés.

**Audit global** : **2179 théorèmes IWS** ; `2179 − 2114 = 65`, exactement les 65 objets
`theorem` de l'audit ciblé. `sorryAx` : aucun.

**Non-régression : rejeu des 27 scripts d'audit.**

| Résultat | Scripts |
|---|---|
| Identiques octet pour octet | `AuditB1`, `AuditB2`, `AuditB3a`, `AuditB3b`, `AuditE1`, `AuditE1b`, `AuditHK1a`, `AuditHK1b`, `AuditL1`, `AuditL2`, `AuditL3`, `AuditLeanForControl` (12) |
| Identiques en contenu | `AuditAnnexG`, `AuditBCertification`, `AuditBEquations`, `AuditHK2`, `AuditHK3a`, `AuditHK3b`, `AuditHK4`, `AuditHKAttribution`, `AuditHKEquations`, `AuditLCertification`, `AuditScalarInstance` (11) |
| Écarts **historiques** (B4), inchangés | `AuditAxioms`, `AuditHKCertification`, `AuditScalarCertification` (3) |
| Nouveau | `AuditE2a` (1) |

- `AuditE1` et `AuditE1b` sont identiques octet pour octet à leurs archives.
- `AuditHKCertification` et `AuditScalarCertification` : sorties identiques au rejeu E1b.
- `AuditAxioms` : seule la ligne de résumé change (2114 → 2179).
- Après le rejeu, seules des références de lignes dans quatre docstrings ont été corrigées ;
  `AuditE2a` et `AuditAxioms`, rejoués après correction, sont identiques octet pour octet.
- **Aucun écart nouveau.**

**Comptes cumulés provisoires de E** : 177 déclarations écrites (60 + 44 + 73), 225 constantes
ciblées (86 + 41 + 98), contribution globale nette + 160 (59 + 36 + 65).

**Intégrité.** Arbre principal : `README.md` (CD0) et `lakefile.toml` modifiés, non commités ;
empreinte du diff de `lakefile.toml` inchangée (`6c154e3c…`). Tags : 8 locaux, 7 publiés.
Dépôt IWS propre à `a129eb6`.

## 10. Annexe : signatures exactes

```lean
structure R2Params where

structure R2Params.Hyp (P : R2Params) : Prop where

noncomputable def cχ : ℝ

noncomputable def chiInf (g : ℝ) : ℝ

noncomputable def pInf (g : ℝ) : ℝ

noncomputable def gK : ℝ

noncomputable def kern (t : ℝ) : ℝ

noncomputable def chiSol (g χ₀ t : ℝ) : ℝ

noncomputable def pSol (g χ₀ p₀ t : ℝ) : ℝ

def IsSolution (g : ℝ) (χ p : ℝ → ℝ) : Prop

theorem cχ_pos (hP : P.Hyp) : 0 < P.cχ

theorem chiInf_nonneg (hP : P.Hyp) {g : ℝ} (hg : 0 ≤ g) : 0 ≤ P.chiInf g

theorem pInf_eq (hP : P.Hyp) (g : ℝ) :
    P.pInf g = P.κχ * √2 * g * P.w / (P.κ₃ * P.lc)

theorem kern_of_ne {t : ℝ} (h : P.κ₃ ≠ P.lc) :
    P.kern t = (exp (-P.lc * t) - exp (-P.κ₃ * t)) / (P.κ₃ - P.lc)

theorem kern_of_eq {t : ℝ} (h : P.κ₃ = P.lc) : P.kern t = t * exp (-P.κ₃ * t)

theorem kern_zero : P.kern 0 = 0

theorem hasDerivAt_kern (t : ℝ) :
    HasDerivAt P.kern (exp (-P.lc * t) - P.κ₃ * P.kern t) t

theorem chiSol_zero (g χ₀ : ℝ) : P.chiSol g χ₀ 0 = χ₀

theorem pSol_zero (g χ₀ p₀ : ℝ) : P.pSol g χ₀ p₀ 0 = p₀

theorem hasDerivAt_chiSol (hP : P.Hyp) (g χ₀ t : ℝ) :
    HasDerivAt (P.chiSol g χ₀) (g * P.w - P.lc * P.chiSol g χ₀ t) t

theorem hasDerivAt_pSol (hP : P.Hyp) (g χ₀ p₀ t : ℝ) :
    HasDerivAt (P.pSol g χ₀ p₀)
      (P.cχ * P.chiSol g χ₀ t - P.κ₃ * P.pSol g χ₀ p₀ t) t

theorem pSol_of_ne (h : P.κ₃ ≠ P.lc) (g χ₀ p₀ t : ℝ) :
    P.pSol g χ₀ p₀ t = p₀ * exp (-P.κ₃ * t) +
      P.cχ * P.chiInf g / P.κ₃ * (1 - exp (-P.κ₃ * t)) +
      P.cχ * (χ₀ - P.chiInf g) * ((exp (-P.lc * t) - exp (-P.κ₃ * t)) / (P.κ₃ - P.lc))

theorem pSol_of_eq (h : P.κ₃ = P.lc) (g χ₀ p₀ t : ℝ) :
    P.pSol g χ₀ p₀ t = p₀ * exp (-P.κ₃ * t) +
      P.cχ * P.chiInf g / P.κ₃ * (1 - exp (-P.κ₃ * t)) +
      P.cχ * (χ₀ - P.chiInf g) * (t * exp (-P.κ₃ * t))

theorem isSolution_sol (hP : P.Hyp) (g χ₀ p₀ : ℝ) :
    P.IsSolution g (P.chiSol g χ₀) (P.pSol g χ₀ p₀)

theorem eqOn_sol_of_isSolution (hP : P.Hyp) {g : ℝ} {χ p : ℝ → ℝ} (h : P.IsSolution g χ p) :
    EqOn χ (P.chiSol g (χ 0)) (Ici 0) ∧ EqOn p (P.pSol g (χ 0) (p 0)) (Ici 0)

theorem tendsto_kern (hP : P.Hyp) : Tendsto P.kern atTop (𝓝 0)

theorem tendsto_chiSol (hP : P.Hyp) (g χ₀ : ℝ) :
    Tendsto (P.chiSol g χ₀) atTop (𝓝 (P.chiInf g))

theorem tendsto_pSol (hP : P.Hyp) (g χ₀ p₀ : ℝ) :
    Tendsto (P.pSol g χ₀ p₀) atTop (𝓝 (P.pInf g))

theorem gK_pos (hP : P.Hyp) : 0 < P.gK

theorem pInf_eq_Theta_iff (hP : P.Hyp) (g : ℝ) : P.pInf g = P.Θ ↔ g = P.gK

theorem Theta_lt_pInf_iff (hP : P.Hyp) (g : ℝ) : P.Θ < P.pInf g ↔ P.gK < g

theorem pInf_le_Theta_iff (hP : P.Hyp) (g : ℝ) : P.pInf g ≤ P.Θ ↔ g ≤ P.gK

theorem chiSol_eq_convex (g χ₀ t : ℝ) :
    P.chiSol g χ₀ t = P.chiInf g * (1 - exp (-P.lc * t)) + χ₀ * exp (-P.lc * t)

theorem chiSol_le (g : ℝ) {χ₀ : ℝ} (h : χ₀ ≤ P.chiInf g) (t : ℝ) : P.chiSol g χ₀ t ≤ P.chiInf g

theorem chiSol_mem_Icc (hP : P.Hyp) {g χ₀ t : ℝ} (h : χ₀ ∈ Icc 0 (P.chiInf g)) (ht : 0 ≤ t) :
    P.chiSol g χ₀ t ∈ Icc 0 (P.chiInf g)

theorem jump_mem_Icc {g rχ χ : ℝ} (hr : rχ ∈ Icc (0 : ℝ) 1) (h : χ ∈ Icc 0 (P.chiInf g)) :
    (1 - rχ) * χ ∈ Icc 0 (P.chiInf g)

theorem pSol_le_bound (hP : P.Hyp) {g χ₀ : ℝ} (hχ₀ : χ₀ ≤ P.chiInf g) (p₀ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    P.pSol g χ₀ p₀ t ≤ exp (-P.κ₃ * t) * p₀ + P.pInf g * (1 - exp (-P.κ₃ * t))

theorem pSol_nonneg (hP : P.Hyp) {g χ₀ p₀ : ℝ} (hχ : χ₀ ∈ Icc 0 (P.chiInf g)) (hp₀ : 0 ≤ p₀)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ P.pSol g χ₀ p₀ t

theorem chiSol_nonneg (hP : P.Hyp) {g χ₀ t : ℝ} (hχ : χ₀ ∈ Icc 0 (P.chiInf g)) (ht : 0 ≤ t) :
    0 ≤ P.chiSol g χ₀ t

theorem continuous_pSol (hP : P.Hyp) (g χ₀ p₀ : ℝ) : Continuous (P.pSol g χ₀ p₀)

def IsFirstPassage (g χ₀ p₀ Δ : ℝ) : Prop

theorem isFirstPassage_unique {g χ₀ p₀ Δ₁ Δ₂ : ℝ} (h₁ : P.IsFirstPassage g χ₀ p₀ Δ₁)
    (h₂ : P.IsFirstPassage g χ₀ p₀ Δ₂) : Δ₁ = Δ₂

theorem exists_isFirstPassage (hP : P.Hyp) {g : ℝ} (hg : P.gK < g) (χ₀ : ℝ) {p₀ : ℝ}
    (hp₀ : p₀ < P.Θ) : ∃ Δ, P.IsFirstPassage g χ₀ p₀ Δ

theorem pSol_lt_Theta_of_le_gK (hP : P.Hyp) {g χ₀ p₀ : ℝ} (hg : g ≤ P.gK)
    (hχ₀ : χ₀ ≤ P.chiInf g) (hp₀ : p₀ < P.Θ) {t : ℝ} (ht : 0 ≤ t) : P.pSol g χ₀ p₀ t < P.Θ

theorem not_isFirstPassage_of_le_gK (hP : P.Hyp) {g χ₀ p₀ : ℝ} (hg : g ≤ P.gK)
    (hχ₀ : χ₀ ≤ P.chiInf g) (hp₀ : p₀ < P.Θ) : ¬ ∃ Δ, P.IsFirstPassage g χ₀ p₀ Δ

noncomputable def firstPassage (g χ₀ p₀ : ℝ) : Option ℝ

theorem firstPassage_eq_some_iff {g χ₀ p₀ Δ : ℝ} :
    P.firstPassage g χ₀ p₀ = some Δ ↔ P.IsFirstPassage g χ₀ p₀ Δ

theorem firstPassage_eq_none_iff {g χ₀ p₀ : ℝ} :
    P.firstPassage g χ₀ p₀ = none ↔ ¬ ∃ Δ, P.IsFirstPassage g χ₀ p₀ Δ

noncomputable def weightedSlope (g χ₀ p₀ t : ℝ) : ℝ

theorem hasDerivAt_weightedSlope (hP : P.Hyp) (g χ₀ p₀ t : ℝ) :
    HasDerivAt (P.weightedSlope g χ₀ p₀)
      (P.cχ * exp (P.κ₃ * t) * (g * P.w - P.lc * P.chiSol g χ₀ t)) t

theorem monotoneOn_weightedSlope (hP : P.Hyp) {g χ₀ : ℝ} (hχ₀ : χ₀ ≤ P.chiInf g) (p₀ : ℝ) :
    MonotoneOn (P.weightedSlope g χ₀ p₀) (Ici 0)

theorem exists_strictMonoOn_of_isFirstPassage (hP : P.Hyp) {g χ₀ p₀ Δ : ℝ}
    (hχ₀ : χ₀ ≤ P.chiInf g) (h : P.IsFirstPassage g χ₀ p₀ Δ) :
    ∃ s ∈ Ioo 0 Δ, StrictMonoOn (P.pSol g χ₀ p₀) (Ici s)

theorem deriv_pos_of_isFirstPassage (hP : P.Hyp) {g χ₀ p₀ Δ : ℝ} (hχ₀ : χ₀ ≤ P.chiInf g)
    (h : P.IsFirstPassage g χ₀ p₀ Δ) :
    0 < P.cχ * P.chiSol g χ₀ Δ - P.κ₃ * P.pSol g χ₀ p₀ Δ

theorem Theta_lt_pSol_of_isFirstPassage (hP : P.Hyp) {g χ₀ p₀ Δ : ℝ} (hχ₀ : χ₀ ≤ P.chiInf g)
    (h : P.IsFirstPassage g χ₀ p₀ Δ) {t : ℝ} (ht : Δ < t) : P.Θ < P.pSol g χ₀ p₀ t

theorem eq_of_pSol_eq_Theta (hP : P.Hyp) {g χ₀ p₀ Δ : ℝ} (hχ₀ : χ₀ ≤ P.chiInf g)
    (h : P.IsFirstPassage g χ₀ p₀ Δ) {t : ℝ} (ht : 0 ≤ t) (heq : P.pSol g χ₀ p₀ t = P.Θ) :
    t = Δ

theorem pSol_le_add (hP : P.Hyp) {g χ₀ p₀ : ℝ} (hχ : χ₀ ∈ Icc 0 (P.chiInf g)) (hp₀ : 0 ≤ p₀)
    {t : ℝ} (ht : 0 ≤ t) : P.pSol g χ₀ p₀ t ≤ p₀ + P.cχ * P.chiInf g * t

theorem dwell_bound (hP : P.Hyp) {g χ₀ p₀ Δ : ℝ} (hχ : χ₀ ∈ Icc 0 (P.chiInf g)) (hp₀ : 0 ≤ p₀)
    (h : P.IsFirstPassage g χ₀ p₀ Δ) : P.Θ - p₀ ≤ P.cχ * P.chiInf g * Δ

theorem dwell_bound_post (hP : P.Hyp) {g χ₀ Δ : ℝ} (hrP : 0 ≤ P.rP)
    (hχ : χ₀ ∈ Icc 0 (P.chiInf g)) (h : P.IsFirstPassage g χ₀ (P.rP * P.Θ) Δ) :
    (1 - P.rP) * P.Θ ≤ P.cχ * P.chiInf g * Δ

theorem le_dwell (hP : P.Hyp) {g χ₀ Δ : ℝ} (hrP : 0 ≤ P.rP) (hχ : χ₀ ∈ Icc 0 (P.chiInf g))
    (h : P.IsFirstPassage g χ₀ (P.rP * P.Θ) Δ) (hpos : 0 < P.cχ * P.chiInf g) :
    (1 - P.rP) * P.Θ / (P.cχ * P.chiInf g) ≤ Δ

noncomputable def returnMap (g χ₀ : ℝ) : Option ℝ

theorem returnMap_eq_some {g χ₀ Δ : ℝ} (h : P.IsFirstPassage g χ₀ (P.rP * P.Θ) Δ) :
    P.returnMap g χ₀ =
      some ((1 - P.rχ) * (P.chiInf g + (χ₀ - P.chiInf g) * exp (-P.lc * Δ)))

theorem returnMap_isSome (hP : P.Hyp) (hrP : P.rP < 1) {g : ℝ} (hg : P.gK < g) (χ₀ : ℝ) :
    (P.returnMap g χ₀).isSome

theorem returnMap_eq_none (hP : P.Hyp) (hrP : P.rP < 1) {g χ₀ : ℝ} (hg : g ≤ P.gK)
    (hχ₀ : χ₀ ≤ P.chiInf g) : P.returnMap g χ₀ = none

theorem returnMap_mem_Icc (hP : P.Hyp) (hrχ : P.rχ ∈ Icc (0 : ℝ) 1) {g χ₀ y : ℝ}
    (hχ : χ₀ ∈ Icc 0 (P.chiInf g)) (h : P.returnMap g χ₀ = some y) : y ∈ Icc 0 (P.chiInf g)

theorem chiInf_pos (hP : P.Hyp) {g : ℝ} (hg : 0 < g) : 0 < P.chiInf g

theorem exists_eventSequence (hP : P.Hyp) (hrP0 : 0 ≤ P.rP) (hrP : P.rP < 1)
    (hrχ : P.rχ ∈ Icc (0 : ℝ) 1) {g : ℝ} (hg : P.gK < g) {χ₀ : ℝ}
    (hχ : χ₀ ∈ Icc 0 (P.chiInf g)) :
    ∃ χs Δs : ℕ → ℝ, χs 0 = χ₀ ∧ (∀ n, χs n ∈ Icc 0 (P.chiInf g)) ∧
      (∀ n, P.IsFirstPassage g (χs n) (P.rP * P.Θ) (Δs n)) ∧
      (∀ n, χs (n + 1) = (1 - P.rχ) * P.chiSol g (χs n) (Δs n)) ∧
      (∀ n, (1 - P.rP) * P.Θ / (P.cχ * P.chiInf g) ≤ Δs n) ∧
      Tendsto (fun n => ∑ k ∈ Finset.range n, Δs k) atTop atTop

```

## 11. Prochain objectif

E2b (application de retour de la trace et moyenne temporelle), après validation de E2a.

## 12. Validation

E2a est validé sans modification de preuve. Sont validés : `EventInterface.lean`, le présent rapport,
`scripts/AuditE2a.lean`, `audits/AuditE2a-lean-4.36.0.txt` et les 73 déclarations écrites
(2 structures, 12 définitions, 52 théorèmes, 7 lemmes privés). Sont notamment validés :
l'unification des deux expressions de la pression par `kern` ; les solutions explicites, leur
existence, leur unicité et leurs limites ; la positivité et l'invariance ; la majoration de la
pression ; la caractérisation de `g_K` ; le premier passage relationnel et sa représentation
fonctionnelle par `Option ℝ` ; l'unimodalité, la transversalité et l'unicité du passage au seuil ;
le temps de séjour sans division ; l'application de retour ; `exists_eventSequence` et la
divergence des temps cumulés.

**Portée scientifique.**

* **E-E-seq** (`exists_eventSequence`) est recensé comme *enrichissement analytique* : construction
  d'une suite infinie de premiers passages successifs dont les temps cumulés divergent, sous les
  hypothèses exactes du théorème (`Hyp`, `0 ≤ r_P < 1`, `r_χ ∈ [0,1]`, `g > g_K`,
  `χ₀ ∈ [0, χ∞]`). Ce résultat est distinct de l'existence d'une exécution hybride complète :
  aucune trajectoire recollée n'est construite, et le bien-posé général de R2 n'est pas établi.
* Les hypothèses exactes des résultats de positivité sont conservées, en particulier la
  distinction entre positivité large (`chiInf_nonneg`, `pSol_nonneg`, `chiSol_nonneg`) et stricte
  (`cχ_pos`, `gK_pos`, `chiInf_pos` sous `0 < g`).
* Les hypothèses de non-négativité de la pression et de majoration de la charge utilisées dans le
  temps de séjour (`0 ≤ p₀` resp. `0 ≤ r_P`, `χ₀ ≤ χ∞`) sont conservées.
* PD-E-χ et PD-E-Δ sont préservées dans leur formulation amendée.
* Rien n'est affirmé pour le régime initial `χ₀ > χ∞` en dehors des résultats effectivement
  démontrés (existence du premier passage pour `g > g_K`, formules explicites, limites).

**Comptes retenus provisoirement.**

| Jalon | Déclarations écrites | Constantes ciblées | Contribution nette |
|---|---|---|---|
| E1 | 60 | 86 | +59 |
| E1b | 44 | 41 | +36 |
| E2a | 73 | 98 | +65 |
| **Cumul E** | **177** | **225** | **+160** |

Audit global IWS : 2179 théorèmes. Les inventaires (`audits/AuditE1*.txt`, `audits/AuditE2a*.txt`)
sont conservés pour la réconciliation exhaustive de E4.
