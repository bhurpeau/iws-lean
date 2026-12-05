# Annexe B — B3a : temps de séjour et comptage des sauts (`Dwell.lean`)

- **Statut** : **validé** (message « Annexe B — Validation de B3a et ouverture de B3b »), commité
  sur `annexe-b/b3a` (issue de `8bc3826`). Les 27 déclarations écrites et les résultats sont
  validés, y compris la portée de l'hypothèse énergétique sur les seuls segments `j < m ≤ k`, sans
  hypothèse sur l'état résultant du dernier saut. Le comptage reste indépendant de `(S)`, de la
  borne de trace et du signe de `ζ`. Aucune preuve n'est à refaire.
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_B.tex` au tag `iws-notations-v1.0` (`6ec4905`),
  section `annexe-energie-temps-sejour`.
- **Dossiers** : `B0_conception.md`, `B0_propositions.md` (PD-B-ν, PR-B-franch), `B1_rapport.md`,
  `B2_rapport.md`.
- **Aucun manuscrit** n'est modifié, ni aucun module certifié, script historique ou copie `tex/`.

B3a établit un **comptage conditionnel** sous une enveloppe énergétique **déclarée** `ℒ ≤ K`. La
préservation de cette enveloppe le long de l'exécution n'est **pas** revendiquée : elle relève de
B3b.

## 1. Résultats démontrés

Module : `IWS/AnnexB/Dwell.lean`, 502 lignes, espace `IWS.AnnexB`, importe
`IWS.AnnexB.FlowEstimate`.

**27 déclarations écrites** : 26 théorèmes et 1 définition.

| Section | Nom | Énoncé |
|---|---|---|
| `Envelope` | `norm_H_le_of_lyapL_le` | `ℒ ≤ K ⇒ ‖H_i‖ ≤ √(2K/(c⁻m₀))` |
| | `norm_V_le_of_lyapL_le` | `ℒ ≤ K ⇒ ‖V_i‖ ≤ √(2K/c⁻)` |
| | `F_A_P_le_nu` | **majoration de la dérivée de la pression** : `κ₁‖H_i‖ + κ₂‖V_i‖ - κ₃P_i ≤ ν(K)` sous `ℒ ≤ K`, `P_i ≥ 0` |
| `Segment` | `P_le_add_segment` | **croissance intégrée** sur un segment : champ de pression `≤ c` sur `[s,t]` ⇒ `P_i(t) ≤ P_i(s) + c(t-s)` |
| `JumpPressure` | `fullJumpStep_P_jumpNode` | le nœud qui saute repart de `r_PΘ` |
| | `fullJumpStep_P_of_ne` | pression des autres nœuds inchangée |
| | `fullJumpStep_P_le` | `P_i⁺ ≤ P_i⁻` pour tout `i`, dès que `r_PΘ ≤ Θ` |
| | `fullJumpStep_P_nonneg` | positivité préservée, dès que `0 ≤ r_PΘ` |
| `Execution` | `JumpsAt` (déf.) | le saut d'indice hybride `j` est déclenché par le nœud `i` |
| | `exists_jumpsAt`, `JumpsAt.unique` | tout saut activé a un et un seul nœud déclencheur |
| | `JumpsAt.P_before` | le déclencheur est au seuil : `P_i⁻ = Θ` |
| | `stateAfterJump` | état post-saut `= fullJumpStep` de l'état pré-saut |
| | `P_after_own_jump` | **pression du nœud après son propre saut** : `r_PΘ` |
| | `P_after_jump_of_ne` | **invariance aux sauts des autres nœuds** |
| | `P_after_jump_le` | aucune pression ne croît à un saut |
| | `P_nonneg_segStart`, `P_nonneg_step` | `P_i ≥ 0` sur l'exécution, depuis `0 ≤ P_i(x₀)` |
| `Dwell` | `P_le_accum` | **accumulation** : `P_i(t) ≤ P_i(segStart j₀) + ν(K)(t - segStart j₀)` à travers segments et sauts |
| | **`dwell_le`** | **inégalité de temps de séjour sans division** |
| | `delta_le_dwell` | **spécialisation `ν(K) > 0`** : `δ(K) ≤ t_k - t_j` |
| | `not_two_jumps_of_nu_eq_zero` | **cas `ν(K) = 0`** : aucun nœud ne saute deux fois |
| | `not_two_jumps_same_time` | **aucune répétition d'un nœud dans une cascade** |
| `Counting` | `eq_of_jumpsAt_window` | au plus un saut par nœud dans une fenêtre admissible |
| | `card_jumpsOf_window_le_one` | **comptage par nœud** : `≤ 1` |
| | **`card_jumps_window_le`** | **au plus `N` sauts par fenêtre semi-ouverte** |
| | `jumps_window_finite_ncard_le` | forme ensembliste : ensemble fini, `ncard ≤ N` |

## 2. Conventions hybrides

- **Indice et temps.** Le saut d'indice hybride `j` est celui de l'état `state j` à l'instant
  `segStart (j+1)`, avec l'état post-saut `state (j+1) (segStart (j+1))` (`IsEnabledJump`, A).
  - Son **temps continu** est `t_j := segStart (j+1)`.
  - Son **rang hybride** est `j`.
- **Cascades.** Plusieurs sauts d'indices distincts peuvent avoir le même temps continu. L'ordre
  des sauts est l'ordre des indices. Le comptage porte sur les **indices** : une cascade de `m`
  sauts au même instant compte pour `m`.
- **Déclencheur.** `JumpsAt e j i` signifie que le nœud `i` est celui que sélectionne `jumpNode`
  (A, plus petit indice au seuil) dans l'état pré-saut.
- **Fenêtres.** Elles sont semi-ouvertes, `[s, s+T)`. Le saut `j` appartient à la fenêtre si
  `t_j ∈ Ico s (s+T)` :
  - un saut au temps `s` est compté ;
  - un saut au temps `s+T` ne l'est pas.
- **Admissibilité (PD-B-ν).**
  - La fenêtre est admissible si `T > 0` et `T·ν(K) ≤ (1-r_P)Θ`, sans division.
  - `ν(K) = 0` n'est pas exclu.
  - Aucun temps continu infini n'est introduit.
- **Premier saut.** Aucun retard n'est supposé pour le premier saut d'un nœud : il peut avoir lieu
  dès `t₀` si `P_i(x₀) = Θ`. Les énoncés ne portent que sur des **couples** de sauts.

## 3. Hypothèse d'enveloppe (précaution pour B3b)

Pour deux sauts d'indices `j < k`, l'enveloppe est requise **seulement** sur les segments
d'indices `m` avec `j < m ≤ k`, pour tout temps de leur segment :

```lean
∀ m, j < m → m ≤ k → ∀ t ∈ Icc (e.segStart m) (e.segStart (m + 1)),
  lyapL P.lam P.eps (stateVecToContinuousState (e.state m t)) ≤ K
```

- Elle couvre les états **précédant** le saut `k`, jusqu'à l'état pré-saut
  `state k (segStart (k+1))` inclus.
- L'état **après** le saut `k` n'y figure jamais : le dernier saut est compté indépendamment de
  la borne énergétique de son état résultant.
- Elle ne porte pas non plus sur les états antérieurs au saut `j`. Le nœud repart de `r_PΘ` par
  la règle de saut, quelle que soit l'énergie.
- Pour le comptage d'un ensemble `S`, elle n'est requise que pour `j, k ∈ S`. Elle découle donc de
  toute enveloppe portant sur les états pré-saut d'un préfixe de l'exécution.

Cette forme est destinée à permettre en B3b le traitement, sans circularité, d'un premier
franchissement potentiel **par saut**. PR-B-franch reste un point de vigilance.

## 4. Signatures exactes des résultats principaux

Abréviations du rapport, et non du code :
- `S(w) := stateVecToContinuousState w` ;
- `Env(j,k) :=` l'hypothèse du § 3 ;
- `Hyp :=` les sept hypothèses communes, dans cet ordre :
  ```lean
  (h : EnergyHyp P)
  (hp : FlowHyp P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 P.umax u)
  (hTheta : 0 < P.Theta) (hrP0 : 0 ≤ P.rP) (hrP1 : P.rP < 1)
  (h0 : ∀ i, 0 ≤ (S x0).P i)
  ```

L'exécution est implicite :

```lean
{e : HybridExecution G0 P.lam P.gamma0 P.gamma1 P.alpha P.beta P.zeta P.kappa1 P.kappa2 kappa3 u
    P.Theta P.rP rV t0 x0}
```

```lean
def JumpsAt (e : HybridExecution …) (j : ℕ) (i : Fin N) : Prop :=
  ∃ h : GuardActive (e.state j (e.segStart (j + 1))) Theta,
    jumpNode (S (e.state j (e.segStart (j + 1)))) Theta h = i

theorem F_A_P_le_nu (h : EnergyHyp P) {kappa3 : ℝ} (hk1 : 0 ≤ P.kappa1) (hk2 : 0 ≤ P.kappa2)
    (hk3 : 0 ≤ kappa3) {K : ℝ} {z : ContinuousState N d} (hK : lyapL P.lam P.eps z ≤ K)
    {i : Fin N} (hP : 0 ≤ z.P i) : F_A_P P.kappa1 P.kappa2 kappa3 z i ≤ P.nu K

theorem P_le_add_segment [NeZero N] (hp : FlowHyp lam … kappa3 umax u) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → StateVec N d} (hc : ContinuousOn γ (Icc a b))
    (hs : IsCaratheodorySolutionOn γ (F_A_bundle G lam … kappa3 u) a (γ a) (Icc a b))
    (i : Fin N) {c s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hbound : ∀ r ∈ Icc s t, F_A_P kappa1 kappa2 kappa3 (S (γ r)) i ≤ c) :
    (S (γ t)).P i ≤ (S (γ s)).P i + c * (t - s)

theorem P_after_own_jump {j : ℕ} {i : Fin N} (hj : IsEnabledJump e j) (hi : JumpsAt e j i) :
    (S (e.state (j + 1) (e.segStart (j + 1)))).P i = rP * Theta

theorem P_after_jump_of_ne {j : ℕ} {i n : Fin N} (hj : IsEnabledJump e j) (hn : JumpsAt e j n)
    (hin : i ≠ n) :
    (S (e.state (j + 1) (e.segStart (j + 1)))).P i = (S (e.state j (e.segStart (j + 1)))).P i

theorem P_le_accum Hyp {K : ℝ} (i : Fin N) (j0 : ℕ) :
    ∀ k, j0 ≤ k → (∀ m ≤ k, IsCaratheodoryStep e m) →
      (∀ m, j0 ≤ m → m ≤ k → ∀ t ∈ Icc (e.segStart m) (e.segStart (m + 1)),
        lyapL P.lam P.eps (S (e.state m t)) ≤ K) →
      ∀ t ∈ Icc (e.segStart k) (e.segStart (k + 1)),
        (S (e.state k t)).P i ≤ (S (e.state j0 (e.segStart j0))).P i + P.nu K * (t - e.segStart j0)

theorem dwell_le Hyp {K : ℝ} {i : Fin N} {j k : ℕ} (hjk : j < k)
    (hsteps : ∀ m ≤ k, IsCaratheodoryStep e m) (hij : JumpsAt e j i) (hik : JumpsAt e k i)
    (hK : Env(j,k)) :
    (1 - P.rP) * P.Theta ≤ P.nu K * (e.segStart (k + 1) - e.segStart (j + 1))

theorem delta_le_dwell Hyp {K : ℝ} (hnu : 0 < P.nu K) … (mêmes hypothèses que dwell_le) :
    P.delta K ≤ e.segStart (k + 1) - e.segStart (j + 1)

theorem not_two_jumps_of_nu_eq_zero Hyp {K : ℝ} (hnu : P.nu K = 0) … : False

theorem not_two_jumps_same_time Hyp … (htime : e.segStart (j + 1) = e.segStart (k + 1)) … : False

theorem card_jumps_window_le Hyp {K s T : ℝ} (hwin : T * P.nu K ≤ (1 - P.rP) * P.Theta)
    (S : Finset ℕ) (hS : ∀ j ∈ S, e.segStart (j + 1) ∈ Ico s (s + T))
    (hsteps : ∀ k ∈ S, ∀ m ≤ k, IsCaratheodoryStep e m)
    (hK : ∀ j ∈ S, ∀ k ∈ S, ∀ m, j < m → m ≤ k →
      ∀ t ∈ Icc (e.segStart m) (e.segStart (m + 1)), lyapL P.lam P.eps (S (e.state m t)) ≤ K) :
    S.card ≤ N

theorem jumps_window_finite_ncard_le Hyp {K s T : ℝ} (hwin : …) (J : Set ℕ)
    (hJ : ∀ j ∈ J, e.segStart (j + 1) ∈ Ico s (s + T)) (hsteps : …) (hK : …) :
    J.Finite ∧ J.ncard ≤ N
```

Remarque sur `T > 0` : `card_jumps_window_le` ne l'exige pas. Si `T ≤ 0`, la fenêtre est vide et
l'énoncé est trivial. La condition de `ZRwin` est donc compatible, sans être requise ici.

## 5. Démonstration et méthode

1. **Bornes sous enveloppe.**
   - Elles s'obtiennent par `norm_H_le_lyapL` et `norm_V_le_lyapL` (B1), puis par la monotonie de
     `√` et de la division (`c⁻ > 0`, `m₀ > 0`).
   - Le terme `-κ₃P_i` est supprimé grâce à `P_i ≥ 0` et `κ₃ > 0` (`FlowHyp`), comme dans le
     manuscrit.
2. **Croissance sur un segment.**
   - On part de la forme de Volterra de `P_i`, quatrième clause de `segment_facts` (A) :
     `P_i(t) = P_i(a) + ∫_a^t F_A_P`.
   - L'intégrande est continu sur le segment (`continuousOn_{H,V,P}_of_bundle`, A), donc
     intégrable.
   - On conclut par `integral_mono_on` contre la constante `c`.
   - Aucune régularité de `u` n'intervient : `F_A_P` ne dépend pas de l'entrée.
3. **Sauts.** Le calcul porte directement sur `fullJumpStep` (A) : `P_{i*}⁺ = r_PΘ`, les autres
   pressions sont inchangées. Comme le déclencheur est au seuil, `P_{i*}⁻ = Θ` (`jumpNode_eq_Theta`,
   A), d'où `P_i⁺ ≤ P_i⁻` pour tout `i`.
4. **Positivité de `P`.** Elle se propage par récurrence sur les pas : deuxième clause de
   `segment_facts` sur les segments, `fullJumpStep_P_nonneg` aux sauts, à partir de
   l'admissibilité initiale.
5. **Accumulation** (`P_le_accum`). Elle procède par récurrence sur l'indice hybride (`Nat.le_induction`) :
   - croissance `≤ ν(K)·durée` sur chaque segment ;
   - décroissance au sens large à chaque saut, de `i` comme des autres nœuds.

   Les durées s'additionnent, y compris pour les segments dégénérés des cascades.
6. **Séjour.** Avec `j₀ = j+1` et `t = t_k` :
   - `Θ = P_i(t_k⁻) ≤ r_PΘ + ν(K)(t_k - t_j)` ;
   - d'où `(1-r_P)Θ ≤ ν(K)(t_k - t_j)` (`dwell_le`).
7. **Fenêtre.**
   - Deux sauts `j < k` du même nœud dans `[s,s+T)` vérifient `t_k - t_j < T`.
   - Si `ν(K) > 0` : `(1-r_P)Θ ≤ ν(K)(t_k - t_j) < ν(K)T ≤ (1-r_P)Θ`, contradiction.
   - Si `ν(K) = 0` : `(1-r_P)Θ ≤ 0`, contradiction.
   - Le nœud déclencheur est donc injectif sur les sauts de la fenêtre, d'où `card ≤ N`.
   - Forme ensembliste : un ensemble infini contiendrait une partie finie de cardinal `N+1`.

## 6. Hypothèses utilisées

- `EnergyHyp P` (B1) : uniquement pour `c⁻ > 0`, `m₀ > 0` et l'équivalence `ℒ`–`E`, à travers
  `norm_H_le_lyapL` et `norm_V_le_lyapL`.
- `FlowHyp` (A) :
  - `κ₁, κ₂ ≥ 0`, `κ₃ > 0` ;
  - interface de `segment_facts`.

  La mesurabilité et la borne de `u` ne servent qu'à cette interface.
- `0 < Θ`, `0 ≤ r_P < 1` : hypothèses de A sur le saut. Elles servent à `0 ≤ r_PΘ ≤ Θ` et à
  `(1-r_P)Θ > 0`.
- `0 ≤ P_i(x₀)` : admissibilité initiale de A (PR-B-A).
- `[NeZero N]` : seulement dans `P_le_add_segment`, hérité de `segment_facts`. Ailleurs, il est
  obtenu localement à partir d'un `i : Fin N`.
- **Ni `ζ ≥ 0`, ni la borne de trace, ni `(S)`** ne sont utilisés : le temps de séjour ne dépend
  que de `ν(K)`, donc de `c⁻`, `m₀`, `κ₁`, `κ₂`.

## 7. Résultats réutilisés (non modifiés)

- **A** :
  - `segment_facts` (clauses 2 et 4) ;
  - `continuousOn_H_of_bundle`, `continuousOn_V_of_bundle`, `continuousOn_P_of_bundle` ;
  - `F_A_P`, `fullJumpStep`, `jumpNode`, `jumpNode_eq_Theta`, `GuardActive` ;
  - `stateVecToContinuousState_continuousStateToStateVec` ;
  - `HybridExecution`, `IsCaratheodoryStep`, `IsEnabledJump`.
- **B1** :
  - `EnergyHyp.norm_H_le_lyapL`, `EnergyHyp.norm_V_le_lyapL` ;
  - `EnergyHyp.cminus_pos`, `EnergyHyp.m0_pos` ;
  - `EnergyParams.nu`, `EnergyParams.delta`, `EnergyParams.nu_nonneg`.
- **B2** : rien directement, hormis l'import ; les estimations de flot serviront en B3b.

## 8. Écarts avec le manuscrit et avec B0

| Point | Manuscrit / B0 | B3a | Nature |
|---|---|---|---|
| Durée de séjour | `δ(K) = (1-r_P)Θ/ν(K)` | inégalité sans division `(1-r_P)Θ ≤ ν(K)(t_k - t_j)` ; `δ(K)` seulement si `ν(K) > 0` ; cas `ν(K) = 0` traité | PD-B-ν, conforme à B0 amendé |
| Fenêtre | `[t, t+δ(K))` | `[s, s+T)` avec `T·ν(K) ≤ (1-r_P)Θ` | PD-B-ν |
| « Sur une portion d'exécution, `ℒ ≤ K` » | portée non précisée | enveloppe sur les seuls états pré-saut `j < m ≤ k` | précision demandée pour B3b |
| « Le même nœud doit accumuler `(1-r_P)Θ` » | entre deux sauts consécutifs | entre deux sauts quelconques `j < k` du nœud : les sauts intermédiaires ne font que diminuer `P_i` | généralisation mineure, même preuve |
| Suppression de `-κ₃P_i` | implicite | requiert `P_i ≥ 0`, démontré depuis l'admissibilité initiale | précision (PR-B-A) |
| Cascades | non traitées | comptage par indice ; pas de répétition d'un nœud au même instant | précision |

**Aucune divergence mathématique** avec le manuscrit. **PD-B-C** : statut documentaire confirmé
au tag (vérification consignée en B1 et dans `B0_propositions.md`), sans changement.

## 9. Difficultés

- **Mathématiques** : aucune. La portée de l'hypothèse `ℒ ≤ K` (« sur une portion
  d'exécution ») est précisée, sans être renforcée (§ 3).
- **Techniques, résolues** :
  1. Analyse syntaxique de `∫ … - ∫ …` : la soustraction a dû être parenthésée.
  2. `dif_pos` et `dif_neg` sont dépréciés : ils sont remplacés par `simp [fullJumpStep, h]`.
  3. `choose!` exige `Nonempty (Fin N)`, obtenu à partir d'un élément de `S` non vide.
  4. Aucune augmentation de `maxHeartbeats`.

## 10. Compilation et audits

- **Compilation.**
  - `lake env lean IWS/AnnexB/Dwell.lean` : aucun avertissement.
  - `lake build` : **succès, 6758 jobs**.
  - `IWS.lean` : une ligne ajoutée, `import IWS.AnnexB.Dwell`.
- **Audit ciblé** (`scripts/AuditB3a.lean`, archive `audits/AuditB3a-lean-4.36.0.txt`).
  - **28** constantes non internes :
    - 27 écrites, dont 26 théorèmes et 1 définition ;
    - 1 engendrée, `P_nonneg_segStart.match_1_1`.
  - Toutes dépendent de `[Classical.choice, Quot.sound, propext]`.
  - Aucun axiome hors liste, aucun `sorry`, `admit` ni `axiom`.
- **Audit global** : **1954** théorèmes (+26 = 26 théorèmes ciblés), aucun `sorryAx`, **aucun
  déplacement d'attribution**.
- **Non-régression.**
  - 25 lignes historiques identiques.
  - Identiques octet pour octet : `AuditB1`, `AuditB2`, L1–L3, HK1a/b, LeanForControl.
  - Identiques en contenu : LCertification, HK2–HK4, HKAttribution, HKEquations, ScalarInstance,
    AnnexG.
  - Écarts validés seulement : `CIRC` (HK5) et `CHOICE` (G11b).
- **Intégrité.**
  - `lakefile.toml` : changement local préservé (SHA-1 du diff `6c154e3c…`).
  - Inchangés : `tex/`, toolchain, manifeste, tags, `main` ; dépôt IWS propre.

**Comptes provisoires cumulés.**

| Jalon | Déclarations écrites | Constantes ciblées | Théorèmes globaux |
|---|---|---|---|
| B1 | 145 | 183 | +123 |
| B2 | 32 | 42 | +35 |
| B3a | 27 | 28 | +26 |
| **Cumul B** | **204** | **253** | **+184** (audit global 1954) |

Trois déplacements d'attribution restent à réconcilier en B4 : `F_A_H.eq_1`,
`jumpNode.congr_simp`, `Mmat_apply.eq_1`.

**Fichiers.**
- Créés :
  - `IWS/AnnexB/Dwell.lean` ;
  - `scripts/AuditB3a.lean` ;
  - `audits/AuditB3a-lean-4.36.0.txt` ;
  - `docs/AnnexB/B3a_rapport.md`.
- Modifié : `IWS.lean`.
- Déjà commités avec B2 (`8bc3826`) : les précisions de validation de B2 dans `B2_rapport.md`
  (§ 10, 11).

## 11. Périmètre et prochain objectif

- Engagés : ni B3b, ni le premier franchissement global, ni les témoins de non-vacuité.
- Revendiqués : ni la préservation de l'enveloppe, ni la bornitude.
- La question ouverte `λ = 2` est préservée.
- Après validation, et sur autorisation :
  1. commit de B3a, sans `lakefile.toml` ;
  2. ouverture de B3b (`Boundedness.lean`) avec :
     - premier franchissement par induction sur les segments et les sauts ;
     - `ZRwin` ;
     - réutilisation de `lyapL_le_step` / `lyapL_le_finalFlow`, de la borne de saut de B1 et de
       `card_jumps_window_le`.
