# Annexe E — E3a.2 : critère de Schur–Jury en dimension deux

## Cadre

- **Date** : 6 décembre 2026.
- **Branche** : `annexe-e/e3a2`, issue de `annexe-e/e3a1` = `d5b1969` (E3a.1 validé, poussé),
  dans l'arbre de travail séparé `iws-lean-e0`.
- **Statut** : **validé** (voir § 11).
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_E.tex`, tag `iws-notations-v1.0`,
  `annexe-r2-dynamique-lineaire` (critère de Floquet du repos périodique réduit, multiplicateurs
  de `𝓜_g`). E3a.2 ne formalise que les **outils spectraux discrets génériques** ;
  l'instanciation `𝓜_g`, le calcul de sa monodromie et le seuil `g_F` relèvent de E3b.
- **Dossier de référence** : E0 amendé, V-E10 (équivalence en dimension deux, régimes
  strictement stable et instable), § 5 (ligne `Schur2.lean`), § 6 (ligne E3a.2), § 7 risque 2.

**Fichiers créés ou modifiés (non commités).**

| Fichier | Nature |
|---|---|
| `IWS/Analysis/Schur2.lean` | **Créé** (306 lignes) : 1 définition, 10 théorèmes, 2 lemmes privés, 4 `example` |
| `IWS.lean` | **Modifié** : une ligne, `import IWS.Analysis.Schur2` |
| `scripts/AuditE3a2.lean` | **Créé** : audit ciblé du module |
| `audits/AuditE3a2-lean-4.36.0.txt` | **Créé** : sortie de l'audit ciblé |
| `docs/AnnexE/E3a2_rapport.md` | **Créé** : ce rapport |

`LinearImpulsive.lean` n'est pas modifié ; `Schur2` ne l'importe pas (séparation entre analyse
spectrale discrète et propagation impulsive).

**Dépendances.**
- LeanForControl (Apache-2.0, **déjà épinglé** au commit `21cb162`, inchangé) :
  `LinearSystems.IsSchur` (définition spectrale), `IsSchur.exists_norm_pow_le` et
  `IsSchur.exists_norm_pow_mulVec_le` (majoration exponentielle par la formule de Gelfand),
  `Matrix.complexify` et ses lemmes (`complexify_apply`, `complexify_pow`,
  `complexify_mulVec_re`, `complexify_mulVec_im`), `Matrix.pow_mulVec_of_mulVec_eq_smul`.
  Le module `LeanForControl.LinearSystems.Stability.Discrete.Schur` est importé pour la première
  fois par IWS ; il a été compilé dans le cache de paquets partagé, sans modification de son code.
- Mathlib : `Matrix.charpoly_fin_two`, `Matrix.exists_mulVec_eq_zero_iff`, `Matrix.det_fin_two`,
  `Matrix.trace_fin_two`, `quadratic_eq_zero_iff`, `Complex.sq_norm`,
  `Complex.norm_le_abs_re_add_abs_im`, `tendsto_pow_atTop_atTop_of_one_lt`.
- Aucun module IWS n'est importé : pas de nouvelle ligne CIRC.

## 1. Définitions : spectrale et algébrique, séparées

- **Stabilité spectrale stricte** : `LinearSystems.IsSchur M`, réutilisée telle quelle :

  ```lean
  def IsSchur (A : Matrix X X ℝ) : Prop :=
    ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → A.complexify *ᵥ v = μ • v → ‖μ‖ < 1
  ```

  Elle porte sur les couples propres de la complexifiée et ne mentionne ni trace ni
  déterminant. C'est le style du dépôt (`IsHurwitz`, déjà utilisé par `Companion2`,
  `BlockDiagonalization`).
- **Conditions de Jury** : définition séparée, sur deux réels `t, d` (destinés à `tr M`,
  `det M`) :

  ```lean
  def Jury (t d : ℝ) : Prop := 0 < 1 - t + d ∧ 0 < 1 + t + d ∧ 0 < 1 - d
  ```

- La stabilité n'est **pas** définie par Jury : `isSchur_iff_jury` est un théorème dont la
  preuve passe par la localisation explicite des racines (§ 3).

## 2. Polynôme caractéristique et multiplicateurs

- `charpoly_complexify` : `χ_{M_ℂ} = X² − C(tr M)·X + C(det M)`, à partir de
  `Matrix.charpoly_fin_two` (Mathlib), sans le redémontrer.
- `exists_eigenpair_iff` : `(∃ v ≠ 0, M_ℂ v = μ v) ↔ μ² − tr M·μ + det M = 0`. Preuve :
  `M_ℂ v = μ v ↔ (μ I − M_ℂ) v = 0`, puis `exists_mulVec_eq_zero_iff` (noyau non trivial ⇔
  déterminant nul) et `det_fin_two`. C'est le raccord entre racines complexes et multiplicateurs.

## 3. Équivalence spectrale ⇔ Jury

**Lemme polynomial** `roots_norm_lt_one_iff_jury` : pour `t, d` réels,
`(∀ μ : ℂ, μ² − tμ + d = 0 → ‖μ‖ < 1) ↔ Jury t d`.

Stratégie : les racines sont **exactement** `(t ± s)/2` pour tout `s` avec `s² = t² − 4d`
(`root_iff`, par `quadratic_eq_zero_iff`). Disjonction sur le signe de `D = t² − 4d` :

- **`D ≥ 0`** : `s = q = √D` réel ; les racines sont réelles, de module `|(t ± q)/2|`.
  `real_roots_iff` : `|(t ± q)/2| < 1 ↔ Jury`, avec `d = (t² − q²)/4`. Sens direct : facteurs
  `4(1 ∓ t + d) = (2 ∓ t − q)(2 ∓ t + q)` et `|d| = |t − q||t + q|/4`. Sens réciproque : de
  `q² < (2 ∓ t)²` et `t² < 4 + q²`, on tire `|t| < 2` (sinon contradiction par cas), puis
  `q < 2 − |t|`.
- **`D < 0`** : `s = i q`, `q = √(−D)` ; les racines `(t ± iq)/2` sont conjuguées, de module
  carré `(t² + q²)/4 = d`. Elles sont dans le disque ssi `d < 1`, et sous `t² < 4d`, `d < 1`
  entraîne `|t| < 1 + d` car `(1 + d)² − t² > (1 − d)² ≥ 0`.

**Matrice** : `isSchur_iff_jury : IsSchur M ↔ Jury (tr M) (det M)`, en combinant avec § 2.
**Formes équivalentes** : `jury_iff : Jury t d ↔ |d| < 1 ∧ |t| < 1 + d` (la somme des deux
premières conditions donne `d > −1`), et `isSchur_iff_abs`.

## 4. Décroissance exponentielle

- `exists_norm_pow_mulVec_le_of_jury` : sous Jury,
  `∃ C > 0, ∃ r, 0 < r ∧ r < 1 ∧ ∀ n x, ‖Mⁿ x‖ ≤ C rⁿ ‖x‖`.
- `exists_norm_pow_le_of_jury` : sous Jury, `∃ C > 0, ∃ r, 0 < r ∧ r < 1 ∧ ∀ n, ‖Mⁿ‖ ≤ C rⁿ`.

**Outil** : `LinearSystems.IsSchur.exists_norm_pow_le` (LeanForControl). Sa preuve : le rayon
spectral de `M_ℂ` dans l'algèbre de Banach `Matrix ι ι ℂ` est `< 1`
(`spectrum.spectralRadius_lt_of_forall_lt`), donc par la **formule de Gelfand** une puissance
`M^m` est contractante, d'où une enveloppe géométrique par blocs de `m` pas. Le taux fourni
vérifie `0 ≤ ρ < 1` ; il est relevé en `r = max ρ ½ ∈ ]0, 1[` comme demandé.

**Aucune hypothèse de diagonalisabilité** : la voie de Gelfand ne fait aucune hypothèse sur la
structure de `M`. Les valeurs propres doubles, matrices non diagonalisables, singulières et
nilpotentes sont donc couvertes par le même énoncé. Des `example` (sans constante nouvelle)
vérifient Jury sur un bloc de Jordan nilpotent `!![0,1;0,0]`, un bloc de Jordan non
diagonalisable `!![½,1;0,½]` (valeur propre double), une matrice singulière non nilpotente
`diag(½,0)`, et l'échec de Jury pour `I` (valeur propre double sur le cercle).

**Convergence et majoration distinguées** : les énoncés donnent la majoration géométrique
explicite, pas seulement `Mⁿ → 0` (qui en découle, `LinearSystems.isSchur_iff_tendsto_pow`,
mais n'est pas réénoncé).

**Normes.**
- Vecteurs `Fin 2 → ℝ` : norme **sup** (instance produit de Mathlib), la même que dans
  `LinearImpulsive.lean` ; c'est la forme adaptée à E3b.
- Matrices (`exists_norm_pow_le_of_jury` seulement) : norme d'**opérateur `L∞`**
  (`Matrix.linftyOpNormedRing`), ouverte localement par `open scoped Matrix.Norms.Operator` sur
  ce seul énoncé, subordonnée à la norme sup. C'est la norme de LeanForControl.
- `ℂ` : le module. Toutes les normes étant équivalentes en dimension finie, seule la constante
  `C` dépend de ce choix, non le taux.

## 5. Instabilité spectrale stricte

- `exists_not_bddAbove_of_eigenpair` (dimension finie quelconque) : si `M_ℂ v = μ v`, `v ≠ 0`,
  `‖μ‖ > 1`, il existe `x` **réel** tel que `n ↦ ‖Mⁿ x‖` ne soit pas majorée.
- `exists_not_bddAbove_of_root` (dimension deux) : même conclusion dès que `μ` est racine de
  `z² − tr M·z + det M` avec `‖μ‖ > 1`.

**Passage du complexe au réel** : `M` étant réelle, `Mⁿ(Re v) = Re(μⁿ v)` et
`Mⁿ(Im v) = Im(μⁿ v)` (`complexify_mulVec_re/im`). Pour une coordonnée `i` où `vᵢ ≠ 0`,
`‖μ‖ⁿ ‖vᵢ‖ = |(μⁿ v)ᵢ| ≤ ‖Mⁿ Re v‖ + ‖Mⁿ Im v‖`. Si les deux suites étaient bornées, `‖μ‖ⁿ`
le serait, ce que contredit `‖μ‖ > 1`. Le vecteur initial est donc `Re v` ou `Im v` ; la preuve
ne dit pas lequel (non constructive sur ce choix). Lorsque `μ` est réel, on peut prendre `v`
réel, mais ce cas n'est pas distingué : l'énoncé couvre les deux.

**Non revendiqué** : aucun résultat non linéaire ; aucune classification du cas critique
`ρ(M) = 1` ; seul l'exemple `M = I` y figure, pour illustrer l'échec de Jury.

## 6. Écarts avec E0 et difficultés

- **Voie de la majoration exponentielle** : E0 (§ 7, risque 2) retenait Cayley–Hamilton en
  dimension 2. Conformément à la consigne d'examiner d'abord Gelfand, la majoration est tirée de
  `LinearSystems.IsSchur.exists_norm_pow_le` (LeanForControl, dépendance déjà épinglée), qui
  réalise exactement la voie Gelfand. Cayley–Hamilton n'a pas été nécessaire. Le risque 2 de E0
  (« formule de Gelfand portant sur des algèbres de Banach complexes ; normes de matrices en
  instances locales ») est levé par cette réutilisation.
- **Dépendances** : E0 § 5 prévoyait « Mathlib » seul pour `Schur2` ; `Schur2` dépend aussi de
  LeanForControl, déjà dépendance du projet (aucune nouvelle dépendance, aucun changement
  d'épinglage, licence Apache-2.0 conservée).
- **Définition spectrale** : réutilisée (`IsSchur`), non redéfinie, pour ne pas dupliquer.
- **Généralité** : l'instabilité est démontrée en dimension finie quelconque (aucun coût
  supplémentaire) ; tout le reste est en dimension deux.
- **Aucune difficulté mathématique.**
- **Difficultés techniques** (résolues) : le lemme `abs_lt_abs_of_sq_lt_sq'` n'existe pas sous
  ce nom ; remplacé par `nlinarith` sur les inégalités de carrés.

## 7. Compilation et audits

- **Vérification rapide** : `lake env lean IWS/Analysis/Schur2.lean` sans erreur ni
  avertissement de preuve.
- **Build intégral** : `lake build` réussi (6778 jobs). Le module ne produit que les
  avertissements d'import habituels (« designed for use with the module system »).
- **Audit ciblé** `scripts/AuditE3a2.lean` → `audits/AuditE3a2-lean-4.36.0.txt` : **11
  constantes**, 10 théorèmes et 1 définition (`Jury`). Toutes dépendent exactement de
  `[Classical.choice, Quot.sound, propext]`, y compris par les théorèmes de LeanForControl
  réutilisés (axiomes collectés transitivement). Aucun `sorryAx`. Les 2 lemmes privés et les 4
  `example` n'apparaissent pas comme constantes ciblées.
- **Comptes pour E4** : 13 déclarations écrites (1 définition, 10 théorèmes, 2 lemmes privés) ;
  11 constantes ciblées ; contribution nette au compte global : **+10**.
- **Audit global** (`AuditAxioms`) : **2292 théorèmes**, soit 2282 + 10 ; axiomes
  `[Classical.choice, Quot.sound, propext]` ; aucun `sorryAx`.
- **Rejeu des 31 scripts** (30 + `AuditE3a2`) :
  - **17 identiques octet pour octet** : `AuditB1`, `AuditB2`, `AuditB3a`, `AuditB3b`, `AuditE1`,
    `AuditE1b`, `AuditE2a`, `AuditE2b`, `AuditE2c`, `AuditE3a1`, `AuditHK1a`, `AuditHK1b`,
    `AuditL1`, `AuditL2`, `AuditL3`, `AuditLeanForControl`, et `AuditE3a2` (archive produite à ce
    jalon ; l'identité n'atteste que la reproductibilité) ;
  - **11 identiques en contenu** : `AuditAnnexG`, `AuditBCertification`, `AuditBEquations`,
    `AuditHK2`, `AuditHK3a`, `AuditHK3b`, `AuditHK4`, `AuditHKAttribution`, `AuditHKEquations`,
    `AuditLCertification`, `AuditScalarInstance` ;
  - **3 scripts avec écarts**, tous attendus (E3a.1 § 11.3), vérifiés individuellement :
    - `AuditAxioms` : ligne de synthèse seule, 2282 → 2292 ;
    - `AuditHKCertification` : CIRC L→K historique ; sortie identique octet pour octet au rejeu
      E3a.1 ;
    - `AuditScalarCertification` : écart historique CHOICE et écart CIRC validé en E3a.1,
      exactement `[(IWS.Analysis.LinearImpulsive, IWS.Analysis.ODEExistence)]` ; sortie
      identique octet pour octet au rejeu E3a.1.
  - **Aucun écart nouveau.** Partition des scripts : 17 + 11 + 3 = 31 ; écarts : 4 (3
    historiques, 1 validé en E3a.1), portés par 3 scripts.
- **Intégrité** : `main` = `47cdf68`, tags inchangés (8 locaux, 7 distants), `lakefile.toml`
  et `README.md` de CD0 non modifiés, dépôt IWS propre.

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
| **Cumul E** | **305** | **360** | **+273** |

## 8. Périmètre

Non engagés : instanciation de `A_g`, `R_V` et de `𝓜_g` (E3b) ; calcul concret de la
monodromie de R2 ; seuil `g_F` ; cas critique `ρ = 1` ; stabilité non linéaire ; saltation ;
bifurcation.

## 9. Signatures exactes

Dans `namespace IWS.Analysis.Schur2`, `open Matrix Filter`.

```lean
theorem charpoly_complexify (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.complexify.charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((M.trace : ℝ) : ℂ) * Polynomial.X +
        Polynomial.C ((M.det : ℝ) : ℂ)

theorem exists_eigenpair_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M.complexify *ᵥ v = μ • v) ↔
      μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = 0

def Jury (t d : ℝ) : Prop := 0 < 1 - t + d ∧ 0 < 1 + t + d ∧ 0 < 1 - d

theorem jury_iff (t d : ℝ) : Jury t d ↔ |d| < 1 ∧ |t| < 1 + d

private lemma root_iff {t d : ℝ} {s : ℂ} (hs : s * s = (t : ℂ) ^ 2 - 4 * d) (μ : ℂ) :
    μ ^ 2 - t * μ + d = 0 ↔ μ = (t + s) / 2 ∨ μ = (t - s) / 2

private lemma real_roots_iff {t d q : ℝ} (hq : 0 ≤ q) (hq2 : q ^ 2 = t ^ 2 - 4 * d) :
    (|(t + q) / 2| < 1 ∧ |(t - q) / 2| < 1) ↔ Jury t d

theorem roots_norm_lt_one_iff_jury (t d : ℝ) :
    (∀ μ : ℂ, μ ^ 2 - t * μ + d = 0 → ‖μ‖ < 1) ↔ Jury t d

theorem isSchur_iff_jury (M : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearSystems.IsSchur M ↔ Jury M.trace M.det

theorem isSchur_iff_abs (M : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearSystems.IsSchur M ↔ |M.det| < 1 ∧ |M.trace| < 1 + M.det

theorem exists_norm_pow_mulVec_le_of_jury {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : Jury M.trace M.det) :
    ∃ C > (0 : ℝ), ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ (n : ℕ) (x : Fin 2 → ℝ), ‖M ^ n *ᵥ x‖ ≤ C * r ^ n * ‖x‖

open scoped Matrix.Norms.Operator in
theorem exists_norm_pow_le_of_jury {M : Matrix (Fin 2) (Fin 2) ℝ} (h : Jury M.trace M.det) :
    ∃ C > (0 : ℝ), ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ n : ℕ, ‖M ^ n‖ ≤ C * r ^ n

theorem exists_not_bddAbove_of_eigenpair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0) (hMv : M.complexify *ᵥ v = μ • v)
    (hμ : 1 < ‖μ‖) :
    ∃ x : ι → ℝ, ¬ BddAbove (Set.range fun n : ℕ => ‖M ^ n *ᵥ x‖)

theorem exists_not_bddAbove_of_root {M : Matrix (Fin 2) (Fin 2) ℝ} {μ : ℂ}
    (hμ : μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = 0) (h1 : 1 < ‖μ‖) :
    ∃ x : Fin 2 → ℝ, ¬ BddAbove (Set.range fun n : ℕ => ‖M ^ n *ᵥ x‖)
```

## 10. Prochain objectif

E3b : instanciation de `A_g` et `R_V` sur le cycle, monodromie `𝓜_g = R_V Φ_g(Δ)`,
`det 𝓜_g`, critère de Floquet du repos périodique réduit (par `LinearImpulsive` et `Schur2`),
après validation de E3a.2.

## 11. Validation

E3a.2 est **validé** sans modification de preuve : `Schur2.lean`, ce rapport et les éléments
d'audit associés. Sont validés : la réutilisation de `LinearSystems.IsSchur` ; la définition
indépendante de `Jury` ; le polynôme caractéristique ; la correspondance racines–multiplicateurs ;
l'équivalence spectre–Jury et sa formulation par trace et déterminant ; la décroissance
exponentielle par Gelfand ; la compatibilité des normes avec `LinearImpulsive` ; la couverture
des cas non diagonalisables et singuliers ; l'instabilité avec vecteur initial réel. La
réutilisation de LeanForControl à la place de la construction par Cayley–Hamilton est validée.

**Comptes retenus (provisoires).** 13 déclarations écrites ; 11 constantes ciblées ; 10
théorèmes selon le critère global ; 4 `example` recensés séparément (aucune constante) ; cumul E
305 / 360 / +273 ; audit global IWS **2292** théorèmes.

**Pour E4.**
- Prévoir un **audit complémentaire** des résultats de `LeanForControl.LinearSystems.Stability.
  Discrete.Schur` effectivement mobilisés (`IsSchur.exists_norm_pow_le`,
  `IsSchur.exists_norm_pow_mulVec_le`, et leurs dépendances logiques : `IsSchur.spectralRadius_lt_one`,
  le lemme privé `IsSchur.exists_pow_norm_lt_one`, `Matrix.complexify*`,
  `Matrix.pow_mulVec_of_mulVec_eq_smul`, `mem_spectrum_iff_exists_eigenpair`), sans modifier
  `scripts/AuditLeanForControl.lean` ni son archive.
- Ce point est un **nouveau périmètre d'utilisation** de LeanForControl (modules importés pour la
  première fois), **non** un changement de dépendance ou de version : l'épinglage `21cb162` est
  inchangé.
- Les écarts CIRC et CHOICE validés (E3a.1 § 11.3) sont conservés.
