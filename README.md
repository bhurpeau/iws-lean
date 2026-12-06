# IWS — formalisation Lean 4 des annexes mathématiques

Formalisation en Lean 4 / mathlib des résultats mathématiques du volume I d'IWS (*Inner World
System*), dans les périmètres de certification retenus. Les démonstrations suivent les
constructions du manuscrit, avec les corrections, précisions et enrichissements documentés au cours
de la formalisation. Chaque certification est contrôlée par un audit axiomatique.

## Sommaire

1. [Présentation et périmètre](#1-présentation-et-périmètre)
2. [Installation et compilation reproductible](#2-installation-et-compilation-reproductible)
3. [État général des certifications](#3-état-général-des-certifications)
4. [Architecture de la bibliothèque](#4-architecture-de-la-bibliothèque)
5. [Correspondances manuscrit ↔ Lean](#5-correspondances-manuscrit--lean)
6. [Audit logique et décomptes](#6-audit-logique-et-décomptes)
7. [Limites scientifiques et obligations ouvertes](#7-limites-scientifiques-et-obligations-ouvertes)
8. [Sources, dépendances et traçabilité historique](#8-sources-dépendances-et-traçabilité-historique)

## 1. Présentation et périmètre

Le volume I du manuscrit comporte douze annexes, de A à L. Le tableau suit l'ordre du manuscrit.
Les certifications sont détaillées au § 3, et les correspondances au § 5.

| Annexe | Objet | État dans ce dépôt |
|---|---|---|
| A | Bien-posé du système hybride : existence et unicité des exécutions de Carathéodory, absence d'explosion et de Zénon | Certifiée (système concret) |
| B | Bornitude énergétique conditionnelle | Certifiée (système concret) |
| C | Réductions exactes, équilibres structurels, stabilité locale, extinction globale, puits, réduction modale à graphe figé | Certifiée (système concret) |
| D | Système réduit forcé : seuil `g_c`, naissance transcritique, condition spectrale de Hopf, couplage mutuel, seuil de compétition, appropriation | Certifiée (système concret) |
| E | Calculs des interfaces R1 (perméabilité dynamique) et R2 (quanta aux événements Kairos) du Livre II | Certifiée (interfaces réduites, système concret) ; questions ouvertes préservées |
| F | Protocoles numériques des Livres I et II (`[PROP-NUM]`, `[NUM]`, `[CTRL]`) | **Hors périmètre de la certification Lean** : relève des `[PROP-NUM]` et de la validation numérique |
| G | Histoires, observation et quotients | Cadre abstrait certifié ; instanciation scalaire sur le système de D certifiée |
| H, I, J, K | Contenu survivant, état lent aligné, couture et pli, présentations plastique et figée | Couche abstraite certifiée (programme H–K) |
| L | Séparabilité ultramétrique | Couche abstraite certifiée |

**Principes.**
- Les seuls axiomes admis sont `propext`, `Classical.choice` et `Quot.sound`. Le code ne contient
  ni `sorry`, ni `admit`, ni déclaration `axiom`.
- Les résultats démontrés, conditionnels, corrigés, enrichis, numériques et ouverts restent
  distingués (nomenclature au § 5.1).
- Les résultats numériques du manuscrit (`[PROP-NUM]`, `[NUM]`) ne sont pas certifiés.
- Une certification porte sur les énoncés Lean et leurs hypothèses déclarées. Elle ne s'étend pas
  aux passages interprétatifs du manuscrit.
- L'achèvement des programmes de certification de A à L ne constitue **pas** une démonstration
  exhaustive de toutes les affirmations du manuscrit. Les corrections en attente d'intégration
  éditoriale, les obligations ouvertes et les résultats numériques sont recensés au § 7.

## 2. Installation et compilation reproductible

**Toolchain et dépendances.**
- [`lean-toolchain`](lean-toolchain) : `leanprover/lean4:v4.36.0`.
- [`lakefile.toml`](lakefile.toml) : mathlib `v4.36.0`, LeanForControl épinglé au commit
  `21cb162342b7b93780136e7950fda6853886d39e`, `doc-gen4` `v4.36.0`, `checkdecls`.
- [`lake-manifest.json`](lake-manifest.json) fige les révisions effectives, dont mathlib
  `fc4f59e` et LeanForControl `21cb162`.

`mathlib` doit être requise **en dernier** dans `lakefile.toml` : c'est la dernière `require` qui
fixe les dépendances partagées avec LeanArchitect (dépendance de LeanForControl).

```bash
lake exe cache get
```

```bash
lake build
```

**Vérification rapide d'un fichier.**

```bash
lake env lean IWS/AnnexB/Boundedness.lean
```

**Audits.**
- Audit global (§ 6) :

  ```bash
  lake env lean scripts/AuditAxioms.lean
  ```

- Les audits exhaustifs de chaque certification ont leur propre script dans [`scripts/`](scripts).
  Leurs sorties archivées sont dans [`audits/`](audits).
- Les dépendances externes ont leurs propres audits : LeanForControl, en deux périmètres (§ 6.5).

Les certifications récentes ont été faites après un build intégral **propre**, en supprimant
`.lake/build` :

| Certification | Tâches du build |
|---|---|
| G11b | 6694 |
| HK5 | 6740 |
| L4 | 6750 |
| B4 | 6760 |
| E4 | 6780 |

Le point d'entrée [`IWS.lean`](IWS.lean) importe les 125 modules de `IWS/`.

## 3. État général des certifications

Chaque certification est identifiée par un tag annoté. Le **commit de référence** est le commit
visé par le tag.

| Programme | Objet | Nature | Statut | Tag (objet) | Commit de référence | Disponibilité du tag | Dossiers |
|---|---|---|---|---|---|---|---|
| A | Bien-posé du système hybride | concrète | Certifiée (Lean et mathlib `v4.33.1`) ; ré-auditée sous `v4.36.0` (§ 6) | `annex-a-certified-v4.33.1` (`12f5d25`) | `e1dcb10` | **local seulement**, non publié | ce README (§ 5.2) |
| B | Bornitude énergétique conditionnelle | concrète | Certifiée (B4) ; close | `annex-b-certified-v4.36.0` (`94c5748`) | `fac3e1b` | publié | [`docs/AnnexB/`](docs/AnnexB) |
| C | Réductions exactes, stabilité, extinction | concrète | Certifiée ; formalisation analytique close | `annex-c-certified-v4.36.0` (`487e331`) | `a9b7fc1` | publié | ce README (§ 5.4) |
| D | Système réduit forcé | concrète | Certifiée | `annex-d-certified-v4.36.0` (`c6843c8`) | `e9fb1a6` | publié | ce README (§ 5.5) |
| E | Interfaces réduites R1 et R2 | concrète (systèmes réduits) | Certifiée (E4) ; close | `annex-e-reduced-interfaces-certified-v4.36.0` (`2dbc963`) | `d367c74` | publié | [`docs/AnnexE/`](docs/AnnexE) |
| F | Protocoles numériques | — | Hors périmètre de la certification Lean (`[PROP-NUM]`, validation numérique) | — | — | — | — |
| G, cadre abstrait | Histoires, observation, quotients | abstraite | Certifiée (G11a) | `annex-g-abstract-certified-v4.36.0` (`2350c88`) | `874fbc1` | publié | [`docs/AnnexG/`](docs/AnnexG) |
| G, instanciation scalaire | Instanciation de G sur le système réduit forcé de D | concrète | Certifiée (G11b) | `annex-g-scalar-instance-certified-v4.36.0` (`07b41e4`) | `89952f0` | publié | [`docs/AnnexG/`](docs/AnnexG) |
| H–K | Annexes H, I, J, K | abstraite | Certifiée (HK5) | `annex-hijk-abstract-certified-v4.36.0` (`f8f7738`) | `7c20e18` | publié | [`docs/HIJK/`](docs/HIJK) |
| L | Séparabilité ultramétrique | abstraite | Certifiée (L4) | `annex-l-abstract-certified-v4.36.0` (`533db63`) | `5238d67` | publié | [`docs/AnnexL/`](docs/AnnexL) |

**Notes sur les certifications.**
- **Concrète ou abstraite.** Une certification *concrète* porte sur un système dynamique
  explicite : le système hybride de A, ou les systèmes réduits de C, D et E. Une certification
  *abstraite* porte sur une couche abstraite, sous hypothèses déclarées. Elle ne vérifie pas le
  modèle canonique.
- **Deux certifications pour G.** Le cadre abstrait (G11a) et l'instanciation scalaire (G11b) ont
  des tags, des périmètres et des audits distincts.
- **A.** Le tag `annex-a-certified-v4.33.1` reste **local** : il n'est pas publié sur le dépôt
  distant. L'annexe A a été ré-auditée sous Lean `v4.36.0` lors de la migration (§ 8.5), avec le
  même résultat (438 théorèmes). Aucun tag `v4.36.0` propre à A n'existe.
- **Manuscrit de référence.**
  - A, C et D se réfèrent aux copies historiques de [`tex/`](tex) (§ 8.1).
  - B, E, G, H–K et L se réfèrent au manuscrit harmonisé, dépôt IWS au tag `iws-notations-v1.0`
    (`6ec4905`).
- **Dossiers de certification.** A, C et D n'ont pas de dossier propre : leurs correspondances
  figurent seulement dans ce README.
- **Commits de clôture.** Pour B et E, un commit documentaire de clôture (`*_cloture.md`) suit le
  commit certifié ; le tag reste sur le commit certifié (E : clôture `781ee93`).
- **F.** L'annexe F ne fait l'objet d'aucune campagne de certification Lean : ses protocoles
  relèvent des `[PROP-NUM]` et de la validation numérique (§ 5.7).

## 4. Architecture de la bibliothèque

| Répertoire | Rôle | Programme |
|---|---|---|
| [`IWS/Core/`](IWS/Core) | Noyau : état continu, matrice relationnelle, préconditionneur, champ de vecteurs, non-explosion, exécutions hybrides | A |
| [`IWS/Vendor/`](IWS/Vendor) | Sources externes vendorées : Sherman-Morrison, Carathéodory (§ 8.3) | A |
| [`IWS/Interop/`](IWS/Interop) | Interopérabilité avec LeanForControl | C, D |
| [`IWS/Analysis/`](IWS/Analysis) | Résultats mathématiques génériques : spectre, Routh–Hurwitz, linéarisation locale, Chetaev, `tanh`, `tanhc`, grand O, EDO, ω-limites, frontières relatives, bascules, matrices triangulaires par blocs, systèmes linéaires impulsifs, critère de Schur–Jury | transversal |
| [`IWS/AnnexB/`](IWS/AnnexB) | Annexe B | B |
| [`IWS/AnnexC/`](IWS/AnnexC) | Annexe C | C |
| [`IWS/AnnexD/`](IWS/AnnexD) | Annexe D | D |
| [`IWS/AnnexE/`](IWS/AnnexE) | Annexe E : interfaces R1 et R2 | E |
| [`IWS/AnnexG/`](IWS/AnnexG) | Cadre abstrait de G ; sous-répertoire [`ScalarInstance/`](IWS/AnnexG/ScalarInstance) pour l'instanciation scalaire | G |
| [`IWS/AnnexH/`](IWS/AnnexH), [`IWS/AnnexI/`](IWS/AnnexI), [`IWS/AnnexJ/`](IWS/AnnexJ), [`IWS/AnnexK/`](IWS/AnnexK), [`IWS/AnnexHIJK/`](IWS/AnnexHIJK) | Programme H–K | H–K |
| [`IWS/AnnexL/`](IWS/AnnexL) | Annexe L | L |
| [`scripts/`](scripts) | Scripts d'audit et outils de comparaison (`compare_audit_inventory.py`, `compare_abstract_audit.py`) | — |
| [`audits/`](audits) | Sorties d'audit archivées | — |
| [`docs/`](docs) | Dossiers de conception, rapports d'étape, certifications, correspondances, propositions, clôtures | — |
| [`tex/`](tex) | Copies historiques des annexes A à L (§ 8.1) | — |

**Dépendances entre programmes**, établies par les audits de certification :
- B s'appuie sur le noyau de A. Aucun module certifié n'importe B.
- E s'appuie sur C et D (système réduit, `tanh`, conditions de stabilité) et sur des outils
  génériques d'`Analysis`. Aucun module certifié hors de E n'importe E ; aucun cycle, aucune
  dépendance inverse.
- **Réutilisation générique autorisée.** `IWS.Analysis.LinearImpulsive` (E3a.1) importe
  `IWS.Analysis.ODEExistence`, fichier générique ajouté par G10a. E n'utilise aucune construction
  spécifique de G (aucune constante `IWS.AnnexG.*`). Cette dépendance n'est pas une circularité ;
  l'isolation stricte de G10a n'est cependant plus littéralement préservée (§ 6.4).
- L importe G et K (`IWS.AnnexL.Invariance` importe `IWS.AnnexK.Presentations`). Aucun module de
  G, de H–K ou des annexes antérieures n'importe L.
- Aucun module antérieur au programme H–K n'importe un module H–K.
- Aucun module extérieur n'importe un module de `IWS/AnnexG/ScalarInstance/`. Le périmètre de
  l'audit G11b comprend aussi les fichiers génériques d'`Analysis` ajoutés par G10a ; depuis
  E3a.1, `ODEExistence` y est importé par `LinearImpulsive` (réutilisation générique autorisée,
  ci-dessus).
- Dans G, la couche réponse importe `Readouts`, qui importe `Executions`. L'audit G11a vérifie
  cependant qu'aucune constante de la couche réponse ne dépend **logiquement** de la couche
  dynamique, même transitivement.

### 4.1 Interopérabilité avec LeanForControl (`IWS/Interop/LeanForControl.lean`)

| Pont | Résultat principal |
|---|---|
| Solution de Carathéodory ⇒ courbe intégrale (intégrande continue) | `isIntegralCurveOn_Icc_of_isCaratheodorySolutionOn`, variante `…_Ici_…` |
| Solution de Carathéodory ⇒ trajectoire d'un système autonome `ẋ = g(x)`, `g` continue | `isTrajectoryOn_Icc_of_isCaratheodorySolutionOn`, variante `…_Ici_…` |
| Changement d'espace d'état par `L : E ≃L[ℝ] F` | `ContinuousSystem.mapEquiv`, `isTrajectoryOn_mapEquiv_iff` |
| Invariance de la stabilité par ce changement | `stable_mapEquiv_iff`, `unstable_mapEquiv_iff`, `locallyExponentiallyStable_mapEquiv_iff` |

E utilise en outre directement le prédicat `LinearSystems.IsSchur` et le module
`LeanForControl.LinearSystems.Stability.Discrete.Schur`, importé par `IWS/Analysis/Schur2.lean`
(audit complémentaire, § 6.5).

### 4.2 Analyse spectrale et outils génériques (`IWS/Analysis/`, fichiers antérieurs à G)

| Résultat | Fichier | Théorème |
|---|---|---|
| Routh–Hurwitz cubique (`a₂ > 0`, `a₀ > 0`, `a₂a₁ > a₀`), au niveau polynomial | `RouthHurwitz.lean` | `cubic_re_neg_of_routhHurwitz` |
| Racine réelle positive d'une cubique unitaire telle que `a₀ < 0` | `RouthHurwitz.lean` | `exists_pos_root_of_cubic_coeff_neg` |
| Routh–Hurwitz pour une matrice `3 × 3`, vers `IsHurwitz` | `RouthHurwitz.lean` | `isHurwitz_fin_three_of_routhHurwitz` |
| `-det A < 0`, vers une valeur propre réelle `> 0` (forme `hunstable`) | `RouthHurwitz.lean` | `exists_eigenpair_re_pos_fin_three_of_charCoeff₀_neg` |
| Invariance par similitude et par réindexation | `BlockDiagonalization.lean` | `isHurwitz_conj_iff`, `isHurwitz_reindex_iff`, ainsi que les variantes `HasEigenvalueRePos` |
| Blocs diagonaux `diag(A, D)` | `BlockDiagonalization.lean` | `isHurwitz_fromBlocks_zero_iff`, `HasEigenvalueRePos.fromBlocks_left`/`_right` |
| Méthode indirecte, branche stable, sous **différentiabilité ponctuelle** (`HasFDerivAt f A x_eq`) | `LocalLinearization.lean` | `locallyExponentiallyStable_of_hasFDerivAt_of_isHurwitz` |
| Localisation : des champs égaux sur une boule donnent la même stabilité | `LocalLinearization.lean` | `stable_of_eq_on_ball`, `unstable_of_eq_on_ball` |
| Méthode indirecte, branche instable, sous régularité **`C¹` locale** (prolongement plateau) | `LocalLinearization.lean` | `unstable_of_contDiffOn_ball_of_hasEigenvalueRePos` |
| Chetaev (géométrique et exponentiel) pour un champ **continu et lipschitzien sur une boule** | `LocalChetaev.lean` | `unstable_of_geometric_chetaev_of_lipschitzOnWith`, `unstable_of_exponential_chetaev_of_lipschitzOnWith` |
| Méthode indirecte, branche instable, sous **différentiabilité ponctuelle** et lipschitzianité locale | `LocalChetaev.lean` | `unstable_of_hasFDerivAt_of_hasEigenvalueRePos` |
| Réciproque de Routh–Hurwitz cubique (par racine réelle et facteur quadratique) ; équivalence `IsHurwitz A ⇔ (c₂ > 0, c₀ > 0, c₂c₁ > c₀)` en `3 × 3` | `RouthHurwitzConverse.lean` | `routhHurwitz_of_cubic_roots_re_neg`, `isHurwitz_fin_three_iff_routhHurwitz` |
| Frontière `a₂a₁ = a₀` : `p(s) = (s + a₂)(s² + a₁)`, racine `i√a₁`, perte du caractère Hurwitz (énoncé spectral, **pas** un théorème de Hopf) | `RouthHurwitzConverse.lean` | `cubic_eq_of_boundary`, `cubic_root_I_sqrt_of_boundary`, `not_isHurwitz_of_boundary` |
| Matrices compagnes `2 × 2` : Hurwitz si `g, a > 0` ; valeur propre réelle `> 0` si `a < 0` | `Companion2.lean` | `isHurwitz_companion2`, `hasEigenvalueRePos_companion2` |
| Spectre réel d'une matrice symétrique réelle, et par similitude | `SymmetricSpectrum.lean` | `im_eq_zero_of_eigenpair_of_transpose_eq`, `im_eq_zero_of_eigenpair_of_conj_symm` |
| Unicité sur `[a, b]` des courbes intégrales d'un champ autonome **localement** lipschitzien (espace propre) | `ODEUniqueness.lean` | `eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz` |
| Lemme de la moyenne en grand O : `f(x₀) = 0`, `f' = O((x - x₀)ⁿ)` ⇒ `f = O((x - x₀)ⁿ⁺¹)` (Mathlib n'a que la version petit o) | `TaylorBigO.lean` | `isBigO_pow_succ_of_hasDerivAt` |

Les fichiers génériques ajoutés par G, H–K et E sont décrits dans les sections de ces programmes.
Pour G, il s'agit de `ODEExistence`, `ODEGlobal`, `OmegaLimitCurve` et `OmegaLimitTendsto` ; pour
H–K, de `SwitchLocalization`, `RelativeFrontier` et `FactorThroughProj` ; pour E, de
`BlockTriangular`, `LinearImpulsive` et `Schur2` (§ 5.6).

### 4.3 Troncature d'une solution de Carathéodory (`IWS/Core/Hybrid/ClampSolution.lean`)

Une solution sur `[a, b]`, seulement continue sur `[a, b]`, coïncide sur `[a, b]` avec une
solution continue sur `ℝ` de même donnée initiale
(`exists_continuous_eqOn_of_caratheodorySolutionOn_Icc`). Le lemme vaut pour tout champ et
regroupe `clampIcc`, `continuous_clampIcc` et `solOn_congr`.

## 5. Correspondances manuscrit ↔ Lean

Chaque annexe suit le même plan :
- objet ;
- statut et périmètre ;
- références de certification ;
- tableau de correspondance ;
- hypothèses et limites ;
- audit ;
- documentation associée.

Les tableaux de ce README sont **condensés**. Les correspondances exhaustives, passage par
passage, sont dans les dossiers de certification de B, E, G, H–K et L. Pour A, C et D, il
n'existe pas de dossier : les tableaux ci-dessous sont la seule correspondance documentée.

### 5.1 Nomenclature harmonisée des statuts

Les dossiers conservent leurs propres codes. La nomenclature ci-dessous ne sert qu'à ce README.
Les statuts employés dans les tableaux sont regroupés en catégories générales ; le statut fin
conserve les distinctions propres à chaque annexe.

| Catégorie générale | Statut employé dans les tableaux | Sens |
|---|---|---|
| Certifié tel quel | **Certifié** | Énoncé du manuscrit démontré tel quel, sous ses hypothèses (au plus à notation près) |
| Certifié tel quel | **Réutilisé** | Résultat certifié antérieurement, non redémontré |
| Certifié sous hypothèses explicites | **Certifié, hyp. explicite** | Démontré sous une hypothèse explicite, supplémentaire ou seulement implicite dans le manuscrit, signalée (par exemple un cycle donné) |
| Certifié sous hypothèses explicites | **Conditionnel** | Une hypothèse du théorème Lean est une obligation, dynamique ou d'instanciation, **non déchargée** (voir aussi « Obligation ouverte ») |
| Certifié après correction ou précision | **Certifié, corrigé** | Démontré après correction nécessaire d'un énoncé du manuscrit |
| Certifié après correction ou précision | **Réfuté** | Énoncé historique non certifié, réfuté par contre-exemple ; seule la version corrigée est certifiée |
| Certifié après correction ou précision | **Certifié, précisé** | Démontré sous une formulation précisée (précision définitionnelle PD ou rédactionnelle PR) ; une précision n'est pas une correction |
| Certification partielle | **Partiel** | Démontré pour une partie de l'énoncé |
| Enrichissement analytique | **Enrichissement** | Résultat nouveau ou renforcement, non énoncé par le manuscrit |
| Enrichissement analytique | **Témoin** | Exemple ou contre-exemple certifié, qui délimite une portée |
| Résultat numérique | **Numérique** | Résultat numérique du manuscrit (`[PROP-NUM]`, `[NUM]`), non certifié |
| Hors périmètre | **Hors périmètre** | Approximation, passage interprétatif, ou élément exclu du périmètre ; non formalisé |
| Hors périmètre | **Réserve de recherche** | Question hors du périmètre de certification |
| Obligation ouverte | **Obligation ouverte** | Obligation mathématique, dynamique ou d'instanciation, reportée ou ouverte |

**Correspondance des anciennes nomenclatures.**

| Source | Ancien code → statut harmonisé |
|---|---|
| A (README historique) | aucun code par ligne → **Certifié** (certification globale de l'annexe, tag `annex-a-certified-v4.33.1`) |
| B ([légende](docs/AnnexB/B4_correspondance.md)) | certifié → Certifié ; certifié, corrigé → Certifié, corrigé ; certifié, précisé → Certifié, précisé ; enrichi → Enrichissement ; rappel de A → Réutilisé ; non formalisé → Hors périmètre ou Numérique |
| C (README historique) | D → Certifié ; D⁺ → Certifié, hyp. explicite (défini, non employé) ; P → Partiel (défini, non employé) ; N → Numérique (`[PROP-NUM]`) ou Hors périmètre (approximation) |
| D (README historique) | D → Certifié ; D accompagné d'une correction signalée (D8b, D10) → Certifié, corrigé ; D (définitions) → Certifié (définitions) ; P → Partiel (défini, non employé) ; N → Numérique |
| E ([catégories](docs/AnnexE/E4_correspondance.md)) | Certifié tel quel → Certifié ; Conditionnel (hypothèse explicite que le manuscrit suppose implicitement, par exemple un cycle donné) → Certifié, hyp. explicite ; Précision (PD, PR) → Certifié, précisé ; Enrichissement → Enrichissement ; Numérique → Numérique ; Hors périmètre → Hors périmètre ; aucune correction nécessaire |
| G11a ([légende](docs/AnnexG/G11a_correspondance.md)) | H → Certifié ; S1 → Certifié, corrigé ; E → Enrichissement ; PD, PR → Certifié, précisé ; I → Hors périmètre ; O → Obligation ouverte ; R → Réserve de recherche ; NC → Réfuté ; H (+ E) → Certifié ; Enrichissement |
| G11b ([légende](docs/AnnexG/G11b_correspondance.md)) | DÉM → Certifié ; D (réutilisé de l'annexe D, de C ou d'`Analysis`) → Réutilisé ; AN → Enrichissement ; EX → Témoin ; HP → Hors périmètre ; RAC, HS, AFF → qualificatifs propres à G11b, sans équivalent ; colonne « hypothèses supplémentaires » → Certifié, hyp. explicite |
| H–K ([légende](docs/HIJK/HK5_correspondance.md)) | C → Certifié ; C\* → Certifié, corrigé ; E → Enrichissement ; P → Certifié, précisé ; H → Conditionnel ; N, I → Hors périmètre ; O → Obligation ouverte |
| L ([légende](docs/AnnexL/L4_correspondance.md)) | C → Certifié ; C\* → Certifié, corrigé ; E → Enrichissement ; P → Certifié, précisé ; H → Conditionnel ; R → Réutilisé ; T → Témoin ; N, I → Hors périmètre |

Attention aux homonymies entre nomenclatures :
- le code **D** signifie « démontré » pour C et D, mais « réutilisé depuis l'annexe D » pour G11b ;
- le code **H** signifie « conforme au manuscrit » pour G11a, mais « conditionnel » pour H–K et L ;
- le code **E** signifie « enrichissement » pour G, H–K et L ; il n'a pas de rapport avec
  l'annexe E ;
- « **Conditionnel** » désigne pour E une hypothèse explicite, implicite dans le manuscrit et
  sans obligation pendante (statut « Certifié, hyp. explicite ») ; pour H–K et L, une obligation
  non déchargée (statut « Conditionnel »).

Une ligne peut porter plusieurs statuts, séparés par « ; ».

### 5.2 Annexe A — bien-posé du système hybride

**Objet.** Existence et unicité des exécutions de Carathéodory du système hybride, absence
d'explosion et de Zénon.

**Statut et périmètre.** Certifiée. Système concret, sous l'hypothèse de domaine initial
`FlowAdmissible`.

**Références de certification.**
- Tag `annex-a-certified-v4.33.1` (Lean et mathlib `v4.33.1`), **local seulement**.
- Ré-audit sous `v4.36.0` : voir § 6.
- Sections citées : celles de la copie historique [`tex/IWS_ANNEXE_A.tex`](tex/IWS_ANNEXE_A.tex).

**Correspondance.**

| Section ou résultat du manuscrit | Statut | Module Lean | Déclarations principales |
|---|---|---|---|
| Matrice relationnelle normalisée, saturation | Certifié | `IWS/Core/Relational.lean` | `normalizedAdjacencyMatrix_lipschitz`, `norm_tanh_matMul_sub_le` |
| Trace | Certifié | `IWS/Core/Relational.lean`, `IWS/Core/NonExplosion/DiniBounds.lean` | `norm_tau_le_max` |
| Préconditionneur, dérivée de `M`, friction | Certifié | `IWS/Core/Preconditioner.lean` | `Mmat_eq_inv_Qmat`, `Mmat_loewner_bounds`, `DMmat_mulVec_norm_le`, `abs_Gamma_sub_le` |
| Champ de vecteurs (hypothèses de Carathéodory) | Certifié | `IWS/Core/VectorField.lean`, `IWS/Core/VectorFieldBundle.lean` | `isCaratheodory_F_A_bundle`, `isCaratheodoryPicardLindelof_F_A_bundle` |
| Existence-unicité locale | Certifié | `IWS/Core/CaratheodoryPicardLindelof.lean`, `IWS/Core/NonExplosion/HybridContinuation.lean` | `exists_local_solution_F_A_bundle` |
| Absence d'explosion (horizon fini) | Certifié | `IWS/Core/NonExplosion/FiniteHorizonExistence.lean` | `exists_caratheodorySolutionOn_finite_horizon`, `eqOn_of_caratheodorySolutionOn_finite_horizon` |
| `prop:A-non-explosion-flot` (flot global) | Certifié | `IWS/Core/Hybrid/GlobalFlow.lean` | `exists_global_caratheodorySolution`, `eqOn_Ici_of_caratheodorySolutionOn` |
| Premier saut, saut bien défini, événements simultanés | Certifié | `IWS/Core/NonExplosion/JumpMechanics.lean` | `isLeast_firstJumpTime`, `card_edgeFinset_rewiredGraph`, `thresholdSet_cascadeState_eq_empty_of_le_N` |
| Borne sur horizon fini malgré les sauts | Certifié | `IWS/Core/Hybrid/WellPosedness.lean` | `segment_bounds`, `finalFlow_bounds` |
| `prop:A-absence-zenon` | Certifié | `IWS/Core/NonExplosion/NonZenoAndBounds.lean`, `IWS/Core/Hybrid/WellPosedness.lean` | `isNonZeno_of_caratheodory_steps` (cas `K_T>0` et `K_T=0`) |
| `prop:A-execution-hybride-unique` | Certifié | `IWS/Core/Hybrid/WellPosedness.lean`, `IWS/Core/Hybrid/Existence.lean` | `exists_unique_caratheodoryExecution`, `hybridDomain_eq`, `eq_on_hybridDomain` |

**Hypothèses et limites.**
- **Exécutions de Carathéodory.** L'unicité est énoncée pour les exécutions *de Carathéodory*
  (`IsCaratheodoryExecution` : segments continus, solutions de l'équation intégrale).
  - Le prédicat plus faible `IsFlowSegment` (dérivée seulement presque partout) n'assure pas
    l'unicité : une fonction de type escalier de Cantor pourrait s'y ajouter.
  - Il est une conséquence de l'unicité de Carathéodory (`isFlowSegment_of_caratheodory`).
- **Domaine hybride valide.** L'unicité porte sur `hybridDomain` : les points `(t,j)` d'un indice
  actif avec `t` dans son segment physique. Les valeurs de `state j : ℝ → StateVec N d` hors de ce
  domaine sont des prolongements sans signification.
- **Domaine initial.** Le théorème final suppose `ContinuousState.FlowAdmissible Θ`
  (`0 ≤ P_i ≤ Θ`, c'est-à-dire un état de `C`) et montre que toute l'exécution reste dans `C`.
  - Sur ces états, la garde Lean `P_i = Θ` coïncide avec la garde `P_i ≥ Θ` du noyau, et le reset
    Lean `r_P Θ` avec le reset `r_P P_i^-`.
  - Hors de `C`, les deux sémantiques divergent ; ce cas n'est pas traité.

**Audit.**
- 438 théorèmes, au tag `v4.33.1` (annotation du tag) comme sous `v4.36.0` (audit global de 905
  théorèmes, § 6).
- Aucun décompte exhaustif par déclaration écrite n'existe pour A.
- Les résultats empruntés (`IWS/Vendor/`) sont dans la clôture transitive du théorème final et
  sont donc couverts par l'audit.

**Documentation associée.**
- Outils génériques : § 4.
- Sources vendorées : § 8.3.
- Migration vers `v4.36.0` : § 8.5.

### 5.3 Annexe B — bornitude énergétique conditionnelle

**Objet.** Deux fonctionnelles, `E` et `ℒ`, et une condition suffisante de bornitude pour le
système hybride de A.

**Statut et périmètre.**
- Certifiée (B4) et close.
- La certification porte sur la **bornitude** conditionnelle seulement, sous `(S)`, `0 ≤ ζ` et
  `(Z_R^♯)` corrigée (ou `ZRwin`).
- Elle n'établit ni convergence, ni stabilité asymptotique, ni attracteur.

**Références de certification.**
- Tag `annex-b-certified-v4.36.0`, commit `fac3e1b`.
- Source : `Volume_I/Annexes/IWS_ANNEXE_B.tex` au tag `iws-notations-v1.0` du dépôt IWS.

**Correspondance** (condensée ; statuts du [dossier B4](docs/AnnexB/B4_correspondance.md)).

| Section ou résultat du manuscrit | Statut | Module Lean | Déclarations principales |
|---|---|---|---|
| `annexe-energie-hypotheses` : borne du forçage `B := ζ√d + u_max` | Certifié, corrigé (CN-B-ζ) | `IWS/AnnexB/Functionals.lean` | `norm_forcing_le` |
| `annexe-energie-hypotheses` : `m₀ I ⪯ M(τ) ⪯ I`, borne de trace | Réutilisé (A) ; Certifié, précisé (PR-B-trace) | `IWS/Core/Preconditioner.lean`, `IWS/AnnexB/` | `Mmat_loewner_bounds`, `norm_tau_le_hybridDomain` |
| `annexe-energie-deux-fonctionnelles`, `annexe-energie-equivalence` | Certifié ; Enrichissement (E-B-c±) | `IWS/AnnexB/Functionals.lean` | `energyE`, `lyapL`, `lyapL_equiv`, `lyapL_equiv_sharp` |
| `annexe-energie-derivee-flot` | Certifié (dérivée formelle) ; Certifié, précisé (dérivée presque partout) | `IWS/AnnexB/Functionals.lean`, `IWS/AnnexB/FlowEstimate.lean` | `formalDerivL_eq`, `hasDerivAt_lyapL_comp` |
| `annexe-energie-partie-quadratique`, condition `(S)` | Certifié ; Enrichissement (E-B-S, E-B-ε) | `IWS/AnnexB/Functionals.lean`, `IWS/AnnexB/Constants.lean` | `formalDerivL_le_quadratic`, `exists_eps_of_S`, `S_of_eps` |
| `annexe-energie-entree-bornee` : estimation de flot | Certifié, précisé ; Enrichissement (E-B-comb) | `IWS/AnnexB/Functionals.lean`, `IWS/AnnexB/FlowEstimate.lean` | `formalDerivL_le_absorbed`, `lyapL_le_segment`, `lyapL_le_finalFlow` |
| `annexe-energie-effet-saut` | Certifié ; Enrichissement (E-B-saut) | `IWS/AnnexB/Functionals.lean` | `energyE_fullJumpStep_le`, `lyapL_fullJumpStep_le` |
| `annexe-energie-temps-sejour` | Certifié, précisé (PD-B-ν) ; comptage des sauts conditionnel à l'enveloppe pré-saut | `IWS/AnnexB/Dwell.lean` | `delta_le_dwell`, `card_jumps_window_le` |
| `annexe-energie-combinaison` : conditions `(Z_R^♯)` | Certifié, corrigé (CN-B-ZR) ; Certifié, précisé (PR-B-franch) | `IWS/AnnexB/Constants.lean`, `IWS/AnnexB/Boundedness.lean` | `ZRsharp`, `window_step`, `flowBound_comp` |
| `prop:B-bornitude-conditionnelle` | Certifié, corrigé et précisé (CN-B-ZR, CN-B-ζ, PR-B-A, PR-B-trace) | `IWS/AnnexB/Boundedness.lean` | `lyapL_le_Rhat`, `exists_execution_lyapL_le_Rhat`, `norm_H_le_of_mem` |
| `annexe-energie-limites` : régime `λ = 2`, déficits, simulations | Numérique ; question ouverte préservée | — | aucun énoncé Lean |
| Témoin de non-vacuité (hors manuscrit) | Enrichissement (E-B-nonvac) | `IWS/AnnexB/Boundedness.lean` | `witnessParams`, `exists_witness` |

**Jalons.**

| Jalon | Fichier | Objet |
|---|---|---|
| B1 | `AnnexB/Constants.lean`, `AnnexB/Functionals.lean` | Constantes, `(S)` ⇔ ε admissible, fonctionnelles `E` et `ℒ`, équivalence, effet exact des sauts, dérivée formelle (CN-B-ζ) |
| B2 | `AnnexB/FlowEstimate.lean` | Estimation de flot effective sur les segments (entrée mesurable bornée), borne de trace sur le domaine hybride |
| B3a | `AnnexB/Dwell.lean` | Temps de séjour sans division, comptage conditionnel des sauts (PD-B-ν) |
| B3b | `AnnexB/Boundedness.lean` | Majorant affine, fenêtres, induction hybride non circulaire (PR-B-franch), `ℒ ≤ R̂` sur tout le domaine hybride (CN-B-ZR), bornes sur `H`, `V`, témoin conjoint |

**Hypothèses et limites.**
- La bornitude dans le régime principal `λ = 2` reste une **question ouverte**.
- Les déficits numériques et les simulations ne sont pas formalisés.
- Le témoin de non-vacuité ne couvre que `λ = 0` sans forçage ; aucun témoin de non-vacuité pour `B > 0` n'a été établi.
- Exclus : optimisation des constantes, nouvelle fonctionnelle de Lyapunov, B5, G10b, volume II,
  réserves de recherche.

**Audit (B4).**
- Script : [`scripts/AuditBCertification.lean`](scripts/AuditBCertification.lean) ; sortie :
  [`audits/AuditBCertification-lean-4.36.0.txt`](audits/AuditBCertification-lean-4.36.0.txt).
- 252 déclarations écrites (aucune privée) et 198 constantes engendrées (dont 121 internes), soit
  450 constantes.
- 329 constantes selon le critère des audits ciblés.
- 252 théorèmes attribués à B selon le critère de l'audit global, dont 3 préexistants
  réattribués : `F_A_H.eq_1`, `jumpNode.congr_simp` et `Mmat_apply.eq_1`. La contribution nette
  de B est donc de 249.
- Seuls les trois axiomes admis apparaissent. Aucun `sorryAx`, aucune déclaration `axiom`.
- Aucun module certifié n'importe B.
- Attributions : [`scripts/AuditBEquations.lean`](scripts/AuditBEquations.lean).

**Documentation associée** ([`docs/AnnexB/`](docs/AnnexB)).
- Dossier de certification : [`B4_certification.md`](docs/AnnexB/B4_certification.md).
- Correspondance exhaustive : [`B4_correspondance.md`](docs/AnnexB/B4_correspondance.md).
- Propositions pour le manuscrit : [`B4_propositions.md`](docs/AnnexB/B4_propositions.md).
- Clôture : [`B4_cloture.md`](docs/AnnexB/B4_cloture.md).
- Conception : [`B0_conception.md`](docs/AnnexB/B0_conception.md) et
  [`B0_propositions.md`](docs/AnnexB/B0_propositions.md).
- Rapports d'étape :
  - [`B1_rapport.md`](docs/AnnexB/B1_rapport.md) ;
  - [`B2_rapport.md`](docs/AnnexB/B2_rapport.md) ;
  - [`B3a_rapport.md`](docs/AnnexB/B3a_rapport.md) ;
  - [`B3b_rapport.md`](docs/AnnexB/B3b_rapport.md).

### 5.4 Annexe C — réductions exactes, stabilité et extinction

**Objet.**
- Invariance de `Δ` et de `𝒟`, cascades.
- Équilibres structurels, stabilité locale, extinction globale.
- Puits, réduction modale à graphe figé.

**Statut et périmètre.** Certifiée. La formalisation analytique est close.
- Toutes les sections analytiques sont certifiées, sous les hypothèses du manuscrit.
- Ce qui n'est pas formalisé relève de trois catégories :
  - le numérique (`[PROP-NUM]`) ;
  - une approximation locale ;
  - ce que le manuscrit déclare lui-même non démontré : stabilité hybride transverse, bassins,
    états mixtes du réseau complet.

**Références de certification.**
- Tag `annex-c-certified-v4.36.0`, commit `a9b7fc1`.
- Sections citées : celles de la copie historique [`tex/IWS_ANNEXE_C.tex`](tex/IWS_ANNEXE_C.tex).

**Correspondance.** Les modules sont dans `IWS/AnnexC/`, sauf mention contraire.

| Section ou résultat du manuscrit | Statut | Module Lean | Déclarations principales |
|---|---|---|---|
| Invariance de `Δ` le long des flots, `prop:C-invariance-flot-delta` (tout graphe, entrée uniforme) | Certifié | `Homogeneous.lean`, `HomogeneousSegment.lean` | `eqOn_liftΔ_of_caratheodorySolutionOn`, `inDelta_of_caratheodorySolutionOn`, variantes `…_continuousOn` |
| Effet d'une cascade Kairos, `prop:C-invariance-cascade-delta` | Certifié | `Cascade.lean` | `cascade_of_homogeneous_threshold`, `inDelta_after_cascade` |
| Enchaînement flot + cascade le long d'une exécution : `state (mN) t ∈ Δ` sur le domaine hybride, cascades instantanées (états intermédiaires exclus) | Certifié | `DeltaExecution.lean` | `inDelta_period`, `inDelta_segStart_mul`, `segStart_succ_mul_eq`, `inDelta_of_mem_hybridDomain` |
| Système réduit sur `Δ` ; raccord réseau → `field6` (`d = 2`) et réseau → `fExt` (`d` quelconque, `λ = 0`), entre deux sauts | Certifié | `Reduction.lean`, `NetworkExtinction.lean` | `structProj_F_A_bundle`, `isTrajectoryOn_field6_of_network`, `structProjD_F_A_bundle`, `isTrajectoryOn_fExt_of_network`, `…_Ici` |
| Équilibres structurels, `prop:C-equilibres-structurels` : `v = 0`, `θ = k tanh h`, composantes dans `{0, ±x_q}`, `x = ζ Λ_q(x) tanh x` | Certifié | `Equilibria.lean`, `FrozenTrace.lean` | `isStructuralEquilibrium_iff`, `abs_eq_abs_of_isStructuralEquilibrium`, `mem_zero_pm_of_isStructuralEquilibrium`, `norm_blockTanh_sq_of_isStructuralEquilibrium`, `amplitude_eq_LambdaQ` |
| Développement près de l'origine (`x_{u,q}` approché) | Hors périmètre (approximation locale) | — | non revendiqué comme théorème par le manuscrit |
| Extinction structurelle, `prop:C-extinction-structurelle` (`ζ(1+λ) ≤ 1`, tout `ζ`) | Certifié | `Equilibria.lean` | `eq_zero_of_isStructuralEquilibrium_of_mul_le_one` ; version historique sous `ζ ≥ 0` : `eq_zero_of_isStructuralEquilibrium` |
| Stabilité locale de l'origine (`ζ < 1` stable, `ζ > 1` instable) | Certifié | `ScalarSystem.lean`, `PlanarSystem.lean` | `locallyExponentiallyStable_origin`, `unstable_origin` |
| Seuil de trace `τ_ign` ; bloc `2 × 2` à trace gelée : Hurwitz sous le seuil, valeur propre `> 0` au-delà, aucun seuil si `ζ(1+λ) ≤ 1` (énoncés à `r` fixé, **pas** une bifurcation du système complet) | Certifié | `Equilibria.lean`, `FrozenTrace.lean` | `mpar_tauIgn`, `tauIgn_reference`, `isHurwitz_frozenBlock_of_lt_tauIgn`, `hasEigenvalueRePos_frozenBlock_of_tauIgn_lt`, `isHurwitz_frozenBlock_of_no_threshold` |
| Extinction globale pour `λ = 0`, `ζ < 1` (Lyapunov, LaSalle, filtre stable) ; transport au flot homogène du réseau | Certifié | `GlobalExtinction.lean`, `NetworkExtinction.lean` | `tendsto_zero_of_lam_zero_of_zeta_lt_one`, `tendsto_hv_zero_of_zeta_lt_one`, `tendsto_zero_of_network_of_zeta_lt_one`, `Vext_lower_max` ; versions historiques sous `ζ ≥ 0` : `tendsto_zero_of_lam_zero`, `tendsto_zero_of_network` |
| Stabilité d'un équilibre en dimension un : coefficients, Routh–Hurwitz, `a₀ = βG'(x*)` ; `G'(x*) < 0` ⇒ instable | Certifié (`ϑ* ≠ 0` sans forçage ; `ϑ* > 0` avec forçage) | `ScalarSystem.lean`, `BranchSlope.lean`, `ScalarSymmetry.lean` | `charCoeffs_jac_equilibrium`, `locallyExponentiallyStable_equilibrium_of_routhHurwitz` (et `…_of_neg`), `charCoeff₀_jac_eq_beta_mul_deriv`, `unstable_of_deriv_Gfun_neg_of_ne`, `unstable_of_deriv_Gfun_neg_of_x_ne` |
| Classification en dimension deux ; points d'axe non attractifs | Certifié | `PlanarSystem.lean`, `Symmetry.lean` | `reindex_jac6_axisPt`, `unstable_axisPt_of_transverse`, `stability_axisPt_images` |
| Points à deux composantes actives : `J ∼ diag(J₊, J₋)`, symétries de signe | Certifié | `PlanarSystem.lean`, `Symmetry.lean` | `reindex_conj_jac6_diagPt`, `locallyExponentiallyStable_diagPt`, `unstable_diagPt_of_disagreement`, `locallyExponentiallyStable_diagPt_signs` |
| Paysage autonome aux paramètres de référence (racines, spectres) | Numérique (`[PROP-NUM]`) | — | les signes des coefficients figurent en hypothèses des théorèmes |
| Pression et sens du mot « puits » : régime **périodique en état** (le graphe n'est pas périodique), infinité de sauts, sans accumulation | Certifié | `PressureWell.lean`, `WellIteration.lean` | `well_periodic`, `well_iterate`, `isCaratheodoryStep_of_well`, `tendsto_segStart_well` |
| Réduction scalaire du Livre II sur `𝒟` (`c = √2`) ; invariance de `𝒟` et réciproque | Certifié (sans forçage) | `Reduction.lean`, `DiagonalInvariance.lean` | `field6_ιD`, `isTrajectoryOn_field6_ιD`, `locallyLipschitz_field6`, `mem_range_ιD_of_isTrajectoryOn_field6`, `exists_scalar_of_isTrajectoryOn_field6` |
| Portée pour le réseau complet : réduction modale à graphe figé, `J(ρ)`, modes `ρ` réels (flot continu seulement) | Certifié | `ModalReduction.lean` | `hasDerivAt_nodeStruct_modal`, `transpose_degSqrt_mul_normalizedAdjacencyMatrix`, `im_eq_zero_of_eigenpair_normalizedAdjacencyMatrix` |
| Décroissance numérique des modes transverses ; stabilité hybride transverse | Numérique ; Hors périmètre (le manuscrit indique « non démontré ici ») | — | hors périmètre |

**Hypothèses et limites.**
- Entrée uniforme pour l'invariance de `Δ`.
- Raccord avec `field6` et `fExt` pendant le flot seulement.
- Symétries énoncées en `d = 2`.
- Restriction `ϑ* > 0` en présence de forçage, qui concerne l'annexe D.
- Les équations d'équilibre et les signes des coefficients sont des hypothèses : les racines
  numériques (`[PROP-NUM]`) ne sont pas certifiées.
- Dérivée de `tanh` (absente de Mathlib) : `IWS/Analysis/Tanh.lean`.
- L'extinction globale pour `ζ < 1` résulte d'une refactorisation autorisée (§ 8.4).

**Audit.**
- Au tag `annex-c-certified-v4.36.0`, l'audit global comptait 777 théorèmes (annotation du tag).
- Au tag de D, la part de C dans l'audit global est de 276 théorèmes, `tanh` compris (§ 6).
- Les audits ciblés de l'extinction globale (six théorèmes) et de l'extinction structurelle (deux
  théorèmes) figurent dans
  [`audits/AuditAxioms-lean-4.36.0.txt`](audits/AuditAxioms-lean-4.36.0.txt).
- Aucun décompte exhaustif par déclaration écrite n'existe pour C.

**Documentation associée.**
- Pas de dossier propre.
- Refactorisation de l'extinction globale : § 8.4.

### 5.5 Annexe D — système réduit forcé

**Objet.** Seuil `g_c`, naissance transcritique de la branche résistante, terme quadratique,
condition spectrale de Hopf, couplage mutuel, seuil de compétition, appropriation.

**Statut et périmètre.** Certifiée, au niveau du **système réduit forcé**, comme dans le
manuscrit.
- C'est le système scalaire `field` de l'annexe C, avec `c = √2` et `u = g w`.
- Le forçage agit sur la trace, alors que l'entrée `uᵢ` de l'annexe A agit sur la vitesse. Aucun
  raccord avec le réseau de l'annexe A n'est donc revendiqué pour ce forçage.
- Le couplage mutuel (D8a) repose sur un modèle à deux copies **défini ici**, conforme au texte.

**Références de certification.**
- Tag `annex-d-certified-v4.36.0`, commit `e9fb1a6`. Ce commit est aussi la référence de la
  certification historique des copies `tex/` (§ 8.1).
- Sections citées : celles de la copie historique [`tex/IWS_ANNEXE_D.tex`](tex/IWS_ANNEXE_D.tex).

**Correspondance.** Les modules sont dans `IWS/AnnexD/`, sauf mention contraire.

| Section ou résultat du manuscrit | Statut | Module Lean | Déclarations principales |
|---|---|---|---|
| Système réduit forcé (D0) | Certifié | `ForcedSystem.lean` | `forcedParams`, `locallyLipschitz_field`, `eqOn_of_isTrajectoryOn_field` |
| Le repos exact reste invariant, `prop:D-repos-invariant`, pour toute intensité `g` ; la trace converge vers `gw/β` (D1) | Certifié | `RestInvariance.lean` | `eq_restState_of_isTrajectoryOn`, `isForwardInvariant_rest`, `tendsto_rest` |
| Perte de stabilité du repos : `g_c = βτ_ign/(√2 w)`, `r₀(g) < τ_ign ⇔ g < g_c` ; repos **localement exponentiellement stable** pour `0 ≤ g < g_c`, **instable** pour `g > g_c` (dynamique non linéaire ; `1/(1+λ) < ζ < 1`, `β, w > 0`, `γ₀ > 0`) (D2) | Certifié | `RestStability.lean` | `gCrit`, `r0_lt_tauIgn_iff`, `locallyExponentiallyStable_rest_of_lt_gc`, `unstable_rest_of_gc_lt` |
| Fonction `tanhc = tanh x/x` prolongée par 1 : analytique, `C^∞`, paire, `tanhc'(0) = 0`, `tanhc''(0) = -2/3` (D5a) | Certifié | `IWS/Analysis/Tanhc.lean` | `Real.tanhc`, `Real.contDiff_tanhc`, `Real.mul_tanhc`, `Real.hasDerivAt_tanhc_zero`, `Real.hasDerivAt_deriv_tanhc_zero` |
| Branche résistante (théorème des fonctions implicites de Mathlib) : `G(g_c, 0) = 0`, `∂ₓG = m₁A ≠ 0`, branche `xRes` unique localement et `C^∞`, `xRes'(g_c) = -w/α`, `xRes < 0` pour `g > g_c`, `xRes > 0` pour `g < g_c` (D5b) ; près de `(g_c, 0)`, équilibre forcé ⇔ `x = 0` ou `x = xRes(g)` (D5c) | Certifié | `ResistantBranch.lean` | `Gres`, `Gfun_forced_eq`, `Gres_crit`, `xRes`, `eventually_Gres_eq_zero_iff`, `contDiffAt_xRes`, `hasDerivAt_xRes`, `xRes_neg_of_gt`, `xRes_pos_of_lt`, `eventually_equilibrium_iff` |
| **Naissance transcritique**, `prop:D-bifurcation-transcritique` : près de `(g_c, 0)`, équilibres = `{x = 0} ∪ {x = xRes(g)}`, croisement en `g_c` de pente `-w/α` ; pour `g < g_c` repos stable et branche (`xRes > 0`) instable, pour `g > g_c` repos instable et branche antiparallèle stable (`a₀ = β·xRes·∂ₓG`, écart RH `Γ_c²β + Γ_cβ² > 0` en `g_c`). Au sens de la structure locale des équilibres et de leur stabilité, sans variété centrale (D6) | Certifié | `ExchangeStability.lean` | `unstable_branch_of_lt`, `locallyExponentiallyStable_branch_of_gt`, `transcritical_bifurcation` |
| Terme quadratique : annulation des termes en `m''` (`quad_cancel`, identité algébrique sous la seule hypothèse `A c₁ + B = 0`), forme close `c₂ = -ζc₁²/(3m₁A)` (`c2_eq_closed`, sous `α > 0`, `β > 0`, `GxCrit ≠ 0`) ; `c₂ > 0` sous `ζ > 0`, `w ≠ 0`, `α > 0`, `GxCrit < 0` (`c2_pos`) ; `xRes''(g_c) = 2c₂` (la norme de trace a une dérivée nulle en `g_c` le long de la branche) ; `xRes(g) = c₁δ + c₂δ² + O(δ³)` (D10). La valeur `0.3220` relève de `[PROP-NUM]` | Certifié, corrigé (annulation exacte, voir ci-dessous) ; Numérique pour `0.3220` | `QuadraticTerm.lean`, `IWS/Analysis/TaylorBigO.lean` | `quad_cancel`, `c2_eq_closed`, `c2_pos`, `hasDerivAt_deriv_xRes`, `isLittleO_xRes`, `isBigO_xRes`, `isBigO_pow_succ_of_hasDerivAt` |
| La trace n'est pas épinglée au seuil : `m(r*) = ζ tanh x*/x*`, donc `m(r*) < ζ`, et `m(r*) = ζ - (ζ/3)x*² + O(x*⁴)` uniformément (`tanhc x = 1 - x²/3 + O(x⁴)`) (D4) | Certifié | `ForcedBranch.lean`, `MarginalityExpansion.lean`, `IWS/Analysis/Tanhc.lean` | `mpar_eq_zeta_tanh_div`, `mpar_lt_zeta_of_equilibrium`, `Real.isBigO_tanhc`, `marginality_expansion` |
| Jacobien sur une branche forcée et signe des coefficients : `sech² x < tanh x/x` (`x ≠ 0`), `κ* > 0`, `b* < 0`, `a₂, a₁, a₀ > 0` sur la branche antiparallèle, `a₂a₁ - a₀ = Γ²β + Γβ² + Γκ + αb*s*` (D3) | Certifié | `ForcedBranch.lean` | `sech_sq_lt_tanh_div`, `kappa_pos_of_equilibrium`, `charCoeffs_pos_of_resistant`, `routhHurwitz_gap_eq`, `locallyExponentiallyStable_of_resistant` |
| Condition de Hopf (algébrique) : si `a₂a₁ = a₀` et `a₁ > 0`, le spectre est exactement `{-a₂, ±i√a₁}`, `ω_H = √a₁`. Énoncé **spectral** : transversalité, coefficient de Lyapunov et orbites périodiques non traités (D7) | Certifié (énoncé spectral seulement) | `IWS/Analysis/HopfSpectral.lean` | `boundary_roots_iff`, `hopf_spectral_condition`, `exists_eigenvector_I_omegaH` |
| Localisation numérique de la perte de stabilité (`g_H = 0.1285`, `ω_H ≃ 0.334`), transversalité de Hopf, premier coefficient de Lyapunov | Numérique (`[PROP-NUM]`) | — | continuation numérique ; seule la condition spectrale est formalisée (D7) |
| Trois seuils de natures différentes : `g_c` (spectral, D2), `g_H` (condition `a₂a₁ = a₀`, D7), `g_ign` (frontière de bassin, dépendante du protocole et de la condition initiale) ; influence du protocole | Numérique pour `g_ign` et les protocoles | — | `g_ign ≃ 0.0556` et la hiérarchie `g_c < g_ign < g_H` sont des observations numériques |
| Appropriation par les bassins, `def:D-appropriation`, et durée minimale `T*` (définitions relationnelles par les trajectoires, ω-limites de Mathlib, `T* ∈ ℝ≥0∞` avec `T* = +∞` si aucune durée ne convient) ; la notion d'attracteur reste une hypothèse (D9) | Certifié (définitions) | `Appropriation.lean` | `IsExposure`, `HasAutonomousOmega`, `IsAppropriated`, `minExposure`, `minExposure_eq_top`, `minExposure_le`, `minExposure_lt_top_iff`, `not_appropriated_of_transient` |
| Trajectoire de charge, système linéaire non autonome, prédicteur `T*_lin`, comparaison avec la dynamique complète ; « prolonger l'exposition ne suffit pas toujours » | Numérique (`[PROP-NUM]`) | — | construction approchée, statut numérique selon le manuscrit |
| Réductions exactes sous couplage mutuel (modèle à deux copies couplées par la trace, défini ici) : sous-espaces aligné `z_B = z_A` et antipodal `z_B = -z_A` (état complet) invariants, réduits exactement au système scalaire avec `α_eff = α ± g` ; `α_eff < 0` admis (D8a) | Certifié | `MutualCoupling.lean` | `coupledField`, `coupledField_aligned`, `coupledField_antipodal`, `mem_aligned_of_isTrajectoryOn`, `mem_antipodal_of_isTrajectoryOn`, `isTrajectoryOn_aligned`, `isTrajectoryOn_antipodal` |
| Seuil de compétition : le minimum `ζ_min(k)` n'existe pas toujours (pour `k = 0`, `Ψ_0 > 1` et l'infimum `1` n'est pas atteint). Avec `ζ_inf(k) = inf_{x>0} Ψ_k`, `ζ > ζ_inf` ⇒ amplitude active, `ζ < ζ_inf` ⇒ aucune, `ζ_inf < 1` ⇒ infimum atteint, donc pour `ζ < 1`, existence ⇔ `ζ ≥ ζ_inf(k)` ; `g_comp` numérique `[PROP-NUM]` (D8b) | Certifié, corrigé (infimum au lieu du minimum) ; Numérique pour `g_comp` | `CompetitionThreshold.lean` | `psiComp`, `zetaInf`, `amplitude_eq_iff_psiComp`, `exists_amplitude_of_zetaInf_lt`, `not_exists_amplitude_of_lt_zetaInf`, `exists_psiComp_eq_zetaInf`, `exists_amplitude_iff`, `psiComp_zero_k_gt_one` |

**Écarts et corrections signalés.**
- **Seuil de compétition (D8b).** Le manuscrit écrit `min_{x>0}`, alors que ce minimum n'existe
  pas toujours. La formalisation utilise l'infimum `ζ_inf(k)` et démontre l'équivalence attendue
  dans le régime `ζ < 1`.
  - *Actualisation (1er décembre 2026)* : ce constat historique est relatif à la copie `tex/`.
  - Le manuscrit harmonisé emploie désormais `ζ_inf(k)` et l'énoncé d'existence de la
    formalisation (IWS, harmonisation G0.7, lot L5, commit `02edfd9`).
- **Terme quadratique (D10).** La copie `tex/` présente comme approchée l'annulation des
  contributions au numérateur de `c₂` (« They almost cancel »). `quad_cancel` établit que les
  termes en `m''` s'annulent exactement, d'où la forme close `c₂ = -ζc₁²/(3m₁A)` (`c2_eq_closed`).
  - *Actualisation (1er décembre 2026)* : le manuscrit harmonisé intègre cette annulation exacte et
    la forme close (IWS, G0.8, lot A15, commit `3bb8103`).
  - La valeur `0.3220` reste `[PROP-NUM]`.
- « Transcritique » s'entend au sens de la structure locale des équilibres et de l'échange de
  stabilité linéarisée, sans variété centrale ni forme normale.
- Condition de Hopf : énoncé spectral uniquement (`hopf_spectral_condition`).

**Hypothèses et limites.**
- Les hypothèses figurent dans chaque ligne.
- Seule la condition spectrale de Hopf est formalisée.
- La notion d'attracteur reste une hypothèse (D9).

**Audit.**
- Au tag `annex-d-certified-v4.36.0`, l'audit global compte 905 théorèmes (annotation du tag).
  La part de D est de 128 théorèmes ; `tanhc`, la condition spectrale de Hopf et les restes de
  Taylor en grand O sont compris (§ 6).
- L'audit ciblé des théorèmes principaux de D figure dans
  [`audits/AuditAxioms-lean-4.36.0.txt`](audits/AuditAxioms-lean-4.36.0.txt).
- Aucun décompte exhaustif par déclaration écrite n'existe pour D.

**Documentation associée.** Pas de dossier propre.

### 5.6 Annexe E — interfaces réduites R1 et R2

**Objet.** Calculs des deux premières interfaces du Livre II : R1, perméabilité dynamique
(solution exacte, couplage effectif, transport du seuil, fenêtre initiale) ; R2, quanta aux
événements Kairos (premier passage, seuil `g_K`, application de retour, cycle de l'interface,
trace moyenne, monodromie et stabilité de Floquet linéaire du repos périodique réduit).

**Statut et périmètre.** Certifiée (E4) et close. Systèmes concrets **réduits**, sous les
hypothèses exactes consignées dans la correspondance.
- Aucune correction nécessaire : aucun énoncé de l'annexe E ne s'est révélé faux.
- Existence du cycle de l'interface pour `g > g_K`, **sans** unicité ni attractivité démontrées ;
  l'éventuelle multiplicité des cycles n'est pas exclue par les résultats démontrés.
- Stabilité de Floquet **linéaire** du repos périodique réduit, **pour un cycle donné**.

**Références de certification.**
- Tag `annex-e-reduced-interfaces-certified-v4.36.0` (objet `2dbc963`), commit `d367c74` ;
  commit de clôture `781ee93`.
- Source : `Volume_I/Annexes/IWS_ANNEXE_E.tex` au tag `iws-notations-v1.0` du dépôt IWS.

**Correspondance** (condensée ; 27 entrées et 346 déclarations dans le
[dossier E4](docs/AnnexE/E4_correspondance.md)). Les modules sont dans `IWS/AnnexE/`, sauf
mention contraire.

| Section ou résultat du manuscrit | Statut | Module Lean | Déclarations principales |
|---|---|---|---|
| `annexe-r1-modele`, `annexe-r1-solution` : modèle R1, solution exacte, convergence, invariance de `[0, 1]` | Certifié ; Enrichissement (existence et unicité explicitées) | `Permeability.lean`, `R1Coupled.lean` | `R1Params.Hyp`, `qSol`, `isSolution_qSol`, `eqOn_qSol_of_isSolution`, `tendsto_of_isSolution`, `qSol_mem_Icc`, `coupledField` |
| `annexe-r1-couplage-effectif` : `g_eff^∞`, plafond strict | Certifié | `Permeability.lean` | `gEffInf_eq`, `strictMonoOn_gEffInf`, `gEffInf_lt_cap`, `tendsto_gEffInf_cap` |
| `prop:E-transport-seuil-R1` : transport quasi-statique du seuil, inaccessibilité stricte | Certifié, précisé (PR-E-qs) ; Certifié, hyp. explicite (`0 < g⋆⁰ < ρ/(ηw)`) | `Permeability.lean` | `gEffInf_transported`, `gEffInf_eq_iff_eq_transported`, `gEffInf_lt_iff_lt_transported`, `gEffInf_lt_of_cap_le`, `inaccessible_limit_case` |
| `annexe-r1-protection` : protection ; transport dynamique local de `g_c` et transport spectral de Hopf | Certifié (implications) ; Enrichissement (E-E-R1dyn) ; Numérique (valeurs) | `Permeability.lean`, `R1Coupled.lean`, `IWS/Analysis/BlockTriangular.lean` | `protection_resistant`, `locallyExponentiallyStable_coupledRest*`, `unstable_coupledRest*`, `hopf_spectral_coupled_equilibrium` |
| `annexe-r1-fenetre-initiale` : excès initial et son intégrale | Certifié (PD-E-g examinée puis retirée ; E-E-int : certification de la formule du manuscrit, non un enrichissement) ; Numérique (`0,0913`, `0,0863`) | `Permeability.lean` | `excess_eq`, `excess_pos_iff`, `pos_of_qInf_lt`, `excess_pos`, `integral_excess` |
| `annexe-r1-absence-hysteresis` | Certifié, précisé (PR-E-hyst : portée du sous-système `q`) | `Permeability.lean` | `field_eq_zero_iff`, `noHysteresis` |
| `annexe-r2-modele`, `annexe-r2-solution-chi`, `annexe-r2-solution-pression` : modèle R2 au repos, solutions, premier passage | Certifié ; Certifié, précisé (PD-E-Δ : `Δ` peut être absent) | `EventInterface.lean` | `R2Params.Hyp`, `chiSol`, `pSol_of_ne`, `pSol_of_eq`, `IsFirstPassage`, `firstPassage`, `firstPassage_eq_none_iff`, `isFirstPassage_unique` |
| `annexe-r2-gk` : seuil `g_K`, suite d'événements | Certifié, précisé (PD-E-χ) ; Enrichissement (E-E-seq) ; Numérique (`g_K = 0,03608`) | `EventInterface.lean`, `CycleExistence.lean` | `gK`, `pInf_eq_Theta_iff`, `exists_isFirstPassage`, `not_isFirstPassage_of_le_gK`, `exists_eventSequence`, `exists_isCycle_iff` |
| `annexe-r2-retour-chi` : application de retour | Certifié, précisé (PD-E-Δ) | `EventInterface.lean` | `returnMap`, `returnMap_eq_some`, `returnMap_eq_none`, `returnMap_isSome`, `returnMap_mem_Icc` |
| `annexe-r2-cycle-fixe` : cycle de l'interface | Certifié, hyp. explicite (formules conditionnelles à `Δ`) ; Enrichissement (E-E-cyc : existence pour `g > g_K`) ; Obligation ouverte (unicité, attractivité) ; Numérique (attractivité constatée) | `Cycle.lean`, `CycleExistence.lean` | `chiStarMinus`, `chiStarPlus`, `isCycle_iff`, `exists_isCycle`, `exists_isCycle_iff` |
| `annexe-r2-retour-trace` | Certifié ; Enrichissement (convergence des itérés) | `Cycle.lean` | `step_eq`, `dist_step`, `thetaPlus`, `eq_thetaPlus_of_step_eq`, `tendsto_step_iterate` |
| `prop:E-trace-moyenne-R2` | Certifié, hyp. explicite (sous `IsCycle`) ; Enrichissement (E-E-bilan, non-vacuité pour `g > g_K`) | `Cycle.lean`, `CycleExistence.lean` | `trace_mean_R2`, `mean_eq`, `balance`, `exists_trace_mean` |
| `annexe-r2-dynamique-lineaire` : matrice fondamentale, monodromie, Floquet, multiplicateurs critiques | Certifié, hyp. explicite (cycle donné) ; Certifié, précisé (PD-E-tri, PR-E-gF) ; Enrichissement (E-E-det, E-E-det-exact) ; Partiel (définition de `g_F` : aucun franchissement en `g`) | `Monodromy.lean`, `IWS/Analysis/LinearImpulsive.lean`, `IWS/Analysis/Schur2.lean` | `fundamental`, `det_fundamental`, `monodromy`, `segment`, `isSchur_iff_jury`, `isSchur_monodromy_iff`, `exists_decay`, `exists_unbounded`, `det_monodromy_exact`, `exists_pm_one_of_critical` |
| `annexe-r2-portee-monodromie` : réduction `(x, v)` à horaire fixé | Certifié, hyp. explicite (hypothèse de modèle) ; Hors périmètre (saltation du noyau complet) | `Monodromy.lean` | `field_eq_linBlock`, `field_rest`, `jac_rest_block` |
| `annexe-r2-gf` : seuil de Floquet `g_F` | Numérique (`g_F = 0,0763`) ; seul le prédicat `IsSchur` est formalisé | `Monodromy.lean` | `IsSchur (mono …)` |
| `annexe-r2-quasi-statique` (entrée 22) | Hors périmètre (arbitré) : `θ_ign = τ_ign/√2` est un changement de variable **exact**, porté par la paramétrisation (`c = √2`) ; son usage dans l'approximation quasi-statique de `g_F` n'est pas formalisé | — | aucune déclaration |
| `annexe-interfaces-comparaison` : débit d'écriture | Certifié (définition) ; Hors périmètre (interprétation) | `Cycle.lean` | `writeRate`, `mean_eq_writeRate` |
| `annexe-r1-duree`, `annexe-r2-verification-moyenne`, `annexe-r2-resistance-pulsee`, `annexe-r2-hierarchie` | Numérique (PR-E-hier : chaîne `g_K < g_F < g_app^{R2} < g_H^{R2}` numérique) | — | aucune déclaration |
| `annexe-interfaces-objet`, `annexe-r2-validation-appropriation`, `annexe-interfaces-limites` | Hors périmètre (interprétation, bassins, appropriation) ; seule `0 < w` est formalisée | — | champs `w_pos` de `R1Params.Hyp`, `R2Params.Hyp` |

**Jalons.**

| Jalon | Fichier | Objet |
|---|---|---|
| E1 | `AnnexE/Permeability.lean` | R1 : solution exacte, convergence, couplage effectif, transport quasi-statique du seuil et inaccessibilité stricte, fenêtre initiale, absence d'hystérésis propre |
| E1b | `AnnexE/R1Coupled.lean`, `Analysis/BlockTriangular.lean` | Transport dynamique local de `g_c` (E-E-R1dyn) et transport spectral de Hopf ; spectre des matrices triangulaires par blocs |
| E2a | `AnnexE/EventInterface.lean` | R2 au repos : solutions explicites, premier passage (`Δ` éventuellement absent), `g_K`, temps de séjour, application de retour, suite d'événements (E-E-seq) |
| E2b | `AnnexE/Cycle.lean` | Cycle à période donnée, carte de trace contractante, trace moyenne sous un cycle (`prop:E-trace-moyenne-R2`), bilan |
| E2c | `AnnexE/CycleExistence.lean` | Existence d'un cycle pour `g > g_K` (E-E-cyc), caractérisation exacte de `g_K` |
| E3a.1 | `Analysis/LinearImpulsive.lean` | Matrice fondamentale non autonome, Liouville, composition impulsive |
| E3a.2 | `Analysis/Schur2.lean` | Critère de Schur–Jury en dimension deux, décroissance (Gelfand), instabilité |
| E3b | `AnnexE/Monodromy.lean` | Monodromie du repos périodique réduit, déterminant (E-E-det, E-E-det-exact), Floquet, multiplicateurs critiques |

**Hypothèses et limites.**
- Ni unicité ni attractivité du cycle de l'interface ; l'éventuelle multiplicité des zéros de
  `Ψ_g` n'est pas exclue par les résultats démontrés. L'absence de preuve d'unicité n'est pas
  une preuve de multiplicité.
- Ni stabilité non linéaire, ni noyau hybride complet ni saltation, ni franchissement spectral
  en `g` (existence, unicité, localisation), ni monotonie du rayon spectral, ni appropriation
  effective, ni ordre analytique des quatre seuils.
- La contraction du déterminant n'est pas une preuve de stabilité ; les multiplicateurs
  critiques ne constituent pas un théorème de bifurcation ; l'existence d'un cycle n'est pas sa
  sélection dynamique.
- PR-E-gF : « Pour les paramètres et le domaine de couplage explorés numériquement, un seul
  franchissement du cercle unité a été observé. » Ce constat n'est une preuve ni d'unicité
  globale ni de monotonie.
- Valeurs numériques (`g_K = 0,03608`, `g_F = 0,0763`, …) non formalisées.

**Audit (E4).**
- Script : [`scripts/AuditECertification.lean`](scripts/AuditECertification.lean) ; sortie :
  [`audits/AuditECertification-lean-4.36.0.txt`](audits/AuditECertification-lean-4.36.0.txt).
- 9 modules ; 346 déclarations écrites (285 théorèmes dont 22 privés, 56 définitions,
  5 structures) et 215 constantes engendrées (dont 122 internes), soit 561 constantes ; 4
  `example` de `Schur2` recensés séparément.
- 417 constantes selon le critère des audits ciblés.
- 318 théorèmes attribués à E selon le critère de l'audit global, sans réattribution ;
  contribution nette 318. Trois **premières matérialisations** (`gEffInf.eq_1`,
  `monodromy.congr_simp`, `segment.congr_simp`), sans déplacement (§ 6.1).
- Seuls les trois axiomes admis apparaissent. Aucun `sorryAx`, aucune déclaration `axiom`.
- Aucun module certifié hors de E n'importe E. Réutilisation générique autorisée de
  `ODEExistence` (§ 4).
- Attributions : [`scripts/AuditEEquations.lean`](scripts/AuditEEquations.lean) ; LeanForControl :
  [`scripts/AuditELeanForControl.lean`](scripts/AuditELeanForControl.lean) (§ 6.5) ; comparaisons :
  [`audits/CompareE4-lean-4.36.0.txt`](audits/CompareE4-lean-4.36.0.txt).

**Documentation associée** ([`docs/AnnexE/`](docs/AnnexE)).
- Dossier de certification : [`E4_certification.md`](docs/AnnexE/E4_certification.md).
- Correspondance exhaustive : [`E4_correspondance.md`](docs/AnnexE/E4_correspondance.md).
- Propositions consolidées : [`E4_propositions.md`](docs/AnnexE/E4_propositions.md).
- Clôture : [`E4_cloture.md`](docs/AnnexE/E4_cloture.md).
- Conception : [`E0_conception.md`](docs/AnnexE/E0_conception.md) et
  [`E0_propositions.md`](docs/AnnexE/E0_propositions.md) ; prototype :
  [`prototype/E0Proto.lean.txt`](docs/AnnexE/prototype/E0Proto.lean.txt).
- Rapports d'étape : de [`E1_rapport.md`](docs/AnnexE/E1_rapport.md) à
  [`E3b_rapport.md`](docs/AnnexE/E3b_rapport.md).

### 5.7 Annexe F — protocoles numériques (hors périmètre de la certification Lean)

- **Objet.** Protocoles numériques des Livres I et II (`[PROP-NUM]`, `[NUM]`, `[CTRL]`). Le
  manuscrit précise que l'annexe F ne remplace pas les preuves des annexes précédentes.
- **Statut.** Hors périmètre de la certification Lean. F relève des `[PROP-NUM]` et de la
  validation numérique ; aucune campagne de certification Lean n'est prévue pour elle.
- Aucun module, dossier ni audit ne lui correspond dans ce dépôt. Ses résultats ne sont pas
  certifiés.

### 5.8 Annexe G — cadre abstrait (histoires, observation et quotients)

**Objet.**
- Histoires et action chronologique, classes admissibles, exécutions et lectures.
- Équivalence observationnelle et quotient, congruence de Nerode.
- Monotonie, système inverse, profondeur de séparation, résumés.

**Statut et périmètre.** Certifié (G11a), pour la couche abstraite.

**Références de certification.**
- Tag `annex-g-abstract-certified-v4.36.0`, commit `874fbc1`.
- Source : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0`.

**Correspondance.** Les modules sont dans `IWS/AnnexG/`.

| Section ou résultat du manuscrit | Statut | Module Lean | Déclarations principales |
|---|---|---|---|
| Histoires, action chronologique, `eq:annexe-G-composition` | Certifié | `Histories.lean` | `histMap`, `histMap_mul` |
| Classes admissibles, fermetures, `eq:annexe-G-quotient-gauche`, budgets | Certifié | `Histories.lean` | `IsPrefixClosed`, `IsContinuationClosed`, `contClass`, `budget`, `isPrefixClosed_budget`, `cumulative` |
| Exécutions, `eq:annexe-G-concatenation-executions`, lectures, (O3) | Certifié | `Executions.lean`, `Readouts.lean` | `ExecModel`, `SplitExec`, `terminalResponse`, `pathResponse`, `anchoredResponse`, `IsSuffixCompatible`, `Refines` |
| Équivalence et quotient, `eq:annexe-G-equivalence` | Certifié | `Equivalence.lean` | `globalResponse`, `ObsEquiv`, `obsSetoid`, `ObsQuotient`, `obsMk_eq_iff` |
| `lem:G-transport-prefixe`, cas terminal | Certifié | `PrefixTransport.lean` | `terminalResponse_transport`, `obsEquiv_transport_terminal` |
| `lem:G-transport-prefixe`, cas de chemin (clause d'ancrage) | Certifié, corrigé (S1) | `PrefixTransport.lean` | `AnchoredEquiv`, `anchoredEquiv_iff`, `obsEquiv_transport_path` ; portée : CE1 |
| `prop:G-congruence-nerode`, lecture terminale | Certifié | `Nerode.lean` | `nerode_congruence_terminal` |
| `prop:G-congruence-nerode`, lecture de chemin, équivalence **ordinaire** | **Réfuté** | `Nerode.lean` | réfuté par `CE2.not_congruence` |
| `prop:G-congruence-nerode`, lecture de chemin, équivalence **ancrée** | Certifié, corrigé (S1) | `Nerode.lean` | `nerode_congruence_anchored`, `obsEquiv_of_anchoredEquivAll` |
| Maximalité, caractérisation, coïncidence, projection, classe, stricte (E1 à E6) | Enrichissement | `Nerode.lean` | `le_anchoredEquivAll_of_congruence`, `anchoredEquivAll_univ_iff`, `anchoredEquivAll_eq_iff`, `anchoredToObs`, `classCongruence_*`, `CE2.strict` |
| `prop:G-monotonie-observabilite` et ses deux cas particuliers | Certifié | `Monotonicity.lean` | `obsEquiv_mono`, `obsSetoid_mono`, `obsSetoid_le_iff` |
| Système inverse, `eq:annexe-G-ordre-produit`, `eq:annexe-G-projection-quotients`, limite | Certifié ; Enrichissement | `InverseSystem.lean` | `ObsLevel`, `quotProj`, `levelProj_comp`, `ObsLimit`, `toLimit_eq_iff` |
| `prop:G-c-independance-quotient`, `eq:annexe-G-longueur-separation` | Certifié ; Enrichissement | `SeparationDepth.lean` | `sepDepth`, `sepDepth_eq_top_iff`, `exists_sepDepth_ne`, `exists_budget_quotient_depends` |
| `eq:annexe-G-resume-suffisant`, sens grossier | Certifié ; Enrichissement | `Summaries.lean` | `IsSufficientSummary`, `IsSufficientSummary.mono`, `summaryFactor` |

**Écart scientifique S1.**
- L'énoncé historique de `prop:G-congruence-nerode` pour une lecture de chemin compatible au
  suffixe, avec l'équivalence ordinaire `∼_{𝔐,𝔯}`, est **faux en général** (CE2). Il n'est pas
  présenté comme certifié.
- La correction proposée (équivalence ancrée) est dans
  [`S1_proposition_correction.md`](docs/AnnexG/S1_proposition_correction.md).
- L'ensemble des propositions pour le manuscrit est dans
  [`G11a_propositions_manuscrit.md`](docs/AnnexG/G11a_propositions_manuscrit.md).
- **Aucun manuscrit n'est modifié.**

**Hypothèses et limites.**
- **Hors formalisation** (voir [`G11a_correspondance.md`](docs/AnnexG/G11a_correspondance.md),
  § 15 à 17) :
  - passages interprétatifs : encadré « Lecture effective », limite idéale ;
  - obligations d'instanciation : (O2′), construction concrète de `Exec`, attracteur de
    référence ;
  - quatre signalements documentaires ouverts : COL-RESP-03, R-G0-23, COL-EQ-01, R-G0-17 ;
  - réserves de recherche.
- **Architecture.**
  - Couche dynamique : `Histories`, `Executions`, `Readouts`, `PrefixTransport`, `Nerode`.
  - Couche réponse : `Equivalence`, `Monotonicity`, `InverseSystem`, `SeparationDepth`,
    `Summaries`.
  - Indépendance logique de la couche réponse : § 4.

**Audit (G11a).**
- Script : [`scripts/AuditAnnexG.lean`](scripts/AuditAnnexG.lean) ; sortie :
  [`audits/AuditAnnexG-lean-4.36.0.txt`](audits/AuditAnnexG-lean-4.36.0.txt).
- 242 déclarations source et 111 constantes engendrées, soit 353 constantes.
- 226 théorèmes selon le critère de l'audit global.
- Seuls les trois axiomes admis apparaissent. Aucun `sorryAx`, aucune déclaration `axiom`.
- `Classical.choice` intervient dans 22 déclarations, pour des raisons documentées : bijection sur
  l'image (G3, G9), `ℝ≥0∞` ou double négation (G8).

**Documentation associée** ([`docs/AnnexG/`](docs/AnnexG)).
- Dossier de certification : [`G11a_certification.md`](docs/AnnexG/G11a_certification.md).
- Correspondance exhaustive : [`G11a_correspondance.md`](docs/AnnexG/G11a_correspondance.md).
- Clôture : [`G11a_cloture.md`](docs/AnnexG/G11a_cloture.md).
- Conception : [`G0_conception.md`](docs/AnnexG/G0_conception.md).
- Rapports d'étape : de [`G1_rapport.md`](docs/AnnexG/G1_rapport.md) à
  [`G9_rapport.md`](docs/AnnexG/G9_rapport.md).
- Audit des usages de S1 : [`audit_usages_S1.md`](docs/AnnexG/audit_usages_S1.md).

### 5.9 Annexe G — instanciation scalaire

**Objet.** Instanciation du cadre abstrait de G sur le système réduit forcé de D (G10a, jalons P1a
à P3).

**Statut et périmètre.** Certifiée (G11b), certification concrète.
- Le flot est un semi-flot **algébrique**. Ne sont établies ni la continuité (en l'état initial ou
  conjointe), ni l'inversibilité, ni la dissipation, ni une convergence générale.
- La lecture du bassin est relative à l'ensemble de référence déclaré. La non-vacuité de cet
  ensemble n'est pas établie en général, et il n'est pas qualifié d'attracteur.
- Aucun verdict effectif d'appropriation n'est revendiqué.

**Références de certification.** Tag `annex-g-scalar-instance-certified-v4.36.0`, commit
`89952f0`.

**Correspondance.**
- Les identifiants O1 à O13 sont ceux du **tableau d'obligations** du dossier de faisabilité. Ce
  ne sont **pas** les conditions (O1) à (O4) du manuscrit.
- Hypothèse commune : `0 ≤ λ`.
- Les chemins sont relatifs à `IWS/` ; `ScalarInstance/` désigne `IWS/AnnexG/ScalarInstance/`.

| Section ou résultat du manuscrit | Statut | Module Lean | Déclarations principales |
|---|---|---|---|
| P1a, existence à horizon fini (obligations O5a, O5c) | Certifié | `Analysis/ODEExistence.lean`, `ScalarInstance/Existence.lean` | `exists_isIntegralCurveOn_field`, `existsUnique_isIntegralCurveOn_field` |
| P1b, transitions et exécutions (O2–O4, O7, O8, O11) | Certifié | `ScalarInstance/Transitions.lean`, `ExecutionModel.lean`, `Exposure.lean` | `Episode`, `Phi`, `execModel`, `RunValid`, `isExposure_iff_eq_Phi` |
| P2a, existence globale et cocycle (O5d, O6) | Certifié | `Analysis/ODEGlobal.lean`, `ScalarInstance/GlobalFlow.lean`, `Cocycle.lean` | `existsUnique_isIntegralCurveOn_field_Ici`, `flow_add`, `Phi_act_add` |
| P2b, bassin, (O2′), appropriation (O9b, O9c, O10, O12) | Certifié, hyp. explicite (équilibres autonomes, régime suffisant ; `β ≠ 0` pour le contre-exemple) | `Analysis/OmegaLimitCurve.lean`, `ScalarInstance/Basin.lean` | `basin`, `existsUnique_hasAutonomousOmega`, `basin_Phi_delay`, `readout_Phi_delay_of_equilibrium`, `not_forall_readout_delay_eq`, `isAppropriated_abrupt_iff` |
| P3, variété de repos (O13), illustration de G3 | Certifié, hyp. explicite (aucune pour l'invariance ; `β ≠ 0` pour le flot explicite ; `β > 0` pour la convergence, l'ω-limite et le bassin) | `Analysis/OmegaLimitTendsto.lean`, `ScalarInstance/Rest.lean` | `Phi_mem_restManifold`, `histMap_mapsTo_restManifold`, `Phi_rest`, `hasAutonomousOmega_rest`, `obsEquiv_basin_rest`, `not_obsEquiv_trace_rest` |

**Hypothèses et limites.** Exclus :
- G10b ;
- les protocoles temporels arbitraires ;
- les lectures de Kairos ;
- la caractérisation des attracteurs et des bassins ;
- les réserves de recherche géométrique.

**Audit (G11b).**
- Script : [`scripts/AuditScalarCertification.lean`](scripts/AuditScalarCertification.lean) ;
  sortie :
  [`audits/AuditScalarCertification-lean-4.36.0.txt`](audits/AuditScalarCertification-lean-4.36.0.txt).
- 178 déclarations écrites (dont 3 privées) et 130 constantes engendrées, soit 308 constantes.
- 189 théorèmes selon le critère de l'audit global.
- Seuls les trois axiomes admis apparaissent. Aucun `sorryAx`, aucune déclaration `axiom`.
- Aucun module extérieur n'importe un module de l'instanciation.
- L'inventaire de l'audit abstrait rejoué est identique en contenu à celui de G11a
  ([`CompareAbstractAudit-G11b-lean-4.36.0.txt`](audits/CompareAbstractAudit-G11b-lean-4.36.0.txt)).

**Documentation associée.**
- Dossier de certification : [`G11b_certification.md`](docs/AnnexG/G11b_certification.md).
- Table des obligations : [`G11b_correspondance.md`](docs/AnnexG/G11b_correspondance.md).
- Propositions : [`G11b_propositions.md`](docs/AnnexG/G11b_propositions.md).
- Clôture : [`G11b_cloture.md`](docs/AnnexG/G11b_cloture.md).
- Faisabilité : [`G10a_faisabilite.md`](docs/AnnexG/G10a_faisabilite.md).
- Rapports d'étape : de [`G10a_P1a_rapport.md`](docs/AnnexG/G10a_P1a_rapport.md) à
  [`G10a_P3_rapport.md`](docs/AnnexG/G10a_P3_rapport.md).

### 5.10 Programme H–K — annexes H, I, J et K (couche abstraite)

**Objet.**
- H : réduction au contenu survivant.
- I : état lent aligné.
- J : couture, pli et transitions.
- K : présentations plastique et figée.

**Statut et périmètre.** Certifié (HK5), pour la **couche abstraite** et sous hypothèses
déclarées. Ce n'est pas une vérification du modèle canonique.

**Références de certification.**
- Tag `annex-hijk-abstract-certified-v4.36.0`, commit `7c20e18`.
- Source : annexes H à K au tag `iws-notations-v1.0`.

**Correspondance** (condensée ; statuts du [dossier HK5](docs/HIJK/HK5_correspondance.md)).

| Section ou résultat du manuscrit | Statut | Module Lean | Déclarations principales |
|---|---|---|---|
| `thm:H-contenu-survivant` | Certifié | `IWS/AnnexH/SurvivingContent.lean` | `response_regraine_eq_omegaH`, `exists_responseMap` |
| `cor:H-prediction-prefixe` | Certifié | `IWS/AnnexH/SurvivingContent.lean` | `terminal_prefix_eq_omegaH`, `anchored_prefix_eq_omegaH` |
| `cor:H-equation-seuil` | Certifié, corrigé (CN-H2) | `IWS/AnnexH/Threshold.lean`, `IWS/Analysis/SwitchLocalization.lean` | `prefixed_isSwitch_iff_threshold`, `isSwitch_closedThreshold_iff` |
| `cor:H-compression-sous-critique` | Certifié ; Enrichissement | `IWS/AnnexH/SurvivingContent.lean` | `terminal_compression`, `anchored_compression` |
| `prop:H-extinction-approchee`, superposition linéaire | Hors périmètre (exclu) | — | — |
| `prop:I-etat-lent-aligne` | Certifié | `IWS/AnnexI/Framework.lean` | `response_eq_omegaHat`, `terminal_history_eq_omegaHat` |
| `cor:I-emboitement-resumes` | Certifié | `IWS/AnnexI/Nesting.lean` | `factor_of_section`, `isSufficientSummary_of_inert` |
| `cor:I-localisation-bascules` (a) | Certifié, corrigé (CN-I6a) | `IWS/AnnexI/Switches.lean` | `switch_mem_Sigma`, `historic_switch_mem_frontier` |
| `annexe-I-activite`, `cor:I-factorisation-ablation` | Certifié, corrigé (CN-I-act) ; Certifié | `IWS/AnnexI/Activity.lean` | `isActiveLocalLit_iff`, `not_isActiveGlobal_iff_factor` |
| `prop:J-pli-couture` (1) à (4) | Certifié ; Certifié, corrigé (CN-J4, CD-J2, CD-J6) ; Certifié, précisé (PD-J1, PD-J2) | `IWS/AnnexJ/Cells.lean`, `IWS/AnnexJ/Fold.lean` | `respFront_decomposition`, `respFront_interior_eq`, `no_plateau_of_accessible`, `closure_respFront_pieces_subset_seam` |
| Types C, K, mixte ; `cor:J-axe-type` (J7) ; J8 | Certifié ; Certifié, précisé (PD-J-mixte) | `IWS/AnnexJ/Transitions.lean`, `IWS/AnnexJ/Examples.lean` | `isTypeC_or_isTypeK`, `j7_axis_both_types`, `j8_four_cases` |
| `cor:J-domaine-realisable` | Certifié ; Enrichissement | `IWS/AnnexJ/Relative.lean` | `respFront_restrict_eq_iff` |
| `lem:K-identite-executions` (K3) | **Obligation ouverte** — `ExecCorrespond` est une hypothèse non déchargée (OI-K1) ; K3 n'est pas démontré | `IWS/AnnexK/Presentations.lean` | — |
| `thm:K-equivalence-plasticite` (K4) | **Conditionnel** (PR-K1) | `IWS/AnnexK/Presentations.lean` | `response_eq_of_correspond`, `responseOn_eq_of_correspond` |
| `prop:K-cinquieme-coordonnee` (K6), critère de fermeture | Certifié (PR-K6) | `IWS/AnnexK/Presentations.lean` | `not_factor_fifth`, `factor_fifth_iff` |
| `cor:K-invariance-frontiere` (K7) | Conditionnel ; Certifié, précisé (PD-K7) | `IWS/AnnexK/Presentations.lean` | `frontier_eq_of_correspond`, `relFrontier_eq_of_correspond` |
| `annexe-K-spectre` (K8, spectre minimal des horloges) | Hors périmètre (exclu) | — | — |
| Raccords au modèle canonique (OI-H1 à OI-H4, OI-I1, OI-I2, OI-J1, OI-K1, OI-K2, OI-G) | Obligation ouverte | — | — |

**Jalons.**

| Jalon | Fichiers | Objet |
|---|---|---|
| HK1a | `Analysis/SwitchLocalization.lean`, `RelativeFrontier.lean`, `FactorThroughProj.lean` | Bascules et leur localisation, frontières relatives et niveau zéro, factorisation par une projection |
| HK1b (annexe H) | `AnnexH/Framework.lean`, `SurvivingContent.lean`, `Threshold.lean`, `Toy.lean` | Réduction au contenu survivant, prédiction après préfixe, compression, équation de seuil corrigée (CN-H2) |
| HK2 (annexe I) | `AnnexI/Framework.lean`, `Nesting.lean`, `Switches.lean`, `Activity.lean`, `Toy.lean` | État lent aligné, emboîtement, localisation des bascules (CN-I6a), activité (CN-I-act), ablation |
| HK3a, HK3b (annexe J) | `AnnexJ/Cells.lean`, `Relative.lean`, `Toy.lean`, `Fold.lean`, `Transitions.lean`, `Examples.lean` | Cellules, couture, pli (CN-J4, CD-J2, CD-J6), transitions C/K/mixte, J7, J8 |
| HK4 (annexe K) | `AnnexHIJK/Trace.lean`, `AnnexK/Presentations.lean`, `AnnexK/Toy.lean` | Présentations plastique et figée : K4 **conditionnel** à la correspondance des exécutions, critère de la cinquième coordonnée, K7 ambiant et relatif |

**Hypothèses et limites.**
- K3 (identité dynamique des exécutions) est une **obligation ouverte** : `ExecCorrespond` est
  une hypothèse non déchargée, et OI-K1 et OI-K2 restent ouvertes. Les résultats K4, K7 et le
  corollaire K de L restent **conditionnels** à cette hypothèse.
- R-G0-17 reste ouvert : « Interface observationnelle résolue ; preuve dynamique ouverte ».
- Exclus :
  - G10b et l'instanciation hybride canonique ;
  - L et le volume II ;
  - l'extinction approchée et la superposition linéaire ;
  - le spectre minimal des horloges ;
  - les résultats numériques et les réserves de recherche.

**Audit (HK5).**
- Script : [`scripts/AuditHKCertification.lean`](scripts/AuditHKCertification.lean) ; sortie :
  [`audits/AuditHKCertification-lean-4.36.0.txt`](audits/AuditHKCertification-lean-4.36.0.txt).
- 314 déclarations écrites (aucune privée) et 183 constantes engendrées, soit 497 constantes.
- 436 constantes selon le critère des audits ciblés.
- 300 théorèmes selon le critère de l'audit global.
- Seuls les trois axiomes admis apparaissent. Aucun `sorryAx`, aucune déclaration `axiom`.
- Aucun module antérieur au programme n'importe un module H–K.
- Attribution des lemmes d'équation :
  [`scripts/AuditHKAttribution.lean`](scripts/AuditHKAttribution.lean).

**Documentation associée** ([`docs/HIJK/`](docs/HIJK)).
- Dossier de certification : [`HK5_certification.md`](docs/HIJK/HK5_certification.md).
- Correspondance exhaustive : [`HK5_correspondance.md`](docs/HIJK/HK5_correspondance.md).
- Propositions consolidées : [`HK5_propositions.md`](docs/HIJK/HK5_propositions.md).
- Clôture : [`HK5_cloture.md`](docs/HIJK/HK5_cloture.md).
- Conception : [`HK0_conception.md`](docs/HIJK/HK0_conception.md) ; plan :
  [`plan_demonstration.md`](docs/HIJK/plan_demonstration.md).
- Rapports d'étape : de [`HK1a_rapport.md`](docs/HIJK/HK1a_rapport.md) à
  [`HK4_rapport.md`](docs/HIJK/HK4_rapport.md).
- Clôtures d'étape : de [`HK1_cloture.md`](docs/HIJK/HK1_cloture.md) à
  [`HK4_cloture.md`](docs/HIJK/HK4_cloture.md).

### 5.11 Annexe L — séparabilité ultramétrique (couche abstraite)

**Objet.** Profondeur de séparabilité, inégalité ultramétrique forte, géométrie ultramétrique du
quotient observationnel, filtration par budgets, invariance par conservation des réponses.

**Statut et périmètre.** Certifiée (L4), pour la couche abstraite et sous hypothèses déclarées.

**Références de certification.**
- Tag `annex-l-abstract-certified-v4.36.0`, commit `5238d67`.
- Source : `Volume_I/Annexes/IWS_ANNEXE_L.tex` au tag `iws-notations-v1.0`.

**Correspondance** (condensée ; statuts du [dossier L4](docs/AnnexL/L4_correspondance.md)).

| Section ou résultat du manuscrit | Statut | Module Lean | Déclarations principales |
|---|---|---|---|
| Séparateurs, profondeur `ℓ` | Réutilisé (G8) ; Enrichissement | `IWS/AnnexG/SeparationDepth.lean`, `IWS/AnnexL/Depth.lean` | `sepDepth`, `sepDepth_eq_top_iff` |
| `prop:L-inegalite-ultrametrique` | Certifié (aucune hypothèse sur `c`, `𝔅`, `E`, `𝒴`) | `IWS/AnnexL/Depth.lean` | `min_sepDepth_le` |
| `cor:L-geometrie-ultrametrique` | Certifié ; Enrichissement (toute jauge) | `IWS/AnnexL/Geometry.lean` | `sepDist_le_max`, `quotientEquiv` |
| `cor:L-boules-budgets` | Certifié (sans infimum atteint) ; Enrichissement | `IWS/AnnexL/Depth.lean`, `IWS/AnnexL/Geometry.lean` | `obsEquiv_budgetLT_iff`, `exists_sepDepth_eq_of_nat` |
| `annexe-L-arbre` : dichotomie des boules ; dendrogramme | Certifié ; Hors périmètre (aucun objet arbre) | `IWS/AnnexL/Geometry.lean` | `closedBall_gauge_trichotomy` |
| `annexe-L-monotonie` | Réutilisé ; Certifié | `IWS/AnnexL/Invariance.lean` | `sepDist_mono` |
| `cor:L-invariance-rebapteme` | Certifié ; Certifié, précisé (injection isométrique) | `IWS/AnnexL/Invariance.lean` | `sepDepth_map_eq`, `isometry_inducedMap` |
| Corollaire K (présentations état–loi) | **Conditionnel** (`ExecCorrespond`, `ObsByExec`) | `IWS/AnnexL/Invariance.lean` | `sepDepth_eq_of_correspond` |
| `annexe-L-resumes` | Certifié ; Réutilisé (G7) ; Hors périmètre (identification au quotient de Nerode, relevé N5) | `IWS/AnnexL/Invariance.lean` | `sepDepth_eq_top_of_summary` |
| `annexe-L-exemple` (triplet) | Certifié, précisé (PD-L-ex : reconstitution) ; Témoin | `IWS/AnnexL/Toy.lean` | `dist_triplet` |

**Jalons.**

| Jalon | Fichier | Objet |
|---|---|---|
| L1 | `AnnexL/Depth.lean` | Inégalité forte sans infimum atteint, budgets stricts, seuil de séparation, filtration, cas discret (CN-L-arbre) |
| L2 | `AnnexL/Geometry.lean` | Jauges, pseudo-ultramétrique `φ ∘ ℓ`, quotient métrique ultramétrique, boules = classes, dichotomie des boules, témoin de jauge à saut |
| L3 | `AnnexL/Invariance.lean`, `AnnexL/Toy.lean` | Invariance par conservation des réponses (injection isométrique), corollaire K **conditionnel**, résumés, monotonie, regraduation, critères déclarés ; témoins |

**Hypothèses et limites.**
- Le corollaire K est conditionnel à `ExecCorrespond` et `ObsByExec`. K3, OI-K1, OI-K2 et
  R-G0-17 restent ouverts.
- La géométrie est canonique **relativement aux données déclarées** (PR-L-can) :
  - le quotient dépend de `(𝔅, 𝔯)` ;
  - la profondeur et la filtration dépendent aussi de `c` ;
  - la structure ultramétrique dépend aussi de `φ`.

  Aucune géométrie intrinsèque n'est revendiquée.
- Le triplet de l'exemple est reconstitué (PD-L-ex).
- Ne sont revendiqués ni complétude, ni compacité, ni dimension, ni stratification, ni
  modération. Ne sont revendiquées ni la compatibilité avec les topologies de I et J, ni
  l'identification à un quotient de Nerode (S1, N5).
- Exclus : G10b, l'instanciation hybride canonique, le volume II, la profondeur événementielle,
  les arbres numériques, les réserves de recherche.

**Audit (L4).**
- Script : [`scripts/AuditLCertification.lean`](scripts/AuditLCertification.lean) ; sortie :
  [`audits/AuditLCertification-lean-4.36.0.txt`](audits/AuditLCertification-lean-4.36.0.txt).
- 157 déclarations écrites (aucune privée) et 65 constantes engendrées, soit 222 constantes.
- 189 constantes selon le critère des audits ciblés.
- 150 théorèmes selon le critère de l'audit global.
- Seuls les trois axiomes admis apparaissent. Aucun `sorryAx`, aucune déclaration `axiom`.
- Aucun module de G, de H–K ou des annexes antérieures n'importe L.

**Documentation associée** ([`docs/AnnexL/`](docs/AnnexL)).
- Dossier de certification : [`L4_certification.md`](docs/AnnexL/L4_certification.md).
- Correspondance exhaustive : [`L4_correspondance.md`](docs/AnnexL/L4_correspondance.md).
- Propositions consolidées : [`L4_propositions.md`](docs/AnnexL/L4_propositions.md).
- Clôture : [`L4_cloture.md`](docs/AnnexL/L4_cloture.md).
- Conception : [`L0_conception.md`](docs/AnnexL/L0_conception.md) et
  [`L0_propositions.md`](docs/AnnexL/L0_propositions.md).
- Rapports d'étape : de [`L1_rapport.md`](docs/AnnexL/L1_rapport.md) à
  [`L3_rapport.md`](docs/AnnexL/L3_rapport.md).

## 6. Audit logique et décomptes

### 6.1 État actuel

**Résultat de l'audit global : 2337 théorèmes.**
- Script [`scripts/AuditAxioms.lean`](scripts/AuditAxioms.lean), archive
  [`audits/AuditAxioms-lean-4.36.0.txt`](audits/AuditAxioms-lean-4.36.0.txt).
- Rejoué après build intégral propre (6780 tâches) à la certification E4, le 6 décembre 2026, puis
  aux contrôles de publication du commit certifié `d367c74`.
- Axiomes `{propext, Classical.choice, Quot.sound}` ; aucun `sorryAx`.

Ventilation par programme, dans l'ordre du manuscrit, selon l'attribution actuelle :

| Périmètre | Théorèmes |
|---|---|
| Historique : A, interopérabilité, analyse spectrale, linéarisation et Chetaev, unicité et troncature, C, D | 902 |
| B | 252 |
| E | 318 |
| G, cadre abstrait | 226 |
| G, instanciation scalaire | 189 |
| H–K | 300 |
| L | 150 |
| **Total** | **2337** |

- **Réattributions historiques de B.** Trois lemmes engendrés préexistants, d'énoncé et
  d'axiomes identiques, sont attribués à B depuis B4 :
  - `IWS.F_A_H.eq_1` : de `AnnexC.Homogeneous` vers `AnnexB.Functionals` ;
  - `IWS.jumpNode.congr_simp` : de `Core.Hybrid.WellPosedness` vers `AnnexB.Functionals` ;
  - `IWS.Mmat_apply.eq_1` : de `AnnexC.Reduction` vers `AnnexB.FlowEstimate`.

  Le périmètre historique est ainsi passé de 905 à 902 théorèmes. À B4, 1767 théorèmes étaient
  attribués hors de B et 252 aux modules de B ; la contribution nette de B est de 249 théorèmes
  (2019 − 1770). Voir
  [`audits/CompareB4-lean-4.36.0.txt`](audits/CompareB4-lean-4.36.0.txt).
- **Premières matérialisations de E.** E n'entraîne **aucune** réattribution : les 2019 théorèmes
  antérieurs sont inchangés en contenu et en attribution, et la contribution nette de E est de 318
  (2337 − 2019), égale à son décompte global. Trois lemmes engendrés de
  définitions de E apparaissent pour la première fois dans un autre module E que celui de leur
  définition mère, et n'ont jamais existé ailleurs :
  - `IWS.AnnexE.R1Params.gEffInf.eq_1` : définition dans `Permeability` (E1), première
    matérialisation et attribution dans `R1Coupled` (E1b) ;
  - `LinearImpulsive.monodromy.congr_simp` et `LinearImpulsive.segment.congr_simp` : définitions
    dans `IWS.Analysis.LinearImpulsive` (E3a.1), première matérialisation et attribution dans
    `IWS.AnnexE.Monodromy` (E3b).

  Quatre notions sont distinguées : provenance définitionnelle, première matérialisation,
  attribution technique et contribution globale
  ([`E4_certification.md`](docs/AnnexE/E4_certification.md), § 4 ;
  [`audits/CompareE4-lean-4.36.0.txt`](audits/CompareE4-lean-4.36.0.txt)).
- **Audits ciblés.** Les 25 lignes `#print axioms` de l'archive (théorème final de A,
  extinctions de C, théorèmes principaux de D) sont rejouées à l'identique à chaque
  certification.

### 6.2 Critères de décompte

Les décomptes ne sont comparables qu'à critère égal.

| Critère | Définition | Script |
|---|---|---|
| Déclarations écrites (ou source, pour G11a) | Déclarations présentes dans le texte source, privées comprises | scripts exhaustifs de certification |
| Constantes engendrées | Constantes produites par l'élaboration (lemmes d'équation, `match`, `congr_simp`, etc.) ; certaines sont internes | idem |
| Inventaire exhaustif | Écrites + engendrées : toutes les constantes des modules | idem |
| Critère des audits ciblés | Constantes non internes | idem |
| Critère de l'audit global | Objets `theorem` non internes, lemmes engendrés compris, attribués à leur module | [`scripts/AuditAxioms.lean`](scripts/AuditAxioms.lean) |
| Contribution nette | Variation de l'audit global entre deux certifications successives | — |

Décomptes par certification, dans l'ordre du manuscrit (les cases vides n'ont pas été
publiées) :

| Certification | Écrites | Engendrées | Inventaire exhaustif | Critère ciblé | Critère global | Contribution nette |
|---|---|---|---|---|---|---|
| B4 | 252 | 198 (dont 121 internes) | 450 | 329 | 252 | 249 |
| E4 | 346 (dont 22 privées) | 215 (dont 122 internes) | 561 | 417 | 318 | 318 |
| G11a | 242 (source) | 111 | 353 | | 226 | 226 |
| G11b | 178 (dont 3 privées) | 130 | 308 | | 189 | 189 |
| HK5 | 314 | 183 | 497 | 436 | 300 | 300 |
| L4 | 157 | 65 | 222 | 189 | 150 | 150 |

**Exclusion des constantes internes et privées** (scripts effectifs) :
- *interne* signifie `Name.isInternal` : un composant du nom commence par `_`. Les déclarations
  **privées** (noms `_private.…`) sont donc internes, de même que les auxiliaires engendrés
  `_aux_…`, `_f`, etc. ;
- le critère ciblé retient les constantes non internes des modules du programme ;
- le critère global ([`scripts/AuditAxioms.lean`](scripts/AuditAxioms.lean)) retient les objets
  `theorem` (`thmInfo`) d'un module dont le nom a le préfixe `IWS`, non internes ; les
  déclarations privées en sont exclues ;
- *engendrée* suit le critère `isGenerated` de `scripts/AuditHKCertification.lean` (celui de
  G11b complété de `match_n.splitter`), repris à l'identique par B4 et E4 : constructeurs,
  récurseurs et récurseurs auxiliaires, `noConfusion`, projections, noms `isInternalDetail`,
  dernier composant `ext_iff`, `injEq`, `inj`, `sizeOf_spec`, `ctorIdx`, `noConfusionType`,
  `congr_simp`, `ctorElimType`, `ctorElim` ou commençant par `_`, `ext` d'une structure,
  descripteurs de syntaxe, `match_n.splitter` ; G11a dénombre des déclarations « source » ;
- les décomptes « écrites (dont privées) » et « engendrées (dont internes) » de l'inventaire
  exhaustif comprennent toutes ces constantes.

- A, C et D n'ont pas de décompte exhaustif. Seuls existent leurs totaux à l'audit global (§ 6.3).
- E4 compte en outre 4 `example` (`Schur2`), recensés séparément : ce ne sont pas des
  déclarations.
- Le détail de l'attribution par jalon de l'audit global :
  - B : B1 125, B2 36, B3a 26, B3b 65 ; contribution nette : B1 123, B2 35, B3a 26, B3b 65 ;
  - E : E1 59, E1b 36, E2a 65, E2b 55, E2c 15, E3a.1 33, E3a.2 10, E3b 45 ;
  - H–K : HK1a 25, HK1b 60, HK2 75, HK3a 51, HK3b 57, HK4 32 ;
  - L : L1 30, L2 49, L3 71.

### 6.3 Progression historique de l'audit global

| Étape | Date | Lean | Théorèmes | Source |
|---|---|---|---|---|
| Certification A (tag `annex-a-certified-v4.33.1`) | 26 novembre 2026 | `v4.33.1` | 438 | annotation du tag |
| Certification C (tag `annex-c-certified-v4.36.0`) | 26 novembre 2026 | `v4.36.0` | 777 | annotation du tag |
| Certification D (tag `annex-d-certified-v4.36.0`) | 26 novembre 2026 | `v4.36.0` | 905 | annotation du tag ; archive |
| G11a | 2 décembre 2026 | `v4.36.0` | 1131 | archive (branche `annexe-g/formalisation`, build intégral reproductible) |
| G11b | 4 décembre 2026 | `v4.36.0` | 1320 | archive |
| HK5 | 4 décembre 2026 | `v4.36.0` | 1620 | archive |
| L4 | 5 décembre 2026 | `v4.36.0` | 1770 | archive |
| B1, B2, B3a (jalons) | 5 décembre 2026 | `v4.36.0` | 1893, 1928, 1954 | rapports d'étape de B |
| B4 | 5 décembre 2026 | `v4.36.0` | 2019 | archive |
| E1, E1b, E2a (jalons) | 5 décembre 2026 | `v4.36.0` | 2078, 2114, 2179 | rapports d'étape de E |
| E2b, E2c, E3a.1, E3a.2, E3b (jalons) | 6 décembre 2026 | `v4.36.0` | 2234, 2249, 2282, 2292, 2337 | rapports d'étape de E |
| E4 | 6 décembre 2026 | `v4.36.0` | 2337 | archive |

**Ventilation du total historique de 905** (état D, avant B) :

| Périmètre | Théorèmes |
|---|---|
| A | 438 |
| Interopérabilité | 14 |
| Analyse spectrale | 35 |
| Linéarisation et Chetaev locaux | 12 |
| Unicité et troncature génériques | 2 |
| C, `tanh` compris | 276 |
| D, `tanhc`, condition spectrale de Hopf et restes de Taylor en grand O compris | 128 |
| **Total** | **905** |

*Correction documentaire (1er décembre 2026).*
- Le sous-total de D indiquait 124. Les quatre théorèmes ajoutés au commit `e9fb1a6` n'y avaient
  pas été comptés : `isBigO_tanhc`, `isBigO_pow_succ_of_hasDerivAt`, `marginality_expansion` et
  `isBigO_xRes`.
- Le total de 905 est inchangé.

**Autres repères.**
- Les étapes G11a à E4 ont rejoué l'audit en conservant chaque fois les totaux antérieurs,
  inchangés en contenu.
- Le décompte « 777 » du tag C et les sous-totaux de la ventilation de 905 relèvent du même
  critère global. Ils ne sont pas comparables aux décomptes exhaustifs du § 6.2.

### 6.4 Rejeux, écarts historiques et dépendances autorisées

À chaque certification, tous les scripts d'audit antérieurs sont rejoués et comparés à leurs
archives (`compare_audit_inventory.py`, `compare_abstract_audit.py`, `cmp`). Aux contrôles de
publication de E4 : 35 scripts (18 identiques octet pour octet, 14 identiques en contenu, 3 avec
écarts attendus) et 25 lignes historiques identiques.

Quatre écarts **attendus et validés** subsistent ; aucun n'est un écart de contenu :

| Script | Écart | Origine | Justification |
|---|---|---|---|
| `AuditAxioms` | ligne de synthèse (total courant) | chaque certification | l'archive conserve les totaux successifs ; le rejeu ne produit que le total courant (2337) |
| `AuditHKCertification` | `CIRC` : `[(IWS.AnnexL.Invariance, IWS.AnnexK.Presentations)]` | L4 | la ligne recense les modules **hors H–K qui importent H–K** : c'est L qui importe K, ce qui n'est pas une circularité |
| `AuditScalarCertification` | format de la ligne `CHOICE` | B4 | différence de format seulement ; listes de 177 noms égales |
| `AuditScalarCertification` | `CIRC` : `[(IWS.Analysis.LinearImpulsive, IWS.Analysis.ODEExistence)]` | E3a.1 | réutilisation générique autorisée du fichier `ODEExistence`, ajouté par G10a ; aucune constante `IWS.AnnexG.*`, aucun cycle, aucune dépendance inverse |

**Dépendances génériques autorisées.** Les lignes `CIRC` recensent des imports **entrants** dans
un périmètre audité. Elles ne signalent pas des cycles, que Lean refuse par construction :
- L importe K (corollaire K, conditionnel) ;
- E réutilise `ODEExistence`, outil générique d'`Analysis`. L'isolation stricte de G10a n'est
  donc plus littéralement préservée, mais E n'utilise aucune construction propre à G.

### 6.5 Portée de l'audit

```lean
import IWS
#print axioms IWS.exists_unique_caratheodoryExecution
-- 'IWS.exists_unique_caratheodoryExecution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Ce sont les trois axiomes standard de Lean/mathlib : extensionnalité propositionnelle, choix,
  quotients. Aucun `sorryAx` et aucun axiome propre au projet n'apparaissent.
- Les résultats empruntés (Sherman-Morrison et Carathéodory, dans `IWS/Vendor/`) sont dans la
  clôture transitive du théorème : ils sont donc couverts par cette vérification.
- Une recherche textuelle de `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` et
  `@[extern]` dans `IWS/` ne renvoie rien.

**LeanForControl : deux périmètres d'audit**, archivés séparément et non modifiés :

| Audit | Script | Périmètre | Résultat |
|---|---|---|---|
| Historique (C, D) | [`scripts/AuditLeanForControl.lean`](scripts/AuditLeanForControl.lean) | fermeture de `Stability.Continuous.Linearization` et `Stability.Continuous.LaSalle` | 515 théorèmes ; axiomes admis seulement ; aucun `sorryAx` |
| Complémentaire (E4) | [`scripts/AuditELeanForControl.lean`](scripts/AuditELeanForControl.lean) | constantes LeanForControl effectivement mobilisées par les 9 modules de E, et théorèmes du module nouvellement importé `LinearSystems.Stability.Discrete.Schur` | 25 constantes mobilisées (15 directes), dont 4 dans le nouveau périmètre ; 7 théorèmes non internes du module ; axiomes admis seulement ; aucune déclaration `axiom`, aucun `sorryAx` |

L'audit complémentaire ne constitue pas un audit de toute la théorie discrète de LeanForControl.
Le commit épinglé (`21cb162`) est inchangé.

## 7. Limites scientifiques et obligations ouvertes

Cette section recense les limites sans les traiter. Le détail figure dans les dossiers cités.
L'achèvement des programmes de certification ne vaut **pas** démonstration exhaustive de toutes
les affirmations du manuscrit. Trois catégories sont distinguées.

### 7.1 Corrections et précisions du manuscrit déjà identifiées, en attente d'intégration éditoriale

Ces points sont établis : la version corrigée ou précisée est certifiée. Ce ne sont pas des
obligations mathématiques ouvertes. **Aucun manuscrit n'est modifié** ; leur intégration relève
de la consolidation scientifique et éditoriale du volume I, opération distincte.

| Élément | Nature | Programme | Dossier |
|---|---|---|---|
| S1 (N1 à N5) : congruence de Nerode d'une lecture de chemin, équivalence ancrée ; N5 : identification au quotient de Nerode (`annexe-L-resumes`) | Corrections nécessaires | G, L | [`S1_proposition_correction.md`](docs/AnnexG/S1_proposition_correction.md), [`G11a_propositions_manuscrit.md`](docs/AnnexG/G11a_propositions_manuscrit.md) |
| Précisions et enrichissements de G11b | Précisions, enrichissements | G | [`G11b_propositions.md`](docs/AnnexG/G11b_propositions.md) |
| CN-H2, CN-I6a, CN-I-act, CN-J4, CD-J2, CD-J6, et précisions (PD, PR) | Corrections nécessaires, précisions | H–K | [`HK5_propositions.md`](docs/HIJK/HK5_propositions.md) |
| CN-L-arbre, PD-L-ex, PR-L-can et autres précisions | Correction, précisions | L | [`L4_propositions.md`](docs/AnnexL/L4_propositions.md) |
| CN-B-ZR, CN-B-ζ ; PD-B-ν, PR-B-A, PR-B-trace, PR-B-franch et autres précisions | Corrections nécessaires, précisions | B | [`B4_propositions.md`](docs/AnnexB/B4_propositions.md) |
| PD-E-Δ, PD-E-χ, PD-E-tri, PD-E-𝓜, PR-E-qs, PR-E-hyst, PR-E-gF, PR-E-stab, PR-E-hier (aucune correction nécessaire) | Précisions | E | [`E4_propositions.md`](docs/AnnexE/E4_propositions.md) |

Les deux écarts historiques de D relatifs aux copies `tex/` (infimum `ζ_inf(k)` en D8b, annulation
exacte du terme quadratique en D10) sont **déjà intégrés** au manuscrit harmonisé (§ 5.5).

### 7.2 Obligations ouvertes et signalements documentaires

**Obligations mathématiques ouvertes.**

| Élément | Nature | Programme | Référence |
|---|---|---|---|
| Bornitude dans le régime principal `λ = 2` (`(S)` non satisfaite) | Question ouverte | B | § 5.3 ; [`B4_certification.md`](docs/AnnexB/B4_certification.md) |
| Unicité et attractivité du cycle de l'interface ; stabilité non linéaire du repos périodique ; franchissement spectral en `g` (existence, unicité, localisation) ; monotonie du rayon spectral ; ordre analytique des quatre seuils | Questions ouvertes | E | § 5.6 ; [`E4_propositions.md`](docs/AnnexE/E4_propositions.md), § 6 |
| K3 : identité dynamique des exécutions ; `ExecCorrespond` est une hypothèse non déchargée | Obligation dynamique ouverte (K4, K7 et le corollaire K de L restent conditionnels) | K, et L par le corollaire K | § 5.10 |
| OI-K1, OI-K2 : sémantique hybride ; choix canonique de `ι`, `jp`, `jf` | Obligations ouvertes | K | [`HK5_correspondance.md`](docs/HIJK/HK5_correspondance.md) |
| R-G0-17 : « Interface observationnelle résolue ; preuve dynamique ouverte » | Signalement ouvert de G11a, dont la preuve dynamique reste une obligation ouverte | G, K | [`G11a_correspondance.md`](docs/AnnexG/G11a_correspondance.md), § 15 |

**Obligations d'instanciation.**

| Élément | Nature | Programme | Référence |
|---|---|---|---|
| OI-H1 à OI-H4, OI-I1, OI-I2, OI-J1, OI-G, raccord H–I | Obligations d'instanciation | H, I, J | [`HK5_correspondance.md`](docs/HIJK/HK5_correspondance.md) |
| (O2′), construction concrète de `Exec`, attracteur de référence, convention pré-saut ou post-saut | Obligations reportées aux instanciations | G | [`G11a_correspondance.md`](docs/AnnexG/G11a_correspondance.md), § 16 |
| G10b : instanciation hybride (réseau) de G | Non entreprise | G | [`G0_conception.md`](docs/AnnexG/G0_conception.md) |

**Signalements documentaires ouverts** (ni obligation mathématique ni obligation
d'instanciation).

| Élément | Nature | Programme | Référence |
|---|---|---|---|
| COL-RESP-03, R-G0-23, COL-EQ-01 | Signalements documentaires ouverts | G | [`G11a_correspondance.md`](docs/AnnexG/G11a_correspondance.md), § 15 |

R-G0-17 appartient formellement aux quatre signalements documentaires ouverts de G11a ; il est
classé ci-dessus parmi les obligations mathématiques parce que sa preuve dynamique reste ouverte.

### 7.3 Résultats numériques et questions hors périmètre de certification

**Éléments numériques non certifiés.**
- B : déficits de `(S)` pour `λ = 2` ; simulations bornées.
- C : paysage autonome aux paramètres de référence (racines, spectres) ; décroissance numérique
  des modes transverses.
- D : `g_H = 0.1285`, `ω_H ≃ 0.334`, transversalité de Hopf, premier coefficient de Lyapunov ;
  `g_ign ≃ 0.0556` et la hiérarchie `g_c < g_ign < g_H` ; valeur `0.3220` ; `g_comp` ; prédicteur
  `T*_lin`.
- E : `g_K = 0,03608`, `g_F = 0,0763`, `0,0913`, `0,0863`, tableaux, `T*`, `θ̄` mesuré,
  `g_F^{qs}` ; attractivité constatée du cycle ; un seul franchissement du cercle unité observé
  (PR-E-gF) ; chaîne des seuils (PR-E-hier).
- F : l'ensemble des protocoles numériques, qui relèvent des `[PROP-NUM]` et de la validation
  numérique.

**Hors périmètre.**
- E : noyau hybride complet et saltation ; appropriation effective ; approximation quasi-statique
  de `g_F` (`annexe-r2-quasi-statique`, entrée 22 ; l'identité `θ_ign = τ_ign/√2` est un
  changement de variable exact, non une approximation).
- H–K : extinction approchée et superposition linéaire ; spectre minimal des horloges.
- L : profondeur événementielle, arbres numériques.
- Volume II ; B5.

**Réserves de recherche** (hors périmètre, non formalisées).
- Simplifiabilité à gauche, congruence ordinaire de chemin :
  [`note_recherche_congruence_ordinaire.md`](docs/AnnexG/note_recherche_congruence_ordinaire.md).
- Opérateur de congruence :
  [`note_recherche_operateur_congruence.md`](docs/AnnexG/note_recherche_operateur_congruence.md).
- Réalisabilité des familles cohérentes : [`G7_rapport.md`](docs/AnnexG/G7_rapport.md), § 12.
- Liste complète : [`G11a_correspondance.md`](docs/AnnexG/G11a_correspondance.md), § 17.

### 7.4 Limites propres aux certifications

- A : sémantique hors de l'ensemble `C` (états non `FlowAdmissible`).
- B : bornitude conditionnelle seulement (ni convergence, ni stabilité asymptotique, ni
  attracteur) ; témoin de non-vacuité seulement pour `λ = 0` sans forçage.
- C : stabilité hybride transverse, bassins, états mixtes du réseau complet. Le manuscrit les
  déclare non démontrés.
- D : la transition transcritique est établie sans variété centrale ni forme normale ; condition
  de Hopf spectrale seulement ; la notion d'attracteur reste une hypothèse.
- E : certification de systèmes **réduits** ; cycle donné pour la stabilité de Floquet
  **linéaire**. La contraction du déterminant n'est pas une preuve de stabilité ; les
  multiplicateurs critiques ne constituent pas un théorème de bifurcation ; l'existence d'un
  cycle n'est pas sa sélection dynamique. L'absence de preuve d'unicité n'est pas une preuve de
  multiplicité.
- G, cadre abstrait : l'énoncé historique de `prop:G-congruence-nerode` pour l'équivalence
  ordinaire est réfuté (S1).
- G, instanciation scalaire : semi-flot algébrique ; bassin relatif à un ensemble de référence
  déclaré, non qualifié d'attracteur ; aucun verdict effectif d'appropriation.
- G, H–K et L abstraits : ces certifications ne vérifient pas le modèle canonique.
- L : géométrie canonique seulement relativement aux données déclarées `(𝔅, 𝔯, c, φ)` ; aucune
  géométrie intrinsèque n'est revendiquée.

## 8. Sources, dépendances et traçabilité historique

### 8.1 Copies `tex/` et manuscrit harmonisé

Cette note est documentaire. Elle ne modifie aucun énoncé, aucune définition ni aucune preuve, et
n'étend pas le périmètre certifié.

Quatre références sont à distinguer.

1. **Copies historiques [`tex/`](tex).**
   - Les annexes A à L de `tex/` ont été ajoutées le 23 septembre 2026 (commit `4bebae9`). Elles
     sont l'instantané du manuscrit, en anglais, sur lequel A, C et D ont été formalisées et
     certifiées. Les tableaux de A, C et D (§ 5) renvoient à leurs sections.
   - Ces copies sont conservées telles quelles et ne sont pas synchronisées avec le manuscrit
     actuel : les remplacer romprait la traçabilité de la certification.
   - Elles n'ont pas d'équivalent versionné dans le dépôt IWS, dont l'historique commence le
     27 novembre 2026. Elles diffèrent de son état de référence `g0-baseline` (`c74fa04`).
2. **Référence de la certification historique.** Les résultats certifiés de A, C et D sont ceux du
   commit `e9fb1a6` (tag `annex-d-certified-v4.36.0`).
3. **Manuscrit harmonisé.** Il s'agit du dépôt IWS au tag `iws-notations-v1.0` (`6ec4905`). B, E,
   G, H–K et L s'y réfèrent par labels (`Volume_I/Annexes/IWS_ANNEXE_*.tex`).
4. **Dossiers de correspondance récents.**
   - [`B4_correspondance.md`](docs/AnnexB/B4_correspondance.md) ;
   - [`E4_correspondance.md`](docs/AnnexE/E4_correspondance.md) ;
   - [`G11a_correspondance.md`](docs/AnnexG/G11a_correspondance.md) ;
   - [`G11b_correspondance.md`](docs/AnnexG/G11b_correspondance.md) ;
   - [`HK5_correspondance.md`](docs/HIJK/HK5_correspondance.md) ;
   - [`L4_correspondance.md`](docs/AnnexL/L4_correspondance.md).

**Raccord des tableaux historiques au manuscrit harmonisé.**
- L'harmonisation notationnelle G0 du dépôt IWS (branche `harmonisation/g0`) a établi le tableau
  `notations/lean_crosswalk.csv` (dépôt IWS). Pour chaque objet du manuscrit harmonisé
  (notation, site), il donne :
  - les déclarations Lean correspondantes de ce dépôt ;
  - un statut : établie, conditionnelle, non formalisée, indéterminée ;
  - un écart : aucun, notation seule, différence de portée, divergence scientifique potentielle.
- Ce tableau a été établi à l'état IWS `23acd16`, contre le commit `e9fb1a6`. Sa colonne
  `resolution` signale les écarts résolus depuis dans le manuscrit.
- Pour retrouver un site du manuscrit harmonisé, se reporter à ce tableau plutôt qu'aux numéros
  de ligne des copies `tex/`.

**Actualisation du raccord (G0.9, 1er décembre 2026).**
- Le tableau historique est conservé.
- Les sites qu'il cite sont recalculés dans le manuscrit harmonisé courant par
  `audits/G0/G0_09_controls/lean_sites_check.py` (dépôt IWS ; sortie `lean_sites_final.csv`). Les
  labels cités y sont tous présents, et les plages de lignes y sont reportées.
- Ces actualisations documentaires ont été faites sur les branches `g0.8-d/documentation` et
  `g0.9/documentation`, sans modifier le tag de certification.
- Leurs commits (`5aac567`, `ed3c5bd`) sont depuis intégrés à `main`, comme ancêtres de la
  formalisation de G. Les branches n'existent plus.

### 8.2 Dépendances de la chaîne de compilation

Voir § 2 : toolchain, mathlib, LeanForControl, `doc-gen4`, `checkdecls`. Le manifeste
[`lake-manifest.json`](lake-manifest.json) fige l'ensemble des révisions transitives.

### 8.3 Sources externes

Ce dépôt vendore (copie dans son propre arbre) deux morceaux de mathématiques formalisées qui ne
sont pas, ou pas encore, dans mathlib, plutôt que de les redémontrer de zéro. Chacun des fichiers
concernés porte son propre en-tête de provenance ; ce qui suit en est le résumé.

#### Sherman-Morrison (`IWS/Vendor/ShermanMorrison.lean`)

Preuve formelle du théorème de Sherman-Morrison (inversion d'une matrice sous perturbation de
rang 1). Elle sert aux résultats de régularité du préconditionneur `M(τ)` (annexe A,
« Régularité et dérivée de M »).

- Auteur : Michael J. Kane (`michael.kane@r-project.org`, ORCID 0000-0003-1899-6662)
- Co-auteur : Daniel Zelterman (`daniel.zelterman@yale.edu`, ORCID 0000-0003-0711-8688)
- Co-auteur : Aristotle (Harmonic) (`aristotle-harmonic@harmonic.fun`) — assistant de preuve IA
- Version Lean d'origine : `leanprover/lean4:v4.24.0`
- Mathlib d'origine (commit) : `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`
- Project UUID d'origine : `72000105-cc0a-45d1-a3d9-9c2c76ac72d6`

#### Carathéodory (`IWS/Vendor/Caratheodory.lean`, `IWS/Vendor/Caratheodory/Picard.lean`, `IWS/Vendor/Caratheodory/Global.lean`)

Théorie de l'existence-unicité pour les EDO de Carathéodory, c'est-à-dire mesurables en `t` et
pas nécessairement continues. Elle est absente de mathlib, qui ne fournit que Picard-Lindelöf
classique, continu en `t`.

Elle sert de brique de base pour l'existence-unicité *locale* de la trajectoire hybride (annexe A,
« Existence et unicité locale »). L'adaptation restreinte en boule est achevée dans
`IWS/Core/CaratheodoryPicardLindelof.lean`. Elle combine ce matériel avec le motif de restriction
en boule de `IsPicardLindelof` de mathlib :
- opérateur de Picard `next` ;
- contraction d'un itéré ;
- point fixe unique et existence-unicité locale (`exists_eq_forall_mem_Icc_eq_caratheodoryPicard`,
  `eqOn_of_isCaratheodorySolutionOn`).

Provenance :
- Dépôt source : [`mcdoll/DynamicalSystems`](https://github.com/mcdoll/DynamicalSystems)
- Branche : `AdoHaha/DynamicalSystems:feat/caratheodory`
- Pull request : #69, « feat(Analysis/ODE/Caratheodory) », ouverte le 12 septembre 2026 par
  AdoHaha — **non mergée** au moment du vendoring (22 septembre 2026)
- Auteurs : Moritz Doll, Igor Zubrycki
- Licence : Apache 2.0 (en-têtes de copyright d'origine conservés dans chaque fichier)
- Mathlib d'origine (pin du fork) : `v4.35.0-rc2` (ce dépôt pin `v4.36.0`, voir
  `lakefile.toml` / `lean-toolchain`)
- Article associé : Moritz Doll, Iman Shames, *Foundations of Machine-Checked Control Theory
  in Lean*, arXiv:2607.19727 (2026)

Références mathématiques citées dans les fichiers eux-mêmes :

- Dalibor Pražák (2024), *Carathéodory theory of ODEs*, notes de cours, Charles University.
- Donal O'Regan (1997), *Existence Theory for Nonlinear Ordinary Differential Equations*,
  Mathematics and Its Applications 398, Kluwer Academic Publishers / Springer.
- Paulo M. de Carvalho-Neto, Cícero L. Frota, Pedro G. P. Torelli (2025),
  *A general version of Carathéodory's existence and uniqueness theorem*,
  arXiv:2505.24516 [math.CA].
- Filip Rindler (2018), *Calculus of Variations*, Universitext, Springer (Lemme 2.4).

#### LeanForControl (dépendance externe épinglée, non vendorée)

Théorie de la stabilité des systèmes continus : méthode indirecte de Lyapunov (linéarisation),
Chetaev, LaSalle, équations de Lyapunov matricielles, stabilité de Schur des systèmes discrets.
Elle sert aux annexes C et D, pour la stabilité des équilibres des systèmes réduits, et à
l'annexe E, pour le prédicat `IsSchur` de la stabilité de Floquet. Elle est requise et épinglée dans
`lakefile.toml` ; elle n'est pas copiée dans ce dépôt.

- Dépôt : [`AnandGokhale/LeanForControl`](https://github.com/AnandGokhale/LeanForControl)
- Commit épinglé : `21cb162342b7b93780136e7950fda6853886d39e` (25 novembre 2026)
- Licence : Apache 2.0
- Toolchain amont : `leanprover/lean4:v4.36.0`, mathlib `v4.36.0` (`fc4f59e`), la même que ce dépôt
- Contrainte de `lakefile.toml` : `mathlib` doit être requise **en dernier**, pour que les
  dépendances partagées avec LeanArchitect restent aux versions du cache mathlib.
- Audit ([`scripts/AuditLeanForControl.lean`](scripts/AuditLeanForControl.lean)) : 515 théorèmes
  dans la fermeture de `Stability.Continuous.Linearization` et `Stability.Continuous.LaSalle`,
  axiomes `{propext, Classical.choice, Quot.sound}`, aucun `sorryAx`.
- Audit complémentaire de E4
  ([`scripts/AuditELeanForControl.lean`](scripts/AuditELeanForControl.lean)) : constantes
  mobilisées par E et module `LinearSystems.Stability.Discrete.Schur`, nouvellement importé
  (§ 6.5).

Restrictions connues, traitées dans des modules d'interopérabilité :
- **Régularité globale exigée.** `hurwitz_linearization_locally_exponentially_stable` et
  `unstable_of_exists_complex_eigenvalue_re_pos` exigent `ContDiff ℝ 1 f` **globalement**.
  - Le champ réduit d'IWS n'est pas `C¹` en `θ = 0` (terme `γ₁‖θ‖v`), mais il y est
    Fréchet-différentiable.
  - Ces deux restrictions sont levées dans `IWS/Analysis/LocalLinearization.lean` et
    `IWS/Analysis/LocalChetaev.lean`.
  - La branche stable n'y demande que `HasFDerivAt` au point d'équilibre.
  - La branche instable demande `HasFDerivAt` au point, plus la continuité et une constante de
    Lipschitz sur une boule. Le Chetaev sous-jacent est généralisé de la même façon.
- **LaSalle.** `lasalle_invariance_principle` exige `f` globalement lipschitzien. Il ne prouve que
  l'invariance **positive** de l'ensemble ω-limite : l'ensemble `M` doit absorber tous les
  sous-ensembles positivement invariants de `{∇V·f = 0}`.

### 8.4 Refactorisation autorisée : extinction globale pour `ζ < 1` (26 novembre 2026)

Branche `refactor/extinction-zeta-lt-one`. L'hypothèse `ζ ≥ 0` de `tendsto_hv_zero` ne servait
qu'à la borne de coercivité `Vext_lower`, et non au mécanisme d'extinction. La preuve a donc été
réorganisée en trois niveaux, dans `IWS/AnnexC/GlobalExtinction.lean` :

1. **Coercivité** : `Vext_lower` (`ζ ≥ 0`) et `Vext_lower_max` (tout `ζ`, déplacée depuis
   `NetworkExtinction.lean`), complétées par `norm_le_coerciveRadius` et
   `isCompact_OmegaSet_of_coercive`.
2. **Cœur analytique.**
   - Le corps de l'ancienne preuve de `tendsto_hv_zero` devient le lemme privé
     `tendsto_hv_zero_of_coercive`. Il reçoit seulement `𝒱 ≥ ½‖v‖² + κ‖h‖²`, `κ > 0`.
   - Seules les lignes qui bornaient `Ω` changent : `coerciveRadius` remplace `omegaRadius`.
   - L'étape sur `θ` devient le lemme privé `tendsto_zero_of_tendsto_hv_zero`.
3. **Théorèmes publics.**
   - `tendsto_hv_zero` et `tendsto_zero_of_lam_zero` gardent leur signature à l'identique et
     deviennent des corollaires.
   - Les nouveaux théorèmes `tendsto_hv_zero_of_zeta_lt_one`,
     `tendsto_zero_of_lam_zero_of_zeta_lt_one` et `tendsto_zero_of_network_of_zeta_lt_one` ne
     supposent que `ζ < 1`.

**Ce qui reste inchangé.**
- Aucune définition n'est modifiée : ni `fExt`, ni `Vext`, ni `OmegaSet`, ni `omegaRadius`, ni le
  champ.
- Aucune signature existante ne change.
- La machinerie de LaSalle n'est pas dupliquée.

La compilation intégrale est réussie. L'audit ciblé des six théorèmes d'extinction figure dans
[`audits/AuditAxioms-lean-4.36.0.txt`](audits/AuditAxioms-lean-4.36.0.txt).

### 8.5 Migration Lean 4.33.1 → 4.36.0 (26 novembre 2026)

La migration a été faite sur la branche `experiment/leanforcontrol`. Aucun énoncé, aucune
définition et aucune hypothèse n'ont été modifiés. Seules quatre preuves ont été adaptées :

| Fichier | Cause | Adaptation |
|---|---|---|
| `IWS/Vendor/Caratheodory/Picard.lean` (×2) | `Set.Subset.eventuallyLE` n'existe plus | `Filter.EventuallySubset.of_subset` |
| `IWS/Core/VectorFieldBundle.lean` | signature de `measurable_pi_lambda` modifiée | `measurable_pi_iff.mpr` |
| `IWS/Core/NonExplosion/DiniBounds.lean` | dépassement de `whnf` (`tau_eq_variationOfConstants`) | `set_option maxHeartbeats 800000 in` |
| `IWS/Core/NonExplosion/FiniteHorizonExistence.lean` | dépassement de `whnf` (`tau_eq_variationOfConstants_on`) | `set_option maxHeartbeats 800000 in` |

**Dette de performance (non mathématique).**
- Les deux dépassements portent sur le même raisonnement de variation de la constante, dans sa
  version globale puis locale. Cela suggère une cause commune d'élaboration ou de réduction,
  plutôt qu'une difficulté de preuve.
- La validité logique n'est pas en cause, l'audit axiomatique étant inchangé.
- La cause n'a pas encore été identifiée.

La version certifiée précédente (Lean `v4.33.1`) est conservée sous le tag local
`annex-a-certified-v4.33.1`, avec le même résultat d'audit (438 théorèmes).

### 8.6 Historique des dépôts Git

- Branches : seule `main` subsiste, localement et sur le dépôt distant. Les branches de
  développement intégrées ont été supprimées lors de la consolidation documentaire CD0 (close le
  7 décembre 2026), localement et sur le dépôt distant :
  - `annexe-b/b0-conception` à `annexe-b/b4` ;
  - `annexe-l/l0-conception` à `annexe-l/l4` ;
  - `annexe-e/e0-conception` à `annexe-e/e4` ;
  - `documentation/consolidation`, branche de travail de CD0, jamais publiée, supprimée
    localement après intégration à `main` par avance rapide.
- Tags : neuf tags locaux, dont huit publiés (§ 3) ; `annex-a-certified-v4.33.1` reste local et
  non publié. CD0, purement documentaire, ne pose aucun tag.
- Audit global de référence : 2337 théorèmes (§ 6.1).
- Rapport de consolidation : [`docs/CD0/CD0_rapport.md`](docs/CD0/CD0_rapport.md).
- Historique des certifications : messages de commit et dossiers de clôture (`*_cloture.md`) de
  chaque programme.
