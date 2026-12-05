# Annexe L — L4 : rapport de clôture (fusion, contrôles et publication)

- **Date** : 5 décembre 2026.
- **Statut** : **validé** (message « Annexe L — Clôture définitive »). Commité au-dessus du commit
  certifié `5238d67`, sans déplacement du tag `annex-l-abstract-certified-v4.36.0` (objet
  `533db63`). L0 à L4 sont définitivement clos dans leur périmètre abstrait.
- **Autorisation** : message « Annexe L — Validation définitive de L4 et publication ».

## 1. Identifiants

| Objet | Identifiant complet |
|---|---|
| `main` avant fusion (`origin/main`) | `55da2d3277a891046ef4595a7874df990da1acf9` |
| L0, conception | `c9f3b758de2e8e688b23a178a4fec1a9b414cd70` |
| L1 | `c81a86c257afed6395c615c1ada2e33178f552cd` |
| L2 | `0c15cd9abc0255e665f5f2c0909e1cad3803464d` |
| L3 | `5fd479802987c24ac8aa35ab222c52b418b641a3` |
| **L4, commit certifié** | **`5238d67f249e343d53ed4603dcce5db9a327fe31`** |
| `main` après fusion (local = distant) | `5238d67f249e343d53ed4603dcce5db9a327fe31` |
| Objet du tag annoté `annex-l-abstract-certified-v4.36.0` | `533db636f02db3c291ab1d3d8ecf84d2e7939a3b` |
| Cible du tag (`^{commit}`) | `5238d67f249e343d53ed4603dcce5db9a327fe31` |

## 2. Déroulement

1. **Intégration de l'arbitrage.** O-L-can est requalifié en **PR-L-can**, précision de portée
   (`L4_propositions.md` § 5). La formulation proposée pour la révision du manuscrit est
   consignée, sans modification du manuscrit et sans notion formelle de canonicité. Les statuts
   des trois documents L4 passent à « validé ».
2. **Ajouts du § 10** appliqués :
   - `README.md` : paragraphe d'introduction, section « Annexe L ↔ Lean » et note de l'audit
     global ;
   - `audits/AuditAxioms-lean-4.36.0.txt` : section L ajoutée en fin de fichier. Les lignes
     antérieures ne sont pas modifiées (le diff ne contient que des ajouts).
3. **Commit** `5238d67` sur `annexe-l/l4`, sans `lakefile.toml`. Push de `annexe-l/l4`.
4. **Vérifications préalables** :
   - `git fetch --prune --tags` ;
   - `main` = `origin/main` = `55da2d3`, ancêtre de `annexe-l/l4` ;
   - `git diff main..annexe-l/l4` limité à `IWS/AnnexL/`, `IWS.lean`, `docs/AnnexL/`,
     `scripts/AuditL*`, `audits/AuditL*`, `audits/CompareL4*`, `README.md` et
     `audits/AuditAxioms-lean-4.36.0.txt` ;
   - 25 fichiers, 4542 insertions, **aucune suppression**.
5. **Fusion** : `git merge --ff-only annexe-l/l4`, `55da2d3..5238d67`, en avance rapide. Aucun
   rebase, aucun commit de fusion, aucune réécriture.
6. **Contrôles après fusion** sur `main` (§ 3) : conformes. Aucun écart inattendu.
7. **Tag annoté** créé sur `5238d67`, puis `git push origin main
   refs/tags/annex-l-abstract-certified-v4.36.0`. Aucun autre tag n'a été poussé.

## 3. Contrôles après fusion (sur `main` = `5238d67`)

### 3.1 Build

- Suppression complète de `.lake/build`, puis `lake build` : succès, **6750 tâches**, 130 s.
- Aucune erreur. Dans les modules L, seuls les avertissements « module system » apparaissent.
- Jetons interdits dans `IWS/AnnexL/` : aucun.

### 3.2 Audits et comparaisons

Comparaisons normalisées, inventaires comparés constante par constante :

| Audit | Résultat sur `main` |
|---|---|
| `AuditLCertification` | identique à l'archive **octet pour octet**, hors en-tête : 222 = 157 + 65 ; ciblé 189 ; global 150 ; `NEG` vide ; `CIRC` : aucun importateur hors L ; `ATTR` 0, `ATTR-EXT` 0 |
| `AuditL1`, `AuditL2`, `AuditL3` | identiques (33, 68, 88) |
| `AuditAxioms` (global) | **1770** théorèmes ; `[Quot.sound, Classical.choice, propext]` ; aucun `sorryAx` |
| `AuditAnnexG` (G11a), avec `compare_abstract_audit.py` | identique en contenu (353 = 242 + 111 ; couche réponse 141) ; 4 écarts de format F1, F2, historiques et validés |
| `AuditScalarCertification` (G11b) | identique en contenu ; écart de format `CHOICE`, historique et validé |
| `AuditScalarInstance` | identique |
| `AuditHKCertification` (HK5) | 497 lignes `INV` identiques (comparaison triée) ; seul écart : la ligne `CIRC`, évolution attendue du contexte d'importation, validée |
| `AuditHKAttribution`, `AuditHKEquations`, `AuditHK1a` à `AuditHK4` | identiques |
| `AuditLeanForControl` | identique (515 théorèmes) |
| 25 lignes historiques (A, C, D) | identiques, constante par constante |

### 3.3 Dépendances

Deux propriétés sont vérifiées séparément :
- **absence de cycle** : les imports entre modules L forment une chaîne linéaire ;
- **absence de dépendance inverse vers L** : aucun module de G, de H–K ou des annexes
  antérieures n'importe L.

### 3.4 Intégrité

| Élément | Résultat |
|---|---|
| `lean-toolchain`, `lake-manifest.json`, `tex/` | identiques à `55da2d3` |
| Manuscrit (dépôt IWS) | `IWS_ANNEXE_L.tex` identique au tag `iws-notations-v1.0` ; arbre propre |
| Scripts et archives historiques | non modifiés (seul ajout en fin de `AuditAxioms-lean-4.36.0.txt`) |
| `lakefile.toml` | changement local préservé, non commité ; empreinte SHA-1 du diff `6c154e3…` inchangée |
| Tags préexistants | 6 tags locaux, objets et cibles inchangés |

## 4. Références distantes après publication

| Référence | Objet | Cible |
|---|---|---|
| `refs/heads/main` | `5238d67` | — |
| `refs/heads/annexe-l/l0-conception` | `c9f3b75` | — |
| `refs/heads/annexe-l/l1` | `c81a86c` | — |
| `refs/heads/annexe-l/l2` | `0c15cd9` | — |
| `refs/heads/annexe-l/l3` | `5fd4798` | — |
| `refs/heads/annexe-l/l4` | `5238d67` | — |
| `annex-c-certified-v4.36.0` | `487e331` | `a9b7fc1` |
| `annex-d-certified-v4.36.0` | `c6843c8` | `e9fb1a6` |
| `annex-g-abstract-certified-v4.36.0` | `2350c88` | `874fbc1` |
| `annex-g-scalar-instance-certified-v4.36.0` | `07b41e4` | `89952f0` |
| `annex-hijk-abstract-certified-v4.36.0` | `f8f7738` | `7c20e18` |
| **`annex-l-abstract-certified-v4.36.0`** | **`533db63`** | **`5238d67`** |

`annex-a-certified-v4.33.1` reste **local et non publié** (`12f5d25` → `e1dcb10`). Aucun tag n'a
été déplacé. Le tag `iws-notations-v1.0` du dépôt IWS n'a pas été touché. Les branches
`annexe-l/*` sont conservées.

## 5. Décomptes définitifs

| Jalon | Écrites | Ciblé | Global |
|---|---|---|---|
| L1 | 31 | 33 | 30 |
| L2 | 50 | 68 | 49 |
| L3 | 76 | 88 | 71 |
| **L** | **157** (127 théorèmes, 29 définitions, 1 structure) | **189** | **150** |

- 65 constantes engendrées, dont 33 internes ; 222 constantes exhaustivement auditées.
- Audit global IWS : 1770 théorèmes.

## 6. Bilan scientifique

La couche abstraite de L est certifiée sur les interfaces de G et de K, réutilisées sans
modification.

- **Inégalité forte**, sans infimum atteint ni hypothèse sur `c`, `𝔅` ou les sorties.
- **Hiérarchie par budgets stricts** et filtration. Le seuil de séparation est distinct de
  l'histoire séparatrice minimale (**CN-L-arbre**). Le cas discret vaut sous non-vacuité.
- **Pseudo-ultramétrique** pour toute jauge, et **quotient métrique** ultramétrique, relié au
  quotient d'observation de G3 par une équivalence de types.
- **Filtration, distance et topologie sont distinctes.** Le quotient est discret pour la jauge à
  saut seulement ; rien n'est affirmé pour `expNeg`.
- **Invariance conditionnelle par présentation** :
  - forme générique : injection isométrique, surjectivité non établie ;
  - forme K : conditionnelle à `ExecCorrespond` et `ObsByExec` (**PR-L-K**).
- **Dépendance de la hiérarchie envers le coût** (`cAlt`). Les **conditions de regraduation**
  sont exactes. Quatre opérations restent distinctes : jauge, regraduation exacte, coût
  quelconque, capacité observationnelle (**PR-L-c**, **PR-L-mon**).
- **Rôle de la transitivité** : l'inégalité forte vaut pour toute équivalence déclarée, et un
  critère non transitif la viole sur une instance (**PR-L-stoch**).
- **Canonicité relative** (**PR-L-can**). Le quotient est fixé par le budget et la lecture ; la
  profondeur et la filtration aussi par le coût ; la structure ultramétrique aussi par la jauge.
  Aucune géométrie intrinsèque n'est revendiquée.
- **Exemple fondateur** : reconstitué (**PD-L-ex**).

**Non revendiqué** :
- complétude, compacité, dimension, stratification, modération ;
- compatibilité avec les topologies de I et J ;
- identification au quotient de Nerode (S1/N5 préservés) ;
- minimalité dimensionnelle ;
- surjectivité générale.

Cette certification ne valide pas le modèle hybride canonique.

## 7. Fin du programme L

- L0 à L4 sont clos. Aucun L5 n'est engagé.
- **Obligations non déchargées**, maintenues ouvertes : K3, OI-K1, OI-K2, R-G0-17 et les
  obligations d'instanciation.
- S1/N5 et les dossiers de propositions antérieurs (G11a, G11b, HK5, L0) sont préservés.
- Aucun manuscrit n'a été modifié. G10b, le volume II et les réserves de recherche ne sont pas
  engagés.
- La consolidation scientifique et éditoriale du volume I fera l'objet d'un programme distinct.
