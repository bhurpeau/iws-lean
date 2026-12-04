# Annexe G — Rapport de clôture de G11b (certification concrète définitive)

Date : 4 décembre 2026. Statut : **clôture validée** (message « Clôture définitive de G11b »). Ce
rapport est commité **au-dessus** du commit certifié : il ne fait pas partie du contenu tagué, et
le tag `annex-g-scalar-instance-certified-v4.36.0` n'est pas déplacé. Le tag historique de l'annexe A
n'est pas publié dans le cadre de cette opération.

## 1. Identifiants

| Élément | Valeur |
|---|---|
| Commit de clôture de G10a (P3) | `bd13b96`, sur `annexe-g/g10a-palier3` |
| Commit de certification (livrables G11b) | `89952f0e7a2081c245151f8b1e5627713d9e5491` sur `annexe-g/g11b-certification` |
| Commit intégré dans `main` | `89952f0e7a2081c245151f8b1e5627713d9e5491`, fusion **fast-forward** depuis `15587e32a15a577e1961aa7fde5f9cbe1a64c019`, sans commit de fusion |
| Tag | `annex-g-scalar-instance-certified-v4.36.0`, **annoté**, objet `07b41e41ff448f9a8d1304a03a49ac6bd155c913` |
| Commit ciblé par le tag | `89952f0e7a2081c245151f8b1e5627713d9e5491` |
| Vérification distante | `origin/main` = `origin/annexe-g/g11b-certification` = `89952f0` ; `refs/tags/annex-g-scalar-instance-certified-v4.36.0^{}` = `89952f0` |
| Branches de travail | `annexe-g/g10a-faisabilite`, `annexe-g/g10a-palier1`, `-palier2a`, `-palier2b`, `-palier3`, `annexe-g/g11b-certification` : conservées |

Commits intégrés à `main` par la fusion : `00c5fa9` (faisabilité), `715a0ba` (P1a), `b83b627`
(P1b), `6bfc516` (P2a), `e7fbd0a` (P2b), `bd13b96` (P3), `89952f0` (G11b).

## 2. Contrôles avant fusion

- Arbre de travail propre.
- Références distantes actualisées (`git fetch --prune --tags`). `main` = `origin/main` =
  `15587e3`, ancêtre de la branche.
- Diff `15587e3..89952f0` : 30 fichiers, dont 27 ajoutés et 3 modifiés. Les modifications sont
  `IWS.lean` (12 imports ajoutés), `README.md` et `audits/AuditAxioms-lean-4.36.0.txt` (section
  ajoutée, aucune ligne supprimée).
- Tags existants intacts, tag concret absent avant création. `tex/`, toolchain, manifeste, modules
  A, C, D, `Core`, `Interop`, `Vendor` et cadre abstrait de G inchangés.

Aucun rebase, aucune réécriture d'historique, aucun force-push.

## 3. Contrôles après fusion, sur `main` = `89952f0`

| Contrôle | Résultat |
|---|---|
| Build intégral (suppression de `.lake/build`, puis `lake build`) | Succès, 6694 tâches, 2 min 04 s. Dans les modules de G10a, seuls des avertissements « module system » |
| `scripts/AuditScalarCertification.lean` | Inventaire, décomptes, profils, non-circularité et usage de D **identiques** à l'archive : 308 = 178 + 130 |
| `scripts/AuditScalarInstance.lean` | Sortie brute **identique** à l'archive (308 constantes, 204 théorèmes) |
| `scripts/AuditAnnexG.lean` et comparaison normalisée | 353 constantes identiques en contenu à G11a ; mêmes 4 écarts de format ; sortie de comparaison **identique** à l'archive |
| `scripts/AuditAxioms.lean` (global) | 1320 théorèmes = 905 + 226 + 189 ; axiomes `{propext, Classical.choice, Quot.sound}` ; aucun `sorryAx` |
| 25 audits historiques ciblés | Rejoués **à l'identique** |
| `scripts/AuditLeanForControl.lean` | **Identique** (515 théorèmes) |
| Jetons interdits et `set_option` dans `IWS/AnnexG/` et les modules `Analysis` de G10a | Aucun |
| Scripts et sorties d'audit historiques et abstraits | Inchangés (`AuditScalarInstance.lean` est un ajout de G10a) |

Aucun écart inattendu n'a été constaté. Le tag a été créé ensuite.

## 4. Décomptes définitifs (unités distinctes)

| Unité | Valeur |
|---|---|
| Déclarations écrites de G10a | 178, dont 3 privées |
| Constantes engendrées de G10a | 130 |
| Constantes auditées de G10a | 308 |
| Objets `theorem` de G10a | 204, dont 155 écrits et 49 engendrés |
| Théorèmes de G10a, critère de l'audit global | 189 |
| Théorèmes de l'audit global | 1320 |
| Déclarations écrites cumulées G1–G9 et G10a | 420 = 242 + 178 |

## 5. Statut des certifications antérieures

| Tag | Commit | État |
|---|---|---|
| `annex-a-certified-v4.33.1` | `e1dcb10` | Intact ; toujours **non publié** sur le dépôt distant, non poussé |
| `annex-c-certified-v4.36.0` | `a9b7fc1` | Intact, publié |
| `annex-d-certified-v4.36.0` | `e9fb1a6` | Intact, publié |
| `annex-g-abstract-certified-v4.36.0` | `874fbc1` | Intact, publié |
| `iws-notations-v1.0` (dépôt IWS) | `6ec4905` | Intact, non déplacé |

## 6. Bilan scientifique

Hypothèse générale `0 ≤ λ`. Statuts selon `G11b_correspondance.md`.
- **Analyse du système de D** :
  - existence et unicité à horizon fini, puis globales ;
  - semi-flot algébrique et cocycle ;
  - raccord avec les expositions abruptes ;
  - élimination de la vacuité de `HasAutonomousOmega` ;
  - hypothèse `hex` de `not_appropriated_of_transient` satisfaite ;
  - invariance de la variété de repos pour tout `β`.
- **Instanciation de G** :
  - `Episode`, `Phi` et `execModel` : instanciation effective d'`ExecModel` ;
  - lectures terminales et lecture du bassin relative à une référence fixée ;
  - (O2′) du bassin sur `ℝ³` ; (O2′) des lectures d'état sur les équilibres autonomes (régime suffisant) ; contre-exemple général ;
  - raccord avec l'appropriation abrupte, sans verdict effectif.
- **Exemple calculable** : sur la variété de repos, flot explicite (`β ≠ 0`), puis ω-limite `{0}`, bassin de l'origine et équivalence observationnelle à résolution fixée (`β > 0`). Le garde-fou de la lecture de trace l'accompagne.
- **B6** : vérifié au tag `iws-notations-v1.0`. C'est un affaiblissement d'hypothèse de la formalisation historique de D et une extension de la portée de sa démonstration. L'énoncé du manuscrit, déjà général, n'est pas renforcé.
- **Propositions** (`G11b_propositions.md`) : aucune correction nécessaire ; B1 à B7 et C9 à C14 validés dans leur principe.

## 7. Exclusions et questions ouvertes

- **Exclusions** :
  - G10b et l'instanciation hybride complète ;
  - les protocoles temporels arbitraires ;
  - les lectures de chemin liées aux Kairos ;
  - la caractérisation générale des attracteurs et des bassins, y compris hors de la variété de repos ;
  - les verdicts effectifs d'appropriation ;
  - la continuité, l'inversibilité, la dissipation et la convergence générale du flot ;
  - les réserves de recherche géométrique.
- **Ouverts** :
  - la non-vacuité générale des ensembles ω-limites hors de la variété de repos ;
  - les quatre signalements documentaires COL-RESP-03, R-G0-23, COL-EQ-01 et R-G0-17 ;
  - les réserves de recherche de G11a.
- **Conservés** : la correction S1 et les propositions de G11a.
- **Manuscrit** : non modifié. Sa révision scientifique et éditoriale fera l'objet d'une étape
  distincte, après la clôture effective de G11b.

## 8. Bilan définitif du programme G

| Périmètre | Déclarations écrites | Constantes auditées |
|---|---|---|
| G1–G9 (cadre abstrait, G11a) | 242 | 353 |
| G10a (instanciation scalaire, G11b) | 178 | 308 |
| **Programme G** | **420** | **661** |

L'audit global compte 1320 théorèmes. G11a, G10a et G11b sont clos par ce commit documentaire. La
qualification de B6, la classification des constantes engendrées, l'analyse des dépendances
axiomatiques et l'origine des déclarations réutilisées sont validées définitivement. G10b n'est
pas engagé ; aucune nouvelle annexe n'est ouverte ; les réserves de recherche ne sont pas
formalisées ; aucun manuscrit n'est modifié. Les dossiers de propositions G11a et G11b, la
correction S1 et les quatre signalements documentaires ouverts sont préservés. La consolidation
scientifique et éditoriale du manuscrit relève d'un programme distinct, soumis à arbitrage
préalable.
