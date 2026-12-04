# Programme H–K — HK5 : rapport de clôture de la certification

Date : 4 décembre 2026. Statut : **clôture validée** (message « HK5 — Clôture définitive du
programme H–K »). Ce rapport est commité au-dessus du commit certifié, sans déplacer le tag.

## 1. Identifiants

| Élément | Valeur |
|---|---|
| Commit certifié | `7c20e18` (« Programme H–K, HK5 : certification de la couche abstraite… ») |
| `main` = `origin/main` | `7c20e18` (avance rapide depuis `862883a`) |
| Tag | `annex-hijk-abstract-certified-v4.36.0`, **annoté** (objet `f8f7738`), pointe sur `7c20e18` ; publié |
| Branche de certification | `annexe-hijk/hk5` = `origin/annexe-hijk/hk5` = `7c20e18` |
| Manuscrit | dépôt IWS, tag `iws-notations-v1.0` = `6ec4905`, inchangé |
| Toolchain | `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0` ; `lake-manifest.json` inchangé |

Commits du programme, linéaires au-dessus de `862883a`, sans commit de fusion :

| Jalon | Commit | Branche conservée |
|---|---|---|
| HK0 | `71a8670` | `annexe-hijk/hk0-conception` |
| HK1a | `dd82fb5` | `annexe-hijk/hk1a` |
| HK1b, clôture H | `de11235`, `1126257` | `annexe-hijk/hk1b` |
| HK2, clôture I | `c2f2ea1`, `4828cdb` | `annexe-hijk/hk2` |
| HK3a | `73bb25b` | `annexe-hijk/hk3a` |
| HK3b, clôture J | `a4e581f`, `f4c44c2` | `annexe-hijk/hk3b` |
| HK4, clôture K | `d9f01c5`, `c51301c` | `annexe-hijk/hk4` |
| HK5 | `7c20e18` | `annexe-hijk/hk5` |

## 2. Procédure suivie (§ 10 de `HK5_certification.md`)

1. Commit des fichiers HK5 (17 fichiers, ajouts seulement) sur `annexe-hijk/hk5`, **sans**
   `lakefile.toml`, puis push de la branche.
2. `git fetch --prune --tags` : `main` = `origin/main` = `862883a`, ancêtre de la branche ;
   12 commits, aucun commit de fusion. Diff `main..7c20e18` : 60 fichiers ajoutés, 3 modifiés par
   ajouts seulement (`IWS.lean` +21, `README.md` +40, `audits/AuditAxioms-lean-4.36.0.txt` +14) ;
   `lean-toolchain`, `lake-manifest.json`, `lakefile.toml` et `tex/` identiques à `main`.
3. `git checkout main` puis `git merge --ff-only annexe-hijk/hk5` : avance rapide réussie.
4. Contrôles sur `main` (§ 3) : tous conformes.
5. Tag annoté créé sur `7c20e18` ; push de `main` et de ce seul tag
   (`git push origin main refs/tags/annex-hijk-abstract-certified-v4.36.0`).
6. Vérification des références distantes (§ 5).

Aucun rebase, aucune réécriture d'historique, aucun force-push. La modification locale de
`lakefile.toml` (champ `version`) est restée hors de tout commit, dans l'arbre de travail.

## 3. Contrôles après fusion, sur `main` = `7c20e18`

| Contrôle | Résultat |
|---|---|
| Build intégral propre (suppression de `.lake/build`, `lake build`) | succès, **6740 tâches**, 145 s ; aucune erreur ; dans les 21 modules H–K, seulement les avertissements « module system » |
| `AuditHKCertification` vs archive | **identique en contenu** (497 constantes) |
| `AuditHKAttribution` vs archive | **identique** (9 constantes) |
| `AuditHKEquations` vs archive | **identique** (énoncés, hachages `2907129829`, `918499881`, `4012029044`, axiomes, attributions) |
| Audits ciblés `AuditHK1a` à `AuditHK4` vs archives | **identiques** (28, 99, 130, 64, 71, 44) |
| `AuditAnnexG` (G11a) + `compare_abstract_audit.py` | **identique en contenu** ; les 4 écarts de format connus de l'archive G11a |
| `AuditScalarCertification` (G11b) | **identique en contenu** ; seul écart : mise en forme de la ligne `CHOICE` dans l'archive, listes de 177 noms égales |
| `AuditScalarInstance` (G10a) | **identique** |
| `AuditLeanForControl` | **identique** (515 théorèmes, deux signatures) |
| 25 lignes d'audit ciblé historiques (A, C, D) | **identiques** |
| `AuditAxioms` (global) | **1620** théorèmes ; `[Quot.sound, Classical.choice, propext]` ; aucun `sorryAx` ; `exists_unique_caratheodoryExecution` inchangé |
| Jetons interdits (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial`, `opaque`, `set_option`) dans les 21 fichiers ; `sorry`/`admit` dans tout `IWS/` | aucun |
| Tags existants | inchangés |

Aucun écart inattendu.

## 4. Décomptes définitifs

Unités distinctes, qui ne s'additionnent pas entre elles :

| Unité | Valeur |
|---|---|
| Déclarations écrites | **314** = 233 théorèmes + 78 définitions + 3 inductifs (aucune privée) |
| Constantes engendrées | **183**, dont 61 internes |
| Constantes exhaustivement auditées | **497** |
| Critère ciblé historique (non internes ; attribution effective HK3a 64, HK3b 71) | **436** |
| Critère global (`theorem` non internes) | **300** |
| Audit global IWS | **1620** = 1320 + 300 |

Par jalon (écrites / exhaustif / ciblé / global) : HK1a 26 / 41 / 28 / 25 ; HK1b 60 / 108 / 99 / 60 ;
HK2 77 / 137 / 130 / 75 ; HK3a 57 / 73 / 64 / 51 ; HK3b 61 / 87 / 71 / 57 ; HK4 33 / 51 / 44 / 32.
Attribution scientifique des deux lemmes d'équation de J : HK3a 66, HK3b 69 (écarts réconciliés,
`HK5_certification.md` § 5).

## 5. Références distantes après publication

| Référence | Valeur |
|---|---|
| `refs/heads/main` | `7c20e18` |
| `refs/heads/annexe-hijk/hk0-conception` … `hk5` | `71a8670`, `dd82fb5`, `1126257`, `4828cdb`, `73bb25b`, `f4c44c2`, `c51301c`, `7c20e18` |
| `refs/tags/annex-hijk-abstract-certified-v4.36.0` | objet `f8f7738` → `7c20e18` |
| `annex-c-certified-v4.36.0`, `annex-d-certified-v4.36.0`, `annex-g-abstract-certified-v4.36.0`, `annex-g-scalar-instance-certified-v4.36.0` | inchangés (`a9b7fc1`, `e9fb1a6`, `874fbc1`, `89952f0`) |
| `annex-a-certified-v4.33.1` | local (`e1dcb10`), **non publié** |

## 6. Bilan scientifique

**Certifié** (couche abstraite, hypothèses déclarées) : réduction au contenu survivant, prédiction
après préfixe, compression sans linéarité (H) ; état lent aligné, emboîtement, localisation des
bascules, activité et ablation (I) ; cellules, couture, pli, transitions C/K/mixte, J7, J8 (J) ;
correspondance **conditionnelle** des présentations, critère de la cinquième coordonnée, K7 ambiant
et relatif (K).

**Corrections du manuscrit identifiées** (manuscrit non modifié) : CN-H2, CN-I6a, CN-I-act, CN-J4 ;
CD-J2, CD-J6 ; précisions PD et PR (`HK5_propositions.md`).

**Résultats structurels** : suffisance observationnelle sans autonomie dynamique ; invariance sans
suffisance ; activité globale sans activité locale ; caractérisations exactes des bascules et des
frontières relatives ; couture ≠ frontière observable ; propriété topologique ≠ transition
effective ; condition différentielle ponctuelle suffisante ; limites des comparaisons non fidèles ;
détection d'une information ≠ détermination de son statut ontologique.

**Non déchargé** : K3 (OI-K1), OI-K2, OI-H1 à OI-H4, OI-I1, OI-I2, raccord H–I, OI-J1, J2, OI-G.
**R-G0-17** reste ouvert : « Interface observationnelle résolue ; preuve dynamique ouverte ».
La certification **n'est pas** une vérification du modèle hybride canonique.

## 7. Préservation des certifications antérieures

- Annexes A, C, D, G (abstrait G11a, instance G11b) : modules, scripts, archives et tags
  inchangés ; leurs audits rejoués sur `main` sont identiques en contenu.
- S1, dossiers G11a et G11b, signalements COL-RESP-03, R-G0-23, COL-EQ-01, R-G0-17 : préservés.
- Aucun manuscrit ni aucune copie `tex/` modifiés.

## 8. Fin du programme

HK0 à HK5 et les annexes H, I, J et K sont clos dans leur périmètre abstrait avec ce commit
documentaire. Les dossiers de propositions, les corrections nécessaires, les corrections de
démonstration et les obligations d'instanciation non déchargées sont préservés ; R-G0-17 reste
ouvert. Aucune démonstration ni généralisation supplémentaire n'est engagée. G10b, L,
l'instanciation hybride canonique, le volume II et les réserves de recherche restent hors
périmètre. La consolidation scientifique et éditoriale du volume I relève d'un programme distinct,
soumis à arbitrage préalable.
