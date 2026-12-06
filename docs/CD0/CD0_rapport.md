# CD0 — Consolidation documentaire du dépôt Lean : rapport

- **Date** : 7 décembre 2026.
- **Autorisation** : message « IWS-Lean — Clôture de E4 et reprise de CD0 ».
- **Statut** : **validé** (message « IWS-Lean — Validation et clôture définitive de CD0 »), avec
  les derniers ajustements documentaires (§ 8). CD0 est **clos**.
- **Branche de travail** : `documentation/consolidation`, actualisée par avance rapide sur
  `main` = `origin/main` = `781ee93` (clôture de E4) ; le commit documentaire de CD0 y est
  intégré à `main` par avance rapide, puis la branche est supprimée (§ 9).
- **Périmètre** : consolidation documentaire et organisationnelle. Aucun théorème, aucune
  définition, aucune preuve, aucun module Lean, manuscrit, copie `tex/`, script ou archive
  historique, dépendance ni toolchain n'est modifié. Aucune obligation ouverte n'est reprise.

## 1. Livrables

| Livrable | Emplacement | État |
|---|---|---|
| README harmonisé | `README.md` (commit documentaire de CD0) | 1458 lignes ; contenu `563f82b7…` (SHA-1, après ajustements définitifs) |
| Rapport de consolidation | le présent fichier, `docs/CD0/CD0_rapport.md` (commit documentaire de CD0) | — |
| Tableau des incohérences corrigées | § 4 | — |
| Informations manquantes ou non réconciliées | § 5 | — |
| Rapport de nettoyage des branches | § 6 | — |
| Vérifications (liens, chemins, références, tags, décomptes, intégrité) | § 7 | — |

## 2. Empreintes et sauvegardes

**Avant toute opération** (identiques aux empreintes de la clôture E4) :

| Élément | Valeur |
|---|---|
| Branche, `HEAD` | `documentation/consolidation`, `47cdf68` |
| Contenu de `README.md` (refonte CD0) | `f31e9601f69cd20c11fe16f9ae537329f8ae4df3` |
| Diff de `README.md` | `09e0359cb5af3b0eef763f83f0da65f7f6e4e40e` |
| Diff de `lakefile.toml` | `6c154e3c0c811c31e060f020851e90545722af2e` |
| Statut | ` M README.md`, ` M lakefile.toml` |

**Sauvegardes indépendantes de la refonte** (toutes vérifiées à `f31e9601…`) :
1. `CD0_README_proposition.md` dans le répertoire temporaire de session (sauvegarde historique) ;
2. `.git/cd0-sauvegardes/` (durable, hors suivi) : `README_refonte_CD0.md`, `README_refonte.diff`,
   `README_base_47cdf68.md`, `lakefile_local.diff` (`6c154e3c…`), `lakefile_local.toml` ;
3. objet Git `cf44e99` (`git hash-object -w`) ;
4. entrée `stash@{0}` « CD0 : refonte README (sauvegarde avant actualisation sur 781ee93) ».

L'entrée ancienne `stash@{1}` (« WIP on main: e672a11 Def A^tilde ») est étrangère à CD0 et
conservée telle quelle.

## 3. CD0.1 — Actualisation de la base

### 3.1 Différences entre `47cdf68` et `781ee93`

Onze commits de E (`6a313fa` E0 à `781ee93` clôture E4), uniquement des **ajouts** : 50 fichiers,
11 729 insertions, 0 suppression.

| Catégorie | Fichiers |
|---|---|
| Lean | `IWS.lean` (+9 imports) ; `IWS/AnnexE/` (6 modules) ; `IWS/Analysis/BlockTriangular.lean`, `LinearImpulsive.lean`, `Schur2.lean` |
| Scripts | `scripts/AuditE1.lean` à `AuditE3b.lean` (8), `AuditECertification.lean`, `AuditEEquations.lean`, `AuditELeanForControl.lean` |
| Archives | `audits/AuditE1…E3b` (8), `AuditECertification`, `AuditEEquations`, `AuditELeanForControl`, `CompareE4` ; `AuditAxioms-lean-4.36.0.txt` (+19 lignes, section E ajoutée en fin) |
| Documentation | `docs/AnnexE/` : E0 (conception, propositions, prototype), rapports E1 à E3b, E4 (certification, correspondance, propositions, clôture) |
| **README** (seule modification documentaire hors `docs/`) | +48 lignes : paragraphe E de l'introduction, section « Annexe E ↔ Lean », note E dans « Dépendances logiques » |

`lakefile.toml`, `lake-manifest.json`, `lean-toolchain` et `tex/` : aucune différence.

### 3.2 Méthode appliquée

1. Sauvegardes indépendantes (§ 2), vérifiées par empreinte.
2. `git stash push -- README.md` : mise de côté de la seule refonte ; `lakefile.toml` reste
   modifié dans l'arbre.
3. `git merge --ff-only refs/heads/main` : avance rapide `47cdf68..781ee93`, acceptée. La branche
   documentaire est désormais à jour, sans réécriture de `main`, sans reset et sans commit.
4. Diff local de `lakefile.toml` revérifié : `6c154e3c…`, inchangé.
5. La refonte est restaurée depuis la sauvegarde durable (contenu `f31e9601…` vérifié), puis
   complétée (CD0.2). Le stash n'est pas dépilé : il reste une sauvegarde supplémentaire.

### 3.3 Conflits et résolution

Fusion à trois voies de contrôle (`git merge-file` : refonte, base `47cdf68`, `main`), hors de
l'arbre : **2 zones de conflit**.

| Zone | Refonte | `main` (E4) | Résolution |
|---|---|---|---|
| Introduction et périmètre | réécrite (sommaire, tableau des douze annexes, E « non formalisée ») | ancien texte + paragraphe E | structure de la refonte conservée ; E requalifiée dans les §§ 1, 3, 5.6 |
| Audit, dépendances logiques, décomptes | réorganisés en §§ 6 et 8 | section « Annexe E ↔ Lean » + note E (2337) | contenu E intégré au § 5.6 (correspondance, jalons, portée, audit) et au § 6 (2337, ventilation, matérialisations, écarts) |

Aucun contenu de `main` n'est abandonné (contrôle du § 7.1).

## 4. Incohérences corrigées

| # | Lieu | Incohérence | Correction |
|---|---|---|---|
| 1 | Refonte §§ 1, 3, 5.6, 7 | E présentée comme « non formalisée », sans décision de périmètre | E certifiée (E4, tag, commit, dossiers) ; § 5.6 dédié ; limites et questions ouvertes reportées |
| 2 | Refonte §§ 1, 3, 5.6 | F « non formalisée », au même titre qu'une annexe en attente | F hors périmètre de la certification Lean, relevant des `[PROP-NUM]` et de la validation numérique (§ 5.7) |
| 3 | Refonte § 2 | `IWS.lean` importe « 116 modules » | 125 modules ; ligne E4 (6780 tâches) ajoutée au tableau des builds |
| 4 | Refonte § 6.1 | Audit global courant : 2019 | 2337 en tête ; ventilation dans l'ordre du manuscrit ; historique séparé (§ 6.3) |
| 5 | Refonte § 4 | « Aucun module extérieur n'importe un module de l'instanciation scalaire » | Nuancé : le périmètre G11b comprend `ODEExistence`, importé par `LinearImpulsive` depuis E3a.1 (réutilisation générique autorisée, non circulaire) |
| 6 | Refonte §§ 3, 8.1 | Manuscrit harmonisé cité pour « G, H–K, L et B » | B, E, G, H–K, L ; `E4_correspondance.md` ajouté aux dossiers de correspondance |
| 7 | Refonte § 5.1 | Statut « Non formalisé » regroupant approximation, interprétation et exclusion | Renommé « Hors périmètre », catégorie explicite ; huit catégories générales demandées, statuts fins conservés |
| 8 | Refonte § 5.1 | « Certifié, hyp. suppl. » ne couvrait pas les hypothèses implicites du manuscrit (cycle donné, E) | « Certifié, hyp. explicite » ; homonymie « Conditionnel » (E ≠ H–K, L) signalée |
| 9 | Refonte § 5.1 | Table de correspondance des nomenclatures sans E, dans un ordre non scientifique | E ajoutée ; ordre A, B, C, D, E, G, H–K, L |
| 10 | Refonte § 4 | Répertoire `IWS/AnnexB/` listé après L ; `IWS/AnnexE/` absent | Ordre du manuscrit ; E ajoutée ; outils génériques de E décrits |
| 11 | Refonte § 7 | Corrections déjà établies (S1/N5, CN-B-*) mêlées aux obligations ouvertes | Trois catégories : corrections en attente d'intégration éditoriale (§ 7.1), obligations ouvertes (§ 7.2), numérique et hors périmètre (§ 7.3) ; limites par certification (§ 7.4) |
| 12 | Refonte § 7 | « E : aucune formalisation » | Questions ouvertes de E (unicité, attractivité, stabilité non linéaire, franchissement, monotonie, ordre des seuils) ; hors périmètre (saltation, appropriation, entrée 22) |
| 13 | Refonte §§ 6.4, 8.3 | Un seul périmètre d'audit LeanForControl ; usage limité à C et D | Deux périmètres documentés (§ 6.5) ; usage `IsSchur` par E ; archives non modifiées |
| 14 | Refonte § 6 | Écarts `CIRC` et `CHOICE` non documentés dans le README | Tableau des quatre écarts attendus et de leur justification (§ 6.4) ; dépendances génériques autorisées distinguées des circularités |
| 15 | Refonte § 8.6 | « Huit tags locaux, dont sept publiés » ; branches E absentes | Neuf tags locaux, dont huit publiés ; branches E supprimées localement (§ 6 du présent rapport) |
| 16 | Refonte § 6 | Informations de `main` perdues : répartition « 1767 hors de B / 252 à B » et branche `annexe-g/formalisation` de G11a | Rétablies (§§ 6.1, 6.3) |
| 17 | `main` § « Annexe E ↔ Lean » | Section E isolée en fin de correspondances, hors de l'ordre du manuscrit | Intégrée en § 5.6, entre D et F |
| 18 | Introduction | « Chaque annexe est traduite […] et certifiée » : portée générale excessive | Formulation limitée aux résultats et aux périmètres de certification retenus |
| 19 | § 5.3 (B) | « il n'existe rien pour `B > 0` » : absence de résultat présentée comme non-existence | « aucun témoin de non-vacuité pour `B > 0` n'a été établi » |
| 20 | § 5.6 (E) | E-E-int classé « Enrichissement » | Certifié : certification de la formule du manuscrit, non un enrichissement ; identifiant conservé ; seule occurrence dans le README |
| 21 | § 5.10 (K) | K3 présenté « Conditionnel ; Hors périmètre » | « Obligation ouverte — `ExecCorrespond` est une hypothèse non déchargée » ; K4, K7 et le corollaire K de L restent conditionnels |
| 22 | § 6.2 | Critères d'exclusion des constantes internes et privées non explicités | `Name.isInternal` (composant commençant par `_`, dont `_private`), critère global `thmInfo` à préfixe `IWS`, critère `isGenerated` (identique dans les scripts HK5, B4, E4) ; aucun script ni décompte modifié |
| 23 | § 7.2 | Signalements documentaires mêlés aux obligations | Trois groupes : obligations mathématiques, obligations d'instanciation, signalements documentaires ; R-G0-17 classé parmi les obligations (preuve dynamique ouverte), son appartenance aux quatre signalements de G11a étant rappelée |
| 24 | § 8.6 | État transitoire des branches | État définitif après clôture de CD0 |

## 5. Informations manquantes ou historiquement non réconciliées

Ces lacunes sont **signalées**, non comblées : aucune correspondance ni aucun décompte n'est
inventé.

| # | Élément | Situation | Conséquence dans le README |
|---|---|---|---|
| 1 | Décompte exhaustif (écrites, engendrées, ciblé) de A, C, D | jamais produit ; seuls les totaux de l'audit global existent (438 ; 276 ; 128) | mention explicite « aucun décompte exhaustif » ; ventilation historique de 905 conservée |
| 2 | Dossiers de certification de A, C, D | inexistants | les tableaux du README restent la seule correspondance documentée |
| 3 | Tag `v4.36.0` propre à A | inexistant ; le tag `annex-a-certified-v4.33.1` est **local et non publié** | signalé §§ 3, 5.2, 8.5, 8.6 |
| 4 | Critère ciblé de G11a et G11b | non publié par leurs dossiers | cases vides dans le tableau du § 6.2 |
| 5 | « Déclarations écrites » de G11a | le dossier compte des déclarations « source » (242), critère voisin mais non identique | mention « (source) » conservée |
| 6 | Sites des tableaux A, C, D dans le manuscrit harmonisé | renvois aux copies `tex/` ; raccord par `notations/lean_crosswalk.csv` du dépôt IWS, hors de ce dépôt | § 8.1 inchangé |
| 7 | Audits globaux intermédiaires de G et de H–K par jalon | seuls les totaux de certification et l'attribution par jalon (H–K) sont archivés | progression limitée aux valeurs archivées |
| 8 | États E2a, E2b, E2c, E3a.1 | non reconstruits en E4 (sans incidence sur les attributions examinées) | non mentionné dans le README ; documenté dans `E4_certification.md`, § 4.2 |
| 9 | Correspondance ligne à ligne des statuts du README avec les dossiers | le README est condensé ; seule la nomenclature est raccordée | renvoi systématique aux dossiers |

## 6. CD0.3 — Nettoyage des branches

### 6.1 Arbre de travail `iws-lean-e0`

Contrôlé avant retrait : branche `annexe-e/e4` à `781ee93` = `origin/annexe-e/e4`, aucun fichier
modifié ni non suivi, aucun commit non poussé ; `.lake/packages` était un lien symbolique vers
les paquets du dépôt principal. Retiré par `git worktree remove` (sans `--force`). Les paquets du
dépôt principal sont intacts. Il ne reste qu'un arbre : le dépôt principal.

### 6.2 Inventaire et décisions

Critères vérifiés individuellement : dernier commit ancêtre de `main` ; branche distante
identique et ancêtre de `main` ; aucun arbre de travail ; aucune PR (la seule liste de PR du
dépôt comporte quatre PR anciennes, fusionnées, sans rapport).

| Branche | Commit | Ancêtre de `main` | Distante | Arbre | Décision | Motif |
|---|---|---|---|---|---|---|
| `annexe-e/e0-conception` | `6a313fa` | oui | identique, intégrée | non | **supprimée** (locale, `-d`) | intégration complète établie |
| `annexe-e/e1` | `3e9576f` | oui | identique, intégrée | non | **supprimée** | idem |
| `annexe-e/e1b` | `745328d` | oui | identique, intégrée | non | **supprimée** | idem |
| `annexe-e/e2a` | `236ce5d` | oui | identique, intégrée | non | **supprimée** | idem |
| `annexe-e/e2b` | `8d88968` | oui | identique, intégrée | non | **supprimée** | idem |
| `annexe-e/e2c` | `f757f3c` | oui | identique, intégrée | non | **supprimée** | idem |
| `annexe-e/e3a1` | `d5b1969` | oui | identique, intégrée | non | **supprimée** | idem |
| `annexe-e/e3a2` | `e8365ea` | oui | identique, intégrée | non | **supprimée** | idem |
| `annexe-e/e3b` | `3ef303f` | oui | identique, intégrée | non | **supprimée** | idem |
| `annexe-e/e4` | `781ee93` | oui | identique, intégrée | retiré (`iws-lean-e0`) | **supprimée** | idem, après retrait de l'arbre |
| `documentation/consolidation` | `781ee93` | oui | aucune | dépôt principal | conservée pendant CD0, puis **supprimée** après intégration (§ 9) | branche de travail CD0, jamais publiée |
| `main` | `781ee93` | — | `origin/main` | non | **conservée** | branche de référence |

### 6.3 Suppression des branches distantes (autorisée à la validation)

Avant suppression : `git fetch --prune origin` ; contrôle individuel de chaque référence
distante (SHA identique au SHA recensé ci-dessus, ancêtre de `origin/main` = `781ee93`, aucun
commit non intégré) ; aucune PR ouverte. Aucune divergence.

Suppression des **dix** références explicitement nommées, en une seule poussée atomique
(`git push --atomic origin :refs/heads/annexe-e/e0-conception … :refs/heads/annexe-e/e4`), sans
`--force`. Après actualisation, le dépôt distant ne compte plus que `refs/heads/main`
(`781ee93` à cet instant) et les 8 tags publiés, inchangés.

**Tags** : aucun supprimé, aucun déplacé.

## 7. Vérifications

### 7.1 Absence de perte d'information

Comparaison automatique des éléments balisés (code, liens, nombres de 3–4 chiffres) :

| Référence | Code absent | Liens absents | Nombres absents |
|---|---|---|---|
| Refonte CD0 (`f31e9601…`) | 0 | 0 | `116` (remplacé par 125, volontaire) |
| README de `main` (`781ee93`) | 58 formes, toutes présentes autrement (chemins devenus liens ou préfixés, commandes en bloc `bash`) sauf 1 | 0 | `1767` |

Les deux informations réellement absentes (`1767`, branche `annexe-g/formalisation`) sont
rétablies (§ 4, n° 16). Aucun élément historique n'est déporté : le README les conserve tous.

### 7.2 Liens, chemins, ancres

- 165 liens relatifs (après ajustements) : toutes les cibles existent.
- 8 ancres du sommaire : toutes résolues.

### 7.3 Références Lean

- 384 citations (375 noms distincts) dans la quatrième colonne des tableaux de correspondance,
  contrôle rejoué après ajustements : toutes déclarées dans `IWS/`. Exceptions attendues :
  fragments de variantes (`…_Ici`, `…_continuousOn`, `…_of_neg`, `classCongruence_*`), noms de
  module (`ODEExistence`, `IWS.AnnexG.*`), notations (`g_c`, `g_H`, `g_ign`), `IsSchur`
  (LeanForControl), `axiom` et `sorryAx` (contrôles négatifs).
- Section E : les 70 déclarations citées existent dans les modules indiqués.
- Codes de propositions cités au § 7.1 du README : tous présents dans leurs dossiers.

### 7.4 Tags, commits, décomptes

- 9 tags du tableau du § 3 : objet, cible et disponibilité conformes (`annex-a-certified-v4.33.1`
  local, les 8 autres publiés).
- Ventilation de l'audit global : 902 + 252 + 318 + 226 + 189 + 300 + 150 = **2337**.
- Décomptes E (346, 215, 122, 561, 417, 318, 318, 4 `example`), jalons E et totaux intermédiaires
  (2078 à 2337) : conformes aux rapports et au dossier E4.

### 7.5 Intégrité

| Contrôle | Résultat |
|---|---|
| Diff de `lakefile.toml` | `6c154e3c…`, inchangé ; non commité, non indexé |
| `IWS/`, `IWS.lean`, `scripts/`, `audits/`, `tex/`, `docs/` (hors ce rapport), toolchain, manifeste | aucune modification |
| Tags locaux (9) | objets et cibles inchangés depuis la clôture E4 |
| Tags distants (8) | inchangés |
| `main`, `origin/main` | `781ee93`, inchangés |
| Arbres de travail | dépôt principal seulement |

## 8. Arbitrages définitifs

Validés : CD0.1 à CD0.4 ; l'actualisation par avance rapide ; la résolution des deux conflits ;
la structure en huit sections ; l'ordre scientifique des annexes ; l'harmonisation des tableaux ;
la nomenclature générale et ses statuts fins ; la distinction entre hypothèse explicite et
obligation conditionnelle non déchargée ; l'emplacement du présent rapport ; la réconciliation
des décomptes ; les contrôles d'intégrité ; la suppression des dix branches locales de E.

Derniers ajustements appliqués : incohérences n° 18 à 24 (§ 4). Aucune restructuration
supplémentaire du README.

## 9. Commit, intégration et sauvegardes

- Commit documentaire sur `documentation/consolidation`, limité à `README.md` et
  `docs/CD0/CD0_rapport.md`, indexés explicitement ; `lakefile.toml` exclu.
- Intégration à `main` par avance rapide sans extraction
  (`git fetch . refs/heads/documentation/consolidation:refs/heads/main`), puis publication de
  `main`. Ni rebase, ni force, ni commit de fusion ; aucun tag.
- Retour sur `main` sans modification du diff local de `lakefile.toml` ; suppression non forcée
  de `documentation/consolidation`.
- Sauvegardes : `.git/cd0-sauvegardes/` **conservé** ; seul le stash créé pour CD0 est supprimé,
  après vérification de la sauvegarde durable ; le stash historique « Def A^tilde » est
  **préservé**.

Le SHA du commit documentaire et les vérifications postérieures figurent dans le rapport final
de clôture transmis après ce commit.

Non engagés : E5, campagne Lean pour F, obligations ouvertes, volume II, consolidation
scientifique et éditoriale du volume I (programme distinct, soumis à autorisation).
