# Annexe E — E4 : rapport de clôture (fusion, contrôles et publication)

- **Date** : 7 décembre 2026.
- **Autorisation** : message « Annexe E — Validation définitive de E4 et publication ».
- **Objet** : consigner l'intégration de E4 dans `main`, les contrôles de publication, la création
  et la publication du tag, et l'intégrité de CD0.
- **Aucune modification** de fichier Lean de `IWS/`, de module certifié, de script historique, de
  copie `tex/`, de manuscrit, de dépendance, de toolchain ni de `lakefile.toml`.

## 1. Identifiants

| Élément | Valeur |
|---|---|
| Commit certifié (E4) | `d367c74042311a5049a2c3c55e6cd0e2ab1d3958` |
| Parent | `3ef303f` (E3b validé) |
| Base de `main` avant intégration | `47cdf688c7b91820e3cc682d8590603a66ea436b` |
| Tag | `annex-e-reduced-interfaces-certified-v4.36.0`, **annoté** |
| Objet du tag | `2dbc96398c87bbcd70f5b33bf35f33905bbde10e` (type `tag`) |
| Cible effective du tag | `d367c74042311a5049a2c3c55e6cd0e2ab1d3958` (`^{commit}`) |
| Branche de travail | `annexe-e/e4`, poussée ; branches `annexe-e/*` conservées jusqu'à CD0 |
| Manuscrit | dépôt IWS, `HEAD` = `a129eb6`, arbre propre ; tag `iws-notations-v1.0` (objet `72a2054`, cible `6ec4905`) non touché |

## 2. Déroulement

1. **Empreintes CD0 relevées avant toute opération** (§ 5).
2. **Arbitrages intégrés** dans les trois dossiers, le `README.md` et le message du tag :
   reclassement de l'entrée 22 hors périmètre (changement de variable exact distingué de son
   usage dans l'approximation quasi-statique) ; isolation vis-à-vis des constructions
   spécifiques de G avec réutilisation générique autorisée d'`ODEExistence`, l'isolation
   stricte de G10a n'étant pas présentée comme préservée ; multiplicité éventuelle des zéros de
   `Ψ_g` non exclue (et non démontrée) ; nouvelle formulation de PR-E-gF ; distinction entre
   corrections du manuscrit en attente d'intégration éditoriale (S1/N5, CN-B-*) et obligations
   mathématiques ouvertes.
3. **Option A** : ajouts appliqués au `README.md` commité de `main` (dans l'arbre `iws-lean-e0`),
   section E ajoutée en fin de `audits/AuditAxioms-lean-4.36.0.txt` sans modification des lignes
   antérieures (diff : 0 ligne supprimée dans chacun des deux fichiers).
4. **Commit E4** : 12 fichiers (3 scripts nouveaux, 4 archives nouvelles, l'archive globale
   complétée, 3 dossiers, `README.md`) ; contenu vérifié avant commit ; poussé sur `annexe-e/e4`
   (distant = `d367c74`).
5. **Intégration** après `git fetch --prune --tags` :
   - `main` = `origin/main` = `47cdf68` ; `47cdf68` ancêtre de `d367c74` ;
   - `main` extrait dans **aucun** arbre de travail (dépôt principal sur
     `documentation/consolidation`, `iws-lean-e0` sur `annexe-e/e4`) ;
   - `git fetch . refs/heads/annexe-e/e4:refs/heads/main` : avance rapide acceptée, sans
     `--force` ; `main` = `d367c74` vérifié ;
   - l'arbre principal n'a pas quitté `documentation/consolidation`.
6. **Contrôles de publication** dans un arbre détaché créé à partir du SHA exact `d367c74`, hors
   du dépôt principal, paquets liés ; arbre retiré ensuite (§ 3).
7. **Tag** annoté créé sur `d367c74` avec le message validé (§ 11 du dossier), puis publication
   **atomique** : `git push --atomic origin refs/heads/main
   refs/tags/annex-e-reduced-interfaces-certified-v4.36.0` (`47cdf68..d367c74`, nouveau tag). Ni
   `--tags`, ni `--force`.

## 3. Contrôles de publication (arbre détaché sur `d367c74`)

### 3.1 Build

`lake build` complet dans un arbre neuf : succès, **6780 tâches**, 150 s.

### 3.2 Rejeux et comparaisons (35 scripts, 25 lignes historiques)

| Résultat | Scripts | Nombre |
|---|---|---|
| Identiques octet pour octet | `AuditB1`, `AuditB2`, `AuditB3a`, `AuditB3b`, `AuditE1` à `AuditE3b` (8), `AuditHK1a`, `AuditHK1b`, `AuditL1` à `AuditL3`, `AuditLeanForControl` | 18 |
| Identiques en contenu | `AuditAnnexG`, `AuditBCertification`, `AuditBEquations`, `AuditECertification`, `AuditEEquations`, `AuditELeanForControl`, `AuditHK2`, `AuditHK3a`, `AuditHK3b`, `AuditHK4`, `AuditHKAttribution`, `AuditHKEquations`, `AuditLCertification`, `AuditScalarInstance` | 14 |
| Avec écarts attendus | `AuditAxioms`, `AuditHKCertification`, `AuditScalarCertification` | 3 |
| **Total** | | **35** |

- Les trois archives E4 portent un en-tête descriptif et des listes recollées : elles sont
  identiques **en contenu** (comparateur normalisé), et les sorties brutes sont identiques octet
  pour octet à celles du rejeu E4 antérieur au commit.
- **Quatre écarts attendus, vérifiés individuellement** :
  1. `AuditAxioms` : ligne de synthèse (le rejeu produit `2337`, présente désormais dans la
     section E de l'archive ; les lignes cumulées antérieures restent propres à l'archive) ;
  2. `AuditHKCertification` : `CIRC` `[(IWS.AnnexL.Invariance, IWS.AnnexK.Presentations)]` (L4) ;
  3. `AuditScalarCertification` : format de la ligne `CHOICE` (B4) ;
  4. `AuditScalarCertification` : `CIRC` exactement
     `[(IWS.Analysis.LinearImpulsive, IWS.Analysis.ODEExistence)]` (E3a.1).
- Les sorties de ces trois scripts sont identiques octet pour octet à celles du rejeu E4.
- **Aucun écart inattendu.** Aucun contrôle n'a été modifié.
- **25 lignes historiques** (`#print axioms`, A, C, D) : identiques, nom par nom.

### 3.3 Inventaires, axiomes, imports

- Inventaire E : 561 constantes, identique en contenu à l'archive ; 346 écrites, 215 engendrées
  (122 internes), 417 ciblé, 318 global ; profil des 346 déclarations écrites
  `[Classical.choice, Quot.sound, propext]` ; aucune déclaration `axiom`, aucun axiome non
  autorisé, aucun `sorryAx`.
- Audit global : **2337** théorèmes, axiomes `[Quot.sound, Classical.choice, propext]`, aucun
  `sorryAx`.
- Imports : aucun module hors de E n'importe E ; aucun cycle ; aucune dépendance inverse ; seule
  dépendance envers G10a : `LinearImpulsive → ODEExistence`, aucune constante `IWS.AnnexG.*`.
- Attributions : `gEffInf.eq_1`, `monodromy.congr_simp`, `segment.congr_simp` inchangées
  (identité en contenu de `AuditEEquations`).
- LeanForControl : `AuditELeanForControl` identique en contenu ; `AuditLeanForControl`
  identique octet pour octet (515 théorèmes) ; épinglage `21cb162`.
- Jetons interdits dans les 9 modules E : aucun.
- `IWS/`, `IWS.lean`, `tex/`, `lean-toolchain`, `lake-manifest.json`, `lakefile.toml` : aucune
  différence entre `3ef303f` et `d367c74`.
- Arbre détaché retiré ; `git worktree list` : dépôt principal et `iws-lean-e0` seulement.

## 4. Références distantes après publication

| Référence | Valeur |
|---|---|
| `refs/heads/main` (distant) | `d367c74` |
| `main` local | `d367c74` |
| `refs/tags/annex-e-reduced-interfaces-certified-v4.36.0` | `2dbc963` (objet tag) → `d367c74` |
| Tags distants | 8 : B, C, D, E, G abstrait, G scalaire, H–K, L ; seul E est nouveau (comparaison avant/après de `git ls-remote --tags`) |
| Tags locaux antérieurs | 8, objets et cibles inchangés (comparaison avant/après) |
| `annex-a-certified-v4.33.1` | local seulement, **non publié** |

## 5. Intégrité de CD0

Empreintes relevées avant l'opération, puis après la publication (et à nouveau après le commit
de clôture, § 8) :

| Élément | Avant | Après publication |
|---|---|---|
| Branche, `HEAD` de l'arbre principal | `documentation/consolidation`, `47cdf68` | identiques |
| Contenu de `README.md` (SHA-1) | `f31e9601f69cd20c11fe16f9ae537329f8ae4df3` | identique |
| Diff de `README.md` | `09e0359cb5af3b0eef763f83f0da65f7f6e4e40e` | identique |
| Diff de `lakefile.toml` | `6c154e3c0c811c31e060f020851e90545722af2e` | identique |
| Statut de l'arbre | ` M README.md`, ` M lakefile.toml` | identique |
| Sauvegarde de la refonte (`CD0_README_proposition.md`, hors dépôt) | `f31e9601…`, identique au `README.md` | identique |

La refonte CD0 non commitée et sa sauvegarde sont **intégralement préservées**. La branche
`documentation/consolidation` reste à `47cdf68` ; elle n'est pas avancée par l'intégration.

## 6. Décomptes définitifs

| Objet | Nombre |
|---|---|
| Modules | 9 |
| Déclarations écrites | 346 : 285 théorèmes (22 privés), 56 définitions, 5 structures |
| Constantes engendrées | 215, dont 122 internes |
| Constantes exhaustivement auditées | 561 |
| Critère ciblé | 417 |
| Critère global | 318 |
| Contribution nette | 318 (aucune réattribution ; 3 premières matérialisations) |
| Audit global IWS | 2337 |
| `example` | 4, recensés séparément |

## 7. Obligations scientifiques préservées

- **Annexe E** : unicité du cycle de l'interface (l'éventuelle multiplicité n'est pas exclue
  par les résultats démontrés) et attractivité ; stabilité non linéaire ; noyau hybride complet
  et saltation ; existence, unicité et localisation d'un franchissement spectral en `g` ;
  monotonie du rayon spectral ; appropriation effective ; ordre analytique des quatre seuils ;
  résultats numériques. Entrée `annexe-r2-quasi-statique` hors périmètre.
- **Distinctions** : la contraction du déterminant n'est pas une preuve de stabilité ; les
  multiplicateurs critiques ne sont pas un théorème de bifurcation ; l'existence d'un cycle n'est
  pas sa sélection dynamique.
- **Programmes antérieurs** :
  - corrections du manuscrit déjà identifiées, en attente d'intégration éditoriale : S1/N5,
    CN-B-ZR, CN-B-ζ ;
  - obligations mathématiques ouvertes : K3, OI-K1, OI-K2, R-G0-17 ; bornitude dans le régime
    `λ = 2` (B).
- Aucun manuscrit n'est modifié.

## 8. Commit de clôture

Le présent rapport est commité sur `annexe-e/e4`, au-dessus du commit certifié `d367c74`, puis
intégré à `main` par avance rapide (`git fetch . refs/heads/annexe-e/e4:refs/heads/main`) et
publié (`git push origin refs/heads/main refs/heads/annexe-e/e4`). Le tag reste sur `d367c74` et
n'est pas déplacé. Les vérifications finales (`main`, `origin/main`, tags, CD0) sont consignées
dans le rapport final transmis après ce commit.

## 9. Fin du programme E

- L'annexe E est **close** : E1 à E3b certifiés, E4 publié sous
  `annex-e-reduced-interfaces-certified-v4.36.0`.
- **Non engagés** : E5 ; aucune campagne de certification Lean de F (l'annexe relève des
  PROP-NUM et de la validation numérique) ; G10b, B5, volume II, réserves de recherche.
- **Prochaine opération**, après retour de clôture : reprise de CD0, avec intégration de E dans
  la refonte documentaire existante et traitement des branches devenues intégrées. La
  consolidation scientifique et éditoriale du volume I reste une opération distincte.
