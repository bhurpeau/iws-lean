# Annexe E — E4 : dossier de certification

- **Date** : 6 décembre 2026.
- **Branche** : `annexe-e/e4`, issue de E3b (`3ef303f`, poussé sur `annexe-e/e3b`), dans l'arbre
  de travail séparé `iws-lean-e0`.
- **Statut** : **validé** (message « Annexe E — Validation définitive de E4 et publication ») :
  dossiers, décomptes définitifs, audit exhaustif, audits complémentaires, reconstitutions
  historiques, trois premières matérialisations sans réattribution, quatre écarts attendus ;
  reclassement de l'entrée 22 ; option A pour le `README.md`. Fusion et tag selon le § 11 ;
  résultat consigné dans `E4_cloture.md`.
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_E.tex` du dépôt IWS au tag `iws-notations-v1.0`.
- **Aucune nouvelle démonstration** : E4 n'ajoute ni ne modifie aucun fichier `.lean` de `IWS/`.
  Aucune anomalie mathématique n'a été constatée ; le point documentaire de l'entrée 22 est
  arbitré (§ 12).

**Décomptes définitifs (validés)** :

| Objet | Nombre |
|---|---|
| Modules | 9 (6 `IWS.AnnexE.*`, 3 génériques `IWS.Analysis.*`), 3892 lignes |
| Déclarations écrites | **346** : 285 théorèmes (dont **22 privés**), 56 définitions, 5 structures (`R1Params`, `R1Params.Hyp`, `R2Params`, `R2Params.Hyp`, `R2Monodromy.Hyp`) |
| Constantes engendrées | **215**, dont **122 internes** (93 non internes) |
| Constantes exhaustivement auditées | **561** |
| Critère ciblé (non internes) | **417** = 346 − 22 + 93 |
| Critère global (objets `theorem` non internes attribués à E) | **318** = 263 écrits + 55 engendrés |
| Contribution nette de E à l'audit global | **318** (aucune constante préexistante réattribuée) |
| Audit global IWS | **2337** = 2019 + 318 |
| Vérifications anonymes | 4 `example` (`Schur2`), hors de tout décompte |

Documents associés :
- `E4_correspondance.md` : correspondance exhaustive avec les 27 entrées de l'inventaire E0 et
  rattachement des 346 déclarations écrites ;
- `E4_propositions.md` : dossier consolidé (PD, PR, enrichissements, questions ouvertes) ;
- `audits/AuditECertification-lean-4.36.0.txt` : inventaire exhaustif des 561 constantes ;
- `audits/AuditEEquations-lean-4.36.0.txt` : les constantes à attribution technique ;
- `audits/AuditELeanForControl-lean-4.36.0.txt` : audit complémentaire LeanForControl ;
- `audits/CompareE4-lean-4.36.0.txt` : rejeux, comparaisons normalisées, reconstitutions.

## 1. Objet et état certifié

| Élément | Valeur |
|---|---|
| Branche | `annexe-e/e4`, créée depuis `annexe-e/e3b` = `3ef303f` (E3b validé) |
| État audité | `3ef303f` plus les fichiers E4 de ce dossier ; aucun fichier `.lean` de `IWS/` modifié par E4 |
| Base | `main` = `origin/main` = `47cdf68`, ancêtre de `3ef303f` : la fusion sera une **avance rapide** |
| Périmètre | E1 à E3b : `IWS.AnnexE.Permeability`, `R1Coupled`, `EventInterface`, `Cycle`, `CycleExistence`, `Monodromy` ; `IWS.Analysis.BlockTriangular`, `LinearImpulsive`, `Schur2` |
| Manuscrit | dépôt IWS, `HEAD` = `a129eb6` ; `IWS_ANNEXE_E.tex` identique au tag `iws-notations-v1.0` ; arbre propre |
| Toolchain | `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`, LeanForControl `21cb162` ; `lean-toolchain`, `lake-manifest.json` et `lakefile.toml` identiques à `main` |

Commits du programme, un par jalon validé, linéaires au-dessus de `47cdf68` :

| Commit | Jalon | Modules |
|---|---|---|
| `6a313fa` | E0, conception arbitrée | — |
| `3e9576f` | E1, perméabilité dynamique | `Permeability` |
| `745328d` | E1b, transport dynamique | `R1Coupled`, `BlockTriangular` |
| `236ce5d` | E2a, interface événementielle | `EventInterface` |
| `8d88968` | E2b, cycle conditionnel et trace moyenne | `Cycle` |
| `f757f3c` | E2c, existence du cycle (E-E-cyc) | `CycleExistence` |
| `d5b1969` | E3a.1, matrice fondamentale et composition impulsive | `LinearImpulsive` |
| `e8365ea` | E3a.2, critère de Schur–Jury | `Schur2` |
| `3ef303f` | E3b, monodromie du repos périodique | `Monodromy` |

`git diff main..3ef303f` ne touche que les 9 modules (nouveaux), `IWS.lean` (+9 imports, sans
autre ligne modifiée), `docs/AnnexE/`, `scripts/AuditE1.lean` à `AuditE3b.lean` et leurs
8 archives. Chaque module n'est touché que par le commit de son jalon.

## 2. Build intégral reproductible

- **Procédure** : suppression complète de `.lake/build` de l'arbre `iws-lean-e0`, puis
  `lake build`. Les paquets `.lake/packages` (lien vers ceux du dépôt principal) restent épinglés
  par le manifeste.
- **Résultat** : succès, **6780 tâches**, 146 s (6760 en B4).
- **Avertissements** dans les modules E : **aucun** hors les avertissements d'import de Lake
  (« designed for use with the module system »), communs à tout le projet. Les autres
  avertissements du build appartiennent à des modules antérieurs (A) et à LeanForControl.
- **Options** : aucun `set_option`, aucun attribut, aucune augmentation de `maxHeartbeats` ni de
  `maxRecDepth` dans les 9 modules.
- **Jetons interdits** (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`,
  `unsafe`, `opaque`) : aucun dans les 9 modules.
- **Commandes anonymes** : 4 `example` (`Schur2`, l. 288–306) ; aucun `#check`, `#eval`,
  `#print`, `#reduce`.

## 3. Audit exhaustif des 9 modules

**Script nouveau** : `scripts/AuditECertification.lean`, en lecture seule, sur le modèle de
`AuditBCertification.lean` (non modifié). Le critère « engendré » est recopié à l'identique.
Extensions documentées :
1. un champ `interne` (`Name.isInternal`) et un décompte « engendrées (dont internes) » ;
2. `parentDecl` est appliqué au **nom complet** (et non au seul dernier composant), afin de
   rattacher les déclarations privées (`_private.….0.…`) à leur module ;
3. section `CIRC` complétée par « dont modules de B » ;
4. section `DEP` nouvelle (§ 3.7) pour l'arbitrage CIRC de E3a.1.

### 3.1 Catégories distinguées

- **Écrites** : déclarations du source (théorèmes, définitions, structures).
- **Privées** : 22, toutes des lemmes (`private lemma`). Écrites, mais **internes**
  (`_private`) : exclues des critères ciblé et global, elles **restent dans l'inventaire**.
- **Engendrées** : lemmes `eq_1`, `congr_simp`, constructeurs, récurseurs, projections,
  `casesOn`, `recOn`, `ctorIdx`, `noConfusion`, `mk.inj`, `mk.injEq`, `mk.sizeOf_spec`,
  auxiliaires `_proof_n`, `_simp_n`, `_abel_n`, auxiliaires de notation.
- **Internes** : 122 engendrées et 22 écrites privées.
- **Critère ciblé** : constantes non internes (critère de `AuditE1` à `AuditE3b`).
- **Critère global** : objets `theorem` non internes (critère de `scripts/AuditAxioms.lean`).
- **Contribution globale** : variation de l'audit global due à E.
- **Vérifications anonymes** : les `example` sont vérifiés par le noyau mais n'introduisent
  **aucune constante** ; ils n'apparaissent dans aucun audit.

### 3.2 Décomptes par module

| Jalon | Module | Écrites (thm / def / struct ; privées) | Engendrées (dont internes) | Total | Ciblé | Global |
|---|---|---|---|---|---|---|
| E1 | `AnnexE.Permeability` | 60 (48 / 10 / 2 ; 0) | 59 (33) | 119 | 86 | 59 |
| E1b | `AnnexE.R1Coupled` | 39 (34 / 5 / 0 ; 5) | 25 (21) | 64 | 38 | 33 |
| E1b | `Analysis.BlockTriangular` | 5 (5 / 0 / 0 ; 2) | 1 (1) | 6 | 3 | 3 |
| E2a | `AnnexE.EventInterface` | 73 (59 / 12 / 2 ; 7) | 66 (34) | 139 | 98 | 65 |
| E2b | `AnnexE.Cycle` | 62 (47 / 15 / 0 ; 2) | 31 (21) | 93 | 70 | 55 |
| E2c | `AnnexE.CycleExistence` | 15 (15 / 0 / 0 ; 0) | 0 (0) | 15 | 15 | 15 |
| E3a.1 | `Analysis.LinearImpulsive` | 38 (32 / 6 / 0 ; 3) | 6 (2) | 44 | 39 | 33 |
| E3a.2 | `Analysis.Schur2` | 13 (12 / 1 / 0 ; 2) | 2 (2) | 15 | 11 | 10 |
| E3b | `AnnexE.Monodromy` | 41 (33 / 7 / 1 ; 1) | 25 (8) | 66 | 57 | 45 |
| | **Total** | **346 (285 / 56 / 5 ; 22)** | **215 (122)** | **561** | **417** | **318** |

Le décompte des théorèmes inclut les lemmes privés. Les 4 `example` de `Schur2` ne figurent
dans aucune colonne.

### 3.3 Réconciliation : 346 / 417 / 318 / 2337

| Jalon | Écrites | Ciblé | Global (attribué) | Contribution globale | Audit global | Écart |
|---|---|---|---|---|---|---|
| (avant E) | — | — | — | — | 2019 | — |
| E1 | 60 | 86 | 59 | +59 | 2078 | — |
| E1b | 44 | 41 | 36 | +36 | 2114 | — |
| E2a | 73 | 98 | 65 | +65 | 2179 | — |
| E2b | 62 | 70 | 55 | +55 | 2234 | — |
| E2c | 15 | 15 | 15 | +15 | 2249 | — |
| E3a.1 | 38 | 39 | 33 | +33 | 2282 | — |
| E3a.2 | 13 | 11 | 10 | +10 | 2292 | — |
| E3b | 41 | 57 | 45 | +45 | 2337 | — |
| **E** | **346** | **417** | **318** | **+318** | **2337** | **0** |

- Les décomptes provisoires retenus aux validations successives sont **confirmés à
  l'identique**.
- **Identités** :
  - ciblé = écrites − privées + engendrées non internes : 417 = 346 − 22 + 93 ;
  - global = théorèmes écrits non privés + objets `theorem` engendrés non internes :
    318 = (285 − 22) + 55 ;
  - audit global : 2337 − 2019 = **318** = critère global attribué à E. Aucune constante
    préexistante n'est réattribuée à E ; les 2019 théorèmes antérieurs restent attribués hors
    de E.
- **Ces nombres ne déterminent pas à eux seuls l'inventaire** : il a été établi constante par
  constante (561 lignes `INV`), puis confronté aux 8 archives ciblées (§ 5), et les
  346 déclarations écrites ont été rattachées une à une au manuscrit
  (`E4_correspondance.md` § 3.11).

**Engendrées non internes (93)** :
- `Permeability` (26) : structures `R1Params` (3 projections `def`, `mk`, `rec`, `recOn`,
  `casesOn`, `ctorIdx`, `noConfusion`, `noConfusionType`, `mk.noConfusion`, `mk.inj`, `mk.injEq`,
  `mk.sizeOf_spec`) et `R1Params.Hyp` (3 projections-théorèmes, `mk`, `rec`, `recOn`, `casesOn`) ;
  `aR`, `cap`, `qInf`, `qSol`, `transported` `.eq_1` ;
- `R1Coupled` (4) : `coupledField`, `coupledJac`, `coupledRest` `.eq_1` et
  **`gEffInf.eq_1`** (§ 4) ;
- `EventInterface` (32) : structures `R2Params` (7 projections, 12 constantes structurelles) et
  `R2Params.Hyp` (5 projections-théorèmes, `mk`, `rec`, `recOn`, `casesOn`) ; `chiSol`, `gK`,
  `kern`, `pSol`, `returnMap` `.eq_1` ;
- `Cycle` (10) : `chiStarMinus`, `chiStarPlus`, `cycDen`, `periodFun`, `flow`, `mean`,
  `quantum`, `step`, `thetaPlus`, `writeRate` `.eq_1` ;
- `LinearImpulsive` (4) : `fundamental`, `monodromy`, `segment` `.eq_1`,
  `fundamental.congr_simp` ;
- `Monodromy` (17) : `R2Monodromy.Hyp` (5 projections-théorèmes, `mk`, `rec`, `recOn`,
  `casesOn`) ; `theta`, `friction`, `linBlock`, `Amat`, `resetV`, `mono` `.eq_1` ;
  **`LinearImpulsive.monodromy.congr_simp`**, **`LinearImpulsive.segment.congr_simp`** (§ 4) ;
- `BlockTriangular`, `CycleExistence`, `Schur2` : aucune.

### 3.4 Profils axiomatiques

Les 346 déclarations écrites ont le même profil `[Classical.choice, Quot.sound, propext]`.
Seules 84 constantes engendrées **internes** ont un profil réduit : `[propext]` pour 74
auxiliaires `_simp_n` et 4 auxiliaires `_proof_n` ; `[]` pour les 6 constantes de notation.
Toutes les constantes non internes (417) ont le profil complet.

### 3.5 Contrôles négatifs

Sur les 561 constantes : aucune déclaration `axiom`, aucun axiome hors de
`{propext, Classical.choice, Quot.sound}`, aucun `sorryAx`.

### 3.6 Imports, cycles et dépendance inverse

| Contrôle | Résultat |
|---|---|
| Modules `IWS.*` extérieurs à E (hors point d'entrée `IWS`) important un module E | **aucun** |
| … dont modules de G, de H–K, de L, de B | aucun |
| Imports entre modules E | `R1Coupled → Permeability`, `R1Coupled → BlockTriangular`, `Cycle → EventInterface`, `CycleExistence → Cycle`, `Monodromy → CycleExistence`, `Monodromy → LinearImpulsive`, `Monodromy → Schur2` |
| Imports directs de E vers l'extérieur (hors Mathlib, `Init`) | `BlockTriangular → Analysis.BlockDiagonalization` ; `LinearImpulsive → Analysis.ODEExistence` ; `R1Coupled → AnnexD.RestStability`, `Analysis.HopfSpectral` ; `Monodromy → AnnexC.ScalarSystem` ; `Schur2 → LeanForControl.LinearSystems.Stability.Discrete.Schur` ; `Permeability`, `EventInterface` : Mathlib seulement |

- **Absence de cycle** : la relation d'import entre modules E est acyclique ; aucun module
  importé par E n'importe E.
- **Absence de dépendance inverse** : aucun module certifié (A, B, C, D, G, scalaire, H–K, L)
  n'importe E. Seul `IWS.lean` le fait, par ses 9 lignes. E est une **feuille** du graphe.

### 3.7 Dépendance autorisée `LinearImpulsive → ODEExistence` (arbitrage CIRC de E3a.1)

| Contrôle (section `DEP`) | Résultat |
|---|---|
| Fermeture transitive IWS de `LinearImpulsive` | exactement `[IWS.Analysis.ODEExistence]` |
| Modules G10a dans la fermeture de `Monodromy` | `[IWS.Analysis.ODEExistence]` seulement (via `LinearImpulsive`) |
| Modules G10a dépendant transitivement d'un module E | **aucun** |
| Constantes G10a utilisées par E (types et valeurs) | `clampR`, `abs_clampR_le`, `abs_clampR_le_abs`, `abs_clampR_sub_le`, `clampR_eq_self`, `norm_le_of_hasDerivWithinAt_Icc` (génériques) |
| Constantes `IWS.AnnexG.*` utilisées par E | **aucune** |

Sont donc **confirmées sur l'état complet de E** :
- l'**absence de cycle** ;
- l'**absence de dépendance inverse** (aucun module G10a ne dépend de E) ;
- l'**isolation vis-à-vis des constructions spécifiques de G** : aucune constante
  `IWS.AnnexG.*` n'est utilisée.

La **réutilisation générique** d'`ODEExistence` (G10a), validée en E3a.1, est la seule
dépendance de E envers un module de G10a. L'isolation **stricte** de G10a vis-à-vis de tout
module extérieur, qu'exprimait la ligne CIRC vide de `AuditScalarCertification`, n'est donc
**pas préservée** : elle est remplacée par cette dépendance autorisée et documentée. L'écart CIRC de `AuditScalarCertification` reste
exactement `[(IWS.Analysis.LinearImpulsive, IWS.Analysis.ODEExistence)]` (§ 5) ; aucune autre
paire n'apparaît, et le contrôle CIRC n'est pas neutralisé.

## 4. Attribution : réconciliation individuelle

La section 6 de `AuditECertification.lean` recense **7** constantes attribuées à un module E
dont la déclaration mère est déclarée dans un autre module, ou dont la provenance n'est pas
résolue ; `ATTR-EXT` (constantes de provenance E attribuées hors de E) : **0**.
`scripts/AuditEEquations.lean` (nouveau, sur le modèle de `AuditBEquations.lean`, non modifié)
imprime, pour les 3 constantes non internes de cette liste et pour `fundamental.congr_simp`,
de même famille : hachage structurel de l'énoncé, paramètres d'univers, axiomes, attribution,
modules qui la contiennent, module de la déclaration mère et énoncé.

### 4.1 Quatre notions distinctes

| Notion | Définition |
|---|---|
| **Provenance définitionnelle** | module où est déclarée la définition mère |
| **Première matérialisation** | premier état du dépôt où la constante existe dans l'environnement |
| **Attribution technique** | module auquel `getModuleIdxFor?` rattache la constante dans l'environnement importé |
| **Contribution globale** | variation de l'audit global due à la constante |

### 4.2 Reconstitutions historiques

Deux sources indépendantes établissent l'histoire des attributions.

1. **Archives ciblées des jalons** (intactes) : chacune a été produite **dans l'état de son
   jalon** et liste toutes les constantes non internes du module. Les 8 se rejouent **octet
   pour octet** sur l'état courant (§ 5) : aucune constante d'un jalon E antérieur n'a changé de
   module, de nature, de critère ou d'axiomes.
2. **Reconstitution effective** de trois états, dans des arbres de travail détachés hors du
   dépôt, avec les paquets épinglés (procédure du § 4.5) : l'état précédant chaque première
   matérialisation, et celui qui la contient.

| État | Build | Audit global | Audits ciblés de l'état | `gEffInf.eq_1` | `fundamental.congr_simp` | `monodromy.congr_simp`, `segment.congr_simp` |
|---|---|---|---|---|---|---|
| `47cdf68` (`main`, avant E) | — (B4 : 6760 tâches) | **2019** (B4) | — | absente (module inexistant) | — | — |
| `3e9576f` (E1) | 6762 tâches, 143 s | **2078** = 2019 + 59 | `AuditE1` identique octet pour octet à l'archive | **absente** | absente (module inexistant) | absentes |
| `745328d` (E1b) | 6766 tâches, 145 s | **2114** = 2078 + 36 | `AuditE1`, `AuditE1b` identiques | **présente**, attribuée à `R1Coupled`, seul module qui la contient ; hachage `2081665085` | absente | absentes |
| `e8365ea` (E3a.2) | 6778 tâches, 161 s | **2292** | `AuditE1` à `AuditE3a2` identiques | identique (même hachage, mêmes axiomes, même attribution) | présente, attribuée à `LinearImpulsive` ; hachage `4146233898` | **absentes** |
| `3ef303f` (E3b, courant) | 6780 tâches, 146 s | **2337** = 2292 + 45 | `AuditE1` à `AuditE3b` identiques | identique | identique | **présentes**, attribuées à `Monodromy` ; hachages `4051017650`, `2807779321` |

Toutes les valeurs reconstituées coïncident avec les rapports validés. Énoncés (hachage
structurel) et axiomes (`[Classical.choice, Quot.sound, propext]`) sont identiques dans tous les
états où chaque constante existe. Les états E2a, E2b, E2c et E3a.1 n'ont pas été reconstruits :
aucune des constantes examinées ne peut y changer (leurs modules n'importent ni `R1Coupled` ni
`Monodromy`), et leurs archives ciblées, produites dans ces états, se rejouent à l'identique dans
l'état E3a.2 et dans l'état courant.

### 4.3 Réconciliation individuelle

**(a) `IWS.AnnexE.R1Params.gEffInf.eq_1`.**

| Notion | Valeur |
|---|---|
| Provenance définitionnelle | `IWS.AnnexE.Permeability` (E1) : `def gEffInf` |
| Première matérialisation | **E1b** (`745328d`) ; absente de l'état E1 (`3e9576f`) et de l'archive `AuditE1` |
| Attribution technique | `IWS.AnnexE.R1Coupled` ; seul module qui la contient |
| Contribution globale | +1, comptée en E1b (36 = 33 + 3) |
| Énoncé, axiomes | `∀ P g, P.gEffInf g = g * P.qInf g` ; hachage `2081665085` ; `[Classical.choice, Quot.sound, propext]` |

Engendrée par un dépliage de `gEffInf` dans `R1Coupled`. **Aucun déplacement** : la constante
n'a jamais existé ailleurs.

**(b) `LinearImpulsive.monodromy.congr_simp`, `LinearImpulsive.segment.congr_simp`.**

| Notion | Valeur |
|---|---|
| Provenance définitionnelle | `IWS.Analysis.LinearImpulsive` (E3a.1) |
| Première matérialisation | **E3b** (`3ef303f`) ; absentes des états E3a.1 et E3a.2 (`e8365ea`) et de l'archive `AuditE3a1` |
| Attribution technique | `IWS.AnnexE.Monodromy` ; seul module qui les contient |
| Contribution globale | +1 chacune, comptées en E3b (45) |
| Axiomes | `[Classical.choice, Quot.sound, propext]` ; hachages `4051017650`, `2807779321` |

Engendrées par `simp` sur des termes `monodromy …` et `segment …` dans `Monodromy`.
`fundamental.congr_simp`, de même famille, est engendrée **dans** `LinearImpulsive` et lui est
attribuée (aucun écart). **Aucun déplacement.**

**(c) Quatre auxiliaires de notation (`R1Coupled`).** `_aux_…___unexpand_EuclideanSpace_1`,
`_2`, et `_aux_…___macroRules_…_termℝ³_1`, `…termℝ⁴_1`, engendrés par les deux `local notation`
de `R1Coupled` (l. 70–71), avec les nœuds de syntaxe `«termℝ³»`, `«termℝ⁴»`. La section 6 les
signale avec une provenance « inconnu » : leur nom, forgé par l'élaborateur de macros, n'a pas
de déclaration mère au sens de `parentDecl`. Ils sont **privés, internes, engendrés**
(non écrits), de profil axiomatique vide, attribués à `R1Coupled`, seul module qui les
contient. Contribution nulle (ni ciblé ni global). La provenance est donc **déterminée** :
les notations locales de `R1Coupled` ; aucune reconstitution n'est nécessaire.

**(d) Auxiliaires évités en E2b et E2c.** Les rapports E2b et E2c signalent la suppression de
4 auxiliaires `match_*` engendrés par des filtrages dans des lambdas, avant validation. L'audit
confirme qu'**aucun** `match_n` n'existe dans `Cycle` ni dans `CycleExistence` (0 engendrée dans
ce dernier). Ces auxiliaires évités ne sont pas des déclarations écrites et ne sont comptés
nulle part.

### 4.4 Conclusion

- **Aucun déplacement d'attribution** dans E : les 3 constantes non internes de la section 6 sont
  des **premières matérialisations**, dans un module E, de lemmes de définitions de E.
- Aucune constante préexistante (A, B, C, D, G, H–K, L) n'est réattribuée à E ; aucune
  constante de E n'est attribuée hors de E.
- Les attributions de toutes les constantes des jalons antérieurs sont inchangées depuis leur
  jalon (archives rejouées octet pour octet).

### 4.5 Procédure de reconstitution

```bash
git worktree add --detach <d>/wt-<c> <c>
mkdir -p <d>/wt-<c>/.lake && ln -s <dépôt>/.lake/packages <d>/wt-<c>/.lake/packages
(cd <d>/wt-<c> && lake build)
(cd <d>/wt-<c> && lake env lean scripts/AuditAxioms.lean; for s in scripts/AuditE*.lean; do lake env lean "$s"; done)
(cd <d>/wt-<c> && lake env lean <iws-lean-e0>/scripts/AuditEEquations.lean)
rm <d>/wt-<c>/.lake/packages && git worktree remove --force <d>/wt-<c> && git worktree prune
```

Aucune branche ni aucun tag créé. Le `lakefile.toml` des états reconstitués est celui du commit ;
le `lakefile.toml` local du dépôt principal (CD0) n'est ni lu ni modifié.

## 5. Intégrité et non-régression

### 5.1 Rejeu de tous les scripts

Build intégral propre (§ 2), puis rejeu des **35 scripts** de `scripts/` et des 25 lignes
historiques de `AuditAxioms` ; comparaison par `cmp`, `compare_audit_inventory.py` et
`compare_abstract_audit.py` (outils inchangés). Détail : `audits/CompareE4-lean-4.36.0.txt`.

| Résultat | Scripts | Nombre |
|---|---|---|
| Identiques octet pour octet | `AuditB1`, `AuditB2`, `AuditB3a`, `AuditB3b`, `AuditE1`, `AuditE1b`, `AuditE2a`, `AuditE2b`, `AuditE2c`, `AuditE3a1`, `AuditE3a2`, `AuditE3b`, `AuditHK1a`, `AuditHK1b`, `AuditL1`, `AuditL2`, `AuditL3`, `AuditLeanForControl` | 18 |
| Identiques en contenu | `AuditAnnexG` (écarts de format connus), `AuditBCertification`, `AuditBEquations`, `AuditHK2`, `AuditHK3a`, `AuditHK3b`, `AuditHK4`, `AuditHKAttribution`, `AuditHKEquations`, `AuditLCertification`, `AuditScalarInstance` | 11 |
| Avec écarts attendus | `AuditAxioms`, `AuditHKCertification`, `AuditScalarCertification` | 3 |
| Nouveaux (E4) | `AuditECertification`, `AuditEEquations`, `AuditELeanForControl` : sorties identiques octet pour octet à leur passage antérieur au build propre | 3 |
| **Total** | | **35** |

**Écarts individuels : 4**, portés par **3 scripts** :

| Script | Écart | Origine | Statut |
|---|---|---|---|
| `AuditAxioms` | ligne de synthèse : 2337 (archive : 905 en tête, sections cumulées) | évolution attendue du compte | historique |
| `AuditHKCertification` | `CIRC` : `[(IWS.AnnexL.Invariance, IWS.AnnexK.Presentations)]` | L4 | historique, validé |
| `AuditScalarCertification` | format de la ligne `CHOICE` (liste de 177 noms contre phrase) | B4 | historique, validé |
| `AuditScalarCertification` | `CIRC` = `[(IWS.Analysis.LinearImpulsive, IWS.Analysis.ODEExistence)]` | E3a.1 | validé (arbitrage CIRC) |

- **Aucun écart nouveau.** Les sorties de `AuditHKCertification`, `AuditScalarCertification` et
  `AuditAxioms` sont identiques octet pour octet à celles du rejeu E3b.
- Les **25 lignes historiques** (`#print axioms` de A, C, D) de l'archive `AuditAxioms` sont
  rejouées : **identiques**, nom par nom.
- Aucun contrôle n'est neutralisé.

### 5.2 Intégrité

| Élément | Contrôle | Résultat |
|---|---|---|
| `main`, `origin/main` | `git rev-parse` après `git fetch --prune --tags` | `47cdf68`, égaux |
| Avance rapide | `git merge-base --is-ancestor main HEAD` | vrai |
| `lean-toolchain`, `lake-manifest.json`, `lakefile.toml` | `git diff main..3ef303f` | inchangés (`v4.36.0`) |
| LeanForControl | manifeste ; `git rev-parse` dans le paquet ; `git status` | `21cb162`, arbre propre |
| `tex/` | `git diff main..3ef303f -- tex` | inchangé |
| Manuscrit (dépôt IWS) | `HEAD` = `a129eb6` ; `git diff iws-notations-v1.0 HEAD` sur `IWS_ANNEXE_E.tex` ; `git status` | identique au tag ; arbre propre |
| Modules certifiés (A, B, C, D, G, scalaire, H–K, L, analyse, interopérabilité) | `git diff main..3ef303f` | inchangés |
| Scripts et archives historiques | `git diff main..3ef303f`, `git status` | inchangés ; `AuditLeanForControl.lean` et son archive (515 théorèmes) inchangés |
| CD0 (dépôt principal) | `git status` ; empreinte SHA-1 de `git diff lakefile.toml` | `README.md` et `lakefile.toml` modifiés, non commités, non touchés ; empreinte `6c154e3…`, identique |
| Tags locaux | `git tag -l` | 8 tags, objets et cibles inchangés |
| Tags distants | `git ls-remote --tags` | 7 tags publiés, inchangés ; `annex-a-certified-v4.33.1` **non publié** |
| Branches | — | `annexe-e/e0-conception` à `annexe-e/e3b` poussées ; `annexe-e/e4` locale |
| Arbres de travail | `git worktree list` | dépôt principal (`documentation/consolidation`, CD0) et `iws-lean-e0` ; arbres de reconstitution retirés |

## 6. Audit complémentaire LeanForControl

**Script nouveau** : `scripts/AuditELeanForControl.lean`, en lecture seule ;
`scripts/AuditLeanForControl.lean` et son archive (515 théorèmes) ne sont **pas modifiés** et
se rejouent octet pour octet.

**Méthode.**
- *Fermeture historique* : fermeture d'import des modules LeanForControl déjà utilisés avant E
  (`Stability.Continuous.Linearization`, `LaSalle`).
- *Modules nouvellement importés par E* : modules LeanForControl de la fermeture de E hors de la
  fermeture historique.
- *Constantes mobilisées* : fermeture transitive, à travers les types **et** les valeurs, des
  constantes LeanForControl utilisées par les 9 modules de E ; marquées « directe » si un
  module E les cite, et classées par module (historique ou nouveau périmètre).
- *`MODS-AX`* : axiomes de tous les théorèmes non internes des modules du nouveau périmètre.

**Résultats.**

| Objet | Résultat |
|---|---|
| Modules LeanForControl nouvellement importés | **1** : `LinearSystems.Stability.Discrete.Schur` (238 lignes ; importe `SpectralRadius`, `DefsStability`, `Complexify`, `Spectrum`, déjà dans la fermeture historique, et Mathlib, `Architect`) |
| Constantes LeanForControl mobilisées par E | **25** (15 directes ; 13 objets `theorem`) : 21 dans des modules de la fermeture historique, 4 dans le nouveau périmètre |
| Nouveau périmètre | `IsSchur.exists_norm_pow_le`, `IsSchur.exists_norm_pow_mulVec_le` (directes), `IsSchur.spectralRadius_lt_one`, `IsSchur.exists_pow_norm_lt_one` (privée) |
| Fermeture historique (extraits) | `IsSchur`, `IsHurwitz`, `Matrix.complexify` et 6 lemmes, `mem_spectrum_iff_exists_eigenpair`, `pow_mulVec_of_mulVec_eq_smul`, `exists_pow_norm_lt_one_of_spectralRadius_lt_one`, `ContinuousSystem` et ses notions de stabilité |
| Axiomes | les 25 : `[Classical.choice, Quot.sound, propext]`, sauf un auxiliaire `match_1_1` : `[]` |
| `MODS-AX` | les 7 théorèmes non internes de `Discrete.Schur` : `[Classical.choice, Quot.sound, propext]` |
| Contrôles négatifs | aucune déclaration `axiom`, aucun axiome non autorisé, aucun `sorryAx` |

**Portée et limites.**
- Le contenu mathématique mobilisé est la **décroissance géométrique des puissances** d'une
  matrice de Schur (`‖Aᵏ‖ ≤ C ρᵏ`), démontrée par la **formule de Gelfand** (rayon spectral de
  `A_ℂ` dans l'algèbre de Banach des matrices) : aucune hypothèse de diagonalisabilité.
- La définition `IsSchur` (multiplicateurs complexes de module `< 1`) était déjà dans la
  fermeture historique ; `Schur2` en donne une caractérisation indépendante (Jury) et ne
  dépend pas de la définition interne de la preuve.
- **Ce n'est pas un audit de toute la théorie discrète de LeanForControl** : seuls le module
  `Discrete.Schur` (intégralement, pour les axiomes) et les constantes effectivement mobilisées
  par E sont audités. Les autres modules discrets non importés ne sont pas examinés.
- C'est un **nouveau périmètre d'utilisation**, non un changement de dépendance : l'épinglage
  `21cb162` est inchangé ; `Architect` (attributs de blueprint) était déjà importé par la
  fermeture historique (`Linearization`, `SpectralRadius`, `DefsStability`).
- Licence et attribution inchangées (dépendance déjà déclarée).

## 7. Bilan scientifique

**E1 à E3b certifient les interfaces réduites R1 et R2 de l'annexe E**, sur les objets certifiés
de C et D, réutilisés sans modification.

1. **R1, perméabilité dynamique** : solution exacte, unicité, invariance de `[0, 1]`,
   convergence exponentielle globale, couplage effectif croissant sous un plafond **strict**.
2. **`prop:E-transport-seuil-R1`** : transport **quasi-statique** du seuil, unique, et
   inaccessibilité stricte (PR-E-qs).
3. **Fenêtre initiale** : excès strictement positif (PD-E-g retirée) et intégrale exacte
   (E-E-int, certification d'une formule du manuscrit).
4. **E-E-R1dyn** : transport **dynamique local** de `g_c` sous les hypothèses exactes de D2,
   et transport **spectral** de Hopf.
5. **R2, interface événementielle** : solutions explicites (deux cas), premier passage
   relationnel puis `Option ℝ` (PD-E-Δ), majoration de pression et domaine invariant (PD-E-χ),
   temps de séjour sans division, application de retour.
6. **Trois caractérisations analytiques de `g_K`** : asymptotique, événementielle soutenue
   (E-E-seq), existence de cycle (E2c).
7. **Cycle à période donnée et trace** : `χ*⁻`, `χ*⁺`, équation de la période, carte de trace
   contractante, `prop:E-trace-moyenne-R2` sous `IsCycle`, E-E-bilan.
8. **E-E-cyc** : existence d'un cycle de l'interface pour tout `g > g_K`, **sans** unicité ni
   attractivité.
9. **Outils génériques** : matrice fondamentale non autonome, Liouville en dimension deux,
   composition impulsive (`LinearImpulsive`) ; critère de Schur–Jury, décroissance par Gelfand,
   instabilité à état initial réel (`Schur2`) ; spectre des matrices triangulaires par blocs
   (`BlockTriangular`).
10. **Monodromie du repos périodique réduit** : raccord exact avec le champ de C, réduction
    `(x, v)` à horaire fixé (PD-E-tri), dépendance explicite envers le cycle choisi
    (PD-E-𝓜), E-E-det et E-E-det-exact, critère de Jury réduit, décroissance en temps physique
    (états pré-saut et post-saut), instabilité, multiplicateurs critiques ponctuels.

## 8. Périmètre de la certification

- **Certifié** : E1 à E3b, sous les hypothèses déclarées (`R1Params.Hyp`, `R2Params.Hyp`,
  `R2Monodromy.Hyp`, hypothèses locales des énoncés).
- **Précisions** : PD-E-χ, PD-E-Δ, PD-E-tri, PD-E-𝓜 ; PR-E-qs, PR-E-hyst, PR-E-gF, PR-E-stab,
  PR-E-hier ; PD-E-g examinée puis retirée (`E4_propositions.md`).
- **Enrichissements** : E-E-R1dyn, E-E-seq, E-E-cyc, E-E-bilan, E-E-det, E-E-det-exact ; E-E-int
  comme certification d'un résultat du manuscrit.
- **Questions ouvertes préservées** : unicité et attractivité du cycle ; stabilité non
  linéaire ; noyau hybride complet et saltation ; existence, unicité et localisation d'un
  franchissement spectral en `g` ; monotonie du rayon spectral ; appropriation effective ;
  ordre analytique des quatre seuils ; résultats numériques.
- **Distinctions** : la contraction du déterminant n'est pas une preuve de stabilité ; la
  caractérisation des multiplicateurs critiques n'est pas un théorème de bifurcation ;
  l'existence d'un cycle n'est pas sa sélection dynamique.
- **Hors périmètre** : l'entrée 22 de l'inventaire E0 (`annexe-r2-quasi-statique`), reclassée
  (§ 12) ; les valeurs numériques, bassins, protocoles et interprétations.
- **Exclus** : E5, F (qui relève des PROP-NUM et de la validation numérique), G10b, B5,
  volume II, réserves de recherche.
- **Programmes antérieurs, deux catégories distinctes** :
  - *corrections du manuscrit déjà identifiées, en attente d'intégration éditoriale* : S1/N5
    et les corrections nécessaires consignées par les dossiers antérieurs (par exemple
    CN-B-ZR, CN-B-ζ) ; elles ne sont pas des obligations mathématiques ouvertes ;
  - *obligations mathématiques véritablement ouvertes* : K3, OI-K1, OI-K2, R-G0-17, et la
    bornitude dans le régime `λ = 2` de B.
- CD0 reste suspendue jusqu'au retour de clôture de E.

## 9. Fichiers créés par E4

| Fichier | Nature |
|---|---|
| `scripts/AuditECertification.lean` | **nouveau** : audit exhaustif, imports, attribution, dépendance G10a |
| `scripts/AuditEEquations.lean` | **nouveau** : constantes à attribution technique, par état |
| `scripts/AuditELeanForControl.lean` | **nouveau** : audit complémentaire LeanForControl |
| `audits/AuditECertification-lean-4.36.0.txt` | **nouvelle** archive (en-tête descriptif ; listes repliées recollées) |
| `audits/AuditEEquations-lean-4.36.0.txt` | **nouvelle** archive |
| `audits/AuditELeanForControl-lean-4.36.0.txt` | **nouvelle** archive |
| `audits/CompareE4-lean-4.36.0.txt` | **nouvelle** archive de comparaison et de reconstitution |
| `docs/AnnexE/E4_certification.md`, `E4_correspondance.md`, `E4_propositions.md` | ce dossier |

Aucun module `.lean` de `IWS/`, aucun script ou archive historique, aucun manuscrit, aucune
copie `tex/`, ni `lakefile.toml` n'est modifié. Les ajouts du § 10, validés (option A), sont
appliqués dans le commit E4 : `README.md` (version commitée de `main`) et
`audits/AuditAxioms-lean-4.36.0.txt` (section ajoutée en fin d'archive, sans modification des
lignes antérieures).

## 10. Ajouts validés (appliqués dans le commit E4)

### 10.1 `README.md` : conflit avec CD0

Le `README.md` du dépôt principal porte une **refonte non commitée** (CD0, suspendue), dans
l'arbre de `documentation/consolidation`. Elle ne doit être ni écrasée, ni fusionnée, ni
reprise. Le `README.md` de `annexe-e/e4` est celui de `main` (`47cdf68`). Deux options ont été
soumises ; **l'option A est retenue**. L'harmonisation générale du `README.md` reste du ressort
de CD0.

- **Option A (retenue)** : appliquer les ajouts ci-dessous au `README.md` **commité** de
  `main`, dans le commit E4 sur `annexe-e/e4`, comme en B4. La fusion par avance rapide met à
  jour le `README.md` de `main` ; la copie de travail modifiée du dépôt principal (CD0) n'est
  pas touchée tant que la branche `documentation/consolidation` n'est pas quittée. CD0 devra,
  à sa reprise, intégrer la section E dans sa refonte.
- **Option B** : ne pas modifier `README.md` en E4 ; consigner les ajouts dans ce dossier et
  les reporter lors de la reprise de CD0.

**Texte appliqué.** Après le paragraphe « L'**Annexe B** … » de l'introduction :

> L'**Annexe E** (interfaces réduites R1 et R2) : formalisée et validée jalon par jalon (E1 à
> E3b) ; certification E4 validée, tag `annex-e-reduced-interfaces-certified-v4.36.0` (posé
> après les contrôles sur `main`) ; voir la section « Annexe E ↔ Lean ».

**Nouvelle section**, après « Annexe B ↔ Lean » :

> ## Annexe E ↔ Lean
>
> Statut : E1 à E3b validés ; certification E4 validée (tag
> `annex-e-reduced-interfaces-certified-v4.36.0`). Dossier : `docs/AnnexE/E4_certification.md` ;
> correspondance exhaustive : `docs/AnnexE/E4_correspondance.md` ; propositions consolidées :
> `docs/AnnexE/E4_propositions.md` ; conception : `docs/AnnexE/E0_conception.md` ; rapports
> d'étape `E1_rapport.md` à `E3b_rapport.md`.
>
> | Jalon | Fichier | Objet |
> |---|---|---|
> | E1 | `AnnexE/Permeability.lean` | R1 : solution exacte, convergence, couplage effectif, transport quasi-statique du seuil et inaccessibilité stricte, fenêtre initiale, absence d'hystérésis propre |
> | E1b | `AnnexE/R1Coupled.lean`, `Analysis/BlockTriangular.lean` | Transport dynamique local de `g_c` (E-E-R1dyn) et transport spectral de Hopf ; spectre des matrices triangulaires par blocs |
> | E2a | `AnnexE/EventInterface.lean` | R2 au repos : solutions explicites, premier passage (`Δ` éventuellement absent), `g_K`, temps de séjour, application de retour, suite d'événements (E-E-seq) |
> | E2b | `AnnexE/Cycle.lean` | Cycle à période donnée, carte de trace contractante, trace moyenne sous un cycle (`prop:E-trace-moyenne-R2`), bilan |
> | E2c | `AnnexE/CycleExistence.lean` | Existence d'un cycle pour `g > g_K` (E-E-cyc), caractérisation exacte de `g_K` |
> | E3a.1 | `Analysis/LinearImpulsive.lean` | Matrice fondamentale non autonome, Liouville, composition impulsive |
> | E3a.2 | `Analysis/Schur2.lean` | Critère de Schur–Jury en dimension deux, décroissance (Gelfand), instabilité |
> | E3b | `AnnexE/Monodromy.lean` | Monodromie du repos périodique réduit, déterminant (E-E-det, E-E-det-exact), Floquet, multiplicateurs critiques |
>
> **Portée.** Existence du cycle de l'interface, sans unicité ni attractivité démontrées
> (l'éventuelle multiplicité des cycles n'est pas exclue par les résultats démontrés) ; stabilité
> de Floquet **linéaire** du repos périodique réduit, pour un cycle donné ; ni stabilité non
> linéaire, ni saltation du noyau complet, ni franchissement spectral en `g`, ni monotonie du
> rayon spectral, ni appropriation, ni ordre analytique des seuils. La contraction du
> déterminant n'est pas une preuve de stabilité ; les multiplicateurs critiques ne constituent
> pas un théorème de bifurcation. Valeurs numériques (`g_K = 0,03608`, `g_F = 0,0763`, …) non
> formalisées ; l'approximation quasi-statique de `g_F` (`annexe-r2-quasi-statique`) est hors
> périmètre, l'identité `θ_ign = τ_ign/√2` n'étant qu'un changement de variable exact.
>
> **Audit (E4).** `scripts/AuditECertification.lean`, sortie dans
> `audits/AuditECertification-lean-4.36.0.txt` : 346 déclarations écrites (dont 22 privées) et
> 215 constantes engendrées (122 internes), soit 561 constantes ; 417 selon le critère des
> audits ciblés ; 318 théorèmes attribués à E selon le critère de l'audit global, sans
> réattribution. Axiomes `{propext, Classical.choice, Quot.sound}` seulement, aucun `sorryAx`,
> aucune déclaration `axiom`. Aucun module certifié n'importe E. Réutilisation générique
> autorisée de `ODEExistence` (G10a) par `LinearImpulsive`, sans cycle ni dépendance inverse et
> sans usage des constructions spécifiques de G (aucune constante `IWS.AnnexG.*`). LeanForControl :
> audit complémentaire du module `Discrete.Schur`, nouvellement importé
> (`scripts/AuditELeanForControl.lean`).

**Dans** « Dépendances logiques du théorème final », après la note B :

> *Annexe E (6 décembre 2026, certification E4)* : après build intégral propre (6780 tâches),
> le même script audite 2337 théorèmes : les 2019 précédents, inchangés en contenu et en
> attribution, et 318 nouveaux, attribués aux neuf modules de E (E1 59, E1b 36, E2a 65, E2b 55,
> E2c 15, E3a.1 33, E3a.2 10, E3b 45). Axiomes inchangés, aucun `sorryAx`.

### 10.2 `audits/AuditAxioms-lean-4.36.0.txt` (section à ajouter en fin de fichier)

```
-- Annexe E (dossier de certification E4, 6 décembre 2026 ; branche annexe-e/e4, contenu 3ef303f ; section validée)
-- Rejeu de scripts/AuditAxioms.lean après build intégral propre (suppression de .lake/build, 6780 tâches) :
2337 théorèmes IWS audités; axiomes utilisés: [Quot.sound, Classical.choice, propext]; avec sorryAx: []
--   dont 2019 hors annexe E (inchangés en contenu et en attribution : 902 historiques, 226 cadre abstrait G,
--   189 instanciation scalaire, 300 H–K, 150 L, 252 B) et 318 attribués aux 9 modules de E (critère du script ;
--   E1 59, E1b 36, E2a 65, E2b 55, E2c 15, E3a.1 33, E3a.2 10, E3b 45). Aucune constante préexistante réattribuée.
--   Les 25 lignes d'audit ciblé ci-dessus ont été rejouées à l'identique ; AuditLeanForControl, AuditB1 à AuditB3b,
--   AuditE1 à AuditE3b, AuditL1 à AuditL3, AuditHK1a, AuditHK1b identiques octet pour octet ; AuditAnnexG,
--   AuditBCertification, AuditBEquations, AuditHK2 à AuditHK4, AuditHKAttribution, AuditHKEquations, AuditLCertification,
--   AuditScalarInstance identiques en contenu ; AuditHKCertification : écart de contexte CIRC déjà validé en L4 ;
--   AuditScalarCertification : écart de format CHOICE (B4) et écart CIRC [(IWS.Analysis.LinearImpulsive,
--   IWS.Analysis.ODEExistence)] validé en E3a.1 ; voir audits/CompareE4-lean-4.36.0.txt.
-- Audit exhaustif E : scripts/AuditECertification.lean, sortie dans audits/AuditECertification-lean-4.36.0.txt :
--   561 constantes = 346 déclarations écrites (22 privées) + 215 engendrées (122 internes) ; 417 selon le critère des
--   audits ciblés ; aucune déclaration `axiom` ; aucun axiome hors {propext, Classical.choice, Quot.sound} ; aucun sorryAx ;
--   aucun module IWS hors de E n'importe un module E (hors point d'entrée IWS) ; 3 attributions techniques
--   (gEffInf.eq_1, monodromy.congr_simp, segment.congr_simp), toutes premières matérialisations, sans déplacement
--   (scripts/AuditEEquations.lean). LeanForControl : scripts/AuditELeanForControl.lean (module Discrete.Schur, 25 constantes).
```

Les 902 historiques et les 252 de B sont ceux consignés en B4 (1767 + 252 = 2019).

## 11. Tag et procédure de fusion (validés)

**Tag** : `annex-e-reduced-interfaces-certified-v4.36.0`, **annoté**, à placer exactement sur
le commit E4 intégré à `main` et contrôlé ; créé seulement après les contrôles de publication
(résultat dans `E4_cloture.md`). Message validé :

> Annexe E (interfaces réduites R1 et R2) certifiée : 346 déclarations écrites (561 constantes ;
> 318 théorèmes attribués, contribution nette 318), axiomes {propext, Classical.choice,
> Quot.sound}, Lean/Mathlib v4.36.0, LeanForControl 21cb162. Couvre R1 (solution exacte,
> convergence, couplage effectif sous plafond strict, transport quasi-statique du seuil et
> inaccessibilité stricte, fenêtre initiale et son intégrale, absence d'hystérésis propre du
> sous-système q), le transport dynamique local de g_c et le transport spectral de Hopf
> (E-E-R1dyn), R2 au repos (solutions explicites, premier passage éventuellement absent, g_K et
> ses trois caractérisations analytiques, temps de séjour, application de retour, suite
> d'événements à instants divergents), le cycle à période donnée et la trace moyenne sous un
> cycle, l'existence d'un cycle pour g > g_K (E-E-cyc), la matrice fondamentale et la
> composition impulsive, le critère de Schur–Jury, et la monodromie du repos périodique réduit
> (E-E-det, E-E-det-exact, Floquet, décroissance en temps physique, multiplicateurs critiques).
> Décomptes : 346 déclarations écrites (285 théorèmes dont 22 privés, 56 définitions,
> 5 structures), 215 engendrées (122 internes), 561 constantes, 417 au critère ciblé, 318 au
> critère global, audit global IWS 2337. Aucune correction du manuscrit ; précisions PD-E-χ,
> PD-E-Δ, PD-E-tri, PD-E-𝓜, PR-E-qs, PR-E-hyst, PR-E-gF, PR-E-stab, PR-E-hier ; PD-E-g examinée
> puis retirée. Monodromie indexée par le cycle choisi, sans sélection canonique ni continue en
> g. Entrée annexe-r2-quasi-statique hors périmètre (θ_ign = τ_ign/√2 est un changement de
> variable exact, porté par la paramétrisation ; son usage dans l'approximation quasi-statique de
> g_F n'est pas formalisé). Questions ouvertes : unicité du cycle (l'éventuelle multiplicité des
> cycles n'est pas exclue par les résultats démontrés) et attractivité, stabilité non linéaire,
> noyau complet et saltation, franchissement spectral et monotonie en g, appropriation, ordre
> analytique des seuils ; résultats numériques non formalisés. La contraction du déterminant
> n'est pas une preuve de stabilité ; les multiplicateurs critiques ne sont pas un théorème de
> bifurcation ; l'existence d'un cycle n'est pas sa sélection dynamique.

**Procédure validée** (avance rapide **exclusivement**) :
1. Après validation, appliquer les ajouts du § 10 retenus, puis committer les fichiers E4 sur
   `annexe-e/e4` (dans `iws-lean-e0`), sans `lakefile.toml`. Pousser cette branche.
2. `git fetch --prune --tags`. Vérifier que `main` = `origin/main` = `47cdf68` et que `47cdf68`
   est ancêtre de la branche (`git merge-base --is-ancestor`), que `main` n'est extrait dans
   aucun arbre de travail, et identifier précisément le SHA du commit E4.
3. **Fusion sans changer de branche dans le dépôt principal** : le dépôt principal est sur
   `documentation/consolidation` avec la refonte CD0 non commitée (`README.md`,
   `lakefile.toml`), qui ne doit être ni écrasée, ni fusionnée, ni reprise. On met donc à jour
   la référence `main` **sans extraction** :
   `git fetch . refs/heads/annexe-e/e4:refs/heads/main` (refusé par Git si ce n'est pas une
   avance rapide). En cas de refus : s'arrêter et signaler, sans rebase ni commit de fusion.
   Aucune commande ne touche l'arbre de travail du dépôt principal ; pas de `--force`. Vérifier
   ensuite que `main` pointe exactement sur le commit E4 attendu.
4. Contrôles sur `main`, avant tout tag, dans un arbre de travail détaché **hors** du dépôt
   principal, créé à partir du **SHA exact** du commit E4 intégré
   (`git worktree add --detach <d>/wt-main <sha>`, paquets liés) :
   - `lake build` complet ;
   - rejeu de `AuditECertification`, `AuditEEquations`, `AuditELeanForControl` et de
     `AuditE1` à `AuditE3b` ;
   - rejeu des 35 scripts et des 25 lignes historiques ;
   - vérification individuelle des quatre écarts attendus, des inventaires, des axiomes, des
     décomptes, des imports, de l'absence de cycle et de dépendance inverse ;
   - aucun contrôle n'est modifié pour faire disparaître un écart ;
   - comparaison par `compare_audit_inventory.py` et `compare_abstract_audit.py` ; seuls écarts
     admis : les 4 du § 5.1 ;
   - contrôle des jetons interdits et des tags existants ;
   - retrait de l'arbre.
5. Seulement si tout est conforme : créer le tag annoté sur `main`
   (`git tag -a annex-e-reduced-interfaces-certified-v4.36.0 <sha>`). Publier atomiquement
   `main` et ce seul tag :
   `git push --atomic origin refs/heads/main refs/tags/annex-e-reduced-interfaces-certified-v4.36.0`
   (jamais `git push --tags`). Vérifier les références distantes, le SHA de `main`, l'objet du
   tag annoté et sa cible effective.
6. Conserver les branches `annexe-e/*` jusqu'à CD0.
7. Ne déplacer aucun tag existant. Ne pas publier ni modifier `annex-a-certified-v4.33.1`. Ne pas
   toucher au tag `iws-notations-v1.0` du dépôt IWS.
8. Consigner le résultat dans un rapport de clôture `E4_cloture.md`, commité au-dessus du commit
   certifié, et publié par avance rapide de `main` ; le tag n'est pas déplacé.
9. Vérifier après coup que `README.md` et `lakefile.toml` du dépôt principal sont toujours
   modifiés, non commités, avec l'empreinte `6c154e3…` pour `lakefile.toml`.

*Note* : la branche courante du dépôt principal, `documentation/consolidation`, est à `47cdf68`
(= `main` actuel). Elle n'est pas avancée par la fusion ; CD0 reste suspendue jusqu'à la clôture
définitive de E.

## 12. Anomalies et difficultés

- **Mathématiques** : aucune anomalie. Aucune démonstration nouvelle n'a été nécessaire.
- **Documentaire, arbitré** : l'entrée 22 de l'inventaire E0 (`annexe-r2-quasi-statique`,
  « `θ_ign = τ_ign/√2` retenue par réutilisation de C ») ne correspond à aucune déclaration de
  E. L'identité `θ_ign = τ_ign/√2` est un **changement de variable exact**, conséquence de la
  réduction diagonale `r* = √2 θ*` ; elle **n'est pas une approximation**, et elle est portée
  par la paramétrisation (`friction`, `linBlock` évalués en `c θ`, hypothèse `c = √2` de
  `det_monodromy_exact_of_isCycle`). Son **utilisation** dans l'approximation quasi-statique du
  seuil de Floquet (`g_F^{qs}`), objet de la section, relève de l'approximation et du
  numérique. **Arbitrage** (validation de E4) : entrée reclassée **hors périmètre** de la
  certification E ; aucun théorème supplémentaire (`E4_correspondance.md` § 4, point 1).
- **Documentaire** : précision PD-E-𝓜 (dépendance de la monodromie envers le cycle), demandée
  par la validation de E3b, formalisée comme proposition documentaire.
- **Techniques**, sans effet sur le contenu :
  - `parentDecl` appliqué au nom complet dans le nouveau script (§ 3) ; les 4 auxiliaires de
    notation restent de provenance « inconnu » pour le script, expliquée au § 4.3 (c) ;
  - l'en-tête de module liste `Init` deux fois pour chaque module E (artefact, comme en B4) ;
  - les archives `AuditE1` à `AuditE3b` n'ont pas d'en-tête descriptif (sortie brute) ; les
    nouvelles archives en portent un, que le comparateur ignore ;
  - la docstring d'usage de `AuditEEquations.lean` citait `AuditBEquations.lean` ; corrigée
    avant archivage (commentaire de module, sans effet sur la sortie).
