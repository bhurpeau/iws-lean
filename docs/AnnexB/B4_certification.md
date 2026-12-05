# Annexe B — B4 : dossier de certification

- **Date** : 5 décembre 2026.
- **Branche** : `annexe-b/b4`, issue de B3b (`f9467ef`, poussé sur `annexe-b/b3b`).
- **Statut** : **validé** (message « Annexe B — Validation définitive de B4 et publication ») :
  dossier, décomptes définitifs, contrôles d'intégrité et de non-régression, reconstitution des
  états `main`, B1, B2 et B3a, réconciliation des 18 attributions techniques, clôture de
  PR-B-franch comme point de vigilance et treize points consolidés. Fusion et tag selon le § 11 ;
  résultat consigné dans `B4_cloture.md`.
- **Source** : `Volume_I/Annexes/IWS_ANNEXE_B.tex` du dépôt IWS au tag `iws-notations-v1.0`
  (`6ec4905`).
- **Aucune nouvelle démonstration** : B4 n'ajoute ni ne modifie aucun fichier `.lean` de `IWS/`.

**Décomptes définitifs (validés)** :

| Objet | Nombre |
|---|---|
| Déclarations écrites (aucune privée) | 252 : 208 théorèmes, 41 définitions, 3 structures (`EnergyParams`, `EnergyHyp`, `BoundednessHyp`) |
| Constantes engendrées | 198, dont 121 internes |
| Constantes exhaustivement auditées | 450 |
| Critère ciblé (non internes) | 329 = 252 + 77 |
| Critère global (objets `theorem` non internes attribués à B) | 252 |
| Contribution nette de B à l'audit global | 249 = 252 − 3 constantes préexistantes réattribuées à B |
| Audit global IWS | 2019 = 1770 + 249 |

Documents associés :
- `B4_correspondance.md` : table exhaustive manuscrit ↔ Lean, avec statuts ;
- `B4_propositions.md` : dossier consolidé (CN, PD, PR, E) ;
- `audits/AuditBCertification-lean-4.36.0.txt` : inventaire exhaustif des 450 constantes ;
- `audits/AuditBEquations-lean-4.36.0.txt` : les 18 constantes à attribution technique, état
  courant ;
- `audits/CompareB4-lean-4.36.0.txt` : comparaisons normalisées, reconstitutions historiques.

## 1. Objet et état certifié

| Élément | Valeur |
|---|---|
| Branche | `annexe-b/b4`, créée depuis `annexe-b/b3b` = `f9467ef` (B3b validé) |
| État audité | `f9467ef` plus les fichiers B4 de ce dossier ; aucun fichier `.lean` de `IWS/` modifié par B4 |
| Base | `main` = `origin/main` = `7fe0ea1`, ancêtre de `f9467ef` : la fusion sera une **avance rapide** |
| Périmètre | B1 à B3b : 5 modules (`IWS.AnnexB.Constants`, `Functionals`, `FlowEstimate`, `Dwell`, `Boundedness`) ; 3030 lignes |
| Manuscrit | dépôt IWS, tag `iws-notations-v1.0` = `6ec4905`. Le `HEAD` du dépôt IWS (`a129eb6`) a `IWS_ANNEXE_B.tex` et `IWS_PART_I.tex` identiques au tag ; arbre propre |
| Toolchain | `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0` ; `lean-toolchain` et `lake-manifest.json` identiques à `main` |

Commits du programme, un par jalon validé, linéaires au-dessus de `7fe0ea1` :

| Commit | Jalon |
|---|---|
| `0e52b34` | B0, conception, propositions et prototype |
| `6b78ec9` | B1, constantes et fonctionnelles `E`, `ℒ` |
| `8bc3826` | B2, estimation de flot effective |
| `70973b4` | B3a, temps de séjour et comptage des sauts |
| `f9467ef` | B3b, bornitude hybride conditionnelle |

`git diff main..f9467ef` ne touche que `IWS/AnnexB/*.lean` (5 fichiers nouveaux), `IWS.lean`
(+5 imports, sans autre ligne modifiée), `docs/AnnexB/`, `scripts/AuditB1.lean` à `AuditB3b.lean`
et leurs archives. Chaque module n'est touché que par le commit de son jalon (`Constants` et
`Functionals` : `6b78ec9` ; `FlowEstimate` : `8bc3826` ; `Dwell` : `70973b4` ; `Boundedness` :
`f9467ef`).

## 2. Build intégral reproductible

- **Procédure** : suppression complète de `.lake/build`, puis `lake build`. Les paquets
  `.lake/packages` restent épinglés par le manifeste.
- **Résultat** : succès, **6760 tâches**, 199 s (horloge murale, machine partagée avec les
  reconstitutions du § 4). Il y en avait 6750 en L4 ; les 10 tâches supplémentaires sont liées aux
  5 modules B.
- **Avertissements** dans les modules B : **aucun**. Seuls subsistent les avertissements
  préexistants d'autres modules (« module system » de Lake, dépréciations dans A).

- **Options** : aucun `set_option`, aucun attribut de linter, aucune augmentation de
  `maxHeartbeats` ni de `maxRecDepth` dans `IWS/AnnexB/`.
- **Jetons interdits** (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`,
  `unsafe`, `opaque`) : aucun dans `IWS/AnnexB/`.

## 3. Audit exhaustif des 5 modules

**Script nouveau** : `scripts/AuditBCertification.lean`, en lecture seule. Il reprend la
méthodologie de HK5 et de L4 (`AuditHKCertification.lean`, `AuditLCertification.lean`, non
modifiés), avec une seule extension documentée : `parentDecl` retire aussi le suffixe
`congr_simp`, pour rattacher `IWS.jumpNode.congr_simp` à `IWS.jumpNode`. Le critère « engendré »
est recopié à l'identique.

### 3.1 Catégories distinguées

- **Écrites** : déclarations du source (théorèmes, définitions, structures).
- **Privées** : aucune.
- **Engendrées** : critère de G11b plus la règle `match_n.splitter` de HK5 : lemmes d'équation
  `eq_1`, `congr_simp`, constructeurs, récurseurs, projections, `casesOn`, `recOn`, `ctorIdx`,
  `noConfusion`, `mk.inj`, `mk.injEq`, `mk.sizeOf_spec`, `match_n`, auxiliaires `_proof_n`,
  `_simp_n`, `_sizeOf`.
- **Internes** (`Name.isInternal`) : 121 engendrées. Exclues des critères ciblé et global, elles
  **restent dans l'inventaire**.
- **Objets `theorem`** : 208 écrits et 44 engendrés non internes, soit les 252 du critère global.
- **Critère ciblé** : constantes non internes (critère de `AuditB1` à `AuditB3b`).
- **Critère global** : objets `theorem` non internes (critère de `scripts/AuditAxioms.lean`).
- **Contribution globale** : variation de l'audit global due à B. Elle diffère du critère global
  appliqué à B des 3 constantes préexistantes réattribuées à B (§ 4).

### 3.2 Décomptes par module

| Jalon | Module | Écrites (thm / def / struct) | Engendrées (dont internes) | Total | Ciblé | Global |
|---|---|---|---|---|---|---|
| B1 | `Constants` | 75 (51 / 22 / 2) | 90 (56) | 165 | 109 | 60 |
| B1 | `Functionals` | 70 (61 / 9 / 0) | 24 (20) | 94 | 74 | 65 |
| B2 | `FlowEstimate` | 32 (28 / 4 / 0) | 30 (20) | 62 | 42 | 36 |
| B3a | `Dwell` | 27 (26 / 1 / 0) | 3 (2) | 30 | 28 | 26 |
| B3b | `Boundedness` | 48 (42 / 5 / 1) | 51 (23) | 99 | 76 | 65 |
| | **Total** | **252 (208 / 41 / 3)** | **198 (121)** | **450** | **329** | **252** |

### 3.3 Réconciliation par jalon

| Jalon | Écrites | Ciblé | Global (attribué) | Contribution globale | Écart |
|---|---|---|---|---|---|
| B1 | 145 | 183 | 125 | +123 | `F_A_H.eq_1`, `jumpNode.congr_simp` |
| B2 | 32 | 42 | 36 | +35 | `Mmat_apply.eq_1` |
| B3a | 27 | 28 | 26 | +26 | — |
| B3b | 48 | 76 | 65 | +65 | — |
| **B** | **252** | **329** | **252** | **+249** | 3 |

Les décomptes provisoires retenus aux validations successives sont **confirmés à l'identique** :
B1 145/183, B2 32/42, B3a 27/28, B3b 48/76 ; cumul 252/329 ; contribution 249 ; audit global 2019.

Engendrées non internes (77) :
- `Constants` (34) : structures `EnergyParams` (13 projections `def`, `mk`, `rec`, `recOn`,
  `casesOn`, `ctorIdx`, `noConfusion`, `noConfusionType`, `mk.noConfusion`, `mk.inj`,
  `mk.injEq`, `mk.sizeOf_spec`) et `EnergyHyp` (6 projections-théorèmes, `mk`, `rec`, `recOn`,
  `casesOn`) ;
- `Functionals` (4) : `quadM.eq_1`, `IWS.F_A_H.eq_1`, `IWS.fullJumpStep.eq_1`,
  `IWS.jumpNode.congr_simp` ;
- `FlowEstimate` (10) : `aM.eq_1`, `DMvec.eq_1`, `cross.eq_1`, `energyE.eq_1`, `lyapL.eq_1`,
  `IWS.Mmat.eq_1`, `IWS.DMmat.eq_1`, `IWS.Mmat_apply.eq_1`, deux `match_1_1` ;
- `Dwell` (1) : `P_nonneg_segStart.match_1_1` ;
- `Boundedness` (28) : `BoundednessHyp` (12 projections-théorèmes, `mk`, `rec`, `recOn`,
  `casesOn`), `flowBound.eq_1`, `jumpsInWindow.eq_1`, `witnessParams.eq_1`, 7
  `EnergyParams.*.eq_1`, `IWS.L_M.eq_1`, `envInv_segStart.match_1_1`.

### 3.4 Profils axiomatiques

Les 252 déclarations écrites ont le même profil `[Classical.choice, Quot.sound, propext]`
(analyse réelle, Mathlib). Aucune n'a de profil réduit.

### 3.5 Contrôles négatifs

Sur les 450 constantes : aucune déclaration `axiom`, aucun axiome hors de
`{propext, Classical.choice, Quot.sound}`, aucun `sorryAx`.

### 3.6 Imports, cycles et dépendance inverse

| Contrôle | Résultat |
|---|---|
| Modules `IWS.*` extérieurs à B (hors point d'entrée `IWS`) important un module B | **aucun** |
| … dont modules de G, de H–K, de L | aucun |
| Imports entre modules B | `Functionals → Constants`, `FlowEstimate → Functionals`, `Dwell → FlowEstimate`, `Boundedness → Dwell` (chaîne linéaire) |
| Imports de B vers l'extérieur | `Constants → IWS.Core.Preconditioner` ; `Functionals → IWS.Core.NonExplosion.HybridContinuation` ; `FlowEstimate → IWS.Core.NonExplosion.FiniteHorizonExistence`, `IWS.Core.Hybrid.WellPosedness` ; `Boundedness → IWS.Core.Hybrid.Existence` ; `Init` (listé deux fois par l'en-tête) |

- **Absence de cycle** : la relation d'import entre modules B est une chaîne ; aucun module importé
  par B n'importe B. Lean refuse les cycles ; le contrôle le confirme.
- **Absence de dépendance inverse** : aucun module certifié (A, C, D, G, scalaire, H–K, L)
  n'importe B. Seul `IWS.lean` le fait, par ses 5 lignes. B est une **feuille** du graphe.
- Les imports de A par B sont **légitimes** et ne constituent pas une circularité.
- La ligne `CIRC` de l'audit H–K est **inchangée** par B (§ 5).

## 4. Attribution : réconciliation individuelle

La section 6 de `AuditBCertification.lean` recense **18** constantes attribuées à un module B dont
la déclaration mère est déclarée dans un autre module, ou présentes dans les données de plusieurs
modules ; `ATTR-EXT` (constantes de provenance B attribuées hors de B) : **0**.
`scripts/AuditBEquations.lean` (nouveau, sur le modèle de `AuditHKEquations.lean`) imprime, pour
chacune, le hachage structurel de l'énoncé, les axiomes, l'attribution, les modules qui la
contiennent et le module de la déclaration mère.

### 4.1 Quatre notions distinctes

| Notion | Définition |
|---|---|
| **Provenance définitionnelle** | module où est déclarée la définition mère |
| **Première matérialisation** | premier état du dépôt où la constante existe dans l'environnement |
| **Attribution technique** | module auquel `getModuleIdxFor?` rattache la constante dans l'environnement importé ; quand plusieurs modules la matérialisent, un seul est retenu |
| **Contribution globale** | variation de l'audit global due à la constante |

### 4.2 Reconstitutions historiques

Les états antérieurs n'archivaient pas l'attribution des constantes engendrées. Ils ont été
**reconstruits** dans des arbres de travail détachés, hors du dépôt, avec les paquets épinglés
(procédure de HK5, § 4.5). Les scripts B4 y sont lus depuis le dépôt courant ; les audits ciblés
de chaque état sont ceux de l'état. Aucune branche ni aucun tag n'est créé ; les arbres sont
supprimés après usage.

| État | Build | Audit global | Audits ciblés de l'état | Inventaire B (nom par nom → courant) |
|---|---|---|---|---|
| `7fe0ea1` (`main`, avant B) | 6750 tâches | **1770** | — | — |
| `6b78ec9` (B1) | 6754 tâches | **1893** = 1770 + 123 | `AuditB1` identique à l'archive | 259 constantes, toutes inchangées (module, nature, critères, axiomes) |
| `8bc3826` (B2) | 6756 tâches | **1928** = 1893 + 35 | `AuditB1`, `AuditB2` identiques | 321, toutes inchangées |
| `70973b4` (B3a) | 6758 tâches | **1954** = 1928 + 26 | `AuditB1` à `AuditB3a` identiques | 351, toutes inchangées |
| `f9467ef` (B3b, courant) | 6760 tâches | **2019** = 1954 + 65 | `AuditB1` à `AuditB3b` identiques | 450 |

Toutes les valeurs reconstituées coïncident avec les rapports validés. Aucune constante B ne change
de module, de nature, de critère ou d'axiomes entre son jalon et l'état courant : l'ajout d'un
jalon B ne réattribue **aucune** constante d'un jalon B antérieur.

### 4.3 Réconciliation individuelle

L'identité des énoncés (hachage structurel `Expr.hash`) et des axiomes
(`[Classical.choice, Quot.sound, propext]`) est vérifiée **entre les états dans lesquels chaque
constante existe** : les cinq états pour les trois constantes du (a) ; à partir de sa première
matérialisation pour les autres. Pour les huit constantes du (b), seul l'état courant les contient :
aucune comparaison inter-états n'est possible, et aucune n'est revendiquée.

**(a) Trois constantes préexistantes, réattribuées à B (contribution globale nulle).**

| Constante | Provenance définitionnelle | Première matérialisation | Attribution avant B (`7fe0ea1`) | Attribution technique actuelle | Modules qui la contiennent | Jalon du changement |
|---|---|---|---|---|---|---|
| `IWS.F_A_H.eq_1` | `IWS.Core.VectorField` (A) | avant B | `AnnexC.Homogeneous` | `AnnexB.Functionals` | `AnnexB.Functionals`, `AnnexC.Homogeneous` | B1 (`6b78ec9`) |
| `IWS.jumpNode.congr_simp` | `IWS.Core.NonExplosion.JumpMechanics` (A) | avant B | `Core.Hybrid.WellPosedness` | `AnnexB.Functionals` | `AnnexB.Functionals`, `Core.Hybrid.WellPosedness` | B1 (`6b78ec9`) |
| `IWS.Mmat_apply.eq_1` | `IWS.Core.Preconditioner` (A) | avant B | `AnnexC.Reduction` | `AnnexB.FlowEstimate` | `AnnexB.FlowEstimate`, `AnnexC.Reduction`, `AnnexC.Equilibria` | B2 (`8bc3826`) |

- Ces lemmes sont **rematérialisés** à l'identique par un module B (même énoncé, mêmes axiomes) ;
  l'environnement importé n'en garde qu'un exemplaire, rattaché à B. Les modules A et C qui les
  contiennent **ne sont pas modifiés** et les contiennent toujours.
- **Contribution globale** : 0 chacune (déjà comptées dans 1770). D'où 252 au critère global
  attribué à B, et +249 de contribution nette (B1 : 125 − 2 = 123 ; B2 : 36 − 1 = 35).
- Les 1770 théorèmes antérieurs se répartissent désormais en **1767** attribués hors de B
  (902 historiques A, C, D et interopérabilité ; 226 cadre G ; 189 scalaire ; 300 H–K ; 150 L)
  et 3 attribués à B ; 1767 + 252 = 2019.

**(b) Huit lemmes d'équation matérialisés pour la première fois en B3b.**

| Constante | Provenance définitionnelle | Première matérialisation et attribution | Contribution |
|---|---|---|---|
| `EnergyParams.B.eq_1`, `EpsAdm.eq_1`, `Gbar.eq_1`, `Rinf.eq_1`, `b.eq_1`, `m0.eq_1`, `mu.eq_1` (7) | `IWS.AnnexB.Constants` (B1) | `AnnexB.Boundedness` (B3b, `f9467ef`) seulement ; **absentes** de tous les états antérieurs | +1 chacune, comptées en B3b |
| `IWS.L_M.eq_1` | **`IWS.Core.Preconditioner` (A)** | `AnnexB.Boundedness` (B3b) seulement ; absente de tous les états antérieurs, y compris `main` | +1, comptée en B3b |

**Précision** : le message de validation parle de « huit lemmes d'équation de définitions de B1 ».
La reconstitution montre que **sept** proviennent de définitions de B1 et que le huitième,
`IWS.L_M.eq_1`, provient d'une définition de **A** (`L_M`, préconditionneur). Il n'existait nulle
part avant B3b : c'est une **première matérialisation**, non un déplacement. Il est engendré par
le `simp only [… L_M …]` de `witness_energyHyp`. Le rapport B3b (§ 7) est à lire avec cette
précision.

**(c) Sept autres attributions techniques, sans déplacement** (recensées par la section 6, non
demandées nommément) :

| Constante | Provenance | Première matérialisation et attribution |
|---|---|---|
| `IWS.fullJumpStep.eq_1` | A (`Core.NonExplosion.HybridContinuation`) | B1 (`AnnexB.Functionals`) ; absente de `main` |
| `IWS.Mmat.eq_1`, `IWS.DMmat.eq_1` | A (`Core.Preconditioner`) | B2 (`AnnexB.FlowEstimate`) ; absentes avant |
| `DMvec.eq_1`, `cross.eq_1`, `energyE.eq_1`, `lyapL.eq_1` | B1 (`AnnexB.Functionals`) | B2 (`AnnexB.FlowEstimate`) ; absentes avant |

Chacune n'existe que dans un seul module, le premier qui l'a matérialisée, et sa contribution
globale (+1) est comptée dans le jalon de cette matérialisation.

### 4.4 Conclusion

- **Aucun déplacement d'attribution** n'est introduit par B3a ni B3b. Les seuls déplacements
  sont les trois du (a), introduits par B1 et B2, **à contenu identique**.
- Les 18 attributions techniques sont toutes expliquées individuellement, avec leur provenance,
  leur première matérialisation et leur contribution.
- Aucune constante de provenance B n'est attribuée hors de B (`ATTR-EXT` : 0).
- Aucune modification d'un module A ou C n'est en cause : la réattribution résulte de l'ordre
  d'import dans l'environnement global, non d'un changement de source.

### 4.5 Procédure de reconstitution

```bash
git worktree add --detach <d>/wt-<c> <c>
mkdir -p <d>/wt-<c>/.lake && ln -s "$PWD/.lake/packages" <d>/wt-<c>/.lake/packages
(cd <d>/wt-<c> && lake build)
(cd <d>/wt-<c> && lake env lean scripts/AuditAxioms.lean; for s in scripts/AuditB*.lean; do lake env lean "$s"; done)
(cd <d>/wt-<c> && lake env lean "$OLDPWD/scripts/AuditBCertification.lean")
(cd <d>/wt-<c> && lake env lean "$OLDPWD/scripts/AuditBEquations.lean")
rm <d>/wt-<c>/.lake/packages && git worktree remove --force <d>/wt-<c> && git worktree prune
```

États : `7fe0ea1`, `6b78ec9`, `8bc3826`, `70973b4`. Le champ `version` modifié localement de
`lakefile.toml` a été copié dans les arbres temporaires ; il est sans effet sur l'élaboration et le
`lakefile.toml` du dépôt n'a pas été touché. Sorties consignées dans
`audits/CompareB4-lean-4.36.0.txt`.

## 5. Comparaison normalisée des audits

Outils inchangés : `scripts/compare_audit_inventory.py` (comparaison multi-ensemble normalisée,
constante par constante) et `scripts/compare_abstract_audit.py` (format G11a). Sorties dans
`audits/CompareB4-lean-4.36.0.txt`. Classes d'écarts : **contenu**, **format**, **attribution**,
**contexte** (définitions de L4, § 5.1).

| Archive | Contenu | Format | Attribution | Contexte |
|---|---|---|---|---|
| `AuditB1`, `AuditB2`, `AuditB3a`, `AuditB3b` | **identiques octet pour octet** (183, 42, 28, 76) | 0 | 0 | — |
| `AuditAnnexG` (G11a) | identique | écarts connus F1, F2 | 0 | — |
| `AuditScalarCertification` (G11b) | identique | ligne `CHOICE` connue (listes de 177 noms égales) | 0 | — |
| `AuditScalarInstance` | identique | 0 | 0 | — |
| `AuditHKCertification` (HK5) | identique (497 constantes) | 0 | 0 | ligne `CIRC` : écart de contexte **déjà validé en L4** (import de K par L) ; **inchangé par B** |
| `AuditHKAttribution`, `AuditHKEquations` | identiques | 0 | 0 | — |
| `AuditHK1a`, `AuditHK1b` | identiques octet pour octet | 0 | 0 | — |
| `AuditHK2` à `AuditHK4` | identiques | en-têtes | 0 | — |
| `AuditLCertification` (L4) | identique (222 constantes ; lignes `CIRC` et `ATTR` égales) | en-tête | 0 | — |
| `AuditL1` à `AuditL3` | identiques octet pour octet | 0 | 0 | — |
| `AuditLeanForControl` | identique octet pour octet | 0 | 0 | — |
| 25 lignes historiques (`#print axioms`, A, C, D) | **identiques, nom par nom** | 0 | 0 | — |
| `AuditAxioms` (global) | **2019** = 1770 + 249 | — | 3 réattributions (§ 4.3 a) | — |

Aucun écart de contenu n'est introduit par B. Les deux seuls écarts hors format, `CIRC` (HK5) et
`CHOICE` (G11b), sont antérieurs à B et déjà validés.

**Remarque sur les réattributions.** Les trois constantes du § 4.3 (a) n'apparaissent dans aucun
audit ciblé ou exhaustif antérieur (C et A n'ont pas d'inventaire par constante engendrée ; H–K, G
et L ne les contiennent pas). Leur réattribution n'affecte donc que le total global, sans écart
dans aucune archive.

## 6. Intégrité

| Élément | Contrôle | Résultat |
|---|---|---|
| `main`, `origin/main` | `git rev-parse` après `git fetch --prune --tags` | `7fe0ea1`, égaux |
| Avance rapide | `git merge-base --is-ancestor main HEAD` | vrai |
| `lean-toolchain`, `lake-manifest.json` | `git diff main..HEAD` | inchangés (`v4.36.0`) |
| `tex/` | `git diff main..HEAD -- tex` | inchangé |
| Manuscrit (dépôt IWS) | `HEAD` = `a129eb6` ; `git diff iws-notations-v1.0 HEAD` sur `IWS_ANNEXE_B.tex` et `IWS_PART_I.tex` ; `git status` | identiques au tag ; arbre propre |
| Modules certifiés (A, C, D, G, scalaire, H–K, L, analyse, interopérabilité, vendorisés) | `git diff main..HEAD` | inchangés |
| Scripts et archives historiques | `git diff main..HEAD`, `git status` | inchangés. Ajouts B4 : 2 scripts, 3 archives, 3 documents |
| `lakefile.toml` | empreinte SHA-1 du diff local | `6c154e3…`, identique ; non indexé |
| Tags locaux | `git tag -l` | 7 tags, objets et cibles inchangés |
| Tags distants | `git ls-remote --tags` | 6 tags publiés, inchangés ; `annex-a-certified-v4.33.1` **non publié** |
| Branches | — | `annexe-b/b0-conception` à `annexe-b/b3b` poussées ; `annexe-b/b4` locale |
| Arbres de travail | `git worktree list` | seul le dépôt principal |

## 7. Bilan scientifique

**B1 à B3b certifient la bornitude énergétique conditionnelle de l'annexe B** sur les objets
certifiés de A, réutilisés sans modification.

1. **Équivalence et coercivité des fonctionnelles** : `c⁻E ≤ ℒ ≤ c⁺E`, `c± = 1 ± 2ε/√m₀`
   (`lyapL_equiv`) ; coercivité en `H` et `V` (`sqH_le_lyapL`, `norm_H_le_lyapL`, …) ; constantes
   plus fines `1 ± ε/√m₀` en enrichissement (E-B-c±).
2. **Effet énergétique exact des sauts** : `E⁺ ≤ E⁻` exactement (`energyE_fullJumpStep_le`) ;
   `ℒ⁺ ≤ (1+q)ℒ⁻` (`lyapL_fullJumpStep_le`) ; forme précise `(1-r_V)/(1+r_V)` (E-B-saut).
3. **Portée algébrique de `(S)` ⇔ ∃ ε admissible** (E-B-S) : équivalence sous `m₀ > 0`,
   purement algébrique. `(S)` n'est **pas** présentée comme nécessaire à la bornitude.
4. **Indépendance de la borne de trace** envers la bornitude énergétique : `‖τ_i‖ ≤ τ̄` se propage
   à tout le domaine hybride sans hypothèse énergétique (PR-B-trace).
5. **Passage rigoureux de la dérivée formelle à l'estimation de flot** : dérivée presque partout,
   continuité absolue, lemme de comparaison `le_of_ae_hasDerivAt_le_linear` ; `lyapL_le_step`,
   `lyapL_le_finalFlow`.
6. **Conservation de l'entrée mesurable bornée** : l'hypothèse `FlowHyp` de A est conservée telle
   quelle ; aucune régularité supplémentaire de `u`.
7. **Temps de séjour sans division** : `(1-r_P)Θ ≤ ν(K)(t_k - t_j)` (`dwell_le`) ; `ν = 0` admis
   (PD-B-ν).
8. **Comptage conditionnel des sauts** : au plus `N` sauts par fenêtre sous l'enveloppe sur les
   seuls segments pré-saut (`card_jumps_window_le`) ; indépendant de `(S)`, de la trace et du
   signe de `ζ`.
9. **Fermeture non circulaire de l'induction hybride** : récurrence sur l'indice hybride avec
   invariant compté (PR-B-franch, levé) ; non-Zénonicité non utilisée dans la bornitude ; aucune
   généralisation aux exécutions zénoniques.
10. **Bornitude conditionnelle sur tout le domaine hybride** : `ℒ ≤ R̂` en tout point `(t,j)` de
    toute exécution de Carathéodory, sous CN-B-ZR et CN-B-ζ (`lyapL_le_Rhat`) ; bornes sur `H_i`,
    `V_i` ; retour sous `R` aux frontières ; corollaire `(Z_R^♯)`.
11. **Non-vacuité des hypothèses** : un témoin conjoint, `λ = 0`, sans forçage (`exists_witness`),
    sous trace initiale nulle ; occurrence effective de sauts non établie.

**Quatre notions distinctes.** Seule la **bornitude** est certifiée. Ne sont revendiquées ni la
**convergence**, ni la **stabilité asymptotique**, ni l'**existence d'un attracteur**.

**Question ouverte préservée** : la bornitude dans le **régime principal `λ = 2`** n'est pas
démontrée ; aucun énoncé Lean ne la suggère ; `(S)` n'y est pas satisfaite numériquement
(`[PROP-NUM]`, non formalisé). Rien n'est revendiqué pour `B > 0` sans témoin.

## 8. Périmètre de la certification

- **Certifié** : B1 à B3b, sous les hypothèses déclarées (`EnergyHyp`, `BoundednessHyp`, `ZRwin`
  ou `ZRsharp`).
- **Corrections et précisions** : CN-B-ZR, CN-B-ζ, PD-B-C, PD-B-ν, PR-B-A, PR-B-franch, PR-B-trace
  (`B4_propositions.md`).
- **Exclus** : optimisation des constantes, nouvelle fonctionnelle de Lyapunov, résultats
  numériques, régime `λ = 2`, B5, G10b, volume II, réserves de recherche. K3, OI-K1, OI-K2,
  R-G0-17 et S1/N5 restent ouverts.

## 9. Fichiers créés par B4

| Fichier | Nature |
|---|---|
| `scripts/AuditBCertification.lean` | **nouveau** : audit exhaustif, imports, attribution |
| `scripts/AuditBEquations.lean` | **nouveau** : constantes à attribution technique, par état |
| `audits/AuditBCertification-lean-4.36.0.txt` | **nouvelle** archive (en-tête descriptif ; listes repliées recollées) |
| `audits/AuditBEquations-lean-4.36.0.txt` | **nouvelle** archive |
| `audits/CompareB4-lean-4.36.0.txt` | **nouvelle** archive de comparaison et de reconstitution |
| `docs/AnnexB/B4_certification.md`, `B4_correspondance.md`, `B4_propositions.md` | ce dossier |

Aucun module `.lean` de `IWS/`, aucun script ou inventaire historique, aucun manuscrit, aucune
copie `tex/`, ni `lakefile.toml` n'est modifié. Les ajouts au `README.md` et à
`audits/AuditAxioms-lean-4.36.0.txt` du § 10, validés, sont appliqués dans le commit B4 (section
ajoutée en fin d'archive, sans modification des lignes antérieures).

## 10. Ajouts validés (appliqués dans le commit B4)

### 10.1 `README.md`

**Après** le paragraphe « L'**Annexe L** … » de l'introduction :

> L'**Annexe B** (bornitude énergétique conditionnelle) : formalisée et validée jalon par jalon
> (B1 à B3b) ; certification B4 validée, tag `annex-b-certified-v4.36.0` (posé après les contrôles
> sur `main`) ; voir la section « Annexe B ↔ Lean ».

**Nouvelle section**, après « Annexe L ↔ Lean » :

> ## Annexe B ↔ Lean
>
> Statut : B1 à B3b validés ; certification B4 validée (tag `annex-b-certified-v4.36.0`).
> Dossier : `docs/AnnexB/B4_certification.md` ; correspondance exhaustive :
> `docs/AnnexB/B4_correspondance.md` ; propositions consolidées : `docs/AnnexB/B4_propositions.md` ;
> conception : `docs/AnnexB/B0_conception.md` ; rapports d'étape `B1_rapport.md` à `B3b_rapport.md`.
>
> | Jalon | Fichier | Objet |
> |---|---|---|
> | B1 | `AnnexB/Constants.lean`, `AnnexB/Functionals.lean` | Constantes, `(S)` ⇔ ε admissible, fonctionnelles `E` et `ℒ`, équivalence, effet exact des sauts, dérivée formelle (CN-B-ζ) |
> | B2 | `AnnexB/FlowEstimate.lean` | Estimation de flot effective sur les segments (entrée mesurable bornée), borne de trace sur le domaine hybride |
> | B3a | `AnnexB/Dwell.lean` | Temps de séjour sans division, comptage conditionnel des sauts (PD-B-ν) |
> | B3b | `AnnexB/Boundedness.lean` | Majorant affine, fenêtres, induction hybride non circulaire (PR-B-franch), `ℒ ≤ R̂` sur tout le domaine hybride (CN-B-ZR), bornes sur `H`, `V`, témoin conjoint |
>
> **Portée.** **Bornitude** conditionnelle seulement, sous `(S)`, `0 ≤ ζ` et `(Z_R^♯)` corrigée
> (ou `ZRwin`) ; ni convergence, ni stabilité asymptotique, ni attracteur. La bornitude dans le
> régime principal `λ = 2` reste une **question ouverte** ; les déficits numériques et les
> simulations ne sont pas formalisés. Témoin de non-vacuité pour `λ = 0` sans forçage seulement ;
> rien pour `B > 0`. Exclus : optimisation des constantes, nouvelle fonctionnelle de Lyapunov, B5,
> G10b, volume II, réserves de recherche.
>
> **Audit (B4).** `scripts/AuditBCertification.lean`, sortie dans
> `audits/AuditBCertification-lean-4.36.0.txt` : 252 déclarations écrites (aucune privée) et
> 198 constantes engendrées, soit 450 constantes ; 329 selon le critère des audits ciblés ; 252
> théorèmes attribués à B selon le critère de l'audit global, dont 3 préexistants réattribués
> (`F_A_H.eq_1`, `jumpNode.congr_simp`, `Mmat_apply.eq_1`), soit une contribution nette de 249.
> Axiomes `{propext, Classical.choice, Quot.sound}` seulement, aucun `sorryAx`, aucune déclaration
> `axiom`. Aucun module certifié n'importe B. Attribution : `scripts/AuditBEquations.lean`.

**Dans** « Dépendances logiques du théorème final », après la note L :

> *Annexe B (5 décembre 2026, certification B4)* : après build intégral propre (6760 tâches), le
> même script audite 2019 théorèmes : les 1770 précédents, inchangés en contenu, et 249 nouveaux.
> Trois lemmes engendrés préexistants étant désormais attribués à B, 1767 sont attribués hors de B
> et 252 aux cinq modules de B (B1 125, B2 36, B3a 26, B3b 65). Axiomes inchangés, aucun
> `sorryAx`.

### 10.2 `audits/AuditAxioms-lean-4.36.0.txt` (section à ajouter en fin de fichier)

```
-- Annexe B (dossier de certification B4, 5 décembre 2026 ; branche annexe-b/b4, contenu f9467ef ; section validée)
-- Rejeu de scripts/AuditAxioms.lean après build intégral propre (suppression de .lake/build, 6760 tâches) :
2019 théorèmes IWS audités; axiomes utilisés: [Quot.sound, Classical.choice, propext]; avec sorryAx: []
--   dont 1767 hors annexe B (les 1770 précédents, inchangés en contenu ; 902 historiques, 226 cadre abstrait G,
--   189 instanciation scalaire, 300 H–K, 150 L) et 252 attribués aux 5 modules de B (critère du script ;
--   B1 125, B2 36, B3a 26, B3b 65). Contribution nette de B : 249 (B1 123, B2 35, B3a 26, B3b 65).
--   Trois lemmes engendrés préexistants, à énoncé et axiomes identiques, sont désormais attribués à B :
--   IWS.F_A_H.eq_1 (AnnexC.Homogeneous → AnnexB.Functionals), IWS.jumpNode.congr_simp (Core.Hybrid.WellPosedness
--   → AnnexB.Functionals), IWS.Mmat_apply.eq_1 (AnnexC.Reduction → AnnexB.FlowEstimate) ; voir audits/CompareB4-lean-4.36.0.txt.
--   Les 25 lignes d'audit ciblé ci-dessus ont été rejouées à l'identique ; AuditLeanForControl, AuditB1 à AuditB3b,
--   AuditL1 à AuditL3, AuditHK1a, AuditHK1b identiques octet pour octet ; AuditLCertification, AuditScalarInstance,
--   AuditHK2 à AuditHK4, AuditHKAttribution, AuditHKEquations identiques en contenu ; AuditScalarCertification et AuditAnnexG
--   identiques en contenu (écarts de format connus) ; AuditHKCertification : 497 constantes identiques, écart de contexte CIRC
--   déjà validé en L4, inchangé par B.
-- Audit exhaustif B : scripts/AuditBCertification.lean, sortie dans audits/AuditBCertification-lean-4.36.0.txt :
--   450 constantes = 252 déclarations écrites (aucune privée) + 198 engendrées (121 internes) ; 329 selon le critère des audits ciblés ;
--   aucune déclaration `axiom` ; aucun axiome hors {propext, Classical.choice, Quot.sound} ; aucun sorryAx ;
--   aucun module IWS hors de B n'importe un module B (hors point d'entrée IWS) ; 18 attributions techniques réconciliées
--   individuellement (scripts/AuditBEquations.lean), dont 3 réattributions héritées de B1 et B2 et aucune introduite par B3a ou B3b.
```

Les 902 historiques valent 905 − 3 (les trois réattributions concernent des constantes de A et C).

## 11. Tag et procédure de fusion (validés)

**Tag** : `annex-b-certified-v4.36.0`, **annoté**, placé exactement sur le commit B4 intégré à
`main` et contrôlé. Message :

> Annexe B (bornitude énergétique conditionnelle) certifiée : 252 déclarations écrites
> (450 constantes ; 252 théorèmes attribués, contribution nette 249), axiomes {propext,
> Classical.choice, Quot.sound}, Lean/Mathlib v4.36.0. Couvre les fonctionnelles E et ℒ et leur
> équivalence, l'effet exact des sauts, l'estimation de flot effective avec entrée mesurable
> bornée, le temps de séjour sans division, le comptage conditionnel des sauts, l'induction
> hybride non circulaire et la bornitude ℒ ≤ R̂ sur tout le domaine hybride de toute exécution de
> Carathéodory de A, avec les corrections CN-B-ZR et CN-B-ζ, et un témoin de non-vacuité (λ = 0,
> sans forçage). Décomptes : 252 déclarations écrites (208 théorèmes, 41 définitions, 3
> structures, aucune privée), 198 engendrées (121 internes), 450 constantes, 329 au critère ciblé,
> 252 au critère global, contribution nette 249, audit global IWS 2019. Formulation à fenêtre finie
> (ZRwin : T > 0, T·ν(R̂) ≤ (1−r_P)Θ, r_J e^{−2aT} ≤ 1/2, 2 r_J R_∞ ≤ R ; ν = 0 admis ; ZRsharp en
> corollaire si ν(R̂) > 0). Fermeture non circulaire : récurrence sur l'indice hybride avec
> invariant compté, sans hypothèse sur l'état post-saut ni usage de la non-Zénonicité.
> Certification conditionnelle : bornitude seulement, sous (S), 0 ≤ ζ et (Z_R^♯) corrigée ; ni
> convergence, ni stabilité asymptotique, ni attracteur ; (S) n'est pas présentée comme
> nécessaire. Le régime principal λ = 2 reste une question ouverte ; rien n'est revendiqué pour
> B > 0 ni pour les résultats numériques.

**Procédure validée** :
1. Appliquer les ajouts du § 10, puis committer les fichiers B4 sur `annexe-b/b4`, sans
   `lakefile.toml`. Pousser cette branche.
2. `git fetch --prune --tags`. Vérifier que `main` = `origin/main` = `7fe0ea1` et que `7fe0ea1`
   est ancêtre de la branche (`git merge-base --is-ancestor`).
3. Fusionner par **avance rapide seulement** : `git checkout main`, puis
   `git merge --ff-only annexe-b/b4`.
   - En cas de refus, s'arrêter et signaler, sans rebase ni commit de fusion.
   - La modification locale de `lakefile.toml` reste dans l'arbre de travail, non commitée. Si
     elle empêche le changement de branche, s'arrêter et signaler.
4. Contrôles sur `main`, avant tout tag :
   - suppression de `.lake/build`, puis `lake build` complet ;
   - rejeu de `AuditBCertification`, `AuditBEquations` et de `AuditB1` à `AuditB3b` ;
   - rejeu de tous les autres audits archivés (`AuditLCertification`, `AuditL1` à `AuditL3`,
     audits H–K, `AuditAnnexG`, `AuditScalarCertification`, `AuditScalarInstance`,
     `AuditLeanForControl`, `AuditAxioms`) et des 25 audits ciblés ;
   - comparaison avec `audits/` par `compare_audit_inventory.py` et
     `compare_abstract_audit.py` ; seuls écarts admis hors format : `CIRC` (HK5) et `CHOICE` (G11b),
     déjà validés ;
   - contrôle des jetons interdits et des tags existants.
5. Seulement si tout est conforme : créer le tag annoté sur `main`. Pousser `main` et ce seul tag
   (`git push origin main refs/tags/annex-b-certified-v4.36.0`).
6. Conserver les branches `annexe-b/*`.
7. Ne déplacer aucun tag existant. Ne pas publier ni modifier `annex-a-certified-v4.33.1`. Ne pas
   toucher au tag `iws-notations-v1.0` du dépôt IWS.
8. Consigner le résultat dans un rapport de clôture `B4_cloture.md`, commité au-dessus du commit
   certifié.

## 12. Anomalies et difficultés

- **Mathématiques** : aucune anomalie nouvelle. PR-B-franch est levé (validation de B3b).
- **Documentaire** : `IWS.L_M.eq_1` provient de A et non de B1 (§ 4.3 b) ; précision apportée
  sans modification du rapport B3b validé.
- **Techniques**, sans effet sur le contenu :
  - `parentDecl` étendu à `congr_simp` dans le nouveau script (§ 3) ;
  - l'en-tête de module liste `Init` deux fois pour chaque module B (artefact) ;
  - lors des reconstitutions, une première passe a omis les audits de l'état `7fe0ea1` (motif de
    fichiers sans correspondance sous `zsh`) ; ils ont été rejoués dans le même arbre avant sa
    suppression ;
  - les archives `AuditB1` à `AuditB3b` n'ont pas d'en-tête descriptif (sortie brute) ; les
    nouvelles archives en portent un, que le comparateur ignore.
