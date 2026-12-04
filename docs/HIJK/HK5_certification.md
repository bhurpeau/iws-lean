# Programme H–K — HK5 : dossier de certification de la couche abstraite

Date : 4 décembre 2026. Statut : **validé** (message « HK5 — Validation définitive et publication de la certification H–K » ; étapes antérieures : messages « Programme H–K — Validation de
HK4, clôture de K et préparation de HK5 » et « HK5 — Validation intermédiaire des arbitrages
d'audit » ; résultats intermédiaires et règle `splitter` validés ; message « HK5 — Dernières
vérifications historiques » : compléments du § 3, classification des auxiliaires privés du `match`
de `phi` et `AuditHKEquations.lean` validés).

**Décomptes réconciliés retenus** : 314 déclarations écrites (233 théorèmes, 78 définitions,
3 inductifs) ; 183 constantes engendrées, dont 61 internes ; 497 constantes exhaustivement
auditées ; 436 selon le critère ciblé ; 300 théorèmes selon le critère global ; 1620 dans l'audit
global IWS. La fusion dans `main` et le tag suivent la procédure du
§ 10 ; le résultat est consigné dans `HK5_cloture.md`.

Documents associés :
- `HK5_correspondance.md` : table exhaustive manuscrit ↔ Lean, avec statuts ;
- `HK5_propositions.md` : dossier consolidé des corrections, précisions et enrichissements ;
- `audits/AuditHKCertification-lean-4.36.0.txt` : inventaire exhaustif des 497 constantes ;
- `audits/AuditHKAttribution-lean-4.36.0.txt` : attribution et provenance des constantes
  matérialisées ;
- `audits/AuditHK2-lean-4.36.0.txt` à `AuditHK4-lean-4.36.0.txt` : premières archives des audits
  ciblés HK2 à HK4 ;
- `audits/CompareHK5-lean-4.36.0.txt` : comparaisons normalisées, reconstitutions historiques et
  contrôle des lemmes d'équation par état ;
- `audits/AuditHKEquations-lean-4.36.0.txt` : contrôle des lemmes d'équation sur l'état courant.

## 1. Objet et état certifié

| Élément | Valeur |
|---|---|
| Branche | `annexe-hijk/hk5`, créée depuis `annexe-hijk/hk4` = `c51301c` (clôture de K) |
| État audité | `c51301c` plus les fichiers HK5 de ce dossier (aucun fichier `.lean` de `IWS/` modifié) |
| Base | `main` = `origin/main` = `862883a`, ancêtre de `c51301c` : la fusion sera une **avance rapide** |
| Périmètre | HK1a, HK1b, HK2, HK3a, HK3b, HK4 : 21 modules |
| Manuscrit | dépôt IWS, tag `iws-notations-v1.0` = `6ec4905` ; annexes H à K identiques au tag |
| Toolchain | `leanprover/lean4:v4.36.0` ; Mathlib `v4.36.0` ; `lean-toolchain`, `lake-manifest.json` identiques à `main` |

Commits du programme, un par jalon validé et un par clôture, linéaires au-dessus de `862883a` :

| Commit | Jalon | Commit | Jalon |
|---|---|---|---|
| `71a8670` | HK0, conception | `73bb25b` | HK3a |
| `dd82fb5` | HK1a | `a4e581f` | HK3b |
| `de11235` | HK1b | `f4c44c2` | clôture de J |
| `1126257` | clôture de H | `d9f01c5` | HK4 |
| `c2f2ea1` | HK2 | `c51301c` | clôture de K |
| `4828cdb` | clôture de I | | |

Chacun des 21 fichiers `.lean` du programme et chacun des six scripts ciblés n'est touché que par
son propre commit de validation.

## 2. Build intégral reproductible

- **Procédure** : suppression complète de `.lake/build`, puis `lake build` ; les paquets
  `.lake/packages` restent épinglés par le manifeste.
- **Résultat** : succès, **6740 tâches**, 165 s (horloge murale). Il y avait 6694 tâches en G11b ;
  les 46 tâches supplémentaires sont liées aux 21 modules H–K.
- **Avertissements** : dans les 21 modules H–K, seulement ceux du « module system » de Lake
  (imports Mathlib), communs au projet. Aucun autre avertissement.
- **Options** : aucun `set_option` dans les 21 modules.

## 3. Audit exhaustif des 21 modules

**Outil.** `scripts/AuditHKCertification.lean` (**nouveau**). Le critère « engendré » est celui de
`scripts/AuditScalarCertification.lean` (G11b), complété d'**une** règle documentée : le
séparateur de filtrage `f.match_n.splitter`, produit par la compilation d'un `match`, est engendré.

**Règle `splitter` : justification et périmètre** (arbitrage validé).
- **Cas unique.** `IWS.AnnexH.Toy.phi.match_1.splitter` (nature `def`, axiomes
  `[Classical.choice, Quot.sound, propext]`) est produit par Lean lors de la compilation du `match`
  de la définition `phi` du jouet H, avec ses quatre équations privées `phi.match_1.eq_1` à `eq_4`.
  Il n'a pas de contenu mathématique propre. Le cadre de G n'en produisait pas.
- **Périmètre.** La règle classe engendrée une constante de dernier composant `splitter` dont le
  composant précédent est `match_n`. Elle ne s'applique à aucune autre constante des 21 modules,
  et à aucun module hors du programme : les scripts de G (`AuditAnnexG`,
  `AuditScalarCertification`) ne sont ni modifiés ni réinterprétés.
- **Privé ≠ engendré.** Le caractère **privé** est une propriété de **visibilité** du nom (préfixe
  `_private`). Le caractère **écrit** ou **engendré** est une propriété d'**origine** : déclaration
  de la source, ou constante produite par l'élaborateur. Les deux sont indépendants : G10a contient
  3 déclarations écrites privées ; les cinq constantes privées de H–K (`splitter` et quatre
  équations) sont engendrées, et elles sont privées parce que le `match` auxiliaire l'est. Le
  critère « engendré » de G11b classait déjà les quatre équations (`isInternalDetail`) ; seul le
  séparateur lui échappait.
- **Effet.** Sans la règle, le décompte donnerait 315 déclarations « écrites », dont une privée ;
  avec elle, il coïncide exactement, jalon par jalon, avec les rapports validés (314).
- **Conservation.** La constante reste dans l'inventaire exhaustif (ligne `INV`, marquée
  `[private] [engendrée]`), dans les profils et dans les contrôles négatifs. Elle est exclue du
  critère ciblé et du critère global, comme tout nom privé (`isInternal`).

Aucun script historique, de G ou ciblé n'est modifié. Les lemmes d'équation `eq_n` sont des
constantes engendrées ; ils **restent** dans l'inventaire.

**Décompte exact par jalon.** Quatre unités distinctes, qui ne s'additionnent pas entre elles :

| Jalon | Écrites | dont `theorem` | Engendrées | Total | Critère ciblé | Critère global | Rapporté (écrites) |
|---|---|---|---|---|---|---|---|
| HK1a | 26 | 24 | 15 | 41 | 28 | 25 | 26 |
| HK1b | 60 | 41 | 48 | 108 | 99 | 60 | 60 |
| HK2 | 77 | 53 | 60 | 137 | 130 | 75 | 77 |
| HK3a | 57 | 45 | 16 | 73 | 64 | 51 | 57 |
| HK3b | 61 | 48 | 26 | 87 | 71 | 57 | 61 |
| HK4 | 33 | 22 | 18 | 51 | 44 | 32 | 33 |
| **Total** | **314** | **233** | **183** | **497** | **436** | **300** | **314** |

- *Écrites* : déclarations de la source, aucune privée.
- *Critère ciblé* : constantes non internes, critère des scripts `AuditHK*.lean` ; attribution
  effective dans l'environnement complet.
- *Critère global* : objets `theorem` non internes, critère de `scripts/AuditAxioms.lean`.

Le détail par module figure dans l'archive (`MOD | …`).

**Différences entre les critères.** Les unités sont emboîtées :
`300 (global) ⊂ 436 (ciblé) ⊂ 497 (exhaustif)`.
- **497 → 436 : 61 constantes.** Le critère ciblé, comme le critère global, exclut les noms
  **internes** (`Name.isInternal` : un composant commence par `_`, ce qui inclut les noms privés).
  Les 61 constantes exclues sont toutes **engendrées** (aucune écrite), 48 `theorem` et 13 `def` :

  | Famille | Nombre | Origine |
  |---|---|---|
  | `…._simp_n` | 37 | lemmes auxiliaires produits par `simp` |
  | `…._proof_n` | 7 | preuves auxiliaires de définitions (par exemple `traceModel._proof_1`) |
  | `_sizeOf_n`, `_sizeOf_inst` | 6 | taille des inductifs `Ep` (H, I) et `St` (I) |
  | `_impl`, `_flat_ctor`, `_unsafe_rec`, `_sunfold`, `_f` | 6 | compilation des définitions récursives et des constructeurs |
  | `phi.match_1.eq_1` à `eq_4`, `phi.match_1.splitter` (privés) | 5 | compilation du `match` de `phi` |

  Par jalon : HK1a 13, HK1b 9, HK2 7, HK3a 9, HK3b 16, HK4 7.
- **436 → 300 : 136 constantes.** Le critère global ne retient que les objets `theorem` :
  sont exclues les 81 déclarations écrites qui ne sont pas des `theorem` (78 `def`, 3 inductifs)
  et les 55 constantes engendrées non internes qui ne sont pas des `theorem` (constructeurs,
  récurseurs, projections, `noConfusion`…) ; 81 + 55 = 136.
- **Composition.** 436 = 314 écrites + 122 engendrées non internes ; 300 = 233 `theorem` écrits
  + 67 `theorem` engendrés non internes (`eq_n`, `injEq`, `ext_iff`…).

**Profils axiomatiques des 314 déclarations écrites.**

| Axiomes | Déclarations |
|---|---|
| `[Classical.choice, Quot.sound, propext]` | 231 |
| `[Quot.sound, propext]` | 22 |
| `[propext]` | 8 |
| `[Quot.sound]` | 2 (`omegaH_indep`, `omegaHat_indep`) |
| `[Classical.choice]` | 1 (`exists_factor_image_iff`) |
| aucun | 50 |

`Classical.choice` est majoritairement **hérité de Mathlib** : réels, topologie, composantes
connexes (`connectedComponentIn`), dérivées. Les utilisations explicites (choix d'une
factorisation dans `exists_factor_iff`, raisonnement classique) ne changent pas le profil.
L'indispensabilité logique du choix n'est pas affirmée.

**Contrôles négatifs.**
- Aucune déclaration `axiom` ; aucun axiome hors de `{propext, Classical.choice, Quot.sound}` ;
  aucun `sorryAx`.
- La recherche textuelle de `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`,
  `extern`, `unsafe`, `partial` et `opaque` (mots entiers) dans les 21 fichiers ne renvoie rien.
  Aucun `set_option`.

**Non-circularité.** Aucun module `IWS.*` antérieur au programme n'importe un module H–K, à
l'exception du point d'entrée `IWS.lean`. En particulier, ni G, ni A, ni C, ni D ne dépendent du
programme. Les 24 imports internes au programme suivent l'ordre des jalons (HK1a → H → I → J → K ; HK3a → HK3b) : aucun module n'importe un module d'un jalon postérieur.

## 4. Réconciliation avec l'audit global

| Unité | Valeur | Source |
|---|---|---|
| Audit global, avant le programme (G11b) | 1320 | archive |
| Critère global des modules H–K | **300** = 25 + 60 + 75 + 51 + 57 + 32 | `AuditHKCertification` |
| Audit global actuel | **1620** = 1320 + 300 | `AuditAxioms` |
| Suite historique de l'audit global | 1320 → 1345 → 1405 → 1480 → 1533 → 1588 → 1620 | rapports HK1a à HK4 |
| Accroissements historiques | +25, +60, +75, **+53**, **+55**, +32 | idem |

Les accroissements de HK3a (+53) et HK3b (+55) diffèrent des valeurs par jalon actuelles (51 et 57)
de deux unités, dans des sens opposés et pour un total identique (108). L'écart est expliqué au § 5.

## 5. Comparaison normalisée des audits et attribution

**Outils (nouveaux).**
- `scripts/compare_audit_inventory.py` : comparaison générique, constante par constante (en
  multi-ensembles), d'une archive et d'un rejeu, après une normalisation de **format** identique
  pour les deux sources. Les écarts sont classés en **attribution** (même constante, même nature et
  mêmes axiomes, module d'attribution différent) et **contenu** (tout autre écart).
- `scripts/AuditHKAttribution.lean` : pour chaque constante H–K, le module d'attribution, la
  **provenance définitionnelle** (module de la déclaration mère) et la liste de tous les modules
  dont les données contiennent la constante.

**Mécanisme.** Lean matérialise les lemmes d'équation `f.eq_n` **à la demande**, dans le premier
module qui les utilise, et non dans le module qui déclare `f`. Si plusieurs modules importés les
matérialisent, l'environnement n'en garde qu'un exemplaire, attribué à l'un d'eux selon l'ordre
de chargement. Un audit ciblé par module peut donc voir une constante changer de module quand de
nouveaux modules sont importés, sans aucun changement d'énoncé.

**Constantes concernées** (`AuditHKAttribution`, 9 constantes, toutes des lemmes d'équation) :

| Constante | Provenance | Présente dans | Attribution actuelle | Effet sur les jalons |
|---|---|---|---|---|
| `IWS.AnnexJ.sigOpen.eq_1` | `Cells` (HK3a) | `AnnexJ.Toy` (HK3a), `Fold` (HK3b) | `Fold` | HK3a → HK3b |
| `IWS.AnnexJ.respFront.eq_1` | `Cells` (HK3a) | `AnnexJ.Toy` (HK3a), `Fold`, `Transitions` (HK3b) | `Transitions` | HK3a → HK3b |
| `IWS.AnnexHIJK.traceModel.eq_1` | `Trace` (HK4) | `AnnexK.Toy` (HK4) seulement | `AnnexK.Toy` | aucun (même jalon) |
| `IWS.Analysis.IsSwitch.eq_1` | `SwitchLocalization` (HK1a) | `AnnexJ.Cells` (HK3a) | `Cells` | compté en HK3a depuis HK3a ; inchangé |
| `IWS.AnnexH.{Extinct, hproj, omegaH}.eq_1`, `writeMap.eq_1` | `Framework`, `SurvivingContent` (HK1b) | `AnnexH.Toy` (et `AnnexI.Nesting` pour `omegaH`) | `AnnexH.Toy` | aucun (même jalon) |
| `IWS.AnnexI.omegaHat.eq_1` | `AnnexI.Framework` (HK2) | `Nesting`, `AnnexI.Toy` | `Nesting` | aucun (même jalon) |

Les trois lemmes à surveiller n'ont pas d'axiome (`sigOpen.eq_1`, `respFront.eq_1`) ou ont
`[Quot.sound, propext]` (`traceModel.eq_1`).

**Reconstitutions historiques.** Les états `c2f2ea1` (HK2), `73bb25b` (HK3a) et `a4e581f` (HK3b),
qui n'avaient pas d'archive, ont été reconstruits dans des arbres de travail détachés, hors du
dépôt, avec les paquets épinglés. Ils ont été audités par leurs propres scripts et par les deux
scripts HK5, puis comparés aux sorties actuelles. Les arbres de travail sont supprimés après
usage ; aucune référence ni aucun tag n'est créé.

| État reconstitué | Build | Audits ciblés de l'époque | Audit global | Attribution des deux `eq_1` de J |
|---|---|---|---|---|
| `c2f2ea1` (HK2) | 6718 tâches | HK1a 28, HK1b 99, HK2 130 | 1480 | — |
| `73bb25b` (HK3a) | 6728 tâches | HK1a 28, HK1b 99, HK2 130, **HK3a 66** | 1533 | `AnnexJ.Toy` seul (HK3a) |
| `a4e581f` (HK3b) | 6734 tâches | HK1a 28, HK1b 99, HK2 130, **HK3a 64**, **HK3b 71** | 1588 | `Fold`, `Transitions` (HK3b), aussi présents dans `AnnexJ.Toy` |
| `c51301c` (rejeu) | 6740 tâches | idem, HK4 44 | 1620 | idem |

Les valeurs reconstituées coïncident toutes avec les rapports validés : HK3a 66 à son commit, 64 dès
que HK3b est importé ; global 1533 = 1480 + 53, puis 1588 = 1533 + 55. Les fichiers de HK3a sont
identiques dans les deux états : seul l'ensemble des modules importés change.

**Vérification nom par nom** des inventaires `AuditHKCertification` (reconstitution → rejeu). La
clé est le nom complet. Le contenu comparé est la nature, le caractère privé, écrit ou engendré,
les critères et les axiomes triés.
- `c2f2ea1` : 286 constantes, toutes présentes et inchangées ; 211 constantes nouvelles (HK3a 73,
  HK3b 87, HK4 51).
- `73bb25b` : 361 constantes, toutes présentes et inchangées ; **2 déplacements d'attribution** à
  contenu identique, `sigOpen.eq_1` (`AnnexJ.Toy` → `Fold`) et `respFront.eq_1` (`AnnexJ.Toy` →
  `Transitions`). Il y a 136 constantes nouvelles (HK3b 85, HK4 51) ; 85 + 2 = 87.
- `a4e581f` : 446 constantes, toutes présentes et inchangées ; 51 constantes nouvelles (HK4).

Les audits ciblés reconstitués HK2 (`c2f2ea1`), HK3a (`a4e581f`) et HK3b (`a4e581f`) sont
**identiques** aux rejeux. L'audit HK3a de `73bb25b` en diffère seulement par les deux lignes
déplacées. Le détail est dans `audits/CompareHK5-lean-4.36.0.txt`.

**Lemmes d'équation à surveiller** (`scripts/AuditHKEquations.lean`, exécuté dans chaque état ;
« hachage » = hachage structurel de l'énoncé, `Expr.hash`) :

| Lemme | État | Présent dans | Attribution | Hachage | Axiomes |
|---|---|---|---|---|---|
| `IWS.AnnexJ.sigOpen.eq_1` | `73bb25b` (HK3a) | `AnnexJ.Toy` | `AnnexJ.Toy` (HK3a) | `2907129829` | aucun |
| | `a4e581f` (HK3b) | `AnnexJ.Toy`, `Fold` | `Fold` (HK3b) | `2907129829` | aucun |
| | `c51301c` | `AnnexJ.Toy`, `Fold` | `Fold` (HK3b) | `2907129829` | aucun |
| `IWS.AnnexJ.respFront.eq_1` | `73bb25b` | `AnnexJ.Toy` | `AnnexJ.Toy` (HK3a) | `918499881` | aucun |
| | `a4e581f` | `AnnexJ.Toy`, `Fold`, `Transitions` | `Transitions` (HK3b) | `918499881` | aucun |
| | `c51301c` | idem | `Transitions` (HK3b) | `918499881` | aucun |
| `IWS.AnnexHIJK.traceModel.eq_1` | `73bb25b`, `a4e581f` | absent (`traceModel` n'existe pas) | — | — | — |
| | `c51301c` (HK4) | `AnnexK.Toy` seul | `AnnexK.Toy` (HK4) | `4012029044` | `Quot.sound`, `propext` |

Énoncés, identiques dans les trois états (comparaison textuelle des énoncés imprimés et égalité
des hachages structurels) :
- `sigOpen.eq_1 : ∀ {X 𝒦} [TopologicalSpace X] (κ : X → 𝒦) (k : 𝒦), sigOpen κ k = interior {q | κ q = k}` ;
- `respFront.eq_1 : ∀ {X} [TopologicalSpace X] (Ω : X → Bool), respFront Ω = frontier (Ω ⁻¹' {true})` ;
- `traceModel.eq_1 : traceModel Φ = { Exec := fun H X => traceList Φ H.toList X, Compat := fun _ _ => True, concat := fun a b _ => a ++ b, … }`.

**Provenance définitionnelle** : `sigOpen` et `respFront` sont définis dans `IWS.AnnexJ.Cells`
(HK3a), `traceModel` dans `IWS.AnnexHIJK.Trace` (HK4). Dans aucun des trois états, les deux
premiers ne sont matérialisés dans `Cells`, ni le troisième dans `Trace`. Les trois sont la simple
équation de dépliage de leur définition, matérialisée par le premier `simp` ou `rw` qui la demande.

**Conclusion pour ces trois constantes.** Présence, énoncé, paramètres d'univers et axiomes sont
invariants. Seule l'attribution technique change, et seulement pour `sigOpen.eq_1` et
`respFront.eq_1`, lors de l'import des modules de HK3b. Pour `traceModel.eq_1`, l'état historique pertinent est HK4 (`d9f01c5`, contenu identique à
`c51301c` pour les modules `.lean`) : la constante n'existe pas avant. Elle n'a jamais changé
d'attribution : il est attribué à `AnnexK.Toy`, hors de son module de définition mais dans son
jalon. L'égalité des totaux n'a pas été prise pour preuve : la conclusion repose sur la comparaison
nom par nom des inventaires et sur la comparaison des énoncés.

**Reproduction.** Commits historiques exacts : `c2f2ea1` (HK2), `73bb25b` (HK3a), `a4e581f`
(HK3b) ; état courant `c51301c`. Pour chaque commit `<c>`, depuis la racine du dépôt (`<d>` est un
répertoire temporaire hors du dépôt) :

```bash
git worktree add --detach <d>/wt-<c> <c>
mkdir -p <d>/wt-<c>/.lake && ln -s "$PWD/.lake/packages" <d>/wt-<c>/.lake/packages
(cd <d>/wt-<c> && lake build)
(cd <d>/wt-<c> && for s in scripts/AuditHK*.lean scripts/AuditAxioms.lean; do lake env lean "$s"; done)
(cd <d>/wt-<c> && lake env lean "$OLDPWD/scripts/AuditHKCertification.lean")
(cd <d>/wt-<c> && lake env lean "$OLDPWD/scripts/AuditHKAttribution.lean")
(cd <d>/wt-<c> && lake env lean "$OLDPWD/scripts/AuditHKEquations.lean")
python3 scripts/compare_audit_inventory.py <sortie historique> <sortie courante>
rm <d>/wt-<c>/.lake/packages && git worktree remove --force <d>/wt-<c> && git worktree prune
```

Le lien symbolique partage les paquets épinglés sans les reconstruire ; il est retiré avant la
suppression de l'arbre, pour ne pas toucher aux paquets du dépôt. Les scripts HK5 sont lus depuis
le dépôt courant, car ils n'existaient pas aux commits historiques. Aucune branche ni aucun tag
n'est créé. Les sorties sont consignées dans `audits/CompareHK5-lean-4.36.0.txt`.

**Archives comparées** (`compare_audit_inventory.py`, sauf mention) :

| Archive | Rejeu | Résultat |
|---|---|---|
| `AuditHK1a-lean-4.36.0.txt` | `AuditHK1a.lean` | **identique** (28 constantes) |
| `AuditHK1b-lean-4.36.0.txt` | `AuditHK1b.lean` | **identique** (99 constantes) |
| `AuditAnnexG-lean-4.36.0.txt` (G11a) | `AuditAnnexG.lean` + `compare_abstract_audit.py` | **identique en contenu** (353 = 242 + 111 ; couche réponse 141) ; les 4 écarts de format F1, F2 de l'archive G11a, déjà documentés en G11b |
| `AuditScalarCertification-lean-4.36.0.txt` (G11b) | `AuditScalarCertification.lean` | **identique en contenu** (308 constantes, 15 lignes de résumé) ; un seul écart de format : l'archive met en forme la ligne `CHOICE` sur deux lignes ; les deux listes de 177 noms sont égales |
| `AuditScalarInstance-lean-4.36.0.txt` (G10a) | `AuditScalarInstance.lean` | **identique** (308 constantes) |
| `AuditLeanForControl-lean-4.36.0.txt` | `AuditLeanForControl.lean` | **identique** (515 théorèmes, deux signatures) |
| 25 lignes d'audit ciblé de `AuditAxioms-lean-4.36.0.txt` (A, C, D) | `#print axioms` | **identiques** |
| `AuditAxioms` (global) | `AuditAxioms.lean` | 1620 ; voir § 4 |

**Conclusion.** Aucune différence de contenu. Les seules différences sont de format (archives G11a
et G11b, déjà connues) et d'attribution (deux lemmes d'équation de HK3a matérialisés aussi en
HK3b). Les déplacements d'attribution ne masquent aucun changement d'énoncé, de définition ou de
dépendance axiomatique : les modules concernés sont inchangés depuis leur commit, et les lignes
sont identiques à l'attribution près.

**Décomptes retenus.** L'attribution **scientifique** compte un lemme d'équation dans le jalon de
sa définition : HK3a 66, HK3b 69, HK4 44 (`traceModel.eq_1` reste en HK4). L'attribution
**effective** est celle de l'environnement complet : HK3a 64, HK3b 71. Les deux totaux sont égaux
(135, et 436 pour l'ensemble). Les archives conservent l'attribution effective ; elles ne sont pas
réécrites.

## 6. Intégrité

| Contrôle | Résultat |
|---|---|
| Diff `main..c51301c` hors des 21 modules H–K et de `docs/HIJK` | 9 fichiers : 6 scripts ciblés et 2 archives (HK1a, HK1b), **ajoutés** ; `IWS.lean`, **21 imports ajoutés**, aucun supprimé |
| Modules A, C, D, G (abstrait et instance), `Core`, `Interop`, `Vendor`, autres modules `Analysis` | inchangés |
| `lean-toolchain`, `lake-manifest.json`, copies `tex/` | inchangés par rapport à `main` |
| `lakefile.toml` | modification locale préexistante (`version`), **non incluse**, non modifiée |
| Scripts d'audit validés (G, scalaires, LeanForControl, `AuditAxioms`, `AuditHK1a` à `AuditHK4`, `compare_abstract_audit.py`) | inchangés |
| Archives existantes | inchangées, sauf `AuditAxioms-lean-4.36.0.txt` : section HK5 **ajoutée**, contenu antérieur intact |
| `main` = `origin/main` | `862883a` |
| Tags `annex-a-certified-v4.33.1`, `annex-c-certified-v4.36.0`, `annex-d-certified-v4.36.0`, `annex-g-abstract-certified-v4.36.0`, `annex-g-scalar-instance-certified-v4.36.0` | inchangés (`e1dcb10`, `a9b7fc1`, `e9fb1a6`, `874fbc1`, `89952f0`) |
| Tag `annex-a-certified-v4.33.1` sur le dépôt distant | toujours **non publié** ; non poussé |
| Tag `iws-notations-v1.0` (dépôt IWS) | inchangé (`6ec4905`) ; annexes H–K du dépôt IWS identiques au tag |

## 7. Bilan scientifique

Résultats établis dans la couche abstraite, sous les hypothèses déclarées. Aucune propriété
géométrique ou dynamique supplémentaire ne leur est attribuée.

| Résultat | Appui | Portée exacte |
|---|---|---|
| **Suffisance observationnelle sans autonomie dynamique** | `IWS.AnnexH.Toy.drift_E3Resp`, `drift_not_E3Dyn` | (E3) littérale vraie sur toute classe, (E3) dynamique fausse : la réduction est observationnelle |
| **Invariance sans suffisance** | `IWS.AnnexI.Toy.toyBad_*` | (A2) préservée, (A3) en défaut |
| **Activité globale sans activité locale** | `activeLocalLit_not_activeLocal`, `isActiveLocalLit_iff` | Fonde CN-I-act ; activité locale sans activité ponctuelle : `activeLocal_not_activePoint` |
| **Caractérisations exactes des bascules** | `isSwitch_closedThreshold_iff`, `prefixed_isSwitch_iff_threshold`, `prefixed_isSwitch_iff_translation` | Continuité relative au point ; accessibilité de la région opposée (CN-H2) |
| **Caractérisations exactes des frontières relatives** | `frontier_preimage_val_eq_iff`, `respFront_restrict_eq_iff`, `frontier_pos_eq`, `frontier_pos_eq_zero_iff`, `respFront_interior_eq_zero_iff` | Accessibilité des deux régions ; adhérence des zéros à la région positive (CN-J4) ; aucune transversalité différentielle |
| **Couture ≠ frontière observable** | `mem_seam_iff`, `mem_respFront_iff`, `j8_four_cases` | `K_κ` et `Σ` sont les lieux de non-constance de deux fonctions distinctes ; les quatre configurations sont réalisées |
| **Propriété topologique ≠ transition effective** | `seam_without_switch`, `seam_front_fold_without_transition` | L'appartenance à `K_κ`, ou à `K_κ ∩ Σ ∩ adh(pli)`, n'entraîne aucune transition |
| **Condition différentielle ponctuelle suffisante** | `respFront_interior_eq_zero_of_hasFDerivAt` | Fréchet au point, différentielle non nulle, accessibilité ambiante ; non nécessaire |
| **Correspondance conditionnelle des présentations** | `response_eq_of_correspond`, `obsEquiv_iff_of_correspond`, `frontier_eq_of_correspond`, `relFrontier_eq_of_correspond` | Conditionnelle à `ExecCorrespond` (K3 non démontré) et (P5) |
| **Limites informationnelles des comparaisons non fidèles** | `IWS.AnnexK.Toy.trivial_comparison` | `ExecCorrespond` seule ne garantit aucune richesse informationnelle |
| **Détection ≠ statut ontologique** | `not_factor_fifth`, `not_isSufficientSummary_of_witness`, `experiment_indistinguishable`, `toy_fifth` | L'activité de `γ` est détectable ; son statut (loi ou état) n'est pas déterminé par les réponses restreintes à `𝔅` ; aucune minimalité dimensionnelle |

## 8. Périmètre de la certification

**Couvert** : les 21 modules du § 3 et leurs énoncés, avec les hypothèses exactes de
`HK5_correspondance.md`.

**Non couvert** :
- la vérification du modèle canonique et toutes les obligations d'instanciation (OI-H1 à OI-H4,
  OI-I1, OI-I2, raccord H–I, OI-J1, J2, OI-K2, OI-G) ;
- **K3**, obligation dynamique non déchargée (OI-K1) ; R-G0-17 reste ouvert (« Interface
  observationnelle résolue ; preuve dynamique ouverte ») ;
- l'extinction approchée, la superposition linéaire, l'hypersurface locale, la durée dans une
  marche, le spectre minimal des horloges, les lois d'usage et échelles de temps, l'existence de
  `Ω̂⁽⁵⁾` (raccord conditionnel à I), les résultats numériques ;
- G10b, l'instanciation hybride canonique, l'annexe L, le volume II, les réserves de recherche.

## 9. Fichiers créés ou modifiés par HK5

| Fichier | Nature |
|---|---|
| `scripts/AuditHKCertification.lean` | Nouveau : audit exhaustif, décomptes à quatre critères, contrôles, non-circularité |
| `scripts/AuditHKAttribution.lean` | Nouveau : attribution et provenance des constantes matérialisées |
| `scripts/compare_audit_inventory.py` | Nouveau : comparaison normalisée générique (contenu, format, attribution) |
| `scripts/AuditHKEquations.lean` | Nouveau : énoncé, hachage, axiomes et attribution des trois lemmes d'équation surveillés |
| `audits/AuditHKEquations-lean-4.36.0.txt` | Nouveau : sortie de ce contrôle sur l'état courant |
| `audits/AuditHKCertification-lean-4.36.0.txt`, `AuditHKAttribution-lean-4.36.0.txt` | Nouveaux : sorties des audits HK5 |
| `audits/AuditHK2-lean-4.36.0.txt`, `AuditHK3a-…`, `AuditHK3b-…`, `AuditHK4-…` | Nouveaux : premières archives des audits ciblés, attribution effective actuelle |
| `audits/CompareHK5-lean-4.36.0.txt` | Nouveau : sorties des comparaisons et des reconstitutions |
| `audits/AuditAxioms-lean-4.36.0.txt` | Section HK5 **ajoutée** ; contenu antérieur intact |
| `README.md` | Introduction ; section « Programme H–K ↔ Lean » ; addendum daté aux dépendances logiques |
| `docs/HIJK/HK5_certification.md`, `HK5_correspondance.md`, `HK5_propositions.md` | Ce dossier |

Aucun fichier `.lean` de `IWS/` n'est modifié par HK5, ni aucun manuscrit ou copie `tex/`.

## 10. Proposition de tag et procédure de fusion

**Tag proposé** (provisoire) : `annex-hijk-abstract-certified-v4.36.0`, **annoté**, placé sur le
commit HK5 intégré à `main`. Message proposé :

> Programme H–K (annexes H, I, J, K), couche abstraite certifiée : 314 déclarations écrites
> (497 constantes ; 300 théorèmes au critère global), axiomes {propext, Classical.choice,
> Quot.sound}, Lean/Mathlib v4.36.0. Couvre la réduction au contenu survivant, l'état lent aligné,
> la couture, le pli et les transitions, et la correspondance conditionnelle des présentations,
> avec les corrections CN-H2, CN-I6a, CN-I-act, CN-J4, CD-J2 et CD-J6. K3 n'est pas démontré
> (OI-K1) ; R-G0-17 reste ouvert. Exclut toute vérification du modèle canonique, G10b, L, le
> volume II, l'extinction approchée, le spectre minimal des horloges et les résultats numériques.

**Procédure proposée.** Elle ne sera exécutée qu'après validation explicite.
1. Commit des fichiers HK5 sur `annexe-hijk/hk5`, sans `lakefile.toml`, puis push de cette
   branche.
2. `git fetch --prune --tags` ; vérifier que `main` = `origin/main` = `862883a` et que `862883a`
   est ancêtre de la branche (`git merge-base --is-ancestor`).
3. Fusion par **avance rapide seulement** : `git checkout main`, puis
   `git merge --ff-only annexe-hijk/hk5`. En cas de refus, s'arrêter et signaler, sans rebase ni
   commit de fusion. La modification locale de `lakefile.toml` reste dans l'arbre de travail, non
   commitée ; si elle empêche le changement de branche, s'arrêter et signaler.
4. Contrôles sur `main`, avant tout tag :
   - suppression de `.lake/build`, puis `lake build` complet ;
   - `AuditHKCertification`, `AuditHKAttribution`, `AuditHK1a` à `AuditHK4`, `AuditAnnexG`
     (avec `compare_abstract_audit.py`), `AuditScalarCertification`, `AuditScalarInstance`,
     `AuditAxioms`, `AuditLeanForControl` et les 25 audits ciblés ;
   - comparaison des sorties avec `audits/` par `compare_audit_inventory.py` ;
   - contrôle des jetons interdits et des tags existants.
5. Seulement si tout est conforme : créer le tag annoté sur `main`, puis pousser `main` et ce seul
   tag (`git push origin main refs/tags/annex-hijk-abstract-certified-v4.36.0`).
6. Conserver les branches `annexe-hijk/*`.
7. Ne déplacer aucun tag existant. Ne pas publier ni modifier `annex-a-certified-v4.33.1`. Ne pas
   toucher au tag `iws-notations-v1.0` du dépôt IWS.
8. Consigner le résultat dans un rapport de clôture `HK5_cloture.md`, commité au-dessus du commit
   certifié.

## 11. Anomalies et difficultés

- **Mathématiques** : aucune anomalie nouvelle.
- **Techniques**, sans effet sur le contenu :
  - le critère « engendré » de G11b ne couvrait pas `match_n.splitter` (une règle ajoutée, dans un
    script nouveau, § 3) ;
  - l'attribution des lemmes d'équation matérialisés à la demande dépend de l'ordre de chargement
    (§ 5) ; documentée, scripts non modifiés ;
  - les audits ciblés HK2 à HK4 n'avaient pas d'archive ; leurs états historiques sont reconstitués
    (§ 5) et leurs sorties actuelles archivées.
- **Documentaire** : l'en-tête des archives HK1a et HK1b est absent (sortie brute) ; les nouvelles
  archives portent un en-tête descriptif, ignoré par le comparateur.
