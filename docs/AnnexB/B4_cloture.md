# Annexe B — B4 : rapport de clôture (fusion, contrôles et publication)

- **Date** : 5 décembre 2026.
- **Statut** : **validé** (message « Annexe B — Clôture définitive »). Commité au-dessus du commit
  certifié `fac3e1b`, sans déplacement du tag `annex-b-certified-v4.36.0` (objet `94c5748`). B0 à
  B4 sont définitivement clos dans leur périmètre conditionnel.
- **Autorisation** : message « Annexe B — Validation définitive de B4 et publication ».

## 1. Identifiants

| Objet | Identifiant complet |
|---|---|
| `main` avant fusion (`origin/main`) | `7fe0ea1673279842d84cfc4000cfc7e324e27504` |
| B0, conception | `0e52b34a8f68833a1bb2562d1ff66cec84100c77` |
| B1 | `6b78ec9f65c6c02f5e7781e153c36a29a28a950e` |
| B2 | `8bc38262b6cddcc9e54e7100e3c6f85f6c605d23` |
| B3a | `70973b4df8786ba5401cb6b04851e08f0018540f` |
| B3b | `f9467ef847cdbc79c451ad814322ed596aecc3a1` |
| **B4, commit certifié** | **`fac3e1b17334a579702a5560f5e4936e164b6b3d`** |
| `main` après fusion (local = distant) | `fac3e1b17334a579702a5560f5e4936e164b6b3d` |
| Objet du tag annoté `annex-b-certified-v4.36.0` | `94c5748b9a93a1d0e243f22348ba17cfa4c4cb15` |
| Cible du tag (`^{commit}`) | `fac3e1b17334a579702a5560f5e4936e164b6b3d` |

## 2. Déroulement

1. **Validation intégrée.** Les trois documents B4 passent au statut validé.
   - `B4_certification.md` § 4.3 précise que l'identité des énoncés et des axiomes est vérifiée
     **entre les états où chaque constante existe**. Aucune comparaison inter-états n'est
     revendiquée pour les huit matérialisations de B3b, qui n'existent que dans l'état courant.
   - Le message du tag est complété : décomptes, fenêtre finie, fermeture non circulaire,
     portée conditionnelle.
   - La documentation du champ `version` de `lakefile.toml` dans les arbres temporaires est
     conservée (§ 4.5).
2. **Ajouts appliqués**, sans modification des lignes antérieures (`git diff` sans ligne retirée) :
   - `README.md` : paragraphe d'introduction, section « Annexe B ↔ Lean », note datée dans
     « Dépendances logiques du théorème final » ;
   - `audits/AuditAxioms-lean-4.36.0.txt` : section B ajoutée en fin de fichier.
3. **Contrôles avant commit.**
   - `git fetch --prune --tags` : `main` = `origin/main` = `7fe0ea1` ; `main` ancêtre de la branche.
   - Diff indexé : 10 fichiers, 1964 insertions, aucune suppression.
   - Aucun fichier de `IWS/`, `tex/`, de toolchain, de manifeste ni `lakefile.toml` dans le diff.
4. **Commit** `fac3e1b` sur `annexe-b/b4`, sans `lakefile.toml`. Branche poussée ; `origin/annexe-b/b4`
   = `fac3e1b`.
5. **Fusion par avance rapide** : `git checkout main`, puis `git merge --ff-only annexe-b/b4`.
   - Accepté, sans rebase ni commit de fusion.
   - La modification locale de `lakefile.toml` n'a pas gêné le changement de branche ; elle est
     restée dans l'arbre de travail, non commitée.
6. **Contrôles après fusion** sur `main` (§ 3) : tous conformes, aucun écart inattendu.
7. **Tag annoté** `annex-b-certified-v4.36.0` créé sur `fac3e1b`.
   - Préalable vérifié : `HEAD` = `fac3e1b`, `origin/main` = `7fe0ea1`, tag absent.
8. **Publication** : `git push origin main refs/tags/annex-b-certified-v4.36.0`. Seuls `main`
   (`7fe0ea1..fac3e1b`) et ce tag ont été poussés.

Aucun rebase, aucune réécriture d'historique, aucun force-push. Aucun tag existant déplacé.

## 3. Contrôles après fusion (sur `main` = `fac3e1b`)

### 3.1 Build

- Suppression de `.lake/build`, puis `lake build` : **succès, 6760 tâches, 133 s**.
- Aucun avertissement dans `IWS/AnnexB/`.
- Jetons interdits (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`,
  `unsafe`, `opaque`) : aucun dans `IWS/AnnexB/`.

### 3.2 Audits et comparaisons

Comparaisons avec `audits/`, réalisées avec `cmp`, `compare_audit_inventory.py` et
`compare_abstract_audit.py`.

| Audit | Résultat |
|---|---|
| `AuditBCertification` | identique en contenu à l'archive. Comparaison **nom par nom** : 450 constantes inchangées (module, nature, critères, axiomes), 0 modifiée, 0 disparue, 0 nouvelle. Résumés : écrites 252, engendrées 198, total 450, ciblé 329, global 252 ; `NEG` vide ; `CIRC` vide ; `ATTR` 18 ; `ATTR-EXT` 0 |
| `AuditBEquations` | identique en contenu ; les 18 constantes sont identiques nom par nom (hachage, attribution, modules, axiomes) |
| `AuditB1`, `AuditB2`, `AuditB3a`, `AuditB3b` | identiques octet pour octet |
| `AuditAxioms` (global) | **2019** théorèmes ; axiomes `{propext, Classical.choice, Quot.sound}`, aucun `sorryAx` |
| 25 contrôles historiques (`#print axioms`) | identiques, nom par nom |
| `AuditAnnexG` (G11a) | identique en contenu (écarts de format connus) |
| `AuditScalarCertification` (G11b) | identique en contenu ; ligne `CHOICE` : écart de format connu |
| `AuditScalarInstance` | identique en contenu |
| `AuditHKCertification` (HK5) | identique en contenu ; ligne `CIRC` : écart de contexte connu (import de K par L), inchangé par B |
| `AuditHKAttribution`, `AuditHKEquations`, `AuditHK2` à `AuditHK4` | identiques en contenu |
| `AuditHK1a`, `AuditHK1b` | identiques octet pour octet |
| `AuditLCertification` (L4) | identique en contenu |
| `AuditL1` à `AuditL3` | identiques octet pour octet |
| `AuditLeanForControl` | identique octet pour octet |

Aucun écart d'attribution dans aucune comparaison. Aucun écart inattendu.

### 3.3 Dépendances

- Aucun module `IWS.*` extérieur à B n'importe un module B, hors point d'entrée `IWS`. Il n'y a
  donc **aucune dépendance inverse** depuis les modules certifiés.
- Les imports entre modules B forment une chaîne linéaire, **sans cycle**.
- Les imports de A par B sont légitimes et ne constituent pas une circularité.

### 3.4 Intégrité

| Élément | Résultat |
|---|---|
| `lean-toolchain`, `lake-manifest.json`, `tex/` | inchangés depuis `7fe0ea1` |
| Modules certifiés (A, C, D, G, scalaire, H–K, L, analyse, interopérabilité, vendorisés) | inchangés depuis `7fe0ea1` |
| Scripts et inventaires historiques | inchangés. `AuditAxioms` et `README.md` reçoivent seulement des ajouts |
| Manuscrit (dépôt IWS) | `HEAD` = `a129eb6`, arbre propre ; `IWS_ANNEXE_B.tex` et `IWS_PART_I.tex` identiques au tag `iws-notations-v1.0` |
| `lakefile.toml` | changement local préservé, non indexé (SHA-1 du diff `6c154e3c0c811c31e060f020851e90545722af2e`) |
| Arbres de travail | seul le dépôt principal |

**Remarque technique, sans effet** : `git fsck --connectivity-only` signalait un fichier
`refs/.DS_Store`, fichier du Finder de macOS et non une référence Git. Sa suppression exclusive a
été autorisée à la clôture. Au moment de l'exécuter, `.git/refs/.DS_Store` n'existait plus ; rien
n'a donc été supprimé. `git fsck --full` (git 2.56.1) se termine ensuite sans erreur (code 0) : 4
objets fantômes (*dangling*) seulement, sans conséquence, non réparés. Les autres `.DS_Store` de
`.git/` (racine, `objects/`, `logs/`) n'étaient pas visés par l'autorisation et sont laissés en
place.

## 4. Références distantes après publication

`git ls-remote origin` après `git fetch --prune --tags` :

| Référence | Objet |
|---|---|
| `refs/heads/main` | `fac3e1b17334a579702a5560f5e4936e164b6b3d` |
| `refs/heads/annexe-b/b0-conception` | `0e52b34a8f68833a1bb2562d1ff66cec84100c77` |
| `refs/heads/annexe-b/b1` | `6b78ec9f65c6c02f5e7781e153c36a29a28a950e` |
| `refs/heads/annexe-b/b2` | `8bc38262b6cddcc9e54e7100e3c6f85f6c605d23` |
| `refs/heads/annexe-b/b3a` | `70973b4df8786ba5401cb6b04851e08f0018540f` |
| `refs/heads/annexe-b/b3b` | `f9467ef847cdbc79c451ad814322ed596aecc3a1` |
| `refs/heads/annexe-b/b4` | `fac3e1b17334a579702a5560f5e4936e164b6b3d` |
| `refs/tags/annex-b-certified-v4.36.0` | `94c5748b…` → `fac3e1b…` |
| `refs/tags/annex-c-certified-v4.36.0` | `487e331…` → `a9b7fc1…` (inchangé) |
| `refs/tags/annex-d-certified-v4.36.0` | `c6843c8…` → `e9fb1a6…` (inchangé) |
| `refs/tags/annex-g-abstract-certified-v4.36.0` | `2350c88…` → `874fbc1…` (inchangé) |
| `refs/tags/annex-g-scalar-instance-certified-v4.36.0` | `07b41e4…` → `89952f0…` (inchangé) |
| `refs/tags/annex-hijk-abstract-certified-v4.36.0` | `f8f7738…` → `7c20e18…` (inchangé) |
| `refs/tags/annex-l-abstract-certified-v4.36.0` | `533db63…` → `5238d67…` (inchangé) |

- **7 tags publiés.** `annex-a-certified-v4.33.1` reste **local, non publié**, inchangé
  (`12f5d25…` → `e1dcb10…`).
- Les branches `annexe-b/*` sont conservées.

## 5. Décomptes définitifs

| Objet | Nombre |
|---|---|
| Déclarations écrites (aucune privée) | 252 : 208 théorèmes, 41 définitions, 3 structures |
| Constantes engendrées | 198, dont 121 internes |
| Constantes exhaustivement auditées | 450 |
| Critère ciblé | 329 |
| Critère global (théorèmes attribués à B) | 252 |
| Contribution globale nette | 249 |
| Audit global IWS | 2019 |

Par jalon (écrites / ciblé / global attribué / contribution) :

| Jalon | Écrites | Ciblé | Global attribué | Contribution |
|---|---|---|---|---|
| B1 | 145 | 183 | 125 | 123 |
| B2 | 32 | 42 | 36 | 35 |
| B3a | 27 | 28 | 26 | 26 |
| B3b | 48 | 76 | 65 | 65 |

Les quatre notions d'attribution restent distinctes : provenance définitionnelle, première
matérialisation, attribution technique et contribution globale (`B4_certification.md` § 4).
- Trois constantes antérieures à B sont réattribuées par B1 et B2.
- Huit lemmes sont matérialisés pour la première fois en B3b : sept issus de définitions de B1, un
  issu de A (`IWS.L_M.eq_1`).
- Sept autres attributions techniques sont documentées.

## 6. Bilan scientifique

L'annexe B est certifiée **dans un périmètre conditionnel**. Les objets de A sont réutilisés sans
modification. Les résultats établis sont les suivants :
1. l'équivalence et la coercivité des fonctionnelles `E` et `ℒ` ;
2. l'effet énergétique exact des sauts (`E⁺ ≤ E⁻`, `ℒ⁺ ≤ (1+q)ℒ⁻`) ;
3. l'équivalence de `(S)` avec l'existence d'un `ε` admissible, de portée **algébrique**.
   `(S)` n'est pas présentée comme nécessaire à la bornitude ;
4. l'indépendance de la borne de trace envers la bornitude énergétique ;
5. le passage rigoureux de la dérivée formelle à l'estimation de flot (presque partout,
   continuité absolue), avec conservation de l'entrée mesurable bornée ;
6. le temps de séjour sans division, `ν = 0` compris ;
7. le comptage conditionnel des sauts ;
8. la fermeture non circulaire de l'induction hybride (PR-B-franch, clos comme point de vigilance
   et conservé comme précision de démonstration) ;
9. la bornitude `ℒ ≤ R̂` sur tout le domaine hybride de toute exécution de Carathéodory de A :
   - avec les corrections CN-B-ZR et CN-B-ζ ;
   - sous `ZRwin` (fenêtre finie), ou sous `ZRsharp` lorsque `ν(R̂) > 0` ;
   - avec des bornes sur `H_i` et `V_i` ;
10. la non-vacuité des hypothèses dans le régime témoin (`λ = 0`, sans forçage, trace initiale
    nulle). L'occurrence effective de sauts n'est pas établie.

**Seule la bornitude est certifiée** : ni convergence, ni stabilité asymptotique, ni existence d'un
attracteur. La **question ouverte du régime principal `λ = 2`** est préservée. Rien n'est revendiqué
pour `B > 0` ni pour les résultats numériques. Les treize points de `B4_propositions.md` sont
validés.

## 7. Fin du programme B

- B0 à B4 sont clos. **B5 n'est pas engagé.**
- Aucune nouvelle fonctionnelle de Lyapunov n'a été recherchée, et aucune constante n'a été
  optimisée.
- Les obligations ouvertes des programmes précédents sont préservées : K3, OI-K1, OI-K2, R-G0-17,
  S1/N5.
- G10b, le volume II et les réserves de recherche ne sont pas engagés.
- La consolidation scientifique et éditoriale du volume I fera l'objet d'un programme distinct.
- Aucun manuscrit, module certifié, script historique ni copie `tex/` n'a été modifié.
