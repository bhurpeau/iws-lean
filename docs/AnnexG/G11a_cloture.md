# Annexe G — Rapport de clôture de G11a (certification abstraite définitive)

Date : 2 décembre 2026. Statut : **clôture validée** (message « Clôture définitive de G11a et
ouverture de l'étude de faisabilité G10a »). Ce rapport est commité **au-dessus** du commit
certifié : il ne fait pas partie du contenu tagué, et le tag `annex-g-abstract-certified-v4.36.0`
n'est pas déplacé. Le tag historique de l'annexe A n'est pas publié dans le cadre de cette
opération.

## 1. Identifiants

| Élément | Valeur |
|---|---|
| Commit de certification (livrables G11a) | `874fbc1f806369ced4d639c6814155cbfd05cd0e` sur `annexe-g/formalisation` |
| Commit intégré dans `main` | `874fbc1f806369ced4d639c6814155cbfd05cd0e`, fusion **fast-forward** depuis `ed3c5bd`, sans commit de fusion |
| Tag | `annex-g-abstract-certified-v4.36.0`, **annoté**, objet `2350c887cb6991ba838b76803b8af4d2edd9cb35` |
| Commit ciblé par le tag | `874fbc1f806369ced4d639c6814155cbfd05cd0e` |
| Vérification distante | `origin/main` = `origin/annexe-g/formalisation` = `874fbc1` ; `refs/tags/annex-g-abstract-certified-v4.36.0^{}` = `874fbc1` |
| Branche de travail | `annexe-g/formalisation`, conservée |

## 2. Contrôles avant fusion

- Arbre de travail propre.
- Références distantes actualisées (`git fetch --prune --tags`). `main` = `origin/main` =
  `ed3c5bd`, ancêtre de la branche.
- Diff final du commit de certification : 7 fichiers, ajouts seulement.
- Tags historiques intacts.

Aucun rebase, aucune réécriture d'historique, aucun force-push.

## 3. Contrôles après fusion, sur `main` = `874fbc1`

| Contrôle | Résultat |
|---|---|
| Build intégral (suppression de `.lake/build`, puis `lake build`) | Succès, 6670 tâches, 2 min 05 s. Aucun avertissement propre à `IWS/AnnexG` hors « module system » |
| `scripts/AuditAnnexG.lean` | 353 constantes = 242 écrites + 111 engendrées ; aucun `axiom` ; aucun axiome non autorisé ; couche réponse : 141 constantes, aucune dépendance dynamique ; sortie brute **identique** à celle d'avant fusion |
| `scripts/AuditAxioms.lean` (audit global) | 1131 théorèmes, axiomes `{propext, Classical.choice, Quot.sound}`, aucun `sorryAx` ; dont 905 hors G (inchangé) et 226 dans G |
| Audits historiques ciblés (25 lignes) | Rejoués **à l'identique** |
| `scripts/AuditLeanForControl.lean` | **Identique** (515 théorèmes) |
| Jetons interdits dans `IWS/AnnexG/` | Aucun |
| Diff `ed3c5bd..874fbc1` hors fichiers G | `IWS.lean` (10 imports), `README.md` et `audits/AuditAxioms-lean-4.36.0.txt` (ajouts seulement) |
| `lean-toolchain`, `lake-manifest.json`, `lakefile.toml`, `tex/`, modules A, C, D, `Core`, `Analysis`, `Interop`, `Vendor` | Inchangés |
| `Classical.choice` | 22 déclarations écrites, conformes à la documentation |

Aucun écart inattendu n'a été constaté, et le tag a été créé.

## 4. Statut des certifications historiques

| Tag | Commit | État |
|---|---|---|
| `annex-a-certified-v4.33.1` | `e1dcb10` | Intact. **Observation antérieure à G** : ce tag annoté existe localement mais n'est **pas publié** sur le dépôt distant. Il n'a pas été poussé, faute d'autorisation |
| `annex-c-certified-v4.36.0` | `a9b7fc1` | Intact, publié |
| `annex-d-certified-v4.36.0` | `e9fb1a6` | Intact, publié |
| `iws-notations-v1.0` (dépôt IWS) | `6ec4905` | Intact, non déplacé |

## 5. Bilan scientifique

- **Certifié conformément au manuscrit (H).**
  - Composition chronologique, classes et fermetures, `contClass`, budgets.
  - Exécutions et lectures, (O3).
  - Équivalence et quotient d'observation.
  - Transport par préfixe dans le cas terminal ; Nerode terminal.
  - `prop:G-monotonie-observabilite` et ses deux cas particuliers.
  - Système inverse (`q₂₁`, composition, limite des familles cohérentes).
  - `eq:annexe-G-longueur-separation` et `prop:G-c-independance-quotient` (sous sa forme
    formelle).
  - `eq:annexe-G-resume-suffisant` et le sens grossier.
- **Certifié après correction S1.** Transport de chemin avec équivalence ancrée au préfixe ;
  Nerode de chemin avec équivalence ancrée complète.
- **Non certifié (réfuté).** `prop:G-congruence-nerode` pour une lecture de chemin compatible au
  suffixe, avec l'équivalence **ordinaire**, dans sa généralité (CE2).
- **Contre-exemples distincts.**
  - CE1 : échec de l'identité de transport intégrale, alors que la congruence tient.
  - CE2 : échec de la congruence ordinaire ; inclusion stricte ; non-injectivité de la
    projection.
- **Enrichissements.**
  - E1 à E6.
  - Antitonie de `ℓ`, caractérisation de l'injectivité de `q₂₁`, noyau de `toLimit`.
  - Factorisations des résumés et contre-exemples de portée.

## 6. Exclusions et obligations restantes

- **Instanciations.** G10a (étude de faisabilité, puis instanciation scalaire conditionnelle) n'est
  pas engagé ; il attend la validation de cette clôture. G11b reste conditionnelle à G10a, et
  G10b reste reportée.
- **Obligations d'instanciation.**
  - (O2′).
  - Construction de `Exec`, et preuves de `exec_compat` et `exec_mul`.
  - Existence globale sous forçage constant et redémarrage.
  - Lecture du bassin avec un attracteur de référence fixé.
  - Convention pré-saut ou post-saut.
  - (O4), si requise.
- **Ouverts.** Les quatre signalements documentaires : COL-RESP-03, R-G0-23, COL-EQ-01,
  R-G0-17.
- **Réserves de recherche, non formalisées.**
  - Simplifiabilité à gauche.
  - Opérateur de congruence.
  - `ℓ(X,Z) ≥ min(ℓ(X,Y), ℓ(Y,Z))`.
  - Réalisabilité des familles cohérentes.
  - Distance de l'annexe L.
- **Manuscrit.** Non modifié. Les propositions sont dans `G11a_propositions_manuscrit.md`.
