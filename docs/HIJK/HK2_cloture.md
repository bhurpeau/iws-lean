# Programme H–K — Clôture documentaire de l'annexe I (HK2)

Date : 4 décembre 2026. Statut : **clôture validée** (message « Programme H–K — Validation de HK2,
clôture de I et ouverture de HK3a »). Ce document est commité **au-dessus** du commit de HK2. Aucun
tag n'est créé : le tag commun provisoire `annex-hijk-abstract-certified-v4.36.0` reste réservé à
HK5.

## 1. Identifiants

| Jalon | Commit | Branche (poussée) |
|---|---|---|
| HK0, dossier de conception | `71a8670` | `annexe-hijk/hk0-conception` |
| HK1a, lemmes génériques | `dd82fb5` | `annexe-hijk/hk1a` |
| HK1b, annexe H | `de11235` | `annexe-hijk/hk1b` |
| HK1, clôture de H | `1126257` | `annexe-hijk/hk1b` |
| HK2, annexe I | `c2f2ea1` | `annexe-hijk/hk2` |

H est close dans son périmètre abstrait (`de11235`, `1126257`, publiés). `main` reste à
`862883a`. Les tags historiques et les deux tags de certification de G sont intacts ; aucun n'est
déplacé. Aucun rebase, aucune réécriture d'historique, aucun force-push.

## 2. Décomptes provisoires

| Unité | HK1a | HK1b | HK2 | Cumul HK |
|---|---|---|---|---|
| Déclarations écrites | 26 | 60 | 77 | **163** |
| Constantes auditées | 28 | 99 | 130 | **257** |

Audit global (`scripts/AuditAxioms.lean`) : **1480** théorèmes ; axiomes
`{propext, Classical.choice, Quot.sound}` ; aucun `sorryAx`.

## 3. Bilan scientifique de I

**Formalisé** (couche abstraite) : cadre de l'état lent aligné ; invariance alignée par épisode et
par histoire ; équivariance ⇒ préservation des points fixes ; (A3) littérale relative à une classe
de sondes et forme structurelle suffisante (ni nécessaire ni équivalente) avec pont ; `Ω̂`
explicite et indépendance de la référence omise ; factorisation et unicité sur l'image du domaine
atteint ; raccord H–I sous conditions explicites de cohérence (injections, références, lectures) ;
emboîtement des résumés ; I6(a) sous continuité relative au point et I6(b) ; caractérisation
nécessaire et suffisante de l'égalité des frontières relatives ; activité ponctuelle, locale,
globale et critère de factorisation par ablation ; deux modèles jouets complémentaires.

**Contributions** (`HK0_propositions.md`) : corrections nécessaires **CN-I6a** (continuité de `H`
au point considéré dans I6(a)) et **CN-I-act** (définition de l'activité locale) ; amélioration de
**PR-I3** (accessibilité des deux régions de réponse, nécessaire et suffisante ; distincte de
l'accessibilité des deux signes stricts ; non qualifiée de transversalité différentielle) ;
confirmation de PR-I1 et PD-I2.

**Non formalisé** : vérification dans le modèle canonique (`annexe-I-verification-canonique`),
passage du flot continu à l'équivariance des transitions, résultats numériques.

**Obligations d'instanciation ouvertes** : OI-I1 (A3 canonique), OI-I2 (équivariance),
cohérence H–I, continuité de la carte historique, accessibilité bilatérale sur `Z_ext` ; OI-H1 à
OI-H4 et OI-G restent ouvertes. Aucune vérification du modèle canonique n'est revendiquée.

**Préservés** : S1, R-G0-17 ouvert et les quatre signalements documentaires ; aucun module de G, de
HK1a ou de H modifié ; aucun manuscrit modifié ; `lakefile.toml` garde sa modification locale
préexistante, non incluse.

## 4. Suite

HK3 est subdivisé : **HK3a** (cadre topologique de J, signatures, cellules, couture,
décomposition, propriétés relatives) sur la branche `annexe-hijk/hk3a`, issue de ce commit ; HK3b
(pli, CN-J4, condition différentielle suffisante, J7/J8) après validation de HK3a.
