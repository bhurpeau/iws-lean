# Programme H–K — Clôture documentaire de l'annexe H (HK1)

Date : 4 décembre 2026. Statut : **clôture validée** (message « Programme H–K — Validation de HK1b,
clôture de H et ouverture de HK2 »). Ce document est commité **au-dessus** du commit de HK1b.
Aucun tag n'est créé : le tag commun provisoire `annex-hijk-abstract-certified-v4.36.0` est réservé
à HK5.

## 1. Identifiants

| Jalon | Commit | Branche (poussée) |
|---|---|---|
| HK0, dossier de conception | `71a8670` | `annexe-hijk/hk0-conception` |
| HK1a, lemmes génériques | `dd82fb5` | `annexe-hijk/hk1a` |
| HK1b, annexe H | `de11235` | `annexe-hijk/hk1b` |

`main` reste à `862883a`. Les tags `annex-a-certified-v4.33.1` (local, non publié),
`annex-c-certified-v4.36.0`, `annex-d-certified-v4.36.0`, `annex-g-abstract-certified-v4.36.0` et
`annex-g-scalar-instance-certified-v4.36.0` sont intacts ; aucun n'est déplacé. Aucun rebase, aucune
réécriture d'historique, aucun force-push.

## 2. Décomptes provisoires

| Unité | HK1a | HK1b | Cumul HK |
|---|---|---|---|
| Déclarations écrites | 26 | 60 | **86** |
| Constantes auditées | 28 | 99 | **127** |

Audit global (`scripts/AuditAxioms.lean`) : **1405** théorèmes ; axiomes
`{propext, Classical.choice, Quot.sound}` ; aucun `sorryAx`.

## 3. Bilan scientifique de H

**Formalisé** (couche abstraite) :
- cadre, regraine (E1), régime d'extinction exacte (E2) distinct de son accessibilité, (E3)
  littérale relative à une classe déclarée de sondes et forme dynamique suffisante avec ponts ;
- `omegaH` explicite et indépendance de la référence omise (PD-H1) ;
- `thm:H-contenu-survivant`, `cor:H-prediction-prefixe` (terminale et ancrée compatible au
  suffixe), `cor:H-compression-sous-critique` (périmètre abstrait) ;
- `cor:H-localisation-bascules` (frontière relative à `Λ`) ; `cor:H-equation-seuil` sous sa forme
  corrigée **CN-H2**, et cas de translation sur un domaine intervalle ;
- modèle jouet non dégénéré et témoins.

**Contributions** (`HK0_propositions.md`) : correction nécessaire CN-H2 ; précision PD-H1 ;
enrichissements B-H1 (la suffisance observationnelle n'entraîne pas l'autonomie dynamique du
résumé) et B-H2 (commutation unique restreinte aux contenus atteints, sans caractérisation globale
de `Ω`).

**Non formalisé** : superposition linéaire des résidus, extinction approchée
(`prop:H-extinction-approchee`), îles et structure des motifs, résultats numériques.

**Obligations d'instanciation ouvertes** : OI-H1 à OI-H4, OI-G.

**Préservés** : S1 (seule l'identité de transport est utilisée), les quatre signalements
documentaires ouverts (R-G0-17 non clos), les dossiers de propositions G11a et G11b. Aucun module de
G n'est modifié ; aucun manuscrit n'est modifié. `lakefile.toml` garde sa modification locale
préexistante, non incluse.

## 4. Suite

HK2 (annexe I), sur la branche `annexe-hijk/hk2`, issue de ce commit de clôture.
