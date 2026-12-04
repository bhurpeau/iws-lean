# Programme H–K — Clôture documentaire de l'annexe J (HK3)

Date : 4 décembre 2026. Statut : **clôture validée** (message « Programme H–K — Validation de HK3b,
clôture de J et ouverture de HK4 »). Ce document est commité au-dessus du commit de HK3b. Aucun tag
n'est créé ; le tag commun provisoire `annex-hijk-abstract-certified-v4.36.0` reste réservé à HK5.

## 1. Identifiants

| Jalon | Commit | Branche (poussée) |
|---|---|---|
| HK0 | `71a8670` | `annexe-hijk/hk0-conception` |
| HK1a | `dd82fb5` | `annexe-hijk/hk1a` |
| HK1b, clôture H | `de11235`, `1126257` | `annexe-hijk/hk1b` |
| HK2, clôture I | `c2f2ea1`, `4828cdb` | `annexe-hijk/hk2` |
| HK3a | `73bb25b` | `annexe-hijk/hk3a` |
| HK3b | `a4e581f` | `annexe-hijk/hk3b` |

`main` reste à `862883a`. Les tags historiques et les certifications de G sont intacts, aucun n'est
déplacé. Il n'y a eu ni rebase, ni réécriture d'historique, ni force-push.

## 2. Décomptes provisoires

| Unité | Déclarations écrites | Constantes (attribution scientifique) |
|---|---|---|
| HK1a | 26 | 28 |
| HK1b | 60 | 99 |
| HK2 | 77 | 130 |
| HK3a | 57 | 66 |
| HK3b | 61 | 69 (nettes) |
| **Cumul HK** | **281** | **392** |

L'attribution effective dans l'environnement compilé donne HK3a 64 et HK3b 71. L'écart vient de
`IWS.AnnexJ.sigOpen.eq_1` et `IWS.AnnexJ.respFront.eq_1`, qui sont les équations de définition de
HK3a ; elles sont matérialisées dans `Fold` et `Transitions` et ne dépendent d'aucun axiome. Les
scripts sont inchangés et les archives conservées. Une comparaison normalisée est prévue en HK5.

Audit global : **1588** théorèmes ; axiomes `{propext, Classical.choice, Quot.sound}` ; aucun
`sorryAx`.

## 3. Bilan scientifique de J

**Formalisé** (couche abstraite), sur `D_r` muni de sa topologie relative, sans connexité locale,
variété, stratification ni définissabilité :
- les ouverts `C_k` ;
- les cellules (composantes connexes, non supposées ouvertes) ;
- la couture `K_κ`, exactement le lieu de non-constance de la signature et fermée dans `D_r` ;
- la partition et la décomposition de `Σ` ;
- `adh C ⊆ C ∪ K_κ` ;
- J6 pour les cellules de signatures différentes ;
- les restrictions de frontière à l'intérieur relatif ;
- J2 comme hypothèse déclarée ;
- la localisation des changements de signature ;
- le raccord avec I ;
- la caractérisation topologique du pli, CN-J4 et sa condition minimale ;
- la condition différentielle ponctuelle suffisante ;
- CD-J2 ;
- les types C/K (partition) et le caractère mixte (transverse) ;
- J7 et J8 ;
- les témoins V-J1, demi-plan, couture sans changement de signature et intersection sans
  transition.

**Contributions** (`HK0_propositions.md`) :
- **Corrections** : CN-J4 (précisée en HK3b), CD-J2, CD-J6.
- **Précisions** : PD-J1, PD-J2, PD-J-switch, PD-J-mixte, PR-J3, PR-J-K.

**Non formalisé** : l'hypersurface locale et le théorème des fonctions implicites, la durée dans une
marche au-delà du point (2), la vérification dans le modèle canonique et les résultats numériques.

**Obligations ouvertes** :
- **OI-J1** : `κ`, `C_k`, `D_r`, `g_C` ;
- **J2** dans le modèle ;
- continuité des chemins ;
- accessibilité ambiante ;
- OI-I*, OI-H*, OI-G.

**Préservés** : S1, R-G0-17 ouvert, les signalements documentaires ; aucun module validé ni
manuscrit modifié ; la modification locale de `lakefile.toml` n'est pas incluse.

## 4. Suite

HK4 (annexe K) sur la branche `annexe-hijk/hk4`, issue de ce commit.
