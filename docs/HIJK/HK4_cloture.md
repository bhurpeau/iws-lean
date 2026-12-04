# Programme H–K — Clôture documentaire de l'annexe K (HK4)

Date : 4 décembre 2026. Statut : **clôture validée** (message « Programme H–K — Validation de HK4,
clôture de K et préparation de HK5 »). Ce document est commité au-dessus du commit de HK4. Aucun tag
n'est créé ; le tag commun provisoire `annex-hijk-abstract-certified-v4.36.0` reste réservé à HK5.

## 1. Identifiants

| Jalon | Commit | Branche (poussée) |
|---|---|---|
| HK0 | `71a8670` | `annexe-hijk/hk0-conception` |
| HK1a | `dd82fb5` | `annexe-hijk/hk1a` |
| HK1b, clôture H | `de11235`, `1126257` | `annexe-hijk/hk1b` |
| HK2, clôture I | `c2f2ea1`, `4828cdb` | `annexe-hijk/hk2` |
| HK3a | `73bb25b` | `annexe-hijk/hk3a` |
| HK3b, clôture J | `a4e581f`, `f4c44c2` | `annexe-hijk/hk3b` |
| HK4 | `d9f01c5` | `annexe-hijk/hk4` |

`main` reste à `862883a`. Les tags historiques et les deux certifications de G sont intacts, aucun
n'est déplacé. Il n'y a eu ni rebase, ni réécriture d'historique, ni force-push. La modification
locale de `lakefile.toml` n'est pas incluse.

## 2. Décomptes provisoires

| Unité | Déclarations écrites | Constantes (attribution scientifique) |
|---|---|---|
| HK1a | 26 | 28 |
| HK1b | 60 | 99 |
| HK2 | 77 | 130 |
| HK3a | 57 | 66 |
| HK3b | 61 | 69 (nettes) |
| HK4 | 33 | 44 |
| **Cumul HK** | **314** | **436** |

Audit global : **1620** théorèmes ; axiomes `{propext, Classical.choice, Quot.sound}` ; aucun
`sorryAx`.

**Attribution différée de `traceModel.eq_1`.** L'équation de définition
`IWS.AnnexHIJK.traceModel.eq_1` est matérialisée dans `IWS.AnnexK.Toy` (premier `simp` qui déplie
`traceModel`) ; l'audit effectif la range donc sous `Toy` (23 constantes) et non sous `Trace`
(6 constantes au lieu de 7). Le total HK4 (44) n'est pas affecté, car les trois modules relèvent du
même jalon. Ses axiomes sont `{propext, Quot.sound}`. Même phénomène que `sigOpen.eq_1` et
`respFront.eq_1` (HK3a → HK3b). Les scripts d'audit ne sont pas modifiés ; la comparaison
normalisée est prévue en HK5.

## 3. Bilan scientifique de K

**Formalisé** (couche abstraite) :
- le modèle générique de trace ;
- deux modèles d'exécution distincts, `ExecCorrespond` et `ObsByExec` ;
- l'interface observationnelle de R-G0-17 ;
- K4 et sa forme fonctionnelle, sous la seule conclusion de K3 et (P5) ;
- les conséquences observationnelles sur `ObsEquiv`, sans injectivité ;
- la comparaison fidèle des exécutions : correspondance entre **relations d'égalité**, non
  identité entre objets de types différents ;
- K7 ambiant (correspondance sur tout l'espace, `ι` homéomorphisme) et K7 relatif (correspondance
  sur `D` ; homéomorphisme ambiant comme condition suffisante) ;
- le critère de la cinquième coordonnée ;
- cinq jouets : positif, négatif, comparaison triviale, cinquième coordonnée, correspondance
  restreinte.

**Précisions** (`HK0_propositions.md`) : PD-K7 (validée dans ses deux versions), PR-K1, PR-K-comp,
PR-K-exp, PR-K6.

**Établi pour K6** : insuffisance de la projection déclarée, activité observationnelle de `γ`.
**Non établi** : statut ontologique de `γ` (sous-déterminé sous K4), minimalité dimensionnelle
(aucune dimension minimale égale à cinq n'est revendiquée).

**Non formalisé** :
- K3 dynamique (sémantique hybride) ;
- l'existence de `Ω̂⁽⁵⁾` sous les hypothèses de I, conservée comme raccord conditionnel non
  reformalisé ;
- le volet lois d'usage et échelles de temps de `cor:K-horloge-ontologie` ;
- le spectre minimal des horloges (K8), l'instanciation canonique.

**Obligations ouvertes** :
- **R-G0-17** : « Interface observationnelle résolue ; preuve dynamique ouverte » ;
- **OI-K1** : K3 dynamique entre présentations du modèle hybride ;
- **OI-K2** : choix canonique de `ι`, `jp`, `jf` et propriété homéomorphe ;
- OI-J1, OI-I*, OI-H*, OI-G.

**Préservés** : S1, COL-EQ-01 et les autres signalements documentaires, les dossiers G11a et G11b ;
aucun module validé ni manuscrit modifié.

## 4. Suite

HK5 (certification commune H–K) sur la branche `annexe-hijk/hk5`, issue de ce commit. Aucune
nouvelle démonstration.
