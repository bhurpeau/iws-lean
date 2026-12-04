# Programme H–K — HK5 : dossier consolidé des propositions scientifiques

Statut : **validé** (dossier HK5, message « HK5 — Validation définitive et publication de la certification H–K »). Consolidation de `HK0_propositions.md` tel que
validé et complété de HK1 à HK4 ; ce dossier ne crée aucune proposition nouvelle. **Aucun
manuscrit n'est modifié**, ni aucune copie `tex/`. Source : `Volume_I/Annexes/IWS_ANNEXE_{H,I,J,K}.tex`
au tag `iws-notations-v1.0` (`6ec4905`).

Sont préservés, distincts et inchangés : la correction **S1**
(`docs/AnnexG/S1_proposition_correction.md`), les dossiers **G11a** et **G11b**, et les
signalements documentaires ouverts COL-RESP-03, R-G0-23, COL-EQ-01 et R-G0-17. La révision
scientifique et éditoriale du manuscrit est une opération distincte.

## 1. Corrections indispensables

Sans elles, le manuscrit contient un énoncé faux. Chacune est appuyée par un contre-exemple
certifié.

| # | Lieu | Énoncé fautif | Correction | Appui Lean (certifié) |
|---|---|---|---|---|
| **CN-H2** | `cor:H-equation-seuil` | « Les points de bascule sont les solutions de `S_𝒜(b) = s*` » : faux dans les deux sens (solution tangente sans bascule ; bascule sans solution si `S_𝒜` discontinue) | Pour la convention fermée et `S_𝒜` continue en `b` relativement à `I` : `b` bascule ⟺ `b ∈ I`, `S_𝒜(b) = s*` et `b` adhérent à `{u ∈ I ∣ S_𝒜(u) < s*}`. Translation sur un intervalle : exclure l'extrémité gauche | `IWS.Analysis.isSwitch_closedThreshold_iff`, `isSwitch_translation_iff` ; `IWS.AnnexH.prefixed_isSwitch_iff_threshold`, `prefixed_isSwitch_iff_translation` ; `Toy.toy_tangent_not_switch`, `toy_endpoint_not_switch` |
| **CN-I6a** | `cor:I-localisation-bascules` (a) | Inclusion des bascules dans `H⁻¹(Σ)` sans hypothèse sur `H` | Ajouter : `H` continue, relativement à `I`, **au point considéré** | `IWS.AnnexI.switch_mem_Sigma`, `historic_switch_mem_frontier` ; `switch_not_mem_frontier_of_discontinuous` |
| **CN-I-act** | `annexe-I-activite` | Les deux formulations de l'activité locale, données comme équivalentes, ne le sont pas ; la première revient à l'activité globale | Retenir : tout voisinage de `z` contient une paire séparatrice de même projection ; ou supprimer « Équivalemment » | `IWS.AnnexI.isActiveLocalLit_iff`, `IsActiveLocal.isActiveLocalLit`, `activeLocalLit_not_activeLocal` |
| **CN-J4** | `prop:J-pli-couture` (1), seconde égalité | `C¹` et valeur régulière ambiante ne suffisent pas sur un domaine relatif | (1) `∂_C{g > 0} = {g = 0} ∩ adh_C{g > 0}` pour `g` continue ; (2) égalité au niveau zéro ⟺ tout zéro adhérent à `{g > 0}` ; (3) accessibilité des deux signes : suffisante, strictement plus forte ; (4) condition différentielle suffisante : différentiabilité de Fréchet **au point**, différentielle non nulle, voisinage ambiant admissible | `IWS.Analysis.frontier_pos_eq`, `frontier_pos_eq_zero_iff` ; `IWS.AnnexJ.respFront_interior_eq`, `respFront_interior_eq_zero_iff`, `respFront_interior_eq_zero_of_hasFDerivAt`, `halfplane` |

Le détail (constats, contre-exemples, rédaction proposée) est celui de `HK0_propositions.md`, § A.

## 2. Corrections de démonstration

L'énoncé est exact ; un passage de la démonstration ne l'est pas.

| # | Passage | Correction | Appui |
|---|---|---|---|
| **CD-J2** | `prop:J-pli-couture`, « en l'absence de plateau de signe, elle lui est égale localement » | Faux si « plateau » signifie « ouvert d'annulation » (`g = −x²`) ; remplacer par la condition (2) de CN-J4 | `IWS.AnnexJ.no_plateau_of_accessible`, `IWS.Analysis.neg_sq_frontier_pos` |
| **CD-J6** | `prop:J-pli-couture` (4), « adhérences incluses dans le complément des intérieurs » | Argument correct : `adh C ⊆ C ∪ K_κ` ; un point commun aux adhérences de deux cellules de signatures **différentes** n'est dans aucun `C_j`. Énoncé non étendu aux cellules de même signature | `IWS.AnnexJ.IsCellOf.closure_subset`, `closure_inter_closure_subset_seam` ; `Toy.nonopen_cell` |

## 3. Précisions validées

Elles fixent une définition ou la portée d'un énoncé juste ; aucune n'est une correction.

| # | Lieu | Précision |
|---|---|---|
| PD-H1 | `eq:annexe-H-definition-omega` | Référence des variables omises fixée ; indépendance sous (E3) |
| PD-I2 | `prop:I-etat-lent-aligne` | Unicité de `Ω̂` sur l'image du domaine atteint seulement |
| PD-J1 | `prop:J-pli-couture` (1) | Intérieur **relatif** de la cellule ; cellules non supposées ouvertes |
| PD-J2 | Hypothèse 4 de `prop:J-pli-couture` | « Sans plateau » : tout zéro adhérent à `{g_C > 0}` |
| **PD-J-switch** | `annexe-J-chemins` | Bascule effective ⇒ `IsSwitch` ; réciproque fausse ; les résultats Lean valent a fortiori pour les bascules effectives |
| PD-J-mixte | `annexe-J-chemins` | C et K partitionnent les bascules ; le caractère mixte est transverse ; l'intersection `K_κ ∩ Σ ∩ adh(pli)` n'entraîne aucune transition |
| **PD-K7** | `cor:K-invariance-frontiere` | Ambiante : `ι` homéomorphisme, correspondance sur tout l'espace. Relative : correspondance sur `D`, homéomorphisme ambiant comme **condition suffisante** |
| PR-I1 | Encadré de (A3) | Ni (A2) ni le lemme d'invariance dans la factorisation |
| PR-I3 | Frontière de la section éteinte | Accessibilité bilatérale des deux régions : nécessaire et suffisante ; non différentielle |
| PR-J3 | Démonstration de `prop:J-pli-couture` | Hypersurface locale inutile aux égalités d'ensembles |
| PR-J-K | `eq:annexe-J-K`, hypothèse (2) | `K_κ` est exactement le lieu de non-constance de la signature, fermé dans `D_r` |
| PR-K1 | `thm:K-equivalence-plasticite` | K4 n'utilise que la conclusion de K3 et (P5) |
| PR-K-comp | K3, K4 | Correspondance arbitraire ≠ comparaison fidèle ; `ExecCorrespond` seule ne garantit aucune richesse informationnelle (`trivial_comparison`) ; `exec_eq_iff_of_faithful` relie des **relations d'égalité**, non des objets de types différents |
| PR-K-exp | `cor:K-horloge-ontologie` | Indiscernabilité limitée aux propriétés de la réponse restreinte à la classe commune `𝔅`, lectures compatibles avec (P5) ; non étendue à toute expérience |
| PR-K6 | `prop:K-cinquieme-coordonnee` | Établis : insuffisance de `π₄`, activité observationnelle de `γ`. Non établis : statut ontologique (sous-déterminé), minimalité dimensionnelle (aucune dimension minimale égale à cinq) ; existence de `Ω̂⁽⁵⁾` : raccord conditionnel à I, non reformalisé |

## 4. Enrichissements optionnels (au choix de l'auteur)

Résultats certifiés, non énoncés par le manuscrit. Leur insertion n'est pas nécessaire à
l'exactitude du texte.

| # | Contenu | Appui | Limite |
|---|---|---|---|
| B-H1 | Suffisance observationnelle sans autonomie dynamique du résumé | `IWS.AnnexH.Toy.drift_E3Resp`, `drift_not_E3Dyn` | Réduction observationnelle, non dynamique |
| B-H2 | Commutation unique requise seulement sur les contenus atteints | `IWS.AnnexH.prefixed_isSwitch_iff_threshold` | Aucune caractérisation globale de `Ω` |
| Compression sans linéarité | `cor:H-compression-sous-critique` vaut sans la superposition linéaire | `terminal_compression`, `anchored_compression` | (E1), (E3) littérale, extinction effective |
| Invariance sans suffisance | (A2) préservée, (A3) en défaut | `IWS.AnnexI.Toy.toyBad_*` | Témoin |
| Activité globale sans activité locale, activité locale sans activité ponctuelle | `activeLocalLit_not_activeLocal`, `activeLocal_not_activePoint` | Liés à CN-I-act | — |
| I6(b) : constance locale automatique hors de `Σ` | `eventually_eq_of_not_mem_frontier` | Continuité de `H`, domaine préconnexe | — |
| Condition différentielle ponctuelle | `respFront_interior_eq_zero_of_hasFDerivAt` | Suffisante, non nécessaire | Accessibilité ambiante requise |
| Distinction couture / frontière / transition | `seam_without_switch`, `j8_four_cases`, `seam_front_fold_without_transition` | — | Propriété topologique ≠ transition effective |
| Limites des comparaisons non fidèles | `IWS.AnnexK.Toy.trivial_comparison` | — | — |
| Frontières relatives sous correspondance restreinte | `relFrontier_eq_of_correspond`, `restricted_correspondence` | — | — |

## 5. Signalement R-G0-17

Statut : **« Interface observationnelle résolue ; preuve dynamique ouverte »**. Le signalement
**n'est pas clos**. K3 n'est pas démontré dans le modèle hybride canonique ; OI-K1 et OI-K2
restent ouvertes.

## 6. Ce qui n'est pas proposé

- Aucune modification au titre des résultats numériques, de l'extinction approchée
  (`prop:H-extinction-approchee`), de la superposition linéaire ou du spectre minimal des horloges.
- Rien au titre de G10b, de l'instanciation hybride canonique, de l'annexe L, du volume II ou des
  réserves de recherche.
- Aucune propriété géométrique ou dynamique supplémentaire n'est attribuée aux résultats.
