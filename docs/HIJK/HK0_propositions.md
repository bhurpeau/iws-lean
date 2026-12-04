# Programme H–K — Propositions scientifiques issues de HK0

Statut : **propositions validées dans leur principe** (message « Programme H–K — Validation de HK0
et ouverture de HK1 »). **Aucun manuscrit n'est modifié**, ni aucune copie `tex/`. Le tag
`iws-notations-v1.0` (dépôt IWS, `6ec4905`) est préservé.

Ce dossier est distinct des dossiers G11a et G11b, qui restent inchangés. Sont préservés : la
correction S1, les propositions de G11a et G11b, et les quatre signalements documentaires ouverts
(COL-RESP-03, R-G0-23, COL-EQ-01, R-G0-17). R-G0-17 n'est pas clos (§ D).

Source : `Volume_I/Annexes/IWS_ANNEXE_{H,I,J,K}.tex` au tag `iws-notations-v1.0`.

## Catégories

| Catégorie | Sens |
|---|---|
| **A. Correction nécessaire** | Sans elle, le manuscrit contient un énoncé faux |
| **CD. Correction de démonstration** | Un passage de démonstration est faux ; l'énoncé ne l'est pas |
| **PD. Précision définitionnelle** | Une définition doit être fixée pour que l'énoncé soit exact |
| **PR. Précision rédactionnelle** | Clarifie la portée d'un énoncé juste |

Les appuis Lean cités sont, au stade HK0, des **prototypes** hors build
(`docs/HIJK/prototype/*.lean.txt`). Leur certification relève de HK1a et des étapes suivantes.

## A. Corrections nécessaires

### CN-H2 — `cor:H-equation-seuil` (annexe H)

**Énoncé du manuscrit.** Sous l'hypothèse de commutation unique `Ω = 𝟏_{[s*,+∞)}` sur `J`
(`eq:annexe-H-omega-seuil`), « les points de bascule `b` de la famille préfixée sont les solutions
de `S_𝒜(b) = s*` ».

**Constat.** L'égalité est fausse dans les deux sens :
- **solution sans bascule** : `S(b) = s* + b²`, `b = 0` (tangence ; `S` lisse). Même phénomène
  avec la convention ouverte, `S(b) = s* − b²` ;
- **bascule sans solution** : sans continuité, `S(b) = s* − 1` pour `b < 0`, `s* + 1` sinon.

**Correction proposée.** La bascule est celle de `cor:H-localisation-bascules` (`f` non constante
sur tout voisinage de `b` relatif à `I`). Pour la convention fermée et `S_𝒜` continue en `b`
relativement à `I` :

> `b` est un point de bascule ⟺ `b ∈ I`, `S_𝒜(b) = s*` et `b` est adhérent à
> `{u ∈ I ∣ S_𝒜(u) < s*}`.

La condition est l'**accessibilité locale de la région de réponse opposée** ; aucune traversée
stricte des deux côtés du seuil n'est exigée. La direction « ⇐ » ne demande pas la continuité.

**Cas de translation** (`S_𝒜(b) = b + δ`), sur un **domaine intervalle** `I` : `b` est une bascule
⟺ `b ∈ I`, `b + δ = s*` et `b` n'est pas l'extrémité gauche de `I` (il existe `u ∈ I`, `u < b`).
La forme historique `b + δ = s*` est donc exacte à cette exclusion près.

**Appui.** `switch_solves`, `switch_of_crossing`, `tangent_solution_not_switch(_open)`,
`switch_without_solution` (prototype) ; caractérisation exacte et cas de translation : HK1a.

### CN-J4 — `prop:J-pli-couture`, point (1), seconde égalité (annexe J)

**Énoncé du manuscrit.** « Si `g_C` est de classe `C¹` et zéro une valeur régulière,
`Σ ∩ C = {g_C = 0}` ».

**Constat.** Sur un domaine relatif, la régularité ambiante ne suffit pas : `D_r = {y ≤ 0}`,
`κ` constante, `C = D_r`, `g = y`. `dg ≠ 0` partout, mais `{g > 0} ∩ C = ∅`, donc `Σ ∩ C = ∅`,
alors que `{g = 0} ∩ C` est la droite `y = 0`.

**Correction proposée.**
1. **Résultat fondamental**, pour `g_C` continue, sans aucune régularité :
   `∂_C{g_C > 0} = {g_C = 0} ∩ adh_C{g_C > 0}`.
2. **Condition nécessaire et suffisante** d'égalité avec le niveau zéro : tout zéro de `g_C` est
   adhérent, dans `C`, à `{g_C > 0}`.
3. L'**accessibilité des deux signes stricts** (tout zéro adhérent à `{g_C > 0}` et à `{g_C < 0}`)
   est suffisante mais **strictement plus forte** : `g = x²` vérifie la condition 2, non la
   condition 3.
4. **Condition différentielle suffisante** : `C` contient un voisinage ambiant du zéro, `g_C` est
   `C¹` en ce point et `dg_C ≠ 0`. Formalisation en HK3.
   **Précision HK3b (validée)** : la différentiabilité (Fréchet) **au seul point**, de
   différentielle non nulle, suffit, sous l'hypothèse de voisinage ambiant admissible ; aucune
   hypothèse `C¹` sur un voisinage. Condition suffisante, non nécessaire (`x²`) ; la
   caractérisation topologique (points 1 et 2) reste le résultat principal. Appui :
   `IWS.AnnexJ.mem_closure_pos_of_hasFDerivAt`, `respFront_interior_eq_zero_of_hasFDerivAt` ;
   demi-plan démontré cellule : `IWS.AnnexJ.halfplane`.

**Appui.** `frontier_pos_eq`, `halfplane_counterexample` (prototype) ; points 1 à 3 : HK1a ;
raccord à la frontière observable sur l'intérieur relatif (`respFront_interior_eq`,
`respFront_interior_eq_zero_iff`) et point 4 : HK3b.

### CN-I6a — `cor:I-localisation-bascules`, point (a) (annexe I) — issue de HK2

**Énoncé du manuscrit.** « Sous les hypothèses de la Proposition `prop:I-etat-lent-aligne`, les
points de bascule de la famille sont contenus dans `H⁻¹(Σ)` », sans hypothèse sur `H`.

**Constat.** Faux sans continuité : `Ω̂ = 𝟏_{[0,+∞)}` sur `Z = ℝ`, `H(a) = −1` pour `a < 0` et `1`
sinon ; la famille `Ω̂ ∘ H` bascule en `0` alors que `H(0) = 1 ∉ Σ = {0}`. La démonstration du
manuscrit (« tant que `H(a)` demeure dans une composante… ») utilise implicitement la continuité.

**Correction proposée.** Ajouter : « si `H` est continue, relativement au domaine `I` des
paramètres, **au point considéré** ». La continuité relative au point suffit pour la localisation
ponctuelle ; aucune hypothèse de continuité globale n'est à propager aux résultats qui ne l'exigent
pas. Le point (b) garde, lui, la continuité de `H` sur le domaine préconnexe parcouru.

**Appui (HK2, certifié).** `IWS.AnnexI.switch_mem_Sigma`, `historic_switch_mem_frontier` ;
contre-exemple `switch_not_mem_frontier_of_discontinuous`.

### CN-I-act — activité locale, `annexe-I-activite` (annexe I) — issue de HK2

**Énoncé du manuscrit.** « La coordonnée `z_i` est active localement au voisinage de `z` s'il
existe un voisinage `U ∋ z` sur lequel la carte de réponse ne se factorise pas par la projection
oubliant `z_i`. Équivalemment, il existe dans tout voisinage suffisamment petit une paire de points
ne différant que selon `z_i` et donnant des réponses distinctes. »

**Constat.** L'équivalence est fausse ; les deux définitions donnent des ensembles d'activité locale
différents.
- La première, avec un voisinage quelconque, est monotone en `U` ; `Z` étant un voisinage de `z`,
  elle **revient à l'activité globale sur `Z`** et ne dépend pas de `z`.
- La seconde l'implique, mais non réciproquement : `Ω̂(x, y) = 𝟏[1 ≤ x]`, coordonnée `x`, au point
  `(0, 0)` : la première est satisfaite (paire `(0,0)`, `(1,0)`), la seconde ne l'est pas (réponse
  constante sur `{x < 1}`).

**Correction proposée (définitionnelle).** Retenir la seconde : `z_i` est active localement en `z`
si **tout voisinage de `z` contient une paire séparatrice de même projection**. Formulation
équivalente par factorisation : « il n'existe **aucun** voisinage de `z` sur lequel la carte se
factorise, sur l'image de ce voisinage, par la projection oubliant `z_i` ». L'inactivité locale
équivaut donc à l'existence d'un voisinage `U` de `z` sur lequel la réponse se factorise par
l'image `π(U)` ; ce lien est la conjonction immédiate de la définition retenue et de
`not_isActiveGlobal_iff_factor_image`, sans déclaration Lean séparée.

**Appui (HK2, certifié).** `IWS.AnnexI.IsActiveLocal`, `IsActiveLocalLit`,
`isActiveLocalLit_iff`, `IsActiveLocal.isActiveLocalLit`, contre-exemple
`activeLocalLit_not_activeLocal`.

## CD. Correction de démonstration

| # | Passage | Constat | Correction |
|---|---|---|---|
| CD-J2 | Démonstration de `prop:J-pli-couture` : « en l'absence de plateau de signe, elle lui est égale localement » | Faux si « plateau » signifie « ouvert d'annulation » : `g = −x²` | Remplacer par la condition 2 de CN-J4 |
| CD-J6 (HK3a) | Démonstration de `prop:J-pli-couture` (4) : les adhérences seraient « incluses dans le complément des intérieurs » | Inexact : `adh C ⊇ C`. L'**énoncé** (4) reste exact pour des cellules de signatures différentes | Argument correct : `adh C ⊆ C ∪ K_κ` (`IWS.AnnexJ.IsCellOf.closure_subset`) ; un point commun aux adhérences de deux cellules de signatures différentes n'appartient à aucun `C_j`, ouvert (`closure_inter_closure_subset_seam`). Distinguer l'adhérence de la cellule, son débordement `adh C ∖ C` (inclus dans `K_κ`), sa frontière relative (non incluse dans `K_κ` en général pour une cellule non ouverte : témoin V-J1, `IWS.AnnexJ.Toy.nonopen_cell`) et la couture. Énoncé non étendu aux cellules de même signature |

## PD. Précisions définitionnelles

| # | Lieu | Précision |
|---|---|---|
| PD-H1 | `eq:annexe-H-definition-omega` | Fixer une valeur de référence des variables omises ; `Ω` n'en dépend pas sous (E3) |
| PD-I2 | `prop:I-etat-lent-aligne` | Unicité de `Ω̂` sur l'image du domaine atteint seulement |
| PD-J1 | `prop:J-pli-couture` (1) | « Intérieur d'une cellule » = intérieur relatif à `D_r` ; les cellules (composantes connexes) ne sont pas supposées ouvertes |
| PD-J2 | Hypothèse 4 de `prop:J-pli-couture` | « Sans plateau de signe » : tout zéro de `g_C` est adhérent à `{g_C > 0}` |
| PD-J-switch (HK3b) | `annexe-J-chemins`, « bascule effective » | La bascule effective (valeurs différentes arbitrairement près de part et d'autre de `t*`) entraîne la bascule `IsSwitch` (non-constance sur tout voisinage relatif) ; la réciproque est fausse (`𝟏_{{0}}` en `0`). Les notions ne sont pas équivalentes ; les résultats Lean qui supposent une bascule valent a fortiori pour les bascules effectives. Vérification hors build : `docs/HIJK/prototype/VerifHK3b.lean.txt` |
| PD-J-mixte (HK3b) | `annexe-J-chemins`, type mixte | C et K partitionnent les bascules ; le caractère mixte est transverse (réalisé avec C et avec K : `IWS.AnnexJ.Examples.mixed_typeC`, `mixed_typeK`), non une troisième classe disjointe. L'appartenance d'un point à `K_κ ∩ Σ ∩ adh(pli)` n'entraîne aucune transition effective (`seam_front_fold_without_transition`) |
| PD-K7 | `cor:K-invariance-frontiere` | `ι` homéomorphisme ; correspondance sur tout l'espace pour les frontières ambiantes, frontières relatives à `D` et à son image sinon. **Validé en HK4** : version ambiante `IWS.AnnexK.frontier_eq_of_correspond` (correspondance sur tout l'espace, `ι` homéomorphisme) ; version relative `relFrontier_eq_of_correspond` (correspondance sur `D` seulement), où l'homéomorphisme ambiant est une **condition suffisante**, non une condition nécessaire revendiquée. Le jouet `IWS.AnnexK.Toy.restricted_correspondence` montre qu'une correspondance restreinte laisse les frontières ambiantes différer |

## PR. Précisions rédactionnelles

| # | Lieu | Précision |
|---|---|---|
| PR-I1 | Encadré de (A3) | La factorisation n'utilise ni (A2) ni le lemme d'invariance alignée |
| PR-I3 | I, frontière de la section éteinte | Définir « transverse », par exemple par l'accessibilité bilatérale dans `Z_ext` ; l'inclusion de la frontière relative dans la trace vaut sans hypothèse. **Amélioration HK2** : l'accessibilité, dans `Z_ext`, des **deux régions de réponse** (`A` et son complémentaire) en tout point de `Σ ∩ Z_ext` est **nécessaire et suffisante** pour `∂_{Z_ext} A^ext = Σ ∩ Z_ext` (`IWS.AnnexI.frontier_preimage_val_eq_iff`). Elle est distincte de l'accessibilité des deux signes stricts d'une fonction de niveau (plus forte, CN-J4 (3)) et n'est pas une transversalité différentielle |
| PR-K1 | `thm:K-equivalence-plasticite` | K4 n'utilise que la conclusion du lemme d'identité des exécutions et (P5) |
| PR-K-comp (HK4) | `lem:K-identite-executions`, `thm:K-equivalence-plasticite` | Distinguer **correspondance arbitraire** et **comparaison fidèle**. `ExecCorrespond` porte sur des applications de comparaison `jp`, `jf` non supposées injectives : seule, elle ne garantit aucune richesse informationnelle particulière (`IWS.AnnexK.Toy.trivial_comparison` : comparaison triviale vers `Unit`, exécutions différentes). Les conséquences observationnelles (K4, `obsEquiv_iff_of_correspond`, `obsEquiv_of_comparison_eq`) n'utilisent aucune injectivité. Sous comparaison fidèle, `exec_eq_iff_of_faithful` établit une correspondance entre les **relations d'égalité** des exécutions de chaque présentation, non une identité entre objets de types différents |
| PR-K-exp (HK4) | `annexe-K-detection`, `cor:K-horloge-ontologie` | `experiment_indistinguishable` porte sur les propriétés de la **réponse restreinte à la classe commune de sondes** `𝔅`, pour les lectures compatibles avec (P5). La conclusion n'est pas étendue à toute expérience imaginable sur les exécutions. Le volet « loi d'usage et échelle de temps » (point 3) reste hors périmètre |
| PR-K6 (HK4) | `prop:K-cinquieme-coordonnee`, `annexe-K-fermeture` | Distinguer (i) l'insuffisance de la projection déclarée `π₄`, (ii) l'activité observationnelle de `γ`, (iii) le statut ontologique de `γ` (loi ou état), (iv) une éventuelle minimalité dimensionnelle. Seuls (i) et (ii) sont établis (`not_factor_fifth`, `not_isSufficientSummary_of_witness`, jouet `toy_fifth`) ; (iii) est sous-déterminé sous K4 ; (iv) n'est pas revendiqué : aucune dimension minimale égale à cinq n'est démontrée. L'existence de `Ω̂⁽⁵⁾` sous les hypothèses de I demeure un **raccord conditionnel non reformalisé** |
| PR-J3 | Démonstration de `prop:J-pli-couture` | L'hypersurface locale n'est pas nécessaire aux égalités d'ensembles |
| PR-J-K (HK3a) | `eq:annexe-J-K` et hypothèse (2) de `prop:J-pli-couture` | `K_κ` est **exactement** le lieu de non-constance locale de la signature (`IWS.AnnexJ.mem_seam_iff`) ; l'hypothèse (2) découle donc de la définition. `K_κ` est fermé dans `D_r` (`isClosed_seam`), sans aucune propriété de dimension ou de régularité supplémentaire |

## B. Enrichissements issus de HK1b (au choix de l'auteur)

Catégorie : résultat nouveau, certifié en HK1b, non énoncé par le manuscrit.

| # | Lieu proposé | Contenu | Lean | Limites à conserver |
|---|---|---|---|---|
| B-H1 | Annexe H, (E3) et encadré « forme markovienne » | **La suffisance observationnelle n'entraîne pas en général l'autonomie dynamique du résumé** : un modèle vérifie (E3) sous sa forme littérale, sur toute classe de sondes, alors que la partie `(y, p, s)` des transitions dépend de la variable omise | `IWS.AnnexH.Toy.drift_E3Resp`, `drift_not_E3Dyn` | Réduction **observationnelle**, non dynamique ; ne pas confondre les deux ; la forme dynamique reste une condition suffisante |
| B-H2 | `cor:H-equation-seuil` | La commutation unique n'est requise que sur les contenus **effectivement atteints** depuis `I` | `IWS.AnnexH.prefixed_isSwitch_iff_threshold` | N'emporte aucune caractérisation globale de `Ω` ni de sa frontière sur `Λ` ; la localisation générale par la frontière reste distincte de la caractérisation exacte des bascules de la famille |

## D. Signalement R-G0-17

Statut proposé : **interface observationnelle établie, preuve dynamique ouverte**. Le signalement
**n'est pas clos**. L'identité dynamique des exécutions entre présentations (P4, P6) reste une
obligation d'instanciation hors périmètre.

**Après HK4** : statut **« Interface observationnelle résolue ; preuve dynamique ouverte »**.
L'interface est réalisée par `IWS.AnnexK.obsEquiv_of_exec_eq` et `response_eq_of_correspond` ;
`ExecCorrespond` reste une hypothèse. K3 n'est pas démontré dans le modèle hybride canonique ;
OI-K1 et OI-K2 restent ouvertes ; `toy_correspond` est un fait sur un jouet et ne vaut pas K3.

## Ce qui n'est pas proposé

- Aucune modification au titre des résultats numériques, de l'extinction approchée ou du spectre
  minimal des horloges.
- Rien au titre de G10b, de l'annexe L ou des réserves de recherche.
- Aucune structure différentielle imposée aux résultats purement topologiques.
