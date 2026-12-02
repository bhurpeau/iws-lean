# Annexe G — Écart S1 : proposition de correction minimale (révision 2)

Statut : **proposition**.
- Aucun manuscrit n'est modifié, et le tag `iws-notations-v1.0` n'est pas déplacé.
- Toute correction relèvera du programme scientifique de G, et non d'une réouverture de
  l'harmonisation G0.
- La révision 2 intègre le vocabulaire validé et les résultats de `audit_usages_S1.md`.

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0`
(`6ec49050040ff3d23cb7ca583a7059e736164cd2`). Les renvois se font par labels et par sections.

## 1. Nature de l'écart

S1 est une **difficulté mathématique de portée de l'énoncé**. Ce n'est pas une difficulté de
traduction en Lean.

`prop:G-congruence-nerode` affirme que l'équivalence **ordinaire** `∼_{𝔐,𝔯}` est une
congruence pour « une lecture terminale ou une lecture de chemin compatible au suffixe ».

- **Lectures terminales.** L'énoncé est exact.
- **Lectures de chemin.** L'énoncé littéral est **faux**. Le contre-exemple CE2 est prouvé dans le
  prototype G0 : `x ∼_{𝔐,𝔯} y`, mais `Φ_e x ≁_{𝔐,𝔯} Φ_e y`, pour la lecture « au moins un
  événement », qui est compatible au suffixe.
- **Origine.** La démonstration invoque `eq:annexe-G-transport`, dont la clause d'ancrage est
  omise dans l'énoncé de la proposition.

## 2. Vocabulaire validé

| Terme | Objet | Statut |
|---|---|---|
| **Quotient d'observation complet** | `𝔛/∼_{𝔐,𝔯}`, quotient ordinaire sur toutes les histoires | Toujours défini |
| **Quotient comportemental complet ancré** | `𝔛/∼^{anc}_{𝔐,𝔯}`, quotient ancré sur toutes les coupes | Défini pour une lecture de chemin compatible au suffixe ; c'est toujours une congruence |
| **Quotient comportemental complet** | `𝔛/∼_{𝔐,𝔯}`, **lorsqu'il est établi** que son équivalence est une congruence | Acquis pour toute lecture terminale |

- **Cas terminal.** Le vocabulaire historique est préservé, puisque les trois objets coïncident.
- **Projection naturelle.**
  - Il existe une projection naturelle
    `𝔛/∼^{anc}_{𝔐,𝔯} → 𝔛/∼_{𝔐,𝔯}`, `[X]^{anc} ↦ [X]`. Elle est **surjective** et **non
    injective** en général (CE2).
  - Elle est bijective si et seulement si `∼_{𝔐,𝔯}` est une congruence.
  - Ces résultats sont prouvés dans le prototype : `anchoredToObs`, `anchoredToObs_surjective`,
    `CE2.not_injective_anchoredToObs` et `anchoredEquivAll_eq_iff`.

La notation `∼^{anc}` est **provisoire et propre à ce document**. Aucune notation nouvelle n'est
proposée au manuscrit ; son choix éventuel relève de l'auteur et du référentiel.

## 3. Corrections nécessaires et enrichissements

### 3.1 Corrections nécessaires

Elles sont indispensables pour que l'annexe ne contienne pas d'énoncé faux.

| # | Objet | Motif |
|---|---|---|
| N1 | Énoncé de `prop:G-congruence-nerode` | Restreindre l'équivalence ordinaire au cas terminal, et formuler le cas de chemin avec l'équivalence ancrée |
| N2 | Clause de `eq:annexe-G-transport` | Préciser quelle équivalence (ancrée en `𝓗₀`) remplace l'hypothèse dans le cas de chemin. La formulation actuelle ne dit pas quelle coupe est visée |
| N3 | Définition de l'équivalence ancrée | Nécessaire pour énoncer N1 et N2 |
| N4 | Paragraphe sur le quotient comportemental complet, encadré « Vocabulaire », tableau de portée, conclusion, `TABLE_ENONCES.tex` | Cohérence avec N1 et avec le vocabulaire validé |
| N5 | Annexe L, l. 404–406 | « coïncide avec le quotient de Nerode lorsque le budget est complet » : selon le vocabulaire validé, c'est le quotient d'observation complet (seul relevé nécessaire de l'audit) |

### 3.2 Enrichissements mathématiques nouveaux

Ils sont obtenus par la formalisation et **ne sont pas énoncés dans le manuscrit harmonisé**.
Ce sont des résultats supplémentaires, que l'auteur peut adopter ou non.

| # | Résultat | Déclaration (prototype) |
|---|---|---|
| E1 | **Maximalité.** L'équivalence ancrée complète est la plus grande congruence contenue dans `∼_{𝔐,𝔯}` | `le_anchoredEquivAll_of_congruence` |
| E2 | **Caractérisation.** `∼^{anc}_{𝔐,𝔯}` est l'intersection des préimages de `∼_{𝔐,𝔯}` par les `Φ_{𝓗₀}` | `anchoredEquivAll_univ_iff` |
| E3 | **Critère de coïncidence.** `∼^{anc} = ∼` si et seulement si `∼` est une congruence | `anchoredEquivAll_eq_iff` |
| E4 | **Projection.** Projection surjective du quotient ancré vers le quotient d'observation complet, non injective en général | `anchoredToObs_surjective`, `CE2.not_injective_anchoredToObs` |
| E5 | **Congruence relative à la classe.** Pour `𝔅` stable par continuation et `𝓗₀ ∈ 𝔅` | `classCongruence_terminal`, `classCongruence_anchored` |
| E6 | **Inclusion stricte en général** | `CE2.not_anchoredEquivAll_xy` |

## 4. Textes historiques et textes cibles

### 4.1 (N3) Définition, section `annexe-histoires-transport`, avant le lemme

**Historique :** absente.

**Cible :**

> Pour une lecture de chemin munie de sa lecture ancrée
> \(\omega_{\mathfrak r}^{\mathrm{fin}}\), on note
> \(\mathcal R_X^{\mathfrak r,\mathrm{fin}}(\mathcal H_0;\mathcal H)\) la lecture du segment
> terminal produit par \(\mathcal H\) dans l'exécution de \(\mathcal H_0\cdot\mathcal H\), découpée
> en \(\mathcal H_0\). Deux systèmes sont *équivalents ancrés en \(\mathcal H_0\)* sur
> \(\mathfrak B\) si
> \(\mathcal R_X^{\mathfrak r,\mathrm{fin}}(\mathcal H_0;\mathcal H)=\mathcal R_Y^{\mathfrak r,\mathrm{fin}}(\mathcal H_0;\mathcal H)\)
> pour toute \(\mathcal H\in\mathcal H_0^{-1}\mathfrak B\). Ils sont *équivalents ancrés* sur
> \(\mathfrak B\) s'ils le sont en tout préfixe \(\mathcal H_0\in\mathfrak M\), c'est-à-dire pour
> toutes les coupes \((\mathcal H_0,\mathcal H)\) des histoires de \(\mathfrak B\).

### 4.2 (N2) Clause de `eq:annexe-G-transport`

**Historique :**

> à condition que, lorsqu'il s'agit d'une lecture de chemin, l'équivalence sur \(\mathfrak B\)
> soit définie avec la même convention d'ancrage terminal pour les histoires préfixées.

**Cible :**

> Pour une lecture de chemin compatible au suffixe, l'hypothèse \(X\sim_{\mathfrak B,\IWSRes}Y\)
> est remplacée par l'équivalence ancrée en \(\mathcal H_0\) sur \(\mathfrak B\). L'équivalence
> ordinaire ne suffit pas en général.

**Enrichissement facultatif (E2, en forme locale).** On peut ajouter : « l'équivalence ancrée en
\(\mathcal H_0\) est alors *équivalente* à la conclusion ».

### 4.3 (N1) Énoncé de `prop:G-congruence-nerode`

**Historique :**

> Soit \(\IWSRes\) une lecture terminale ou une lecture de chemin compatible au suffixe. La
> relation \(X\sim_{\mathfrak M,\IWSRes}Y \Longleftrightarrow \forall\mathcal H\in\mathfrak M,\
> \mathcal R_X^\IWSRes(\mathcal H)=\mathcal R_Y^\IWSRes(\mathcal H)\) est une congruence pour
> l'action des histoires […]

**Cible minimale (correction seule) :**

> (i) Soit \(\IWSRes\) une lecture terminale. La relation \(\sim_{\mathfrak M,\IWSRes}\) est une
> congruence pour l'action des histoires : pour tout \(\mathcal H_0\in\mathfrak M\),
> \(X\sim_{\mathfrak M,\IWSRes}Y \Rightarrow \Phi_{\mathcal H_0}(X)\sim_{\mathfrak M,\IWSRes}\Phi_{\mathcal H_0}(Y)\).
>
> (ii) Soit \(\IWSRes\) une lecture de chemin compatible au suffixe. L'équivalence ancrée sur
> \(\mathfrak M\) est une congruence pour l'action des histoires, et elle est contenue dans
> \(\sim_{\mathfrak M,\IWSRes}\).
>
> **Remarque.** Pour une lecture de chemin, \(\sim_{\mathfrak M,\IWSRes}\) n'est pas une
> congruence en général.

**Complément facultatif (enrichissements E1, E3 et E6, non présents dans le manuscrit
harmonisé) :**

> L'équivalence ancrée est la plus grande congruence contenue dans \(\sim_{\mathfrak M,\IWSRes}\).
> Elle coïncide avec \(\sim_{\mathfrak M,\IWSRes}\) si et seulement si celle-ci est une congruence,
> et l'inclusion peut être stricte.

La démonstration de (i) est inchangée. Celle de (ii) applique le transport ancré, avec
\(\mathcal H_0^{-1}\mathfrak M=\mathfrak M\) et la stabilité des coupes sous préfixage.

### 4.4 (N4) Paragraphe qui suit la démonstration

**Historique :**

> Le quotient \(\mathfrak X/{\sim_{\mathfrak M,\IWSRes}}\) est le quotient comportemental complet
> à la résolution \(\IWSRes\). […] deux représentants d'une même classe restent indiscernables
> après toute histoire préalable et sous toute continuation admissible.

**Cible (vocabulaire validé) :**

> Le quotient \(\mathfrak X/{\sim_{\mathfrak M,\IWSRes}}\) est le *quotient d'observation
> complet*. Il est le *quotient comportemental complet* lorsque son équivalence est une
> congruence, ce qui est toujours le cas pour une lecture terminale. Pour une lecture de chemin
> compatible au suffixe, le quotient par l'équivalence ancrée sur \(\mathfrak M\) est le
> *quotient comportemental complet ancré*. Dans ces deux derniers cas, […] deux représentants
> d'une même classe restent indiscernables après toute histoire préalable et sous toute
> continuation admissible. Le quotient ancré se projette naturellement sur le quotient
> d'observation complet.

L'enrichissement E4 (surjectivité et non-injectivité de la projection) peut être ajouté
séparément.

### 4.5 (N4) Encadré « Vocabulaire » (section `annexe-histoires-equivalence`)

**Historique :**

> Le terme \emph{quotient de Nerode} est réservé à la classe complète des continuations
> admissibles, pour laquelle l'équivalence devient une congruence comportementale, lorsque la
> lecture est terminale ou de chemin compatible au suffixe (Proposition~\ref{prop:G-congruence-nerode}).

**Cible :**

> Le terme \emph{quotient de Nerode} est réservé à la classe complète des continuations
> admissibles, lorsque l'équivalence considérée y est une congruence comportementale :
> l'équivalence ordinaire pour une lecture terminale, l'équivalence ancrée pour une lecture de
> chemin compatible au suffixe (Proposition~\ref{prop:G-congruence-nerode}). Le quotient
> ordinaire sur toutes les histoires est, en général, le quotient d'observation complet.

Le reste de l'encadré est inchangé, y compris la phrase sur le volume II (COL-EQ-01).

### 4.6 (N4) Tableau de portée (`annexe-histoires-table-portee`), ligne Nerode

**Historique :**

| Résultat | Niveau requis | Raison |
|---|---|---|
| Proposition Nerode | Stabilité par continuation | Elle assure \(\mathcal H_0^{-1}\mathfrak M=\mathfrak M\) et transforme le transport par préfixe en congruence sur la même classe. |

**Cible :**

| Résultat | Niveau requis | Raison |
|---|---|---|
| Proposition Nerode | Classe complète \(\mathfrak M\) ; équivalence ancrée pour une lecture de chemin | Elle utilise \(\mathcal H_0^{-1}\mathfrak M=\mathfrak M\) pour tout \(\mathcal H_0\). |

**Enrichissement E5, facultatif :** « Pour une classe seulement stable par continuation, on
obtient la congruence relative à la classe, pour les préfixes \(\mathcal H_0\in\mathfrak B\). »

### 4.7 (N4) Conclusion

**Historique :** stabilité par continuation ⟹ congruence de Nerode.

**Cible :** classe complète des continuations ⟹ congruence de Nerode (équivalence ordinaire pour
une lecture terminale, ancrée pour une lecture de chemin).

La puce correspondante de l'introduction est inchangée.

### 4.8 (N4) `Volume_I/TABLE_ENONCES.tex`, ligne `prop:G-congruence-nerode`

**Historique :** `[PROP]`, « Congruence de Nerode ».

**Cible :** `[PROP]`, « Congruence de Nerode (ordinaire : lecture terminale ; ancrée : lecture de
chemin) ».

### 4.9 (N5) Annexe L, l. 404–406 au tag

**Historique :**

> Réciproquement, le quotient d'observation fournit le résumé comportemental minimal au sens
> ensembliste ; il coïncide avec le quotient de Nerode lorsque le budget est complet : […]

**Cible :**

> Réciproquement, le quotient d'observation fournit le résumé comportemental minimal au sens
> ensembliste ; lorsque le budget est complet, c'est le quotient d'observation complet, qui
> coïncide avec le quotient de Nerode lorsque son équivalence est une congruence, en particulier
> pour une lecture terminale : […]

L'affirmation de minimalité qui suit est inchangée et reste exacte pour le quotient ordinaire.

### 4.10 Précisions rédactionnelles recommandées (audit, non nécessaires)

**Décisions de validation.** Les précisions des annexes I et J sont retenues. Celle des annexes H
et I est retenue **sous réserve de vérifier** que l'attracteur de référence est effectivement fixé
par le protocole. Le renvoi du Tome III (l. 424) est **conservé tel quel**, en l'absence de
nécessité démontrée. Toutes ces propositions seront appliquées après la formalisation du cadre
abstrait, et non à ce stade.

- **Annexe I (l. 486–490) et annexe J (l. 448–452).** Préciser que le « transport » invoqué est
  l'identité de transport (`eq:annexe-G-identite-transport`). Comparer des histoires complètes par
  l'équivalence ordinaire sur des mots concaténés exigerait l'équivalence ancrée.
- **Annexes H (l. 280–296) et I (l. 285–300).** Expliciter que l'attracteur de référence du verdict
  binaire d'appropriation est fixé, le repos de la section éteinte. C'est ce qui justifie son
  caractère de lecture terminale ; la condition reste préservée (cf. R-G0-23).
- **Tome III (l. 424), facultatif.** Le renvoi au « transport de l'équivalence par préfixe » peut
  mentionner « ordinaire pour une lecture terminale, ancrée pour une lecture de chemin ».

## 5. Correspondance avec la formalisation

| Texte cible | Déclarations (prototype G0, à reprendre en G4 et G5) |
|---|---|
| 4.1 | `anchoredResponse`, `AnchoredEquiv`, `AnchoredEquivAll` |
| 4.2 | `obsEquiv_transport_path` ; facultatif : `anchoredEquiv_iff` |
| 4.3 (i) | `nerode_congruence_terminal` |
| 4.3 (ii) | `nerode_congruence_anchored`, `obsEquiv_of_anchoredEquivAll` |
| 4.3 complément | E1 `le_anchoredEquivAll_of_congruence`, E3 `anchoredEquivAll_eq_iff`, E6 `CE2.not_anchoredEquivAll_xy` |
| Remarque 4.3 | `CE2.obsEquiv_xy`, `CE2.not_obsEquiv_after` |
| 4.4 | `anchoredSetoid`, `obsSetoidPath`, `anchoredToObs` ; E4 `anchoredToObs_surjective`, `CE2.not_injective_anchoredToObs` |
| 4.6, E5 | `classCongruence_terminal`, `classCongruence_anchored` |

La formalisation **ne prétend pas** certifier l'énoncé historique de `prop:G-congruence-nerode`
dans le cas général des lectures de chemin.
