# Annexe G — Audit ciblé des usages concernés par S1 (Tome III, annexes H à L)

Statut : **rapport d'audit**. Aucun manuscrit n'est modifié et le tag `iws-notations-v1.0` n'est pas
déplacé. Ce n'est pas un audit général des notations.

## Périmètre et méthode

- **État examiné.** Dépôt IWS, `Volume_I/IWS_PART_III.tex` et `Volume_I/Annexes/IWS_ANNEXE_{H,I,J,K,L}.tex`.
  La copie de travail est identique au tag `iws-notations-v1.0` (`git diff --stat iws-notations-v1.0 -- Volume_I` vide).
  Les numéros de ligne sont ceux de ce tag et servent seulement de repère, les labels faisant foi.
- **Objet.** Les usages du transport par préfixe (`lem:G-transport-prefixe`), de la congruence de
  Nerode (`prop:G-congruence-nerode`), et des constructions qui en dépendent : quotient
  comportemental complet ou de Nerode, relation entre histoires induite par l'état atteint,
  lectures après un préfixe.
- **Repérage.** Recherche des termes « transport », « congruence », « Nerode »,
  « comportemental », « ancr », « compatible au suffixe », « lecture de chemin / terminale /
  intégrale », « préfixe », « segment », « regraine », `\mathcal H_0`, `\Phi_{\mathcal H}`, `\sim_`,
  `\equiv` et des labels de G, suivie d'une lecture de chaque site.
- **Questions posées à chaque site.**
  1. Le texte **infère-t-il** une équivalence après un préfixe à partir d'une équivalence avant
     le préfixe ? C'est le transport de l'équivalence, ou Nerode.
  2. Le texte **lit-il seulement** des réponses depuis une réalisation transformée,
     `𝓡_{Φ_{𝓗₀}X}(𝓗)` ? Une telle lecture est par construction la lecture ancrée sur la coupe
     `(𝓗₀, 𝓗)` d'une lecture compatible au suffixe (`anchoredResponse_eq_of_suffixCompatible`), et
     ne transporte aucune équivalence.

**Les trois types de lecture.**
- **T** : lecture terminale.
- **A** : lecture de sonde ancrée, c'est-à-dire une lecture de chemin portant sur la sonde lancée
  depuis l'état atteint.
- **I** : lecture intégrale, c'est-à-dire une lecture de chemin portant sur l'histoire entière.

## Résultats

### Tome III (`IWS_PART_III.tex`)

| Site | Résultat ou construction | Lecture | Domaine et ancrage | Conditions disponibles | Précision nécessaire |
|---|---|---|---|---|---|
| l. 296–345 (§ avant `t3-equivalence-declaree`) | Définition des lectures, et `𝓡_{𝓗₀}(𝔲) = 𝓡^𝔯_{Φ_{𝓗₀}(X₀)}(𝓗_𝔲)` | T ou chemin, non spécifiée | Réponse de la sonde lue depuis `Φ_{𝓗₀}(X₀)`, donc ancrée par construction | Aucune requise, ce n'est pas une inférence | Aucune pour S1. Le raccord au triplet relève de R-G0-23, inchangé |
| l. 396–426 (`t3-equivalence-declaree`) | Renvoi : « transport de l'équivalence par préfixe […] Annexe G » | Quelconque | — | — | **Rédactionnelle, facultative.** Le renvoi peut préciser « ordinaire pour une lecture terminale, ancrée pour une lecture de chemin » une fois la correction S1 arbitrée |
| l. 436–470, 505–515 (`t3-contenu-survivant`) | Relation `𝓗₁ ≡ 𝓗₂ :⇔ Φ_{𝓗₁}(X₀) ∼_{𝔅,𝔯} Φ_{𝓗₂}(X₀)` à `X₀` fixé | Quelconque | Équivalence ordinaire entre réalisations transformées | Aucune propriété de congruence n'est affirmée | **Aucune**, en l'état. Vigilance : la stabilité à droite `𝓗₁ ≡ 𝓗₂ ⇒ 𝓗₁𝓗 ≡ 𝓗₂𝓗` n'est pas énoncée. Elle exigerait Nerode : vraie pour T, et pour A seulement avec l'équivalence ancrée |
| l. 478–486 | « Une distinction perdue pour une lecture terminale peut subsister pour une lecture de chemin » | T ou chemin | — | Monotonie (`prop:G-monotonie-observabilite`) | Aucune, non concerné |
| l. 850–905 (`t3-…` conditionnalité) | Comparaison de `Φ_e(X₁)` et `Φ_e(X₂)` | Non spécifiée | Comparaison directe | — | Aucune, il n'y a pas d'inférence d'équivalence |
| l. 1000–1030 (`t3-meme-episode-change-issue`) | Critère `eq:t3-episode-change-issue` | **T** (« lecture terminale retenue ») | Réponses directes `𝓡_{X_i}(𝓛)` et `𝓡_{X_i}(e·𝓛)` | — | Aucune. Le critère *exhibe* une séparation et ne transporte rien |
| l. 1060–1090 (amorce) | Amorce silencieuse puis révélée | **T** | Réponses directes `𝓡(ε)` et `𝓡(C·𝓛)` | `ε` doit être admissible dans la classe lue (implicite) | Aucune pour S1 |
| l. 1466–1500 | `Acc_{𝔅,𝔯}(X_{𝓗₀})` | Quelconque | Réponses lues depuis `Φ_{𝓗₀}(X₀)` (ancrage par construction) | — | Aucune |
| l. 1600–1645 (branches témoins) | `∀ 𝓗 ∈ 𝔅, 𝓡_{X_{𝓗₀}}(𝓗) = 𝓡_{X_{témoin}}(𝓗)` | Quelconque | Réponses lues depuis les réalisations transformées | — | Aucune. Comparaison directe sur `𝔅`, sans transport |
| l. 1840–1856 | Seuil déplacé `𝔲*_{𝓗₀}` | Famille de sondes | Lecture depuis la réalisation transformée | — | Aucune pour S1. Le typage du seuil relève de R-G0-23 |
| l. 2195–2230, 2295–2320 (géométrie de réponse) | Géométries de `Φ_{𝓗₁}X₀` et `Φ_{𝓗₂}X₀` | Famille de sondes | Comparaison directe | — | Aucune |

**Conclusion pour le Tome III.**
- Aucun site examiné n'infère une équivalence après préfixe à partir d'une équivalence avant
  préfixe, et aucun n'invoque `prop:G-congruence-nerode`.
- Toutes les réponses « après une histoire » sont lues depuis la réalisation transformée. C'est
  exactement la lecture ancrée d'une lecture compatible au suffixe, qui ne dépend d'aucune
  équivalence.
- L'affirmation du paragraphe « Portée » de G (« cette restriction ne touche ni les lectures
  terminales ni les lectures de sonde employées dans le Tome III ») est donc **confirmée a
  posteriori pour les sites listés**, et seulement pour eux. Elle concerne d'ailleurs
  l'échec de l'identité de transport (cas intégral, CE1), et non S1.
- S1 n'atteint le Tome III qu'au travers du renvoi de la l. 424, et seulement de façon
  facultative.

### Annexes H à L

| Site | Résultat ou construction | Lecture | Domaine et ancrage | Conditions disponibles | Précision nécessaire |
|---|---|---|---|---|---|
| H, l. 18–21 | Cadre : classe minimale, « aucune stabilité par continuation n'est utilisée », résolution « compatible avec la sonde au sens de G » | T ou A | Sonde lancée après regraine | Classe minimale déclarée | Aucune |
| H, `annexe-H` théorème de réduction (l. 195–215) et l. 276–278 | `𝓡_X^𝔯(𝓟) = 𝒬_{𝓟,𝔯}(𝐬_r)` ; « la carte nue suffit à prédire toute expérience préfixée » | T ou A | `X` est l'état au moment de la regraine. L'expérience préfixée est lue sur la coupe (préfixe `𝓐`, sonde `𝓟`), donc **ancrée** | Identité de transport (compatibilité au suffixe), et non transport d'équivalence | Aucune pour S1 |
| H, l. 280–296 ; I, l. 285–300 | Lecture binaire d'appropriation, ensemble `A_{𝓟,𝔯}` | **T** si l'attracteur de référence est fixé | Section éteinte après regraine canonique | Le régime d'extinction exacte et la regraine canonique placent la référence au repos, **implicitement** | **Rédactionnelle recommandée.** Expliciter que l'attracteur de référence du verdict est fixé, le repos, pour justifier le caractère terminal. Condition préservée, cf. R-G0-23 |
| H, l. 773–777 (« Lectures historiques intégrales ») | Le résultat porte sur la sonde après regraine, ou une lecture terminale compatible | I écartée explicitement | Ancrage explicite | — | Aucune. Le texte est conforme à l'arbitrage S1 |
| I, l. 108–121 (`annexe-I-lecture`) | « Pour une lecture de chemin, on suppose la compatibilité à la segmentation et au suffixe » | T ou A | `𝓡_X(𝓟) = ω(Exec_𝓟(X))` depuis l'état regrainé | Compatibilité au suffixe supposée | Aucune |
| I, l. 486–490 | « son transport à une histoire concaténée requiert la compatibilité au suffixe » | I discutée | Il s'agit de l'**identité** de transport | Compatibilité au suffixe | **Rédactionnelle recommandée.** « transport » désigne ici l'identité `eq:annexe-G-identite-transport`. Comparer des histoires complètes par l'équivalence ordinaire sur les mots concaténés exigerait l'équivalence ancrée (S1) |
| J, l. 448–452 | Même paragraphe que I | I discutée | Identité de transport | Idem | Même précision que I, recommandée |
| J, l. 462–470 | Chaîne « G : segmentation et transport ⇒ H–I ⇒ … » | T ou A | Identité de transport | — | Aucune, sinon la même précision terminologique |
| K, proposition (l. 168–190) | `(Ψ, 𝒢_pl) ∼_{𝔅,𝔯} (Ψ ⊕ γ, 𝒢_fig)` pour toute classe et toute résolution | Quelconque | Égalité des réponses par identité des exécutions | Pas de transport ni de Nerode | Aucune pour S1. R-G0-17 reste distinct et inchangé |
| L, l. 36–50, 151, 315 | Définitions, profondeur (« ne requiert ni concaténation… »), monotonie | Quelconque | — | Classe minimale | Aucune |
| **L, l. 404–406** | « [le quotient d'observation] coïncide avec le quotient de Nerode lorsque le budget est complet » | Quelconque (non restreinte) | Équivalence **ordinaire** sur `𝔐` | La congruence n'est établie que pour T | **Précision rédactionnelle nécessaire, sans portée mathématique.** Avec le vocabulaire validé, le quotient ordinaire sur `𝔐` est le *quotient d'observation complet*. Il n'est le *quotient comportemental complet* (de Nerode) que si son équivalence est une congruence, ce qui est toujours vrai en lecture terminale. L'affirmation de minimalité ensembliste qui suit reste exacte |

## Synthèse

| Catégorie | Sites |
|---|---|
| Inférence par transport de l'équivalence ou par Nerode | **aucun** |
| Lecture ancrée par construction, identité de transport seulement | III l. 296–345, 1466–1500, 1600–1645, 1840–1856 ; H théorème de réduction ; I l. 108–121 ; J l. 462–470 |
| Lecture terminale explicite | III l. 1000–1090 ; H et I, verdict binaire d'appropriation (référence fixée implicite) |
| Lecture intégrale explicitement écartée ou encadrée | H l. 773–777 ; I l. 486–490 ; J l. 448–452 |
| Précision **nécessaire** | L l. 404–406 (vocabulaire « quotient de Nerode ») |
| Précisions **recommandées** | I l. 486–490 et J l. 448–452 (« transport » = identité) ; H et I (référence fixée du verdict d'appropriation) |
| Précision **facultative** | III l. 424 (renvoi) |

**Aucune nouvelle difficulté mathématique.** L'audit ne révèle aucune difficulté au-delà de S1.
Aucun nouvel arbitrage scientifique n'est requis. Les précisions relevées sont rédactionnelles
et sont reportées dans `S1_proposition_correction.md` (§ 4).

## Décisions de validation

- Conclusions validées ; la confirmation du paragraphe « Portée » est limitée aux sites audités.
- Annexe L, l. 404–406 : correction nécessaire retenue.
- Annexes I et J : précision sur l'identité de transport retenue.
- Annexes H et I : explicitation de l'attracteur de référence retenue, **après vérification**
  qu'il est fixé par le protocole.
- Tome III, l. 424 : conservé tel quel.
- Aucune application au manuscrit à ce stade.
