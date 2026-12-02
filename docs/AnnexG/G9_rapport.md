# Annexe G — Rapport G9 : résumés suffisants (`IWS/AnnexG/Summaries.lean`)

Statut : **validé** (G9 commité sur `annexe-g/formalisation`). Voir § 12.

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (`6ec4905`),
section `annexe-histoires-consequences` (l. 774–795), `eq:annexe-G-resume-suffisant`. Voir aussi
l'encadré « Principe de relativité observationnelle » (l. 32–36) et la conclusion (l. 965–966).
Dossier : `G0_conception.md`, § 5 (G9).

## 1. Fichiers

| Fichier | Nature |
|---|---|
| `IWS/AnnexG/Summaries.lean` | Nouveau : 19 déclarations. Importe uniquement `Monotonicity` (G6) |
| `IWS.lean` | Ajout d'un import |
| `docs/AnnexG/G9_rapport.md` | Ce rapport |

**Couche réponse.** Aucun énoncé n'utilise `Φ`, `Exec` ni une lecture. Seuls interviennent
`Z : 𝔛 → 𝒵`, `R : 𝔛 → 𝔐 → 𝒴` et des classes. La dépendance technique indirecte vers
`Executions` est la même qu'en G6.

## 2. Définition

```lean
def IsSufficientSummary (Z : 𝔛 → 𝒵) (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) : Prop :=
  ∀ X Y, Z X = Z Y → ObsEquiv R 𝔅 X Y
```

Le codomaine `𝒵` est un type quelconque, sans structure. La dépendance en `(𝔅, 𝔯)` est explicite
dans la signature : un résumé n'est jamais suffisant « absolument ».

## 3. Signatures et hypothèses

| Déclaration | Énoncé | Hypothèses |
|---|---|---|
| `isSufficientSummary_iff_ker_le` | `IsSufficientSummary Z R 𝔅 ↔ Setoid.ker Z ≤ obsSetoid R 𝔅` | aucune |
| `isSufficientSummary_obsMk` | `IsSufficientSummary (obsMk R 𝔅) R 𝔅` | aucune |
| `isSufficientSummary_globalResponse` | `IsSufficientSummary (globalResponse R 𝔅) R 𝔅` | aucune |
| `isSufficientSummary_id` | `IsSufficientSummary id R 𝔅` | aucune |
| `isSufficientSummary_empty` | `IsSufficientSummary Z R ∅` | aucune |
| `IsSufficientSummary.of_comp` | `IsSufficientSummary (g ∘ Z') R 𝔅 → IsSufficientSummary Z' R 𝔅` | aucune sur `g` |
| `IsSufficientSummary.mono_budget` | suffisant pour `𝔅₂` ⇒ suffisant pour `𝔅₁` | `𝔅₁ ⊆ 𝔅₂` |
| `IsSufficientSummary.mono_refines` | suffisant pour `R₂` ⇒ suffisant pour `R₁` | `Refines R₁ R₂` |
| `IsSufficientSummary.mono` | suffisant pour `(𝔅₂, R₂)` ⇒ suffisant pour `(𝔅₁, R₁)` | les deux |
| `summaryKerFactor h` | `Quotient (Setoid.ker Z) → ObsQuotient R 𝔅`, `[X]_Z ↦ [X]` | `h` : suffisance |
| `summaryKerFactor_mk` | `summaryKerFactor h ⟦X⟧ = obsMk R 𝔅 X` | `h` |
| `summaryFactor h` | `Set.range Z → ObsQuotient R 𝔅` | `h` |
| `summaryFactor_spec` | `summaryFactor h ⟨Z X, X, rfl⟩ = obsMk R 𝔅 X` | `h` |
| `summaryFactor_unique` | deux factorisations par l'image coïncident | aucune |
| `isSufficientSummary_iff_exists_factor` | `IsSufficientSummary Z R 𝔅 ↔ ∃ f : Set.range Z → ObsQuotient R 𝔅, ∀ X, f ⟨Z X, X, rfl⟩ = obsMk R 𝔅 X` | aucune |
| `exists_sufficient_not_converse` | `∃ Z R 𝔅 X Y, suffisant ∧ X ∼ Y ∧ Z X ≠ Z Y` | exemple |
| `exists_sufficient_not_mono_budget` | `∃ Z R 𝔅₁ 𝔅₂, 𝔅₁ ⊆ 𝔅₂ ∧ suffisant pour 𝔅₁ ∧ ¬ suffisant pour 𝔅₂` | exemple |
| `exists_sufficient_not_mono_refines` | `∃ Z R₁ R₂ 𝔅, Refines R₁ R₂ ∧ suffisant pour R₁ ∧ ¬ suffisant pour R₂` | exemple |

**Hypothèses non requises.**
- `Z` n'est supposé ni injectif, ni surjectif, ni minimal, ni unique.
- La réciproque `X ∼ Y → Z X = Z Y` n'est pas supposée : `exists_sufficient_not_converse` montre
  qu'elle peut échouer.
- Aucune structure sur `𝒵`, et aucune hypothèse sur `𝔅` (le budget vide est admis).

## 4. Factorisation : image et codomaine

Deux formes, distinctes :

1. **`summaryKerFactor` (par le noyau de `Z`).** Elle est construite par `Quot.factor`, à partir
   de la seule inclusion des noyaux, sans choix.
2. **`summaryFactor` (par l'image `Set.range Z`).** C'est la forme du dossier. Elle compose la
   précédente avec la réciproque de `Setoid.quotientKerEquivRange Z`. Cette bijection est la même
   que celle utilisée par `obsQuotientEquivRange` en G3 ; elle choisit un antécédent, d'où
   `Classical.choice`.

**Codomaine entier.** Aucune extension à `𝒵` entier n'est construite ni supposée.
- Une telle extension demanderait de choisir des valeurs hors de l'image, donc au moins que le
  quotient soit non vide pour les points hors de l'image, ou que `Z` soit surjectif.
- Ces hypothèses ne sont pas posées.
- La caractérisation `isSufficientSummary_iff_exists_factor` porte sur l'image seulement.

**Unicité.** `summaryFactor_unique` montre que la factorisation par l'image est unique. Elle est
donc naturelle : elle n'est pas un choix parmi d'autres.

## 5. Correspondance avec l'annexe G

| Élément du manuscrit | Déclaration | Statut |
|---|---|---|
| `eq:annexe-G-resume-suffisant` : `Z(X) = Z(Y) ⇒ X ∼_{𝔅,𝔯} Y` | `IsSufficientSummary` | **Historique, exact** |
| « Elle ne vaut pas automatiquement après enrichissement du budget ou de la résolution » | `exists_sufficient_not_mono_budget`, `exists_sufficient_not_mono_refines` | Contre-exemples certifiés (« pas automatiquement ») |
| « un résumé suffisant à un niveau fin reste suffisant après projection vers un niveau moins exigeant » | `IsSufficientSummary.mono`, `.mono_budget`, `.mono_refines` | **Historique, exact**, déduit de `prop:G-monotonie-observabilite` (G6) |
| « Aucun résumé suffisant n'est attaché à un système isolément » ; « pour un couple `(𝔅, 𝔯)` déclaré » | paramètres `R`, `𝔅` de `IsSufficientSummary` | Conforme |
| — | `isSufficientSummary_iff_ker_le`, factorisations, unicité, exemples élémentaires | **Enrichissements** (dossier § 5 ; `summaryKerFactor`, `summaryFactor_unique` et les exemples élémentaires en plus) |

**Notation.** L'indexation `Z_{𝔅,𝔯}` du manuscrit est un nom. La formalisation porte `(𝔅, 𝔯)`
comme paramètres du **prédicat**, et non comme indice de `Z`. Ainsi, un même `Z` peut être
comparé à plusieurs niveaux, ce qu'exige la remarque sur le sens grossier.

## 6. Écarts avec le dossier de conception

1. **Signature de `.mono`.** Elle est reprise. La suffisance est en premier argument, ce qui permet
   la notation pointée, et les deux cas particuliers sont ajoutés.
2. **Factorisation.** `summaryFactor` et `summaryFactor_spec` sont repris à l'identique.
   `summaryKerFactor` est ajouté, comme version sans choix.
3. **Ajouts.**
   - `isSufficientSummary_iff_ker_le`, `summaryFactor_unique`, les exemples élémentaires
     (`obsMk`, `globalResponse`, `id`, budget vide) et `of_comp`.
   - Trois contre-exemples de portée.

## 7. Ce qui n'est pas affirmé

- Ni réciproque, ni minimalité, ni unicité du résumé.
- Aucune conservation de la suffisance par enrichissement.
- Aucune extension de la factorisation au codomaine entier.
- Aucune notion statistique ou probabiliste de suffisance.
- Aucune identification des résumés suffisants à des objets du volume II (contenu survivant, état
  lent, etc.) : la conclusion de l'annexe les annonce, sans résultat explicite.

## 8. Compilation

- `lake env lean IWS/AnnexG/Summaries.lean` : 0 erreur, 0 avertissement.
- `lake build` complet : succès, 6670 tâches.
- Aucun `sorry`, `admit` ni `axiom` dans `IWS/AnnexG/`. La seule occurrence du mot « axiomatique »
  est dans une docstring.

## 9. Audit des axiomes (`#print axioms`, 19 déclarations)

| Dépendances | Nombre | Déclarations |
|---|---|---|
| aucune | 8 | `IsSufficientSummary`, `isSufficientSummary_id`, `isSufficientSummary_empty`, `IsSufficientSummary.of_comp`, `.mono_budget`, `.mono_refines`, `.mono`, `exists_sufficient_not_converse` |
| `[Quot.sound]` | 2 | `isSufficientSummary_globalResponse`, `summaryFactor_unique` |
| `[propext, Quot.sound]` | 6 | `isSufficientSummary_iff_ker_le`, `isSufficientSummary_obsMk`, `summaryKerFactor`, `summaryKerFactor_mk`, `exists_sufficient_not_mono_budget`, `exists_sufficient_not_mono_refines` |
| `[propext, Classical.choice, Quot.sound]` | 3 | `summaryFactor`, `summaryFactor_spec`, `isSufficientSummary_iff_exists_factor` |

Aucune dépendance à `sorryAx`.

**Provenance de `Classical.choice`.** Dans l'implémentation actuelle, elle provient de
`Setoid.quotientKerEquivRange` (Mathlib), utilisée pour la factorisation par l'image. Le sens
direct de `isSufficientSummary_iff_exists_factor` en hérite par `summaryFactor`. La factorisation
par le noyau, la monotonie et la caractérisation par le noyau n'en dépendent pas. Son
indispensabilité logique n'est pas affirmée.

## 10. Difficultés

- **Mathématiques.** Aucune.
- **Techniques.** Aucune.

## 11. Prochain objectif

La consigne écrit « ne pas engager **G11a** avant validation de G9 ». Le plan certifié prévoyait,
après G9 :
- la clôture du cadre abstrait : build complet, section « Annexe G » de
  `audits/AuditAxioms-lean-4.36.0.txt`, tableau de correspondance du README, fusion sur accord,
  tag `annex-g-abstract-certified-v4.36.0` ;
- puis **G10a**, après une étude de faisabilité, G10b étant reporté.

Il faut confirmer si « G11a » désigne G10a ou une autre étape. Aucune de ces étapes n'est engagée.

## 12. Précisions de validation

- **Validé.**
  - Les 19 déclarations.
  - Le choix de faire du niveau observationnel un **paramètre du prédicat** de suffisance, plutôt
    qu'un indice constitutif du résumé.
  - La distinction entre l'image du résumé et son codomaine entier.
  - Les dépendances à `Classical.choice` et leur provenance.
- **Aucun enrichissement supplémentaire n'est demandé.**
- **Numérotation (clarifiée).**
  - G1 à G9 : formalisation abstraite.
  - **G11a** : certification abstraite indépendante.
  - G10a : étude de faisabilité, puis instanciation scalaire conditionnelle.
  - G11b : certification concrète éventuelle.
  - G10b est reportée à un programme indépendant.
