# Annexe G — Rapport G6 : monotonie bidimensionnelle (`IWS/AnnexG/Monotonicity.lean`)

Statut : **validé** (G6 commité sur `annexe-g/formalisation`). Voir § 11 pour les précisions
de validation.

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (`6ec4905`),
section `annexe-histoires-monotonie`, `prop:G-monotonie-observabilite`. Dossier :
`G0_conception.md`, § 5 (G6).

## 1. Fichiers

| Fichier | Nature |
|---|---|
| `IWS/AnnexG/Monotonicity.lean` | Nouveau. Importe `Equivalence` (G3) et `Readouts` (G2, pour `Refines`) |
| `IWS.lean` | Ajout d'un import |
| `docs/AnnexG/G6_rapport.md` | Ce rapport |

G1 à G5 ne sont pas modifiés, et aucun manuscrit n'est modifié.

**Imports.** Le module n'importe ni `PrefixTransport` (G4) ni `Nerode` (G5). L'import de `Readouts`
ne sert qu'à `Refines` (O3), une définition de la couche réponse placée en G2, conformément au
dossier (« G6 dépend de G2 (raffinement), G3 »). Aucun énoncé de G6 n'utilise `Φ`, `histMap`,
`Exec` ni une lecture : la couche réponse reste indépendante de la dynamique **dans les
hypothèses**. Seule la dépendance de fichiers subsiste, puisque `Readouts` importe
`Executions`.

## 2. Signatures exactes et hypothèses

Les types `R₁ : 𝔛 → FreeMonoid E → 𝒴₁` et `R₂ : 𝔛 → FreeMonoid E → 𝒴₂` ont des **codomaines
distincts**.

| Déclaration | Énoncé | Hypothèses |
|---|---|---|
| `obsEquiv_mono_budget h𝔅 h` | `ObsEquiv R 𝔅₂ X Y → ObsEquiv R 𝔅₁ X Y` | `h𝔅 : 𝔅₁ ⊆ 𝔅₂` |
| `obsEquiv_mono_refines hρ h` | `ObsEquiv R₂ 𝔅 X Y → ObsEquiv R₁ 𝔅 X Y` | `hρ : Refines R₁ R₂` |
| `obsEquiv_mono h𝔅 hρ h` | `ObsEquiv R₂ 𝔅₂ X Y → ObsEquiv R₁ 𝔅₁ X Y` | `h𝔅`, `hρ` |
| `obsSetoid_le_iff` | `obsSetoid R₂ 𝔅₂ ≤ obsSetoid R₁ 𝔅₁ ↔ ∀ X Y, ObsEquiv R₂ 𝔅₂ X Y → ObsEquiv R₁ 𝔅₁ X Y` | aucune |
| `obsSetoid_mono_budget h𝔅` | `obsSetoid R 𝔅₂ ≤ obsSetoid R 𝔅₁` | `h𝔅` |
| `obsSetoid_mono_refines hρ` | `obsSetoid R₂ 𝔅 ≤ obsSetoid R₁ 𝔅` | `hρ` |
| `obsSetoid_mono h𝔅 hρ` | `obsSetoid R₂ 𝔅₂ ≤ obsSetoid R₁ 𝔅₁` | `h𝔅`, `hρ` |

**Hypothèses non requises.**
- Aucune fermeture des classes (préfixes, continuation), et aucune non-vacuité.
- Aucune hypothèse sur `𝔛` ni sur `E`.
- `Refines` ne demande que l'**existence** d'une projection `π : 𝒴₂ → 𝒴₁`. Elle n'est supposée ni
  injective, ni surjective, ni unique.
- Ni l'antisymétrie du raffinement ni la cohérence O4 ne sont requises.

## 3. Sens de l'ordre sur les setoïdes (vérifié)

- **Convention de Mathlib.** `s ≤ t` signifie `∀ X Y, s X Y → t X Y` (`Setoid.le_def`) : la
  relation la plus **fine** est la plus **petite**.
- **Application.** L'enrichissement observationnel (budget plus grand, lecture plus fine) produit
  `obsSetoid R₂ 𝔅₂`, relation plus fine. Elle est **incluse** dans la relation plus grossière
  `obsSetoid R₁ 𝔅₁`, d'où `obsSetoid R₂ 𝔅₂ ≤ obsSetoid R₁ 𝔅₁`.
- **Vérification.** `obsSetoid_le_iff` rend cette lecture explicite et prouvée, sans appel
  implicite à la convention de Mathlib.

## 4. Correspondance avec `prop:G-monotonie-observabilite`

| Élément du manuscrit | Déclaration | Statut |
|---|---|---|
| « On ordonne les budgets par inclusion » ; `𝔯₁ ⪯ 𝔯₂` lorsque (O3) | `𝔅₁ ⊆ 𝔅₂`, `Refines R₁ R₂` | Conforme. `⪯` est au niveau des réponses (P3) |
| `eq:annexe-G-monotonie` : `∼_{𝔅₂,𝔯₂} ⊆ ∼_{𝔅₁,𝔯₁}` | `obsEquiv_mono`, `obsSetoid_mono` | **Historique, exact** |
| Cas particulier `𝔅₁ ⊆ 𝔅₂ ⇒ ∼_{𝔅₂,𝔯} ⊆ ∼_{𝔅₁,𝔯}` | `obsEquiv_mono_budget`, `obsSetoid_mono_budget` | **Historique, exact** |
| Cas particulier `𝔯₁ ⪯ 𝔯₂ ⇒ ∼_{𝔅,𝔯₂} ⊆ ∼_{𝔅,𝔯₁}` | `obsEquiv_mono_refines`, `obsSetoid_mono_refines` | **Historique, exact** |
| Démonstration : inclusion des budgets, puis application de `π₂₁` | preuves de `obsEquiv_mono_budget` et `obsEquiv_mono_refines` | Conforme |
| « peut scinder des classes […] mais ne peut pas en fusionner » | inclusion `≤`, non stricte | Conforme. Aucune scission n'est garantie |

## 5. Ce qui n'est pas affirmé

- **Monotonie non stricte.** L'inclusion peut être une égalité. Aucun énoncé ne garantit une
  scission effective. G3 (`obsEquiv_relative`) montre seulement qu'une scission est possible.
- **Aucune compensation.** Les deux hypothèses (`h𝔅`, `hρ`) sont requises séparément. Rien n'est
  affirmé lorsqu'on enrichit le budget en appauvrissant la résolution, ou inversement.
- **Pas d'extension aux équivalences ancrées (G4).** Une telle extension demanderait de
  raffiner des lectures ancrées `ωfin`, et n'a pas fait l'objet d'un arbitrage.
- **Pas de quotients.** Aucune projection entre quotients (`quotProj`) ni système inverse :
  c'est G7.

## 6. Écarts avec le dossier de conception

1. **Signature centrale.** `obsSetoid_mono` (dossier, § 5) est reprise à l'identique.
2. **Ajouts.**
   - Les deux cas particuliers, au niveau des relations et des setoïdes, explicitement énoncés
     dans le manuscrit.
   - La forme relationnelle `obsEquiv_mono`.
   - `obsSetoid_le_iff`, qui vérifie le sens de l'ordre.
3. **Nommage.** `obsEquiv_mono_refines` et `obsSetoid_mono_refines` portent le nom de l'hypothèse
   `Refines` (O3), et non celui de la résolution.

## 7. Compilation

- `lake env lean IWS/AnnexG/Monotonicity.lean` : 0 erreur, 0 avertissement.
- `lake build` complet : succès, 6664 tâches. Les avertissements affichés sont tous antérieurs et
  hors de G.
- Aucun `sorry`, `admit` ni `axiom` dans `IWS/AnnexG/`.

## 8. Audit des axiomes (`#print axioms`, 7 déclarations)

| Dépendances | Nombre | Déclarations |
|---|---|---|
| aucune | 3 | `obsEquiv_mono_budget`, `obsEquiv_mono_refines`, `obsEquiv_mono` |
| `[propext, Quot.sound]` | 4 | `obsSetoid_le_iff`, `obsSetoid_mono_budget`, `obsSetoid_mono_refines`, `obsSetoid_mono` |

Aucune dépendance à `Classical.choice` ni à `sorryAx`.

## 9. Difficultés

- **Mathématiques.** Aucune.
- **Techniques.** Aucune. L'emplacement de `Refines` dans `Readouts` (G2) impose une dépendance de
  fichiers vers la couche dynamique, sans aucune hypothèse dynamique (voir § 1). Déplacer
  `Refines` modifierait un module validé : ce n'est pas fait.

## 10. Prochain objectif

Après validation : commit de G6, puis G7 (`InverseSystem.lean`) :
- niveaux d'observation (familles déclarées de budgets et de résolutions), préordre ;
- projections entre quotients ;
- limite projective par familles cohérentes ;
- application canonique `toLimit` et son noyau.

## 11. Précisions de validation

- **Validé.** Les sept déclarations, le sens explicite de l'ordre (`obsSetoid_le_iff`), les
  hypothèses minimales et le caractère non strict de la monotonie. `prop:G-monotonie-observabilite`
  et ses deux cas particuliers sont certifiés exactement.
- **Dépendance technique et dépendance logique.**
  - *Technique (modules).* `Monotonicity` importe `Readouts`, qui importe `Executions` : G6
    dépend donc **indirectement** d'`Executions.lean`.
  - *Logique (théorèmes).* Aucun résultat de G6 ne requiert d'hypothèse dynamique : aucun
    énoncé ne mentionne `Φ`, `histMap`, `ExecModel`, `SplitExec` ni une lecture.
  - `Refines` est maintenu dans `Readouts.lean`. Les modules validés ne sont pas refactorisés.
