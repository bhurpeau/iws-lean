# Annexe G — Rapport G2 : exécutions et lectures

Statut : **validé** (message « Validation de G2 et ouverture de G3 »), après les vérifications
de portée du § 13.

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (`6ec4905`),
section `annexe-histoires-observation`. Dossier de conception : `G0_conception.md`, § 2 (G2), § 3,
§ 4.1–4.2 et § 6.

## 1. Fichiers

| Fichier | Nature |
|---|---|
| `IWS/AnnexG/Executions.lean` | Nouveau. Importe `IWS.AnnexG.Histories` seulement |
| `IWS/AnnexG/Readouts.lean` | Nouveau. Importe `Executions` et `Mathlib.Order.Defs.Unbundled` |
| `IWS.lean` | Ajout de deux imports |
| `docs/AnnexG/G2_rapport.md` | Ce rapport |

Ces modules n'ont aucune dépendance vers le noyau hybride, l'annexe C, l'annexe D ou
LeanForControl, ni vers des quotients. G1 n'est pas modifié.

## 2. Signatures implémentées (espace de noms `IWS.AnnexG`)

```lean
structure ExecModel (Φ : E → 𝔛 → 𝔛) (Ex : Type*) where
  Exec : FreeMonoid E → 𝔛 → Ex
  Compat : Ex → Ex → Prop
  concat : (E₀ E₁ : Ex) → Compat E₀ E₁ → Ex
  exec_compat : ∀ H₁ H₂ X, Compat (Exec H₁ X) (Exec H₂ (histMap Φ H₁ X))
  exec_mul : ∀ H₁ H₂ X,
    Exec (H₁ * H₂) X = concat (Exec H₁ X) (Exec H₂ (histMap Φ H₁ X)) (exec_compat H₁ H₂ X)

structure SplitExec (M : ExecModel Φ Ex) where
  init : Ex
  term : Ex
  compat : M.Compat init term
def ExecModel.split (M) (X : 𝔛) (H₀ H : FreeMonoid E) : SplitExec M :=
  ⟨M.Exec H₀ X, M.Exec H (histMap Φ H₀ X), M.exec_compat H₀ H X⟩

def terminalResponse (Φ) (τ : 𝔛 → 𝒴) (X) (H) : 𝒴 := τ (histMap Φ H X)
def pathResponse (M : ExecModel Φ Ex) (ω : Ex → 𝒴) (X) (H) : 𝒴 := ω (M.Exec H X)
def anchoredResponse (M) (ωfin : SplitExec M → 𝒴) (X) (H₀ H) : 𝒴 := ωfin (M.split X H₀ H)
def IsSuffixCompatible (M) (ω : Ex → 𝒴) (ωfin : SplitExec M → 𝒴) : Prop := ∀ s, ωfin s = ω s.term
def IsIntegralAnchoring (M) (ω) (ωfin) : Prop := ∀ s, ωfin s = ω (M.concat s.init s.term s.compat)
def suffixAnchoring (M) (ω) : SplitExec M → 𝒴 := fun s => ω s.term
def integralAnchoring (M) (ω) : SplitExec M → 𝒴 := fun s => ω (M.concat s.init s.term s.compat)
def Refines (R₁ : 𝔛 → FreeMonoid E → 𝒴₁) (R₂ : 𝔛 → FreeMonoid E → 𝒴₂) : Prop :=
  ∃ π : 𝒴₂ → 𝒴₁, ∀ X H, R₁ X H = π (R₂ X H)
def lengthModel (E 𝔛) : ExecModel (fun _ x => x) ℕ      -- modèle témoin
```

`ExecModel`, `SplitExec`, `split` et les trois réponses ont les signatures exactes du dossier.

## 3. Théorèmes démontrés (34 déclarations, dont 12 définitions ou structures)

**Exécutions** (`Executions.lean`). Les lemmes sur `concat` sont tous **dérivés** de `exec_mul` et
valent sur les segments réalisés seulement. Aucun n'est postulé sur `Ex`.
- `split_init` et `split_term` donnent les deux segments du découpage.
- `concat_split` : le découpage se recolle en `Exec_{𝓗₀·𝓗}(X)`.
- `concat_split_eq_of_mul_eq` : deux coupes d'un même mot ont la même exécution concaténée, qui
  ne détermine donc pas la coupe **en général** (voir § 13).
- `exec_eq_concat_one_left` et `exec_eq_concat_one_right` : absorption par `Exec_ε`, sur les
  segments réalisés et compatibles seulement.
- `concat_exec_assoc` : associativité, sous la forme des deux groupements de trois segments
  consécutifs.
- `exec_not_determined_by_histMap` : **l'exécution ne se déduit pas de la transformation
  terminale**. Dans `lengthModel`, `(e)` et `ε` ont la même transformation et des exécutions
  différentes.

**Lectures** (`Readouts.lean`).
- `isSuffixCompatible_suffixAnchoring` et `isIntegralAnchoring_integralAnchoring` : chaque
  ancrage satisfait sa condition.
- `IsSuffixCompatible.eq_suffixAnchoring` et `IsIntegralAnchoring.eq_integralAnchoring` : chaque
  condition détermine `ωfin` à partir de `ω`.
- `anchoredResponse_eq_of_integral` : sous ancrage intégral, la réponse ancrée sur `(𝓗₀, 𝓗)` est
  la réponse de chemin intégrale du mot `𝓗₀ · 𝓗`.
- `anchoredResponse_depends_on_cut` : **la lecture ancrée dépend de la coupe déclarée**. Les deux
  coupes `(ε, (e))` et `((e), ε)` du même mot reçoivent des lectures compatibles au suffixe
  différentes.

**Raffinement (O3).**
- `Refines.refl`, `Refines.trans`, et `refines_isPreorder`, qui en fait un préordre sur un type de
  réponses fixé.
- `not_antisymm_refines` : **contre-exemple à l'antisymétrie générale** du raffinement.
- Passage du raffinement des lectures à celui des réponses : `refines_terminal_of`,
  `refines_path_of`, `refines_anchored_of` (à préfixe fixé), `suffixAnchoring_comp`.

## 4. Hypothèses utilisées

- **`𝔛`, `E`, `Ex`, `𝒴`** : types quelconques. `Φ` est quelconque.
- **`Ex`** : aucune structure algébrique (ni monoïde, ni unité, ni associativité de `concat` en
  général). `concat` est partielle, puisqu'elle exige `Compat`. `Ex` ne porte aucune application
  vers `𝔛`.
- **`exec_compat` et `exec_mul`** : champs de structure, c'est-à-dire **obligations
  d'instanciation**. Aucun axiome n'est introduit.
- **`not_antisymm_refines`** suppose seulement `[Nonempty 𝔛]`.
- **Modèles témoins.** `exec_not_determined_by_histMap` et `anchoredResponse_depends_on_cut`
  prennent seulement un élément `e : E` (et `X : 𝔛`).

## 5. Garanties O1 à O4

| Condition | Statut | Garantie précise |
|---|---|---|
| O1 | Portée par le typage | `histMap`, `Exec`, `τ`, `ω`, `ωfin` sont des fonctions : chaque réponse est déterminée par `(X, 𝓗)` (ou `(X, 𝓗₀, 𝓗)`). Déterminisme **de chaque réalisation**, non identité des exécutions de deux réalisations ou présentations distinctes |
| O2 | Portée par le typage | `Φ` et `ExecModel` ne prennent aucune résolution en paramètre. Les lectures s'appliquent après coup à `Φ_𝓗(X)`, `Exec_𝓗(X)` ou au découpage, et ne peuvent pas modifier la dynamique |
| O2′ | **Obligation d'instanciation**, non portée | Aucun objet abstrait, faute de notion abstraite de régime terminal. À énoncer et démontrer pour chaque lecture terminale concrète (G10a). Aucun théorème de G ne l'utilise |
| O3 | Hypothèse explicite `Refines` | Existence d'une projection au niveau des réponses. Préordre non antisymétrique, `π` non unique. Lemmes de passage depuis `τ₁ = π ∘ τ₂`, `ω₁ = π ∘ ω₂` et `ωfin₁ = π ∘ ωfin₂` |
| O4 | **Non imposée** | `Refines` n'est pas une projection choisie, et aucune condition `π₃₁ = π₂₁ ∘ π₃₂` n'est requise |

## 6. Distinctions préservées

- **Histoire, transformation, exécution, lecture.** Il y a quatre objets distincts : un mot
  `FreeMonoid E`, `histMap Φ 𝓗 : 𝔛 → 𝔛`, `M.Exec 𝓗 X : Ex`, et `τ`, `ω` ou `ωfin`.
  `exec_not_determined_by_histMap` certifie que l'exécution n'est pas une fonction de la
  transformation.
- **Lectures terminale, de chemin intégrale et ancrée.** Ce sont trois définitions distinctes :
  la lecture terminale n'utilise pas `ExecModel`, et la lecture ancrée lit une `SplitExec`.
- **Coupe déclarée et découpe reconstructible.** `ωfin` lit la paire découpée. Le seul lien avec
  l'exécution concaténée est `concat_split`.
  - `concat_split_eq_of_mul_eq` montre que l'exécution concaténée ne détermine pas la coupe en
    général.
  - `anchoredResponse_depends_on_cut` montre que la lecture ancrée en dépend.
  - Aucune hypothèse de reconstructibilité n'est faite (précision P1).
- **Signalements documentaires.** COL-RESP-03, R-G0-23, COL-EQ-01 et R-G0-17 ne sont pas résolus.
  Ils sont rappelés dans la docstring de `Readouts.lean` : aucun objet ne représente le triplet,
  `𝓡_{𝓗₀}(𝔲)`, `T*`, `∼_N`, des domaines individuels, ni une identification de présentations.

## 7. Écarts avec le dossier de conception

Aucun écart sur les signatures prévues. Il y a seulement des compléments d'interface.

1. **`suffixAnchoring` et `integralAnchoring` sont ajoutées.** Ce sont les lectures ancrées
   canoniques d'une lecture de chemin. Elles servent de témoins pour les deux conditions, et les
   lemmes `eq_…` montrent que chaque condition détermine `ωfin`.
2. **Dérivés sur `concat`.** Le dossier annonçait l'associativité et l'absorption comme lemmes
   dérivés. Elles sont énoncées sur les segments réalisés, sans former `concat (concat a b) c`, ce
   qui éviterait de transporter des preuves de compatibilité.
3. **Trois lemmes témoins sont ajoutés** pour les distinctions demandées :
   `concat_split_eq_of_mul_eq`, `exec_not_determined_by_histMap` et
   `anchoredResponse_depends_on_cut`, avec le modèle `lengthModel`. Ce dernier est le modèle de CE1
   du prototype, réutilisé ici comme simple témoin. L'échec de l'identité de transport reste
   réservé à G4.
4. **Raffinement.** `refines_isPreorder` et `not_antisymm_refines` sont ajoutés, ainsi que
   `refines_anchored_of`.
5. **Non anticipé, comme demandé.**
   - L'identité de transport (`anchoredResponse_eq_of_suffixCompatible`), la stabilité sous
     préfixes successifs, `AnchoredEquiv` et `AnchoredEquivAll` sont reportées en G4.
   - Nerode est reporté en G5, et `globalResponse`, `ObsEquiv` et les quotients en G3.
   - Seul `anchoredResponse_eq_of_integral` lie une réponse ancrée à une réponse de chemin. C'est
     un simple corollaire de `concat_split`, qui ne transporte aucune équivalence.

## 8. Compilation

- `lake env lean` sur les deux fichiers : 0 erreur, 0 avertissement.
- `lake build IWS.AnnexG.Executions` : succès.
- `lake build` complet : succès, 6656 tâches. Les avertissements affichés sont tous antérieurs et
  hors de G.
- Aucun `sorry`, `admit` ni `axiom` dans `IWS/AnnexG/`.

## 9. Audit des axiomes (`#print axioms`, 34 déclarations)

| Dépendances | Nombre | Déclarations |
|---|---|---|
| aucune | 5 | `terminalResponse`, `Refines`, `Refines.refl`, `Refines.trans`, `refines_isPreorder` |
| `[propext]` | 1 | `refines_terminal_of` |
| `[propext, Quot.sound]` | 28 | toutes les autres |

Aucune dépendance à `Classical.choice`, aucun `sorryAx`, et aucun axiome hors de la liste
autorisée.

## 10. Correspondance avec l'annexe G harmonisée

| Passage | Déclarations |
|---|---|
| `Exec_𝓗(X)`, « supposé déterminé par `X` et `𝓗` » | `ExecModel.Exec` (O1) |
| `eq:annexe-G-concatenation-executions`, « segments compatibles » | `ExecModel.Compat`, `concat`, `exec_compat`, `exec_mul` |
| « suffixe terminal de l'exécution composée ; […] pas identique à l'exécution complète » | `split`, `split_term`, `concat_split` |
| Lecture terminale `τ_𝔯(Φ_𝓗(X))` | `terminalResponse` |
| Lecture de chemin `ω_𝔯(Exec_𝓗(X))` | `pathResponse` |
| `eq:annexe-G-compatibilite-suffixe` | `IsSuffixCompatible`, `suffixAnchoring`, `anchoredResponse` |
| « nombre total de Kairos de toute l'exécution composée » (lecture intégrale) | `IsIntegralAnchoring`, `integralAnchoring`, `anchoredResponse_eq_of_integral` |
| (O1), (O2) | typage (§ 5) |
| (O2′) | obligation d'instanciation (§ 5) |
| (O3) | `Refines`, `refines_terminal_of`, `refines_path_of`, `refines_anchored_of` |
| (O4) | non imposée (§ 5) |
| Résolution binaire terminale, « l'attracteur de référence étant fixé » | non formalisée (R-G0-23, G10a) |

## 11. Difficultés

- **Mathématiques.** Aucune nouvelle.
- **Techniques.** Aucune. L'associativité dérivée est énoncée sans emboîter de concaténations,
  pour éviter des transports de preuves de compatibilité.

## 12. Prochain objectif

Après validation : commit de G2 sur `annexe-g/formalisation`, puis G3 (`Equivalence.lean` :
`globalResponse`, `ObsEquiv`, `obsSetoid`, quotient d'observation).

## 13. Vérifications de portée (validation)

Les docstrings et ce rapport ont été vérifiés et précisés. Seules les docstrings ont changé :
aucune signature ni aucune preuve n'est modifiée, et le compte reste de 34 déclarations.

- **Absorption et associativité.** Elles sont limitées aux segments **réalisés et compatibles** :
  `Exec_ε(X)` voisin de `Exec_𝓗(X)`, `Exec_ε(Φ_𝓗(X))` voisin de `Exec_𝓗(X)`, et trois segments
  consécutifs réalisés. Les énoncés eux-mêmes ne portent que sur de tels segments.
- **Aucun élément neutre universel.** Aucun énoncé n'affirme que `Exec_ε(X)` est neutre pour un
  segment quelconque, ni qu'il est indépendant de `X`. Les docstrings le disent explicitement.
- **`concat_split_eq_of_mul_eq`.** Le lemme dit seulement que l'exécution concaténée ne dépend que
  du mot, donc ne détermine pas la coupe **en général**. Il n'affirme pas que toute concaténation
  détruit la coupe. La reconstructibilité reste possible dans certaines instanciations, par
  exemple si `Ex` enregistre les frontières d'épisode. Elle n'est ni postulée ni exclue.
- **O1 et O2.** Ce sont des garanties de la construction abstraite, et non des preuves
  d'existence, d'unicité ou de non-invasivité physique d'un modèle concret. Les docstrings de
  `Readouts.lean` et `Executions.lean` le précisent.
- **O2′.** Elle reste une obligation d'instanciation distincte de O1 et O2.
- **`not_antisymm_refines`.** C'est un contre-exemple à l'antisymétrie *générale*. Il n'exclut
  pas que deux réponses particulières qui se raffinent mutuellement soient égales.
