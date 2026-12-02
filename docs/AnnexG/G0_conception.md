# Annexe G — Dossier de conception G0 (phase Lean interne)

Statut : **proposition soumise à validation**, révision 2 actualisée (arbitrage S1 et validation
des résultats de conception S1 intégrés). Aucune implémentation définitive de G1 n'est engagée.

La révision 1 a été validée : architecture à deux couches, traitement des quatre signalements,
séparation des certifications abstraite et concrète.
Ce dossier ne modifie pas le manuscrit et ne rouvre pas le chantier d'harmonisation G0 (clos).

## 0. Référence et périmètre

- **Référence scientifique exclusive.** Annexe G harmonisée, dépôt IWS,
  `Volume_I/Annexes/IWS_ANNEXE_G.tex`, tag `iws-notations-v1.0`, commit
  `6ec49050040ff3d23cb7ca583a7059e736164cd2`. Le fichier y est identique à la copie de travail
  actuelle (vérification par `git diff iws-notations-v1.0`).
- **Renvois.** Ils se font par labels (`lem:G-transport-prefixe`, `prop:G-congruence-nerode`,
  `prop:G-monotonie-observabilite`, `prop:G-c-independance-quotient`, `eq:annexe-G-…`), jamais
  par numéros de ligne.
- **Notations.** Les notations sont celles du référentiel harmonisé : `𝔯` (`\IWSRes`),
  `𝒴_𝔯` (`\IWSObs`), `𝓡_X^𝔯(𝓗)` (`\IWSResp`), `𝓡^{𝔅,𝔯}` (`\IWSGlobResp`),
  `∼_{𝔅,𝔯}` (`\IWSEquiv`), `ℓ_{c,𝔅,𝔯}` (`\IWSSepDepth`).
- **Copie historique.** `tex/IWS_ANNEXE_G.tex` est conservée telle quelle comme référence
  historique, et n'est pas utilisée comme référence de formalisation.
- **Branche.** `annexe-g/formalisation`, créée depuis `main` (`ed3c5bd`).
- **Certifications antérieures.** Les certifications A, C et D sont préservées : aucun fichier
  existant n'est modifié, hors `IWS.lean` (imports), `README.md` et `audits/`.

## 1. Architecture des modules

Dossier `IWS/AnnexG/`, **sans aucune dépendance** vers `IWS.Core`, `IWS.AnnexC`,
`IWS.AnnexD` ni `LeanForControl`. Seul Mathlib est importé.

| Étape | Module | Contenu | Dépend de |
|---|---|---|---|
| G1 | `Histories.lean` | Monoïde libre, action à droite, `H₀⁻¹𝔅`, niveaux de clôture, budgets | Mathlib |
| G2 | `Executions.lean` | `ExecModel`, compatibilité, exécution découpée | G1 |
| G2 | `Readouts.lean` | Réponses terminales, de chemin, ancrées ; raffinement O3 | G1, G2 |
| G3 | `Equivalence.lean` | `globalResponse`, `ObsEquiv`, `obsSetoid`, quotient | G1 |
| G4 | `PrefixTransport.lean` | `lem:G-transport-prefixe` et contre-exemples | G1–G3 |
| G5 | `Nerode.lean` | `prop:G-congruence-nerode` et congruence relative à la classe | G4 |
| G6 | `Monotonicity.lean` | `prop:G-monotonie-observabilite` | G2 (raffinement), G3 |
| G7 | `InverseSystem.lean` | Projections, limite projective, application canonique | G6 |
| G8 | `SeparationDepth.lean` | `prop:G-c-independance-quotient`, `ℓ` dans `ℝ≥0∞` | G3, G6 |
| G9 | `Summaries.lean` | Résumés suffisants, factorisation | G3, G6 |

**Principe structurant : deux couches.**

- **Couche réponse.** G3 et G6 à G9 ne portent que sur une famille de réponses
  `R : 𝔛 → 𝔐 → 𝒴`. Ils n'utilisent ni `Φ` ni `Exec`, ce qui correspond au tableau de portée :
  classe minimale, seule l'égalité des réponses intervient.
- **Couche dynamique.** Seuls G4 et G5 utilisent `Φ`, `Exec` et la concaténation.

Chaque résultat porte ainsi exactement les hypothèses de sa ligne du tableau
`annexe-histoires-table-portee`.

## 2. Signatures envisagées pour G1 à G3

Les signatures ci-dessous ont été vérifiées par un prototype jetable, hors dépôt, compilé contre
Mathlib v4.36.0. Il ne contient aucun `sorry` sur les définitions.

### G1 — Histoires (`Histories.lean`)

```lean
variable {E 𝔛 : Type*}

/-- `Φ_𝓗` : action chronologique à droite, `Φ_{e₁⋯eₙ} = Φ_{eₙ} ∘ ⋯ ∘ Φ_{e₁}`. -/
def histMap (Φ : E → 𝔛 → 𝔛) (H : FreeMonoid E) (X : 𝔛) : 𝔛 :=
  H.toList.foldl (fun x e => Φ e x) X

theorem histMap_one (Φ) : histMap Φ 1 = id
theorem histMap_of (Φ) (e : E) : histMap Φ (FreeMonoid.of e) = Φ e
/-- `eq:annexe-G-composition` -/
theorem histMap_mul (Φ) (H₁ H₂ : FreeMonoid E) :
    histMap Φ (H₁ * H₂) = histMap Φ H₂ ∘ histMap Φ H₁

/-- `𝓗₀⁻¹𝔅` (`eq:annexe-G-quotient-gauche`) -/
def contClass (H₀ : FreeMonoid E) (𝔅 : Set (FreeMonoid E)) : Set (FreeMonoid E) :=
  {H | H₀ * H ∈ 𝔅}
theorem contClass_one : contClass 1 𝔅 = 𝔅
theorem contClass_mul : contClass (H₀ * H₁) 𝔅 = contClass H₁ (contClass H₀ 𝔅)
theorem contClass_univ : contClass H₀ Set.univ = Set.univ

def IsPrefixClosed (𝔅 : Set (FreeMonoid E)) : Prop := ∀ H₁ H₂, H₁ * H₂ ∈ 𝔅 → H₁ ∈ 𝔅
def IsContinuationClosed (𝔅 : Set (FreeMonoid E)) : Prop := ∀ H₀ ∈ 𝔅, ∀ H ∈ 𝔅, H₀ * H ∈ 𝔅
theorem isContinuationClosed_univ : IsContinuationClosed (Set.univ : Set (FreeMonoid E))
theorem subset_contClass (h : IsContinuationClosed 𝔅) (hH₀ : H₀ ∈ 𝔅) : 𝔅 ⊆ contClass H₀ 𝔅

/-- Budget, ensemble inférieur d'une complexité à valeurs dans un préordre `V`
(`eq:annexe-G-budget-vectoriel`, scalaire ou vectorielle). -/
def budget {V : Type*} [Preorder V] (c : FreeMonoid E → V) (b : V) : Set (FreeMonoid E) :=
  {H | c H ≤ b}
def IsPrefixMonotone {V} [Preorder V] (c : FreeMonoid E → V) : Prop := ∀ H₁ H₂, c H₁ ≤ c (H₁ * H₂)
theorem isPrefixClosed_budget (hc : IsPrefixMonotone c) (b) : IsPrefixClosed (budget c b)
```

Hypothèses et absences d'hypothèses :

- Une classe minimale est un simple `Set (FreeMonoid E)`. Aucune clôture n'est imposée, et
  l'appartenance de `1 = ε` n'est jamais requise.
- Une classe préfixe-fermée et non vide contient `ε`. C'est une conséquence, qui sera énoncée
  comme lemme et non postulée.
- Les **délais** et les **regraînes** sont des lettres de `E` comme les autres, avec leur
  propre `Φ_e`. Rien n'impose `Φ_d = id`, ni n'identifie un délai nul à `ε`.
- Le monoïde libre n'identifie pas les mots `d_s · d_t` et `d_{s+t}`. Une égalité de leurs effets
  serait une propriété de semi-groupe du modèle, à établir lors de l'instanciation.
- La décomposition `𝓔 = 𝓔_act ∪ 𝒟` n'est utilisée par aucun résultat de G. Aucun objet Lean ne
  la porte (pas d'abstraction sans besoin). Elle est documentée dans la docstring du module.

### G2 — Exécutions (`Executions.lean`)

```lean
/-- Modèle d'exécution au-dessus des transitions `Φ`. `Ex` est le type des segments
d'exécution ; aucune structure algébrique n'est postulée sur `Ex`. -/
structure ExecModel (Φ : E → 𝔛 → 𝔛) (Ex : Type*) where
  /-- `Exec_𝓗(X)` : exécution complète, déterminée par `X` et `𝓗` (O1). -/
  Exec : FreeMonoid E → 𝔛 → Ex
  /-- Compatibilité de deux segments consécutifs (raccord chronologique). -/
  Compat : Ex → Ex → Prop
  /-- `⌢` : concaténation chronologique, définie seulement sur les paires compatibles. -/
  concat : (E₀ E₁ : Ex) → Compat E₀ E₁ → Ex
  /-- Les segments réalisés successifs sont compatibles. -/
  exec_compat : ∀ H₁ H₂ X, Compat (Exec H₁ X) (Exec H₂ (histMap Φ H₁ X))
  /-- `eq:annexe-G-concatenation-executions` -/
  exec_mul : ∀ H₁ H₂ X,
    Exec (H₁ * H₂) X = concat (Exec H₁ X) (Exec H₂ (histMap Φ H₁ X)) (exec_compat H₁ H₂ X)

/-- Exécution découpée de `𝓗₀ · 𝓗` en `𝓗₀` : paire de segments compatibles. -/
structure SplitExec (M : ExecModel Φ Ex) where
  init : Ex
  term : Ex
  compat : M.Compat init term
def ExecModel.split (M) (X : 𝔛) (H₀ H : FreeMonoid E) : SplitExec M
theorem ExecModel.concat_split : M.concat (M.split X H₀ H).init (M.split X H₀ H).term _ = M.Exec (H₀ * H) X
```

Choix et obligations :

- **Concaténation partielle.** `concat` prend une preuve de compatibilité : il n'y a pas de
  valeur arbitraire hors des paires compatibles. L'associativité et l'unité ne sont **pas**
  postulées.
- **Conséquences dérivées.** Sur les segments *réalisés*, `exec_mul` combiné à l'associativité
  du monoïde libre entraîne
  `concat (concat a b) c = concat a (concat b c)`, ainsi que l'absorption par `Exec 1 X`. Ce
  seront des lemmes dérivés et documentés, jamais des hypothèses.
- **Hypothèses abstraites et obligations d'instanciation.** Côté G, `exec_compat` et `exec_mul`
  sont des champs de structure. Toute instanciation concrète devra les **démontrer**, ce qui
  inclut le redémarrage, la translation temporelle et la convention aux frontières d'épisodes.
  Aucun axiome n'est permis pour cela.
- **Pas de lecture de l'état terminal.** `Ex` ne porte aucune application vers `𝔛`, qui serait
  une structure supplémentaire non requise. Les lectures terminales passent par `histMap`.

### G2 — Lectures (`Readouts.lean`)

```lean
/-- Réponse terminale : `𝓡_X^𝔯(𝓗) = τ_𝔯(Φ_𝓗(X))`. -/
def terminalResponse (Φ : E → 𝔛 → 𝔛) (τ : 𝔛 → 𝒴) (X : 𝔛) (H : FreeMonoid E) : 𝒴 :=
  τ (histMap Φ H X)
/-- Réponse de chemin intégrale : `𝓡_X^𝔯(𝓗) = ω_𝔯(Exec_𝓗(X))`. -/
def pathResponse (M : ExecModel Φ Ex) (ω : Ex → 𝒴) (X : 𝔛) (H : FreeMonoid E) : 𝒴 :=
  ω (M.Exec H X)
/-- Réponse ancrée sur la coupe `(𝓗₀ ; 𝓗)` : `𝓡_X^{𝔯,fin}(𝓗₀·𝓗 ; 𝓗)`. -/
def anchoredResponse (M : ExecModel Φ Ex) (ωfin : SplitExec M → 𝒴)
    (X : 𝔛) (H₀ H : FreeMonoid E) : 𝒴 :=
  ωfin (M.split X H₀ H)

/-- `eq:annexe-G-compatibilite-suffixe` : la lecture ancrée ne lit que le segment terminal. -/
def IsSuffixCompatible (ω : Ex → 𝒴) (ωfin : SplitExec M → 𝒴) : Prop := ∀ s, ωfin s = ω s.term
/-- Ancrage intégral : la lecture ancrée relit toute l'exécution composée. -/
def IsIntegralAnchoring (ω : Ex → 𝒴) (ωfin : SplitExec M → 𝒴) : Prop :=
  ∀ s, ωfin s = ω (M.concat s.init s.term s.compat)

/-- O3 : `R₂` raffine `R₁` (préordre ; `π` non unique). -/
def Refines (R₁ : 𝔛 → FreeMonoid E → 𝒴₁) (R₂ : 𝔛 → FreeMonoid E → 𝒴₂) : Prop :=
  ∃ π : 𝒴₂ → 𝒴₁, ∀ Z H, R₁ Z H = π (R₂ Z H)
theorem Refines.refl ; theorem Refines.trans
theorem refines_terminal_of (hπ : τ₁ = π ∘ τ₂) : Refines (terminalResponse Φ τ₁) (terminalResponse Φ τ₂)
theorem refines_path_of (hπ : ω₁ = π ∘ ω₂) : Refines (pathResponse M ω₁) (pathResponse M ω₂)
```

**Domaine exact de l'ancrage.**

- **Ce qu'on ancre.** L'ancrage porte sur une **coupe d'histoire** `(𝓗₀, 𝓗)` ∈ `𝔐 × 𝔐`, et non
  sur le mot `𝓗₀ · 𝓗`. Un même mot a autant d'ancrages que de factorisations, et la réponse
  ancrée en dépend.
- **Lien avec l'exécution composée.** `concat_split` assure que l'exécution découpée est bien un
  découpage de `Exec_{𝓗₀·𝓗}(X)`. C'est là, et seulement là, qu'intervient l'axiome de
  concaténation.
- **Stabilité par compositions successives.** On aura
  `anchoredResponse X (H₁ * H₀) H` = `anchoredResponse (histMap Φ H₁ X) H₀ H` pour les lectures
  compatibles au suffixe. Cela s'obtient par `histMap_mul` et `contClass_mul`.

### G3 — Équivalence (`Equivalence.lean`)

```lean
/-- `𝓡^{𝔅,𝔯}` : application globale de réponse `𝔛 → (𝒴_𝔯)^𝔅`, sans structure sur le but. -/
def globalResponse (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) : 𝔛 → (𝔅 → 𝒴) :=
  fun X H => R X H
/-- `X ∼_{𝔅,𝔯} Y` (`eq:annexe-G-equivalence`) -/
def ObsEquiv (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) (X Y : 𝔛) : Prop :=
  ∀ H ∈ 𝔅, R X H = R Y H
theorem obsEquiv_iff_globalResponse_eq : ObsEquiv R 𝔅 X Y ↔ globalResponse R 𝔅 X = globalResponse R 𝔅 Y
def obsSetoid (R) (𝔅) : Setoid 𝔛 := Setoid.ker (globalResponse R 𝔅)
abbrev ObsQuotient (R) (𝔅) := Quotient (obsSetoid R 𝔅)          -- `𝔛/∼_{𝔅,𝔯}`, `[X]_{𝔅,𝔯}`
/-- L'équivalence ne dépend que des réponses sur `𝔅`. -/
theorem obsEquiv_congr (h : ∀ X, ∀ H ∈ 𝔅, R X H = R' X H) : ObsEquiv R 𝔅 = ObsEquiv R' 𝔅
theorem obsEquiv_iUnion : ObsEquiv R (⋃ k, 𝔅 k) X Y ↔ ∀ k, ObsEquiv R (𝔅 k) X Y
```

- **Choix de l'identifiant.** `globalResponse` traduit la désignation de référence
  « application globale de réponse » (`I.K.CLASS_RESPONSE`, décisions S4 et D-A1). Aucune
  notation nouvelle n'est introduite : ni `Γ`, ni identifiant `responseMap`, qui entrerait en
  collision avec `\IWSRespMap = 𝒬` des annexes suivantes. Les docstrings écrivent `𝓡^{𝔅,𝔯}`.
- **Réponse totale sur `𝔐`.** `R : 𝔛 → 𝔐 → 𝒴` est une fonction totale. C'est un choix
  technique : ses valeurs hors de `𝔅` ne sont jamais lues, et `obsEquiv_congr` le rend
  vérifiable.
  - Il ne dit rien de l'exécutabilité hors de `𝔅`.
  - La variante dépendante `R : 𝔛 → 𝔅 → 𝒴` est écartée, car elle rendrait la monotonie et le
    transport, qui changent de classe, inutilement lourds.
- **Généralité de `𝔛`.** `𝔛 : Type*` est quelconque, comme domaine déclaré de réalisations.
  - Il n'est identifié à aucun espace d'états hybride, et G n'importe pas le noyau.
  - Les états d'un système fixé n'en sont qu'un cas particulier, obtenu lors d'une instanciation.

## 3. Hypothèses portées par chaque objet ; conditions O1 à O4

| Condition | Statut Lean | Garantie précise |
|---|---|---|
| O1 (exécution et lecture déterminées) | Portée par le typage | `Exec`, `histMap` et `R` sont des fonctions. Cela donne le déterminisme **de chaque réalisation**, pas l'identité des exécutions de deux réalisations distinctes. |
| O2 (lecture non invasive) | Portée par le typage | `Φ` et `ExecModel` ne prennent pas la résolution en paramètre, donc la lecture ne peut pas modifier la dynamique. Les réponses se factorisent par `Exec` ou `histMap`. |
| O2′ (invariance par prolongation de la relaxation) | **Obligation mathématique**, non portée | Aucun théorème de G ne l'utilise. Elle sera énoncée et démontrée pour chaque lecture terminale concrète à laquelle elle est attribuée (G10a), avec la notion de régime terminal propre au modèle. Elle n'est pas prédéfinie abstraitement en G2, pour éviter une forme prématurée. |
| O3 (raffinement) | Hypothèse explicite `Refines` | Porte sur les réponses (ce qu'utilisent les preuves). Lemmes de passage depuis `τ₁ = π ∘ τ₂` et `ω₁ = π ∘ ω₂`. |
| O4 (cohérence des projections choisies) | Non imposée | Inutile au système inverse des quotients, comme le dit aussi le manuscrit. Une structure optionnelle `ResolutionTower`, avec des `π` choisies et O4, pourra être ajoutée si une annexe ultérieure en a besoin. |

**Verdict d'appropriation.** Il n'est qualifié de lecture terminale que si l'attracteur de
référence est **fixé**, par exemple le repos : `τ(X)` = bassin de `Φ_𝓗(X)` relativement à cette
référence. Le verdict qui compare `ω₀(y_T)` à `ω₀(z₀)` dépend aussi de l'état initial : ce n'est
pas une lecture terminale. Son ancrage compatible au suffixe comparerait d'ailleurs à l'état
atteint au point de coupe, et non à l'état initial d'origine, ce qui donnerait un autre verdict.
G ne définit aucun verdict d'appropriation ; cette condition est reportée telle quelle dans G10a.

## 4. Ancrage, transport et Nerode : signatures exactes (arbitrage S1 intégré)

Toutes les déclarations ci-dessous sont **prouvées** dans le prototype
`docs/AnnexG/prototype/G0_prototype.lean.txt` (§ 10). Les signatures définitives de G4 et G5
les reprendront à l'identique, sauf ajustement de nommage validé.

### 4.1 Domaines

| Objet | Domaine | Rapport aux histoires |
|---|---|---|
| Coupe | Paire `(H₀, H) : FreeMonoid E × FreeMonoid E` | Coupe du mot `H₀ * H`. Un même mot a autant de coupes que de factorisations. |
| Exécution découpée `M.split X H₀ H : SplitExec M` | `⟨Exec H₀ X, Exec H (Φ_{H₀} X), exec_compat⟩` | `M.concat_split` : son concaténé est `Exec (H₀ * H) X`. C'est le seul usage de `exec_mul`. |
| `AnchoredEquiv M ωfin 𝔅 H₀` | Coupes `(H₀, H)` avec `H ∈ H₀⁻¹𝔅`, préfixe **fixé** | Famille de relations indexée par `H₀`. |
| `AnchoredEquivAll M ωfin 𝔅` | **Toutes les coupes admissibles** : `(H₀, H)` avec `H₀ * H ∈ 𝔅`, `H₀ ∈ 𝔐` quelconque | Relation unique sur `𝔛`. |

L'équivalence ancrée complète quantifie sur **toutes les coupes admissibles des histoires de
`𝔅`**, et non sur une famille déclarée de coupes.
- Une famille déclarée `C ⊆ 𝔐 × 𝔐` serait une généralisation possible. Elle n'est pas retenue,
  car aucun résultat de G n'en a besoin.
- Le transport par un `H₀` donné n'utilise que les coupes de préfixe `H₀`, d'où la version
  `AnchoredEquiv … H₀`.

### 4.2 Définitions

```lean
def anchoredResponse (M : ExecModel Φ Ex) (ωfin : SplitExec M → 𝒴) (X : 𝔛)
    (H₀ H : FreeMonoid E) : 𝒴 := ωfin (M.split X H₀ H)
def IsSuffixCompatible (M : ExecModel Φ Ex) (ω : Ex → 𝒴) (ωfin : SplitExec M → 𝒴) : Prop :=
  ∀ s, ωfin s = ω s.term
def IsIntegralAnchoring (M : ExecModel Φ Ex) (ω : Ex → 𝒴) (ωfin : SplitExec M → 𝒴) : Prop :=
  ∀ s, ωfin s = ω (M.concat s.init s.term s.compat)
def AnchoredEquiv (M) (ωfin) (𝔅 : Set (FreeMonoid E)) (H₀ : FreeMonoid E) (X Y : 𝔛) : Prop :=
  ∀ H ∈ contClass H₀ 𝔅, anchoredResponse M ωfin X H₀ H = anchoredResponse M ωfin Y H₀ H
def AnchoredEquivAll (M) (ωfin) (𝔅 : Set (FreeMonoid E)) (X Y : 𝔛) : Prop :=
  ∀ H₀, AnchoredEquiv M ωfin 𝔅 H₀ X Y
```

### 4.3 Trois notions distinctes

**(a) Compatibilité au suffixe**, propriété d'une lecture ancrée :

```lean
theorem anchoredResponse_eq_of_suffixCompatible (hsc : IsSuffixCompatible M ω ωfin) (X H₀ H) :
    anchoredResponse M ωfin X H₀ H = pathResponse M ω (histMap Φ H₀ X) H   -- eq:annexe-G-identite-transport
theorem anchoredResponse_one (hsc) (X H) : anchoredResponse M ωfin X 1 H = pathResponse M ω X H
theorem anchoredResponse_eq_of_integral (hint : IsIntegralAnchoring M ω ωfin) (X H₀ H) :
    anchoredResponse M ωfin X H₀ H = pathResponse M ω X (H₀ * H)
```

**(b) Transport de l'équivalence**, propriété d'une relation sous un préfixe donné :

```lean
-- terminal : équivalence ORDINAIRE, classe minimale
theorem terminalResponse_transport (τ X H₀ H) :
    terminalResponse Φ τ (histMap Φ H₀ X) H = terminalResponse Φ τ X (H₀ * H)
theorem obsEquiv_transport_terminal (h : ObsEquiv (terminalResponse Φ τ) 𝔅 X Y) (H₀) :
    ObsEquiv (terminalResponse Φ τ) (contClass H₀ 𝔅) (histMap Φ H₀ X) (histMap Φ H₀ Y)
-- chemin : équivalence ANCRÉE en H₀ ; caractérisation exacte
theorem anchoredEquiv_iff (hsc) (𝔅 H₀ X Y) :
    AnchoredEquiv M ωfin 𝔅 H₀ X Y ↔
      ObsEquiv (pathResponse M ω) (contClass H₀ 𝔅) (histMap Φ H₀ X) (histMap Φ H₀ Y)
theorem obsEquiv_transport_path (hsc) (h : AnchoredEquiv M ωfin 𝔅 H₀ X Y) :
    ObsEquiv (pathResponse M ω) (contClass H₀ 𝔅) (histMap Φ H₀ X) (histMap Φ H₀ Y)
```

**(c) Stabilité sous préfixages successifs**, propriété du domaine des coupes :

```lean
theorem contClass_mul : contClass (H₀ * H₁) 𝔅 = contClass H₁ (contClass H₀ 𝔅)
theorem anchoredResponse_mul (hsc) (X H₁ H₀ H) :
    anchoredResponse M ωfin X (H₁ * H₀) H = anchoredResponse M ωfin (histMap Φ H₁ X) H₀ H
theorem anchoredEquivAll_prefix (hsc) (h : AnchoredEquivAll M ωfin 𝔅 X Y) (H₁) :
    AnchoredEquivAll M ωfin (contClass H₁ 𝔅) (histMap Φ H₁ X) (histMap Φ H₁ Y)
```

**Stabilité du domaine.**
- Une coupe `(H₁ * H₀, H)` de `𝔅` correspond exactement à la coupe `(H₀, H)` de `H₁⁻¹𝔅`
  (`contClass_mul`).
- Le domaine « toutes les coupes admissibles » est donc stable sous l'opération
  `𝔅 ↦ H₁⁻¹𝔅` qu'utilisent le transport et Nerode.
- **`anchoredResponse_mul` exige la compatibilité au suffixe.** Pour un ancrage intégral, la
  lecture de la coupe `(H₁·H₀, H)` relit `H₁`, ce que la lecture depuis `Φ_{H₁}X` ne fait pas.

### 4.4 Nerode et congruence relative à la classe

```lean
-- (i) lecture terminale : énoncé du manuscrit, équivalence ordinaire
theorem nerode_congruence_terminal (h : ObsEquiv (terminalResponse Φ τ) univ X Y) (H₀) :
    ObsEquiv (terminalResponse Φ τ) univ (histMap Φ H₀ X) (histMap Φ H₀ Y)
-- (ii) lecture de chemin compatible au suffixe : équivalence ancrée complète
theorem nerode_congruence_anchored (hsc) (h : AnchoredEquivAll M ωfin univ X Y) (H₁) :
    AnchoredEquivAll M ωfin univ (histMap Φ H₁ X) (histMap Φ H₁ Y)
-- résultat dérivé distinct : congruence relative à la classe
theorem classCongruence_terminal (h𝔅 : IsContinuationClosed 𝔅) (hH₀ : H₀ ∈ 𝔅)
    (h : ObsEquiv (terminalResponse Φ τ) 𝔅 X Y) :
    ObsEquiv (terminalResponse Φ τ) 𝔅 (histMap Φ H₀ X) (histMap Φ H₀ Y)
theorem classCongruence_anchored (hsc) (h𝔅 : IsContinuationClosed 𝔅) (hH₀ : H₀ ∈ 𝔅)
    (h : AnchoredEquiv M ωfin 𝔅 H₀ X Y) :
    ObsEquiv (pathResponse M ω) 𝔅 (histMap Φ H₀ X) (histMap Φ H₀ Y)
```

### 4.5 Rapport entre équivalence ancrée et équivalence ordinaire

Leur identité n'est **pas postulée**. Toutes les déclarations ci-dessous sont prouvées dans le
prototype, sous l'hypothèse `hsc : IsSuffixCompatible M ω ωfin`.

**Résultats à préfixe fixé** (`AnchoredEquiv … 𝔅 H₀`, classe `𝔅` quelconque) :

```lean
theorem anchoredEquiv_iff (hsc) (𝔅 H₀ X Y) :
    AnchoredEquiv M ωfin 𝔅 H₀ X Y ↔
      ObsEquiv (pathResponse M ω) (contClass H₀ 𝔅) (histMap Φ H₀ X) (histMap Φ H₀ Y)
```

**Résultats sur toutes les coupes, classe `𝔅` quelconque** (`AnchoredEquivAll … 𝔅`) :

```lean
-- caractérisation : intersection des préimages (avec changement de classe H₀⁻¹𝔅)
theorem anchoredEquivAll_iff (hsc) (𝔅 X Y) :
    AnchoredEquivAll M ωfin 𝔅 X Y ↔ ∀ H₀,
      ObsEquiv (pathResponse M ω) (contClass H₀ 𝔅) (histMap Φ H₀ X) (histMap Φ H₀ Y)
-- inclusion dans l'équivalence ordinaire (coupe (ε, H) ; n'exige pas ε ∈ 𝔅)
theorem obsEquiv_of_anchoredEquivAll (hsc) (h : AnchoredEquivAll M ωfin 𝔅 X Y) :
    ObsEquiv (pathResponse M ω) 𝔅 X Y
-- stabilité sous préfixage (§ 4.3 c)
theorem anchoredEquivAll_prefix (hsc) (h : AnchoredEquivAll M ωfin 𝔅 X Y) (H₁) :
    AnchoredEquivAll M ωfin (contClass H₁ 𝔅) (histMap Φ H₁ X) (histMap Φ H₁ Y)
```

**Résultats sur toutes les coupes du monoïde complet `𝔐`** (`AnchoredEquivAll … univ`) :

```lean
-- caractérisation : intersection des préimages de ∼_{𝔐,𝔯} par les Φ_{H₀}
theorem anchoredEquivAll_univ_iff (hsc) (X Y) :
    AnchoredEquivAll M ωfin univ X Y ↔ ∀ H₀,
      ObsEquiv (pathResponse M ω) univ (histMap Φ H₀ X) (histMap Φ H₀ Y)
-- maximalité : plus grande congruence contenue dans ∼_{𝔐,𝔯}
theorem le_anchoredEquivAll_of_congruence (hsc) (r : 𝔛 → 𝔛 → Prop)
    (hcong : ∀ X Y, r X Y → ∀ H₁, r (histMap Φ H₁ X) (histMap Φ H₁ Y))
    (hle : ∀ X Y, r X Y → ObsEquiv (pathResponse M ω) univ X Y) {X Y} (h : r X Y) :
    AnchoredEquivAll M ωfin univ X Y
-- coïncidence ssi l'équivalence ordinaire est déjà une congruence
theorem anchoredEquivAll_eq_iff (hsc) :
    (∀ X Y, AnchoredEquivAll M ωfin univ X Y ↔ ObsEquiv (pathResponse M ω) univ X Y) ↔
      (∀ X Y, ObsEquiv (pathResponse M ω) univ X Y → ∀ H₀,
        ObsEquiv (pathResponse M ω) univ (histMap Φ H₀ X) (histMap Φ H₀ Y))
-- quotients et projection naturelle (sans injectivité supposée)
def obsSetoidPath (M ω) : Setoid 𝔛            -- ∼_{𝔐,𝔯}
def anchoredSetoid (M ωfin) : Setoid 𝔛        -- équivalence ancrée sur 𝔐
def anchoredToObs (hsc) : Quotient (anchoredSetoid M ωfin) → Quotient (obsSetoidPath M ω)  -- via Quot.factor
theorem anchoredToObs_mk (hsc X) : anchoredToObs hsc ⟦X⟧ = ⟦X⟧
theorem anchoredToObs_surjective (hsc) : Function.Surjective (anchoredToObs hsc)
```

**Lecture de ces résultats.**
- **Préimages.** L'équivalence ancrée complète sur `𝔐` est l'intersection des préimages de
  l'équivalence ordinaire par les transformations `X ↦ Φ_{𝓗₀}X`.
- **Moins discriminante.** C'est le **raffinement le moins discriminant de `∼_{𝔐,𝔯}` qui soit
  une congruence**.
- **Coïncidence.** Elle coïncide avec `∼_{𝔐,𝔯}` exactement quand celle-ci est déjà une
  congruence. C'est le cas des lectures terminales, et le cas étudié par la note
  `note_recherche_congruence_ordinaire.md`.
- **Inclusion stricte.** Elle peut être stricte, ce que certifie CE2 (§ 4.6).
- **Projection.** La projection `anchoredToObs` est surjective, et non injective en général
  (`CE2.not_injective_anchoredToObs`).
- **Statut.** La maximalité et le critère de coïncidence sont des **enrichissements** : ils
  ne figurent pas dans le manuscrit harmonisé (voir `S1_proposition_correction.md`, § 3.2).
- **Lecture comme opérateur.** Elle est consignée dans `note_recherche_operateur_congruence.md`,
  sans formalisation.

**Vocabulaire validé**, détaillé dans `S1_proposition_correction.md` § 2 :
- **quotient d'observation complet** : `Quotient (obsSetoidPath M ω)` ;
- **quotient comportemental complet ancré** : `Quotient (anchoredSetoid M ωfin)` ;
- **quotient comportemental complet** : le premier, lorsque sa relation est établie comme
  congruence, ce qui est toujours vrai en lecture terminale.

Le cas terminal conserve le vocabulaire historique.

### 4.6 Contre-exemples (prouvés dans le prototype)

**CE2 — échec de la congruence ordinaire et stricte distinction des relations.**

Le modèle :
- `𝔛 = Fin 4`, avec `0 = x`, `1 = y`, `2 = x'`, `3 = y'` ;
- `E = Unit`, avec `Φ_e x = x'`, `Φ_e y = y'`, et `x'`, `y'` fixes ;
- un épisode produit un événement depuis tout état sauf `y'` ;
- `Ex = List Bool` (indicateurs d'événement par épisode), `Compat = True`, `concat = (++)`.
  `exec_mul` est prouvé, et non postulé.
- La lecture est `ω = List.any id` (« au moins un événement »), ancrée en
  `ωfin s = ω s.term` (`suffixCompatible`).

Les énoncés prouvés :

```lean
theorem CE2.obsEquiv_xy : ObsEquiv (pathResponse M₂ ω₂) univ (0 : Fin 4) 1
theorem CE2.not_obsEquiv_after :
  ¬ ObsEquiv (pathResponse M₂ ω₂) univ (histMap Φ₂ (FreeMonoid.of ()) 0) (histMap Φ₂ (FreeMonoid.of ()) 1)
theorem CE2.not_anchoredEquivAll_xy : ¬ AnchoredEquivAll M₂ ωfin₂ univ (0 : Fin 4) 1
```

CE2 certifie à la fois deux choses :
- l'échec de la congruence de `∼_{𝔐,𝔯}` pour une lecture de chemin compatible au suffixe ;
- la **stricte** distinction `AnchoredEquivAll … univ ⊊ ∼_{𝔐,𝔯}` : `x, y` sont équivalents
  ordinaires mais pas ancrés.

**CE1 — échec de l'identité de transport intégrale sans échec de congruence.**

Le modèle : `𝔛 = Unit`, `Ex = ℕ`, `Exec H _ = |H|`, `concat = (+)`, `ω = id`.

```lean
theorem CE1.identity_fails :
  pathResponse M₁ id (histMap Φ₁ (FreeMonoid.of ()) ()) (FreeMonoid.of ())
    ≠ pathResponse M₁ id () (FreeMonoid.of () * FreeMonoid.of ())
theorem CE1.congruence_holds (X Y) (_h : ObsEquiv (pathResponse M₁ id) univ X Y) (H₀) :
  ObsEquiv (pathResponse M₁ id) univ (histMap Φ₁ H₀ X) (histMap Φ₁ H₀ Y)
```

CE1 et CE2 séparent donc les deux échecs : l'échec de l'identité de transport n'entraîne pas
celui de la congruence (CE1), et la congruence peut échouer pour une lecture compatible au
suffixe (CE2).

### 4.7 Ce qui n'est pas certifié

L'énoncé historique de `prop:G-congruence-nerode` n'est pas certifié littéralement dans le cas
général. Il affirme que `∼_{𝔐,𝔯}` est congruente pour une lecture de chemin compatible au
suffixe, et il est **réfuté** par CE2. Seuls (i) et (ii) du § 4.4 sont certifiés. La proposition
de correction minimale du manuscrit figure dans `S1_proposition_correction.md`.

## 5. Raffinement, système inverse, complexité, résumés (G6 à G9)

```lean
-- G6
theorem obsSetoid_mono (h𝔅 : 𝔅₁ ⊆ 𝔅₂) (hρ : Refines R₁ R₂) : obsSetoid R₂ 𝔅₂ ≤ obsSetoid R₁ 𝔅₁

-- G7 : familles déclarées de budgets (κ) et de résolutions (ι, 𝒴 : ι → Type*)
structure ObsLevel (κ ι : Type*) where (budget : κ) (res : ι)
instance : Preorder (ObsLevel κ ι)    -- 𝔅 k₁ ⊆ 𝔅 k₂ ∧ Refines (R i₁) (R i₂) ; ni antisymétrie ni directivité
def quotProj (h : a ≤ b) : ObsQuotient b → ObsQuotient a      -- `q₂₁`, via `Quot.factor`
theorem quotProj_mk ; theorem quotProj_refl : quotProj le_rfl = id
theorem quotProj_comp : quotProj h₁₂ ∘ quotProj h₂₃ = quotProj (h₁₂.trans h₂₃)
def ObsLimit := {C : ∀ a, ObsQuotient a // ∀ a b (h : a ≤ b), quotProj h (C b) = C a}
def toLimit : 𝔛 → ObsLimit
theorem toLimit_eq_iff : toLimit X = toLimit Y ↔ ∀ a, ObsEquiv (R a.res) (𝔅 a.budget) X Y
theorem toLimit_eq_iff_iUnion : toLimit X = toLimit Y ↔ ∀ i, ObsEquiv (R i) (⋃ k, 𝔅 k) X Y

-- G8 : complexité scalaire c : 𝔐 → ℝ≥0
noncomputable def sepDepth (c : FreeMonoid E → ℝ≥0) (R) (𝔅) (X Y) : ℝ≥0∞ :=
  ⨅ H ∈ {H | H ∈ 𝔅 ∧ R X H ≠ R Y H}, (c H : ℝ≥0∞)       -- `ℓ_{c,𝔅,𝔯}`
theorem sepDepth_eq_top_iff : sepDepth c R 𝔅 X Y = ⊤ ↔ ObsEquiv R 𝔅 X Y
theorem sepDepth_le (hH : H ∈ 𝔅) (hne : R X H ≠ R Y H) : sepDepth c R 𝔅 X Y ≤ c H
theorem sepDepth_anti (h𝔅 : 𝔅₁ ⊆ 𝔅₂) (hρ : Refines R₁ R₂) : sepDepth c R₂ 𝔅₂ X Y ≤ sepDepth c R₁ 𝔅₁ X Y
theorem sepDepth_eq_top_iff_indep : sepDepth c R 𝔅 X Y = ⊤ ↔ sepDepth c' R 𝔅 X Y = ⊤   -- ombre formelle de la c-indépendance
theorem exists_sepDepth_ne : ∃ …, sepDepth c R 𝔅 X Y ≠ sepDepth c' R 𝔅 X Y          -- exemple
theorem exists_budget_quotient_depends : ∃ …, ObsEquiv R (budget c b) X Y ∧ ¬ ObsEquiv R (budget c' b) X Y

-- G9
def IsSufficientSummary (Z : 𝔛 → 𝒵) (R) (𝔅) : Prop := ∀ X Y, Z X = Z Y → ObsEquiv R 𝔅 X Y
theorem IsSufficientSummary.mono (h) (h𝔅 : 𝔅₁ ⊆ 𝔅₂) (hρ : Refines R₁ R₂) : IsSufficientSummary Z R₁ 𝔅₁
def summaryFactor (h : IsSufficientSummary Z R 𝔅) : Set.range Z → ObsQuotient R 𝔅   -- via `Setoid.quotientKerEquivRange`
theorem summaryFactor_spec : summaryFactor h ⟨Z X, X, rfl⟩ = ⟦X⟧
theorem isSufficientSummary_iff_exists_factor : IsSufficientSummary Z R 𝔅 ↔ ∃ f : Set.range Z → ObsQuotient R 𝔅, ∀ X, f ⟨Z X, X, rfl⟩ = ⟦X⟧
```

**Système inverse.**
- La limite projective est construite comme l'ensemble des familles cohérentes. Elle n'est
  **pas** identifiée au quotient comportemental complet, et l'on ne suppose ni l'injectivité ni
  la surjectivité de `toLimit`.
- Le noyau de `toLimit` est l'intersection des équivalences observationnelles.
- Il ne coïncide avec `∼_{𝔐,𝔯ᵢ}` que si `⋃ₖ 𝔅ₖ = 𝔐`. C'est un énoncé conditionnel prouvé, et non
  une identification.

**Profondeur de séparation `ℓ`.**
- On ne suppose ni que l'infimum est atteint, ni que `ℓ > 0` pour les paires séparées. Rien
  n'empêche en effet `c ε = 0` avec `ε` séparante.
- Aucune structure métrique n'est introduite. La distance `d_{c,𝔅,𝔯}` (annexe L) est hors du
  périmètre de G.
- `ℓ` se distingue de la profondeur événementielle du volume II (`≡_k^𝓗`, en nombre de Kairos) :
  c'est un infimum de complexité. Le nom Lean `sepDepth` et sa docstring le rappellent.

**Résumés suffisants.** La factorisation se fait par l'**image** de `Z`, `Set.range Z`.
L'étendre au codomaine `𝒵` entier exigerait de choisir des valeurs hors de l'image, et d'avoir
`Nonempty` pour le quotient. C'est une extension, qui sera justifiée séparément si elle est
demandée.

## 6. Traitement des quatre signalements documentaires

Aucun de ces points n'est résolu implicitement par un choix de typage. Pour chacun, la
formalisation fait **moins** que ce qui trancherait la question, et le documente.

### COL-RESP-03 — familles de réponses

Trois écritures sont en présence : le triplet `𝓡_𝓗(𝔲)` du livre II, `𝓡_{𝓗₀}(𝔲)` du livre III, et
`𝓡_X^𝔯(𝓗)`.

- **Ce qui est formalisé.** Seulement `𝓡_X^𝔯(𝓗)`, sous trois formes (`terminalResponse`,
  `pathResponse`, `anchoredResponse`), et l'application globale `𝓡^{𝔅,𝔯}` (`globalResponse`).
- **Ce qui ne l'est pas.** Aucun objet Lean ne représente le triplet, ni le paramètre de sonde
  `𝔲`. Aucun lemme ne relie `𝓡_{𝓗₀}(𝔲)` à une réponse de G.
- **Nommage.** Les noms Lean évitent toute collision avec `𝒬` (`\IWSRespMap`).

### R-G0-23 — raccord entre lectures et quantités expérimentales

`T*`, `g_app` et `𝓐_∞` sont construits sur des **familles** d'expériences, par infimum en `T`
ou par seuil en `g`. Ce ne sont ni des lectures terminales ni des lectures de chemin.

- G ne les type pas comme des résolutions.
- `minExposure` (annexe D) reste un objet de l'annexe D, défini en temps continu. Aucun pont ne
  le rattache aux histoires finies `𝔐 = 𝓔*` : cette compatibilité est l'une des [HYP] de la
  réserve.
- La piste d'une « restriction de `𝓡^{𝔅,𝔯}` à des sous-familles de sondes paramétrées » n'est pas
  engagée : c'est de la recherche.
- La condition de référence fixée pour le verdict d'appropriation est reportée en G10a (§ 3).

### COL-EQ-01 — terme « Nerode »

- **Volume I.** Le terme est réservé à la classe complète `𝔐` (`nerode_…`).
- **Volume II.** Aucun objet Lean ne représente `∼_N` (fibre d'opacité et clause d'égalité des
  domaines `𝔐^adm_x = 𝔐^adm_{x'}`).
- **Classe commune ou domaines individuels.** G repose sur une **classe commune** `𝔅`, exécutable
  depuis toute réalisation. Les domaines admissibles **individuels** `(𝔐^adm_x)_x` du volume II ne
  sont pas modélisés, et `ObsEquiv` ne contient aucune clause d'égalité de domaines.
- **Relations candidates.** Les relations X028 et X029 restent candidates : aucun lemme Lean ne
  les établit, et H-EXEC n'est pas assimilée à l'égalité des domaines.

### R-G0-17 — (P4) de l'annexe K

La distinction de la réserve est préservée.

- Le typage de G donne le **déterminisme de chaque réalisation** (`Exec : … → 𝔛 → Ex`).
- Il ne donne **pas** l'identité des exécutions de deux présentations distinctes. Deux éléments
  de `𝔛` peuvent avoir des exécutions différentes, et rien dans G ne les identifie.
- La comparaison suppose un type commun de segments `Ex`. Le choix de l'identification canonique
  qui y plonge les exécutions de deux présentations relève de l'annexe K, et non de G.
- **Lemme d'interface possible.** `(∀ H ∈ 𝔅, M.Exec H X = M.Exec H Y) → ObsEquiv (pathResponse M ω) 𝔅 X Y`
  traduit (P5) dans le langage de G. Il est trivial, et ne serait ajouté que sur demande, au
  moment de K.

## 7. Divergences et qualifications

| # | Point | Qualification |
|---|---|---|
| T1 | Action à droite via `foldl` (et non `FreeMonoid.lift` vers `Function.End`, qui inverserait l'ordre) | Choix technique |
| T2 | Réponse totale sur `𝔐`, justifiée par `obsEquiv_congr` | Choix technique |
| T3 | `concat` dépendant d'une preuve de compatibilité | Choix technique |
| T4 | Familles déclarées `κ` (budgets) et `ι` (résolutions), pour les univers | Choix technique |
| T5 | `ℝ≥0` pour `c`, `ℝ≥0∞` pour `ℓ` ; `Setoid.ker`, `Quot.factor` | Choix technique |
| P1 | Ancrage sur une coupe d'histoire et une exécution découpée. `eq:annexe-G-compatibilite-suffixe` écrit `ω^fin(E₀ ⌢ E)` comme une fonction du concaténé, ce qui n'est bien défini que si la coupe est récupérable. La compatibilité au suffixe et l'ancrage intégral deviennent deux conditions sur la même `ωfin`. | Précision définitionnelle |
| P2 | L'équivalence ancrée dépend du préfixe `𝓗₀` (famille de relations). Le manuscrit dit « même convention d'ancrage terminal pour les histoires préfixées » sans dire quelle coupe. | Précision définitionnelle |
| P3 | Raffinement au niveau des réponses ; c'est un préordre, et `π` n'est pas unique | Précision définitionnelle |
| P4 | O1 et O2 portées par le typage ; O2′ obligation d'instanciation ; O4 optionnelle | Précision définitionnelle |
| P5 | c-indépendance : l'énoncé est métathéorique ; son ombre formelle est `sepDepth_eq_top_iff_indep`, plus deux exemples | Précision définitionnelle |
| **S1** | **Nerode pour une lecture de chemin.** C'est une difficulté mathématique de portée de l'énoncé, et non une difficulté de traduction. L'énoncé littéral, avec `∼_{𝔐,𝔯}`, est réfuté par CE2. **Arbitrage retenu : « ancrage seul ».** On formalise (i) le cas terminal avec l'équivalence ordinaire et (ii) le cas de chemin avec l'équivalence ancrée complète (§ 4). La condition de simplifiabilité à gauche est hors périmètre (`note_recherche_congruence_ordinaire.md`). Correction minimale proposée : `S1_proposition_correction.md`. | **Écart scientifique** identifié par la formalisation ; consigné, manuscrit non modifié. L'audit ciblé (`audit_usages_S1.md`) ne relève aucune inférence par Nerode ou par transport ordinaire dans le Tome III ni dans les annexes H à L, et une seule précision nécessaire (annexe L, l. 404–406, vocabulaire) |
| S2 | Le tableau de portée attribue à Nerode le niveau « stabilité par continuation », alors que l'énoncé porte sur `𝔐`. La variante `classCongruence_…` (préfixe dans `𝔅`) est autorisée. | Résultat dérivé distinct |
| S3 | Noyau de `toLimit` égal à `⋂ ∼` ; égalité à `∼_{𝔐}` seulement si `⋃ 𝔅ₖ = 𝔐` | Précision (aucune identification de la limite) |

## 8. Plan de certification

**Cadre abstrait (G1 à G9).**
- Branche `annexe-g/formalisation`, avec un commit après chaque étape validée.
- Chaque module est vérifié par `lake env lean`, puis `lake build IWS.AnnexG.<Module>`.
- En fin de cadre :
  - `lake build` complet ;
  - section « Annexe G » dans `audits/AuditAxioms-lean-4.36.0.txt` (seuls `propext`,
    `Classical.choice` et `Quot.sound` sont admis) ;
  - table de correspondance du README par labels de la version harmonisée (`iws-notations-v1.0`) ;
  - fusion dans `main` sur accord, puis tag `annex-g-abstract-certified-v4.36.0`.

**Instanciation G10a (système scalaire forcé de l'annexe D).**
- Certification **séparée** : sous-programme distinct, branche et tag propres
  (`annex-g-instance-d-…`).
- Elle commence par une étude de faisabilité qui couvre :
  1. l'existence globale sous forçage constant, qui n'est pas établie à ce jour ;
  2. la propriété de redémarrage (cocycle), dérivable de `eqOn_of_isTrajectoryOn_field` ;
  3. la construction de `Exec` avec translation temporelle, et la preuve de `exec_compat` et
     `exec_mul` ;
  4. la lecture terminale « bassin relativement au repos » et la preuve de O2′.
- Le système scalaire n'a pas de saut : la convention pré-saut ou post-saut ne s'y pose pas, et
  reste **non arbitrée**. La convention post-cascade du volume II (granularité `G₁`) est notée
  pour mémoire, sans être adoptée.
- Aucun axiome ne sera introduit dans le noyau concret.

**Reporté.**
- G10b (réseau hybride) relève d'un programme spécifique.
- Le manuscrit n'est pas modifié. Les points S1 à S3 sont consignés dans le README de la
  formalisation, comme divergences à l'attention de l'auteur.

## 9. Arbitrage S1 (révision 2)

- **Option retenue : « ancrage seul ».** S1 est une difficulté mathématique de portée de
  l'énoncé, et non une difficulté de traduction en Lean.
- **Ce qui est formalisé (§ 4.4).**
  - Nerode pour les lectures terminales, avec l'équivalence ordinaire ;
  - Nerode pour les lectures de chemin compatibles au suffixe, avec l'équivalence ancrée
    complète ;
  - la congruence relative à la classe, comme résultat dérivé distinct.
- **Contre-exemple formel.** CE2 est conservé. Il certifie aussi la stricte distinction entre les
  deux relations (§ 4.6).
- **Ce qui n'est pas affirmé.** La formalisation ne prétend pas certifier l'énoncé historique
  dans le cas général (§ 4.7).
- **Simplifiabilité à gauche.** Elle est hors du périmètre initial. La note de recherche est
  `note_recherche_congruence_ordinaire.md` : elle prend `F(a, ·)` injective, avec l'égalité des
  lectures du préfixe (`𝓗₀ ∈ 𝔅`), et ne l'impose à aucune résolution.
- **Raccord au manuscrit.** Il est présenté dans `S1_proposition_correction.md` : textes
  historiques et textes cibles pour la clause du lemme de transport, l'énoncé de Nerode, le
  paragraphe sur le quotient comportemental complet, l'encadré « Vocabulaire », le tableau de
  portée, la conclusion et `TABLE_ENONCES.tex`.
  - Aucun manuscrit n'est modifié, et le tag `iws-notations-v1.0` n'est pas déplacé.
  - L'usage éventuel de lectures de sonde de chemin avec un quotient complet dans le Tome III est
    signalé à l'auteur, pour vérification.
- **Instanciations.** Aucun nouvel arbitrage.

### 9 bis. Résultats de conception S1 validés et compléments

- **Ce qui est validé.** Les principes de `AnchoredEquivAll` (toutes les coupes admissibles) et
  d'`AnchoredEquiv` (préfixe fixé), avec les résultats du § 4.5 : stabilité sous préfixage,
  inclusion, maximalité et coïncidence.
- **Ce qui est documenté.**
  - Le § 4.5 contient la caractérisation par intersection des préimages, la projection naturelle
    et le vocabulaire validé.
  - `note_recherche_operateur_congruence.md` décrit l'opérateur contractant, monotone et
    idempotent, dont les points fixes sont les congruences. Il n'est pas formalisé, et aucune
    notation n'est proposée au manuscrit.
- **Hors périmètre.** La simplifiabilité à gauche reste hors du périmètre initial
  (`note_recherche_congruence_ordinaire.md`).
- **Audit ciblé.** `audit_usages_S1.md` couvre le Tome III et les annexes H à L.
  - Aucune inférence par Nerode, ni par transport de l'équivalence ordinaire.
  - Les réponses « après une histoire » sont lues depuis la réalisation transformée, ce qui revient
    à l'ancrage par construction.
  - **Une précision nécessaire** : annexe L, l. 404–406, vocabulaire « quotient de Nerode ».
  - **Précisions recommandées** : le « transport » des annexes I et J est l'identité de transport ;
    l'attracteur de référence du verdict d'appropriation des annexes H et I est fixé.
  - Aucune nouvelle difficulté mathématique, donc aucun nouvel arbitrage.
- **Proposition de correction.** `S1_proposition_correction.md` (révision 2) distingue les
  **corrections nécessaires** N1 à N5 des **enrichissements** E1 à E6. La maximalité (E1) n'y est pas
  présentée comme déjà énoncée dans le manuscrit harmonisé.

## 10. Prototype : contenu et résultats de compilation

- **Fichier.** `docs/AnnexG/prototype/G0_prototype.lean.txt`, archivé avec l'extension `.txt`
  pour rester **hors du `lake build`** pendant la conception. Il est autonome
  (`import Mathlib`), dans l'espace de noms `Proto`. Les résultats retenus seront intégrés aux
  modules compilés lors des étapes G1 à G5.
- **Compilation.** `lake env lean` contre la toolchain et le Mathlib du dépôt (v4.36.0) :
  **0 erreur, 0 avertissement, aucun `sorry` ni `admit`.**
- **Audit `#print axioms`.** 24 déclarations sont auditées, toutes à **`[propext, Quot.sound]`**.
  - Les 14 de la révision 2 initiale :
    - transport et Nerode : `anchoredEquiv_iff`, `anchoredEquivAll_prefix`,
      `nerode_congruence_anchored`, `le_anchoredEquivAll_of_congruence`,
      `classCongruence_anchored`, `nerode_congruence_terminal`, `classCongruence_terminal`,
      `anchoredResponse_eq_of_integral` ;
    - contre-exemples : `CE2.obsEquiv_xy`, `CE2.not_obsEquiv_after`,
      `CE2.not_anchoredEquivAll_xy`, `CE1.identity_fails`, `CE1.congruence_holds` ;
    - hors périmètre, note de recherche : `nerode_congruence_path_of_injective_comp`.
  - Les 10 ajoutées en révision 2 actualisée :
    - caractérisations et projection : `anchoredEquivAll_univ_iff`, `anchoredEquivAll_eq_iff`,
      `anchoredToObs_surjective`, `CE2.not_injective_anchoredToObs` ;
    - identités et transports : `anchoredResponse_eq_of_suffixCompatible`,
      `anchoredResponse_mul`, `obsEquiv_transport_path`, `obsEquiv_of_anchoredEquivAll`,
      `terminalResponse_transport`, `obsEquiv_transport_terminal`.
- **CE1 et CE2 sont conservés et logiquement distincts.**
  - CE1 : l'identité de transport intégrale échoue, mais la congruence tient.
  - CE2 : la congruence ordinaire échoue pour une lecture compatible au suffixe. Il établit aussi
    la stricte distinction des relations et la non-injectivité de la projection.
- **Statut.** Le prototype valide la cohérence des signatures et des contre-exemples. Ce n'est
  **pas** l'implémentation définitive.

## 11. Documents soumis à validation

| Document | Contenu |
|---|---|
| `docs/AnnexG/G0_conception.md` | Ce dossier (révision 2 actualisée) |
| `docs/AnnexG/S1_proposition_correction.md` | Correction minimale de S1 : vocabulaire, N1 à N5, E1 à E6, textes historiques et cibles |
| `docs/AnnexG/audit_usages_S1.md` | Audit ciblé : Tome III et annexes H à L |
| `docs/AnnexG/note_recherche_congruence_ordinaire.md` | Simplifiabilité à gauche, hors périmètre |
| `docs/AnnexG/note_recherche_operateur_congruence.md` | Opérateur de congruence, hors périmètre |
| `docs/AnnexG/prototype/G0_prototype.lean.txt` | Prototype archivé, hors `lake build` |

Après validation, le commit de conception regroupera ces documents sur la branche
`annexe-g/formalisation`. G1 ne sera engagé qu'ensuite.

## 12. Clôture de la conception (validation)

La conception est **validée** (message « Clôture de la conception et ouverture de G1 »).

- **Validé.** Les orientations et résultats de ce dossier ; la caractérisation de l'équivalence
  ancrée, sa maximalité, la condition de coïncidence et la projection naturelle entre quotients.
- **Conservé.** CE1 et CE2, logiquement distincts. La maximalité et la projection restent des
  **enrichissements** (E1 à E6), distincts des corrections nécessaires de S1 (N1 à N5). Les deux
  notes de recherche restent hors du périmètre initial de certification.
- **Audit.** Conclusions validées ; la confirmation du paragraphe « Portée » est limitée aux
  usages effectivement audités. Décisions retenues :
  - annexe L, l. 404–406 : correction nécessaire du vocabulaire du quotient de Nerode ;
  - annexes I et J : précision sur l'identité de transport ;
  - annexes H et I : explicitation de l'attracteur de référence, **après vérification** qu'il est
    effectivement fixé par le protocole (vérification à faire lors de l'application) ;
  - Tome III, l. 424 : **conservé tel quel**, en l'absence de nécessité démontrée.
- **Application.** Aucun manuscrit n'est modifié à ce stade. Les propositions restent dans le
  dossier S1, pour une application ultérieure après formalisation du cadre abstrait. Le tag
  `iws-notations-v1.0` est préservé.
- **Prototype.** Ses 24 déclarations auditées, leurs dépendances axiomatiques
  (`[propext, Quot.sound]`) et ses résultats de compilation sont consignés au § 10. Il reste hors
  du `lake build`.
- **Suite.** G1 (`Histories.lean`) est autorisé selon les signatures du § 2 ; il sera soumis à
  validation avant son commit et avant l'engagement de G2.
