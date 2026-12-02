import IWS.AnnexG.PrefixTransport

/-!
# Annexe G, G5 : congruence de Nerode (arbitrage S1, « ancrage seul »)

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
section `annexe-histoires-nerode`, `prop:G-congruence-nerode`,
`eq:annexe-G-nerode-congruence`. Dossier de conception : `docs/AnnexG/G0_conception.md`, § 4.4
à 4.7 ; écart S1 et vocabulaire : `docs/AnnexG/S1_proposition_correction.md`, § 2, § 3 et § 4.3.

## Résultats historiques (corrigés selon S1)

`prop:G-congruence-nerode` affirme que `∼_{𝔐,𝔯}` est une congruence pour une lecture terminale
**ou** une lecture de chemin compatible au suffixe. Le second cas est **réfuté** par CE2 : il
n'est pas certifié. Sont certifiés, séparément :
* (i) **cas terminal**, équivalence **ordinaire** sur `𝔐` : `nerode_congruence_terminal` ;
* (ii) **cas de chemin compatible au suffixe**, équivalence **ancrée sur toutes les coupes** de
  `𝔐`, contenue dans l'équivalence ordinaire : `nerode_congruence_anchored`,
  `obsEquiv_of_anchoredEquivAll` ;
* la remarque « pour une lecture de chemin, `∼_{𝔐,𝔯}` n'est pas une congruence en général » :
  `CE2.not_congruence`.

## Enrichissements (non énoncés dans le manuscrit harmonisé)

* **E1** maximalité (`le_anchoredEquivAll_of_congruence`) ;
* **E2** caractérisation par intersection des préimages (`anchoredEquivAll_univ_iff`) ;
* **E3** coïncidence si et seulement si `∼_{𝔐,𝔯}` est une congruence (`anchoredEquivAll_eq_iff`) ;
  pour une lecture terminale, la forme correspondante est `obsEquiv_terminal_univ_iff` ;
* **E4** setoïde et quotient ancrés, projection naturelle surjective (`anchoredToObs`,
  `anchoredToObs_surjective`), non injective en général (`CE2.not_injective_anchoredToObs`) ;
* **E5** congruence relative à une classe stable par continuation, pour un préfixe de la classe
  (`classCongruence_terminal`, `classCongruence_anchored`) ;
* **E6** inclusion stricte en général (`CE2.not_anchoredEquivAll_xy`, `CE2.strict`).

**Lien congruence, coïncidence, bijectivité** (conséquence des résultats démontrés, sans
théorème nouveau). Sous compatibilité au suffixe et sur le monoïde complet `𝔐`, les trois
propriétés suivantes sont équivalentes :
1. `∼_{𝔐,𝔯}` est une congruence pour l'action des histoires ;
2. l'équivalence ancrée complète et `∼_{𝔐,𝔯}` coïncident ;
3. `anchoredToObs` est injective, donc bijective, puisqu'elle est toujours surjective.
L'équivalence 1 ⇔ 2 est `anchoredEquivAll_eq_iff` (E3). L'équivalence 2 ⇔ 3 résulte de
`anchoredToObs_injective_iff` (injectivité ⇔ inclusion `∼_{𝔐,𝔯} ⊆ ∼^{anc}`), de
`obsEquiv_of_anchoredEquivAll` (inclusion réciproque, toujours vraie) et de
`anchoredToObs_surjective`. CE2 montre qu'aucune des trois n'est acquise pour une lecture de
chemin compatible au suffixe.

La **maximalité** (E1) est relative à l'**action déclarée** des histoires (`𝓗₀ ↦ Φ_{𝓗₀}`) et à
l'**inclusion dans l'équivalence ordinaire** `∼_{𝔐,𝔯}` de la lecture de chemin : parmi les
relations `r` compatibles avec cette action et contenues dans `∼_{𝔐,𝔯}`, l'équivalence ancrée
complète est la plus grande. Aucun autre ordre ni aucune autre action n'est visé.

## Vocabulaire validé des trois quotients complets

* **quotient d'observation complet** : `ObsQuotient (pathResponse M ω) univ` (G3), toujours défini ;
* **quotient comportemental complet ancré** : `AnchoredQuotient M ωfin`, pour une lecture de
  chemin compatible au suffixe ; sa relation est toujours une congruence ;
* **quotient comportemental complet** : le quotient d'observation complet **lorsqu'il est
  établi** que son équivalence est une congruence, ce qui est acquis pour toute lecture
  terminale (`nerode_congruence_terminal`). Dans le cas terminal, le vocabulaire historique est
  préservé.

Aucune structure n'est posée sur ces quotients. Ni la simplifiabilité à gauche, ni l'opérateur
d'intérieur ne sont formalisés (notes de recherche, hors périmètre).
-/

open Set

namespace IWS.AnnexG

variable {E 𝔛 Ex 𝒴 : Type*} {Φ : E → 𝔛 → 𝔛}

/-! ## (i) Cas terminal : équivalence ordinaire -/

/-- **`prop:G-congruence-nerode` (i), `eq:annexe-G-nerode-congruence`, lecture terminale** :
`∼_{𝔐,𝔯}` est une congruence pour l'action des histoires. Aucune hypothèse. -/
theorem nerode_congruence_terminal {τ : 𝔛 → 𝒴} {X Y : 𝔛}
    (h : ObsEquiv (terminalResponse Φ τ) univ X Y) (H₀ : FreeMonoid E) :
    ObsEquiv (terminalResponse Φ τ) univ (histMap Φ H₀ X) (histMap Φ H₀ Y) := by
  simpa using obsEquiv_transport_terminal h H₀

/-- **Coïncidence dans le cas terminal.** Pour une lecture terminale, l'équivalence ordinaire sur
`𝔐` est égale à l'intersection de ses préimages par les `Φ_{𝓗₀}` : c'est la forme terminale de
la caractérisation E2 et du critère E3, les deux relations y coïncidant. -/
theorem obsEquiv_terminal_univ_iff {τ : 𝔛 → 𝒴} (X Y : 𝔛) :
    ObsEquiv (terminalResponse Φ τ) univ X Y ↔
      ∀ H₀ : FreeMonoid E,
        ObsEquiv (terminalResponse Φ τ) univ (histMap Φ H₀ X) (histMap Φ H₀ Y) :=
  ⟨fun h H₀ => nerode_congruence_terminal h H₀, fun h => h 1⟩

/-- **E5, cas terminal** : congruence relative à une classe stable par continuation, pour un
préfixe appartenant à la classe. -/
theorem classCongruence_terminal {τ : 𝔛 → 𝒴} {𝔅 : Set (FreeMonoid E)}
    (h𝔅 : IsContinuationClosed 𝔅) {H₀ : FreeMonoid E} (hH₀ : H₀ ∈ 𝔅) {X Y : 𝔛}
    (h : ObsEquiv (terminalResponse Φ τ) 𝔅 X Y) :
    ObsEquiv (terminalResponse Φ τ) 𝔅 (histMap Φ H₀ X) (histMap Φ H₀ Y) :=
  obsEquiv_terminal_of_subset_contClass (subset_contClass h𝔅 hH₀) h

/-! ## (ii) Cas de chemin compatible au suffixe : équivalence ancrée -/

variable {M : ExecModel Φ Ex} {ω : Ex → 𝒴} {ωfin : SplitExec M → 𝒴}

/-- **`prop:G-congruence-nerode` (ii), corrigée selon S1** : pour une lecture de chemin
compatible au suffixe, l'équivalence **ancrée** sur toutes les coupes de `𝔐` est une congruence
pour l'action des histoires. -/
theorem nerode_congruence_anchored (hsc : IsSuffixCompatible M ω ωfin) {X Y : 𝔛}
    (h : AnchoredEquivAll M ωfin univ X Y) (H₁ : FreeMonoid E) :
    AnchoredEquivAll M ωfin univ (histMap Φ H₁ X) (histMap Φ H₁ Y) := by
  simpa using anchoredEquivAll_prefix hsc h H₁

/-- **Inclusion dans l'équivalence ordinaire** : l'équivalence ancrée complète sur `𝔅` entraîne
l'équivalence ordinaire sur `𝔅` (coupes `(ε, 𝓗)` ; n'exige pas `ε ∈ 𝔅`). -/
theorem obsEquiv_of_anchoredEquivAll (hsc : IsSuffixCompatible M ω ωfin)
    {𝔅 : Set (FreeMonoid E)} {X Y : 𝔛} (h : AnchoredEquivAll M ωfin 𝔅 X Y) :
    ObsEquiv (pathResponse M ω) 𝔅 X Y :=
  (anchoredEquiv_one_iff hsc 𝔅 X Y).1 (h 1)

/-- **E5, cas de chemin** : congruence relative à une classe stable par continuation, pour un
préfixe `𝓗₀ ∈ 𝔅`, à partir de l'équivalence ancrée au préfixe `𝓗₀`. -/
theorem classCongruence_anchored (hsc : IsSuffixCompatible M ω ωfin) {𝔅 : Set (FreeMonoid E)}
    (h𝔅 : IsContinuationClosed 𝔅) {H₀ : FreeMonoid E} (hH₀ : H₀ ∈ 𝔅) {X Y : 𝔛}
    (h : AnchoredEquiv M ωfin 𝔅 H₀ X Y) :
    ObsEquiv (pathResponse M ω) 𝔅 (histMap Φ H₀ X) (histMap Φ H₀ Y) :=
  obsEquiv_path_of_subset_contClass hsc (subset_contClass h𝔅 hH₀) h

/-! ## Rapport entre équivalence ancrée et équivalence ordinaire (enrichissements E1 à E3) -/

/-- **E2** : sur `𝔐`, l'équivalence ancrée complète est l'intersection des préimages de
`∼_{𝔐,𝔯}` par les transformations `Φ_{𝓗₀}`. -/
theorem anchoredEquivAll_univ_iff (hsc : IsSuffixCompatible M ω ωfin) (X Y : 𝔛) :
    AnchoredEquivAll M ωfin univ X Y ↔ ∀ H₀ : FreeMonoid E,
      ObsEquiv (pathResponse M ω) univ (histMap Φ H₀ X) (histMap Φ H₀ Y) := by
  simpa using anchoredEquivAll_iff hsc univ X Y

/-- **E1, maximalité** : toute relation `r` compatible avec l'action déclarée des histoires et
contenue dans `∼_{𝔐,𝔯}` est contenue dans l'équivalence ancrée complète. Avec
`nerode_congruence_anchored` et `obsEquiv_of_anchoredEquivAll`, l'équivalence ancrée complète
est la plus grande telle relation. La maximalité est relative à cette action et à cette
inclusion seulement. -/
theorem le_anchoredEquivAll_of_congruence (hsc : IsSuffixCompatible M ω ωfin)
    (r : 𝔛 → 𝔛 → Prop) (hcong : ∀ X Y, r X Y → ∀ H₁, r (histMap Φ H₁ X) (histMap Φ H₁ Y))
    (hle : ∀ X Y, r X Y → ObsEquiv (pathResponse M ω) univ X Y) {X Y : 𝔛} (h : r X Y) :
    AnchoredEquivAll M ωfin univ X Y :=
  (anchoredEquivAll_univ_iff hsc X Y).2 fun H₀ => hle _ _ (hcong X Y h H₀)

/-- **E3, critère de coïncidence** : l'équivalence ancrée complète et `∼_{𝔐,𝔯}` coïncident si et
seulement si `∼_{𝔐,𝔯}` est déjà une congruence. -/
theorem anchoredEquivAll_eq_iff (hsc : IsSuffixCompatible M ω ωfin) :
    (∀ X Y, AnchoredEquivAll M ωfin univ X Y ↔ ObsEquiv (pathResponse M ω) univ X Y) ↔
      (∀ X Y, ObsEquiv (pathResponse M ω) univ X Y → ∀ H₀ : FreeMonoid E,
        ObsEquiv (pathResponse M ω) univ (histMap Φ H₀ X) (histMap Φ H₀ Y)) := by
  constructor
  · intro h X Y hXY H₀
    exact (h _ _).1 (nerode_congruence_anchored hsc ((h X Y).2 hXY) H₀)
  · intro hcong X Y
    exact ⟨obsEquiv_of_anchoredEquivAll hsc, fun hXY =>
      le_anchoredEquivAll_of_congruence hsc _ hcong (fun _ _ h => h) hXY⟩

/-! ## Setoïde et quotient ancrés, projection naturelle (enrichissement E4) -/

/-- Setoïde de l'équivalence ancrée sur toutes les coupes de `𝔐`. -/
def anchoredSetoid (M : ExecModel Φ Ex) (ωfin : SplitExec M → 𝒴) : Setoid 𝔛 where
  r := AnchoredEquivAll M ωfin univ
  iseqv := anchoredEquivAll_equivalence M ωfin univ

/-- **Quotient comportemental complet ancré** `𝔛/∼^{anc}_{𝔐,𝔯}` (notation `∼^{anc}` propre à la
documentation). Aucune structure n'y est posée. -/
abbrev AnchoredQuotient (M : ExecModel Φ Ex) (ωfin : SplitExec M → 𝒴) : Type _ :=
  Quotient (anchoredSetoid M ωfin)

/-- **Projection naturelle** du quotient comportemental complet ancré vers le quotient
d'observation complet, `[X]^{anc} ↦ [X]_{𝔐,𝔯}`, bien définie par
`obsEquiv_of_anchoredEquivAll`. Aucune injectivité n'est supposée. -/
def anchoredToObs (hsc : IsSuffixCompatible M ω ωfin) :
    AnchoredQuotient M ωfin → ObsQuotient (pathResponse M ω) univ :=
  Quot.factor _ _ fun _ _ h => obsSetoid_r_iff.2 (obsEquiv_of_anchoredEquivAll hsc h)

theorem anchoredToObs_mk (hsc : IsSuffixCompatible M ω ωfin) (X : 𝔛) :
    anchoredToObs hsc (Quotient.mk _ X) = obsMk (pathResponse M ω) univ X := rfl

/-- **E4** : la projection naturelle est surjective. -/
theorem anchoredToObs_surjective (hsc : IsSuffixCompatible M ω ωfin) :
    Function.Surjective (anchoredToObs hsc) := by
  intro q
  induction q using ObsQuotient.ind with
  | h X => exact ⟨Quotient.mk _ X, rfl⟩

/-- La projection naturelle est injective si et seulement si les deux relations coïncident sur
les paires, c'est-à-dire (E3) si et seulement si `∼_{𝔐,𝔯}` est une congruence. -/
theorem anchoredToObs_injective_iff (hsc : IsSuffixCompatible M ω ωfin) :
    Function.Injective (anchoredToObs hsc) ↔
      ∀ X Y, ObsEquiv (pathResponse M ω) univ X Y → AnchoredEquivAll M ωfin univ X Y := by
  constructor
  · intro hinj X Y hXY
    have : anchoredToObs hsc (Quotient.mk (anchoredSetoid M ωfin) X)
        = anchoredToObs hsc (Quotient.mk (anchoredSetoid M ωfin) Y) := by
      rw [anchoredToObs_mk, anchoredToObs_mk]; exact obsMk_eq_iff.2 hXY
    exact Quotient.exact (hinj this)
  · intro h q q' hqq'
    induction q using Quotient.inductionOn with
    | h X => induction q' using Quotient.inductionOn with
      | h Y =>
        rw [anchoredToObs_mk, anchoredToObs_mk, obsMk_eq_iff] at hqq'
        exact Quotient.sound (h X Y hqq')

/-! ## CE2 : échec de la congruence ordinaire pour une lecture compatible au suffixe

États `0 = x`, `1 = y`, `2 = x'`, `3 = y'` ; un seul épisode `e = ()`, avec `Φ_e x = x'`,
`Φ_e y = y'`, `x'` et `y'` fixes ; un épisode produit un événement depuis tout état sauf `y'`.
Exécution : liste des indicateurs d'événement par épisode (`Ex = List Bool`), segments toujours
compatibles, concaténation `++`. Lecture `ω = List.any id` (« au moins un événement »), ancrée de
façon compatible au suffixe. -/

namespace CE2

/-- Transitions de CE2. -/
def Φ₂ : Unit → Fin 4 → Fin 4 := fun _ s => if s = 0 then 2 else if s = 1 then 3 else s

/-- Un épisode produit un événement depuis `x`, `y`, `x'`, mais pas depuis `y'`. -/
def ev (s : Fin 4) : Bool := decide (s ≠ 3)

/-- Trace des événements le long d'une liste d'épisodes. -/
def trace : List Unit → Fin 4 → List Bool
  | [], _ => []
  | e :: l, s => ev s :: trace l (Φ₂ e s)

theorem trace_append (l₁ l₂ : List Unit) (s : Fin 4) :
    trace (l₁ ++ l₂) s = trace l₁ s ++ trace l₂ (l₁.foldl (fun x e => Φ₂ e x) s) := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons e l ih => simp [trace, ih]

/-- Modèle d'exécution de CE2 ; l'axiome de concaténation est **démontré**. -/
def M₂ : ExecModel Φ₂ (List Bool) where
  Exec H s := trace H.toList s
  Compat _ _ := True
  concat a b _ := a ++ b
  exec_compat _ _ _ := trivial
  exec_mul H₁ H₂ s := by simp [FreeMonoid.toList_mul, trace_append, histMap]

/-- Lecture de chemin « au moins un événement ». -/
def ω₂ (L : List Bool) : Bool := L.any id

/-- Ancrage compatible au suffixe de `ω₂`. -/
def ωfin₂ : SplitExec M₂ → Bool := suffixAnchoring M₂ ω₂

/-- CE2 satisfait l'hypothèse mise à l'épreuve : l'ancrage est compatible au suffixe. -/
theorem suffixCompatible : IsSuffixCompatible M₂ ω₂ ωfin₂ :=
  isSuffixCompatible_suffixAnchoring M₂ ω₂

/-- Équivalence ordinaire initiale : `x ∼_{𝔐,𝔯} y`. -/
theorem obsEquiv_xy : ObsEquiv (pathResponse M₂ ω₂) univ (0 : Fin 4) 1 := by
  intro H _
  cases H using FreeMonoid.recOn with
  | _ l => cases l <;> rfl

/-- Non-conservation après préfixage par `e` : `Φ_e x ≁_{𝔐,𝔯} Φ_e y`. -/
theorem not_obsEquiv_after :
    ¬ ObsEquiv (pathResponse M₂ ω₂) univ (histMap Φ₂ (FreeMonoid.of ()) 0)
      (histMap Φ₂ (FreeMonoid.of ()) 1) := by
  intro h
  have := h (FreeMonoid.of ()) trivial
  revert this; decide

/-- **Remarque de N1** : pour une lecture de chemin compatible au suffixe, `∼_{𝔐,𝔯}` n'est pas
une congruence en général. -/
theorem not_congruence :
    ¬ ∀ X Y : Fin 4, ObsEquiv (pathResponse M₂ ω₂) univ X Y → ∀ H₀ : FreeMonoid Unit,
      ObsEquiv (pathResponse M₂ ω₂) univ (histMap Φ₂ H₀ X) (histMap Φ₂ H₀ Y) :=
  fun h => not_obsEquiv_after (h 0 1 obsEquiv_xy (FreeMonoid.of ()))

/-- `x` et `y` ne sont pas équivalents ancrés. -/
theorem not_anchoredEquivAll_xy : ¬ AnchoredEquivAll M₂ ωfin₂ univ (0 : Fin 4) 1 := by
  intro h
  exact not_obsEquiv_after ((anchoredEquiv_iff suffixCompatible univ _ 0 1).1 (h _))

/-- **E6, distinction stricte** : l'équivalence ancrée complète est strictement contenue dans
l'équivalence ordinaire. -/
theorem strict :
    ∃ X Y : Fin 4, ObsEquiv (pathResponse M₂ ω₂) univ X Y ∧
      ¬ AnchoredEquivAll M₂ ωfin₂ univ X Y :=
  ⟨0, 1, obsEquiv_xy, not_anchoredEquivAll_xy⟩

/-- **E4** : la projection naturelle du quotient ancré vers le quotient d'observation complet
n'est pas injective. -/
theorem not_injective_anchoredToObs : ¬ Function.Injective (anchoredToObs suffixCompatible) := by
  rw [anchoredToObs_injective_iff]
  exact fun h => not_anchoredEquivAll_xy (h 0 1 obsEquiv_xy)

end CE2

end IWS.AnnexG
