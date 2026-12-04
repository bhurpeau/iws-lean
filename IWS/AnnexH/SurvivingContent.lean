import IWS.AnnexH.Framework
import IWS.AnnexG.PrefixTransport

/-!
# Annexe H, HK1b : réduction au contenu survivant, composition et compression

Référence : `Volume_I/Annexes/IWS_ANNEXE_H.tex` au tag `iws-notations-v1.0`,
`thm:H-contenu-survivant` (`eq:annexe-H-theoreme-reduction`), `cor:H-prediction-prefixe`
(`eq:annexe-H-composition`, `eq:annexe-H-carte-ecriture`), `cor:H-compression-sous-critique`
(`eq:annexe-H-compression-equivalence`). Dossier : `docs/HIJK/HK0_conception.md`, § 2 et § 15.

## Notation et raccord au manuscrit (arbitrage A-6)

Le préfixe est écrit `𝒜 · g · 𝒫`, avec la regraine `g` **explicite**. Le préfixe complet du
manuscrit (épisodes actifs, délai d'extinction et regraine) est `𝒜_complet = 𝒜 · g` ; l'hypothèse
« le préfixe conduit au régime d'extinction exacte » porte sur l'état atteint **avant** la
regraine, `histMap Φ 𝒜 X₀ ∈ Extinct`. La carte totale d'écriture est
`writeMap Φ 𝒜 X₀ = content (histMap Φ 𝒜 X₀)` ; (E1) garantit que la regraine la préserve.

## Lectures

* terminales : identité de transport `terminalResponse_transport` (G4), sans hypothèse ;
* de chemin : réponse **ancrée** à la coupe `(𝒜 · g, 𝒫)`, sous **compatibilité au suffixe**, par
  `anchoredResponse_eq_of_suffixCompatible` (G4).

Seule l'identité de transport est utilisée. Aucun transport d'une équivalence ordinaire de chemin
n'est invoqué (correction S1 préservée).

## Ce qui n'est pas fait ici

* La superposition linéaire des résidus (`eq:annexe-H-superposition`) relève de la dynamique
  concrète : seule l'implication abstraite de `cor:H-compression-sous-critique` est formalisée.
* L'extinction approchée (`prop:H-extinction-approchee`) n'est pas formalisée.
* L'accessibilité effective de l'extinction est une **hypothèse** de chaque énoncé ; aucune
  existence générale d'histoires réalisant l'extinction n'est affirmée.
-/

namespace IWS.AnnexH

open IWS.AnnexG

variable {E Y P S O 𝒴 : Type*} [Zero P]

/-- **Carte totale d'écriture** (`eq:annexe-H-carte-ecriture`) : contenu atteint après le
préfixe `𝒜` (avant regraine). -/
def writeMap (Φ : E → Y × P × S × O → Y × P × S × O) (A : FreeMonoid E) (X₀ : Y × P × S × O) :
    S :=
  content (histMap Φ A X₀)

/-- **`thm:H-contenu-survivant`.** Sous (E1), (E2) pour l'état regrainé et (E3) sur la classe
`𝔓`, la réponse à toute sonde de `𝔓` après la regraine est la carte de réponse de la sonde nue
évaluée au contenu survivant. -/
theorem response_regraine_eq_omegaH {Φ : E → Y × P × S × O → Y × P × S × O} {g : E} {y₀ : Y}
    {R : Y × P × S × O → FreeMonoid E → 𝒴} {𝔓 : Set (FreeMonoid E)}
    (hE1 : IsRegraine Φ g y₀) (hE3 : E3Resp R 𝔓 y₀) (o₀ : O) {X : Y × P × S × O}
    (hX : X ∈ Extinct) {Pr : FreeMonoid E} (hPr : Pr ∈ 𝔓) :
    R (Φ g X) Pr = omegaH R y₀ o₀ Pr (content X) := by
  rw [regraine_eq_reduced hE1 hX]
  exact hE3 Pr hPr _ _ _

/-- **`eq:annexe-H-theoreme-reduction`, forme existentielle du manuscrit.** Il existe une carte
`Ω : S → 𝒴` telle que la réponse après regraine de tout état éteint soit `Ω` du contenu. La
donnée d'une valeur `o₀` des variables omises sert à **définir** `Ω` (PD-H1). -/
theorem exists_responseMap {Φ : E → Y × P × S × O → Y × P × S × O} {g : E} {y₀ : Y}
    {R : Y × P × S × O → FreeMonoid E → 𝒴} {𝔓 : Set (FreeMonoid E)}
    (hE1 : IsRegraine Φ g y₀) (hE3 : E3Resp R 𝔓 y₀) (o₀ : O) {Pr : FreeMonoid E}
    (hPr : Pr ∈ 𝔓) :
    ∃ Ω : S → 𝒴, ∀ X ∈ (Extinct : Set (Y × P × S × O)), R (Φ g X) Pr = Ω (content X) :=
  ⟨omegaH R y₀ o₀ Pr, fun _ hX => response_regraine_eq_omegaH hE1 hE3 o₀ hX hPr⟩

/-- **`cor:H-prediction-prefixe`, lecture terminale** (`eq:annexe-H-composition`). -/
theorem terminal_prefix_eq_omegaH {Φ : E → Y × P × S × O → Y × P × S × O} {g : E} {y₀ : Y}
    {τ : Y × P × S × O → 𝒴} {𝔓 : Set (FreeMonoid E)} (hE1 : IsRegraine Φ g y₀)
    (hE3 : E3Resp (terminalResponse Φ τ) 𝔓 y₀) (o₀ : O) (X₀ : Y × P × S × O) (A : FreeMonoid E)
    (hA : histMap Φ A X₀ ∈ Extinct) {Pr : FreeMonoid E} (hPr : Pr ∈ 𝔓) :
    terminalResponse Φ τ X₀ (A * FreeMonoid.of g * Pr) =
      omegaH (terminalResponse Φ τ) y₀ o₀ Pr (writeMap Φ A X₀) := by
  rw [← terminalResponse_transport, histMap_mul_apply, histMap_of]
  exact response_regraine_eq_omegaH hE1 hE3 o₀ hA hPr

/-- **`cor:H-prediction-prefixe`, lecture de chemin ancrée compatible au suffixe.** La réponse est
la lecture ancrée de la coupe `(𝒜 · g, 𝒫)` ; seule l'identité de transport de G4 est utilisée. -/
theorem anchored_prefix_eq_omegaH {Φ : E → Y × P × S × O → Y × P × S × O} {Ex : Type*}
    {M : ExecModel Φ Ex} {ω : Ex → 𝒴} {ωfin : SplitExec M → 𝒴} {g : E} {y₀ : Y}
    {𝔓 : Set (FreeMonoid E)} (hsc : IsSuffixCompatible M ω ωfin) (hE1 : IsRegraine Φ g y₀)
    (hE3 : E3Resp (pathResponse M ω) 𝔓 y₀) (o₀ : O) (X₀ : Y × P × S × O) (A : FreeMonoid E)
    (hA : histMap Φ A X₀ ∈ Extinct) {Pr : FreeMonoid E} (hPr : Pr ∈ 𝔓) :
    anchoredResponse M ωfin X₀ (A * FreeMonoid.of g) Pr =
      omegaH (pathResponse M ω) y₀ o₀ Pr (writeMap Φ A X₀) := by
  rw [anchoredResponse_eq_of_suffixCompatible hsc, histMap_mul_apply, histMap_of]
  exact response_regraine_eq_omegaH hE1 hE3 o₀ hA hPr

/-- **`cor:H-compression-sous-critique`, périmètre abstrait, lecture terminale.** Deux préfixes
qui conduisent à l'extinction exacte avec le même contenu survivant ont la même réponse à toute
sonde de `𝔓` placée après la regraine. Aucune linéarité n'est utilisée. -/
theorem terminal_compression {Φ : E → Y × P × S × O → Y × P × S × O} {g : E} {y₀ : Y}
    {τ : Y × P × S × O → 𝒴} {𝔓 : Set (FreeMonoid E)} (hE1 : IsRegraine Φ g y₀)
    (hE3 : E3Resp (terminalResponse Φ τ) 𝔓 y₀) {X₀ X₀' : Y × P × S × O} {A A' : FreeMonoid E}
    (hA : histMap Φ A X₀ ∈ Extinct) (hA' : histMap Φ A' X₀' ∈ Extinct)
    (hs : writeMap Φ A X₀ = writeMap Φ A' X₀') {Pr : FreeMonoid E} (hPr : Pr ∈ 𝔓) :
    terminalResponse Φ τ X₀ (A * FreeMonoid.of g * Pr) =
      terminalResponse Φ τ X₀' (A' * FreeMonoid.of g * Pr) := by
  rw [terminal_prefix_eq_omegaH hE1 hE3 X₀.2.2.2 X₀ A hA hPr,
    terminal_prefix_eq_omegaH hE1 hE3 X₀.2.2.2 X₀' A' hA' hPr, hs]

/-- **Injection du contenu** (`cor:H-compression-sous-critique`, « en particulier ») : injecter le
contenu survivant dans un système regrainé éteint `(y₀, 0, s, o)`, pour toute valeur `o` des
variables omises, reproduit la réponse de l'histoire complète. -/
theorem terminal_injection {Φ : E → Y × P × S × O → Y × P × S × O} {g : E} {y₀ : Y}
    {τ : Y × P × S × O → 𝒴} {𝔓 : Set (FreeMonoid E)} (hE1 : IsRegraine Φ g y₀)
    (hE3 : E3Resp (terminalResponse Φ τ) 𝔓 y₀) (X₀ : Y × P × S × O) (A : FreeMonoid E)
    (hA : histMap Φ A X₀ ∈ Extinct) (o : O) {Pr : FreeMonoid E} (hPr : Pr ∈ 𝔓) :
    terminalResponse Φ τ X₀ (A * FreeMonoid.of g * Pr) =
      terminalResponse Φ τ (y₀, 0, writeMap Φ A X₀, o) Pr :=
  terminal_prefix_eq_omegaH hE1 hE3 o X₀ A hA hPr

/-- **`cor:H-compression-sous-critique`, lecture de chemin ancrée compatible au suffixe.** -/
theorem anchored_compression {Φ : E → Y × P × S × O → Y × P × S × O} {Ex : Type*}
    {M : ExecModel Φ Ex} {ω : Ex → 𝒴} {ωfin : SplitExec M → 𝒴} {g : E} {y₀ : Y}
    {𝔓 : Set (FreeMonoid E)} (hsc : IsSuffixCompatible M ω ωfin) (hE1 : IsRegraine Φ g y₀)
    (hE3 : E3Resp (pathResponse M ω) 𝔓 y₀) {X₀ X₀' : Y × P × S × O} {A A' : FreeMonoid E}
    (hA : histMap Φ A X₀ ∈ Extinct) (hA' : histMap Φ A' X₀' ∈ Extinct)
    (hs : writeMap Φ A X₀ = writeMap Φ A' X₀') {Pr : FreeMonoid E} (hPr : Pr ∈ 𝔓) :
    anchoredResponse M ωfin X₀ (A * FreeMonoid.of g) Pr =
      anchoredResponse M ωfin X₀' (A' * FreeMonoid.of g) Pr := by
  rw [anchored_prefix_eq_omegaH hsc hE1 hE3 X₀.2.2.2 X₀ A hA hPr,
    anchored_prefix_eq_omegaH hsc hE1 hE3 X₀.2.2.2 X₀' A' hA' hPr, hs]

end IWS.AnnexH
