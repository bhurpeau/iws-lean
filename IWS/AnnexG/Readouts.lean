import IWS.AnnexG.Executions
import Mathlib.Order.Defs.Unbundled

/-!
# Annexe G, G2 : lectures terminales, de chemin et ancrées ; raffinement des résolutions

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
section `annexe-histoires-observation` : lecture terminale, lecture de chemin,
`eq:annexe-G-compatibilite-suffixe`, conditions (O1) à (O4). Dossier de conception :
`docs/AnnexG/G0_conception.md`, § 2 (G2), § 3, § 4.1–4.2 et § 6.

## Trois lectures distinctes

* **Terminale** : `terminalResponse Φ τ X 𝓗 = τ_𝔯(Φ_𝓗(X))`. Elle ne lit que l'état terminal,
  par `histMap`, et n'utilise aucune exécution.
* **De chemin intégrale** : `pathResponse M ω X 𝓗 = ω_𝔯(Exec_𝓗(X))`. Elle lit l'exécution
  complète.
* **Ancrée** : `anchoredResponse M ωfin X 𝓗₀ 𝓗 = ω_𝔯^fin(découpage de Exec_{𝓗₀·𝓗}(X) en 𝓗₀)`.
  Elle porte sur une **coupe d'histoire déclarée** `(𝓗₀, 𝓗)`, et non sur le mot `𝓗₀ · 𝓗` :
  `ωfin` lit une `SplitExec`, pas une exécution concaténée. Un même mot a autant de lectures
  ancrées que de factorisations (`anchoredResponse_depends_on_cut`).

Deux conditions sur `ωfin`, relatives à une lecture de chemin `ω` :
* `IsSuffixCompatible ω ωfin` (`eq:annexe-G-compatibilite-suffixe`) : `ωfin(E₀, E) = ω(E)` ;
* `IsIntegralAnchoring ω ωfin` : `ωfin(E₀, E) = ω(E₀ ⌢ E)`.
Le manuscrit écrit `ω^fin(E₀ ⌢ E)` ; la formalisation fait lire à `ωfin` la paire découpée, ce
qui ne suppose pas que la coupe soit reconstructible depuis `E₀ ⌢ E` (précision P1 du dossier).

Aucun résultat de transport ni de Nerode n'est établi ici (G4, G5), et aucun quotient n'est
construit (G3).

## Conditions O1 à O4

O1 et O2 sont des **garanties de la construction abstraite** : elles disent ce que le typage
rend impossible dans le modèle formel. Ce ne sont ni des preuves d'existence ou d'unicité des
exécutions d'un modèle concret, ni des preuves de non-invasivité physique d'un protocole réel ;
celles-ci relèvent de l'instanciation et de la modélisation.

* **O1** (exécution et lecture déterminées) : **portée par le typage**. `histMap`, `Exec`, `τ`,
  `ω`, `ωfin` sont des fonctions, donc chaque réponse est une fonction de `(X, 𝓗)`. C'est le
  déterminisme de chaque réalisation, non l'identité des exécutions de réalisations distinctes.
* **O2** (lecture non invasive) : **portée par le typage**. `Φ` et `ExecModel` ne dépendent
  d'aucune résolution ; une lecture est appliquée après coup à `Φ_𝓗(X)` ou à `Exec_𝓗(X)`, et ne
  peut pas modifier la dynamique **formelle**.
* **O2′** (invariance par prolongation de la relaxation) : **obligation d'instanciation, non
  portée**, distincte de O1 et O2. Aucun objet abstrait ne la représente, faute d'une notion abstraite de régime
  terminal ; elle sera énoncée et démontrée pour chaque lecture terminale concrète (G10a).
  Aucun théorème de G ne l'utilise.
* **O3** (raffinement) : **hypothèse explicite** `Refines R₁ R₂`, au niveau des réponses :
  il existe `π` telle que `R₁ = π ∘ R₂`. C'est un préordre (`refines_isPreorder`), **non
  antisymétrique** (`not_antisymm_refines`), et `π` n'est pas unique.
* **O4** (cohérence des projections choisies) : **non imposée**. `Refines` est une proposition
  d'existence, sans projection choisie ; aucune condition `π₃₁ = π₂₁ ∘ π₃₂` n'est requise.

## Signalements documentaires (non résolus)

* **COL-RESP-03** : seules les réponses `𝓡_X^𝔯(𝓗)` sont formalisées. Ni le triplet du livre II
  ni `𝓡_{𝓗₀}(𝔲)` du livre III ne sont représentés, et aucun lemme ne les relie à G.
* **R-G0-23** : `T*`, `g_app`, `𝓐_∞` ne sont pas typés comme des résolutions. Aucun verdict
  d'appropriation n'est défini ; la condition de référence fixée est reportée à G10a.
* **COL-EQ-01** : aucun objet ne représente `∼_N` du volume II ni des domaines admissibles
  individuels ; G repose sur une classe commune.
* **R-G0-17** : le typage donne le déterminisme de chaque réalisation, non l'identité des
  exécutions de deux présentations ; aucune identification n'est faite.
-/

namespace IWS.AnnexG

variable {E 𝔛 Ex 𝒴 𝒴₁ 𝒴₂ : Type*} {Φ : E → 𝔛 → 𝔛}

/-! ## Les trois réponses -/

/-- **Réponse terminale** : `𝓡_X^𝔯(𝓗) = τ_𝔯(Φ_𝓗(X))`. -/
def terminalResponse (Φ : E → 𝔛 → 𝔛) (τ : 𝔛 → 𝒴) (X : 𝔛) (H : FreeMonoid E) : 𝒴 :=
  τ (histMap Φ H X)

/-- **Réponse de chemin intégrale** : `𝓡_X^𝔯(𝓗) = ω_𝔯(Exec_𝓗(X))`. -/
def pathResponse (M : ExecModel Φ Ex) (ω : Ex → 𝒴) (X : 𝔛) (H : FreeMonoid E) : 𝒴 :=
  ω (M.Exec H X)

/-- **Réponse ancrée** sur la coupe déclarée `(𝓗₀, 𝓗)` : la lecture `ωfin` du découpage de
`Exec_{𝓗₀·𝓗}(X)` en `𝓗₀`. -/
def anchoredResponse (M : ExecModel Φ Ex) (ωfin : SplitExec M → 𝒴) (X : 𝔛)
    (H₀ H : FreeMonoid E) : 𝒴 :=
  ωfin (M.split X H₀ H)

/-- **`eq:annexe-G-compatibilite-suffixe`** : la lecture ancrée ne lit que le segment terminal,
`ω^fin(E₀, E) = ω(E)`. -/
def IsSuffixCompatible (M : ExecModel Φ Ex) (ω : Ex → 𝒴) (ωfin : SplitExec M → 𝒴) : Prop :=
  ∀ s : SplitExec M, ωfin s = ω s.term

/-- **Ancrage intégral** : la lecture ancrée relit toute l'exécution composée,
`ω^fin(E₀, E) = ω(E₀ ⌢ E)`. -/
def IsIntegralAnchoring (M : ExecModel Φ Ex) (ω : Ex → 𝒴) (ωfin : SplitExec M → 𝒴) : Prop :=
  ∀ s : SplitExec M, ωfin s = ω (M.concat s.init s.term s.compat)

/-- La lecture ancrée canonique d'une lecture de chemin, compatible au suffixe par
construction. -/
def suffixAnchoring (M : ExecModel Φ Ex) (ω : Ex → 𝒴) : SplitExec M → 𝒴 :=
  fun s => ω s.term

/-- La lecture ancrée intégrale d'une lecture de chemin. -/
def integralAnchoring (M : ExecModel Φ Ex) (ω : Ex → 𝒴) : SplitExec M → 𝒴 :=
  fun s => ω (M.concat s.init s.term s.compat)

theorem isSuffixCompatible_suffixAnchoring (M : ExecModel Φ Ex) (ω : Ex → 𝒴) :
    IsSuffixCompatible M ω (suffixAnchoring M ω) := fun _ => rfl

theorem isIntegralAnchoring_integralAnchoring (M : ExecModel Φ Ex) (ω : Ex → 𝒴) :
    IsIntegralAnchoring M ω (integralAnchoring M ω) := fun _ => rfl

/-- Une lecture ancrée compatible au suffixe est déterminée par `ω`. -/
theorem IsSuffixCompatible.eq_suffixAnchoring {M : ExecModel Φ Ex} {ω : Ex → 𝒴}
    {ωfin : SplitExec M → 𝒴} (h : IsSuffixCompatible M ω ωfin) : ωfin = suffixAnchoring M ω :=
  funext h

/-- Une lecture ancrée intégrale est déterminée par `ω`. -/
theorem IsIntegralAnchoring.eq_integralAnchoring {M : ExecModel Φ Ex} {ω : Ex → 𝒴}
    {ωfin : SplitExec M → 𝒴} (h : IsIntegralAnchoring M ω ωfin) :
    ωfin = integralAnchoring M ω :=
  funext h

/-- Sous ancrage intégral, la réponse ancrée sur `(𝓗₀, 𝓗)` ne dépend que du mot `𝓗₀ · 𝓗` : c'est
la réponse de chemin intégrale de ce mot (seul usage de `concat_split`). -/
theorem anchoredResponse_eq_of_integral {M : ExecModel Φ Ex} {ω : Ex → 𝒴}
    {ωfin : SplitExec M → 𝒴} (h : IsIntegralAnchoring M ω ωfin) (X : 𝔛) (H₀ H : FreeMonoid E) :
    anchoredResponse M ωfin X H₀ H = pathResponse M ω X (H₀ * H) := by
  rw [anchoredResponse, h, M.concat_split, pathResponse]

/-! ## La lecture ancrée dépend de la coupe déclarée -/

/-- **Coupe déclarée et découpe reconstructible.** Dans `lengthModel`, les coupes `(ε, (e))` et
`((e), ε)` du même mot `(e)` ont la même exécution concaténée, mais la lecture ancrée compatible
au suffixe « longueur du segment terminal » leur attribue des valeurs différentes. La lecture
ancrée est donc une fonction de la coupe, et non de l'exécution concaténée. -/
theorem anchoredResponse_depends_on_cut (e : E) (X : 𝔛) :
    (1 : FreeMonoid E) * FreeMonoid.of e = FreeMonoid.of e * 1 ∧
      anchoredResponse (lengthModel E 𝔛) (suffixAnchoring _ id) X 1 (FreeMonoid.of e) ≠
        anchoredResponse (lengthModel E 𝔛) (suffixAnchoring _ id) X (FreeMonoid.of e) 1 := by
  refine ⟨by rw [one_mul, mul_one], ?_⟩
  simp [anchoredResponse, suffixAnchoring, ExecModel.split, lengthModel]

/-! ## O3 : raffinement des réponses -/

/-- **(O3)** `R₂` raffine `R₁` : il existe `π : 𝒴₂ → 𝒴₁` telle que la réponse grossière s'obtienne
par projection de la réponse fine. `π` n'est pas choisie : aucune cohérence (O4) n'est imposée. -/
def Refines (R₁ : 𝔛 → FreeMonoid E → 𝒴₁) (R₂ : 𝔛 → FreeMonoid E → 𝒴₂) : Prop :=
  ∃ π : 𝒴₂ → 𝒴₁, ∀ (X : 𝔛) (H : FreeMonoid E), R₁ X H = π (R₂ X H)

theorem Refines.refl (R : 𝔛 → FreeMonoid E → 𝒴) : Refines R R :=
  ⟨id, fun _ _ => rfl⟩

theorem Refines.trans {𝒴₃ : Type*} {R₁ : 𝔛 → FreeMonoid E → 𝒴₁}
    {R₂ : 𝔛 → FreeMonoid E → 𝒴₂} {R₃ : 𝔛 → FreeMonoid E → 𝒴₃}
    (h₁₂ : Refines R₁ R₂) (h₂₃ : Refines R₂ R₃) : Refines R₁ R₃ := by
  obtain ⟨π₂₁, h₁⟩ := h₁₂
  obtain ⟨π₃₂, h₂⟩ := h₂₃
  exact ⟨π₂₁ ∘ π₃₂, fun X H => by rw [h₁, h₂]; rfl⟩

/-- Sur un type de réponses fixé, le raffinement est un **préordre**. -/
theorem refines_isPreorder : IsPreorder (𝔛 → FreeMonoid E → 𝒴) Refines where
  refl := Refines.refl
  trans _ _ _ := Refines.trans

/-- **Contre-exemple à l'antisymétrie générale du raffinement** : il existe deux réponses
distinctes qui se raffinent mutuellement (ici, deux réponses constantes booléennes échangées par
la négation). Le raffinement n'est donc pas un ordre partiel en général ; cela n'empêche pas que
deux réponses particulières se raffinant mutuellement puissent être égales. -/
theorem not_antisymm_refines [Nonempty 𝔛] :
    ∃ R₁ R₂ : 𝔛 → FreeMonoid E → Bool, Refines R₁ R₂ ∧ Refines R₂ R₁ ∧ R₁ ≠ R₂ := by
  refine ⟨fun _ _ => true, fun _ _ => false, ⟨not, fun _ _ => rfl⟩, ⟨not, fun _ _ => rfl⟩, ?_⟩
  intro h
  obtain ⟨X⟩ := ‹Nonempty 𝔛›
  exact Bool.noConfusion (congrFun (congrFun h X) 1)

/-- Passage du raffinement des lectures terminales à celui des réponses. -/
theorem refines_terminal_of {τ₁ : 𝔛 → 𝒴₁} {τ₂ : 𝔛 → 𝒴₂} {π : 𝒴₂ → 𝒴₁} (hπ : τ₁ = π ∘ τ₂) :
    Refines (terminalResponse Φ τ₁) (terminalResponse Φ τ₂) :=
  ⟨π, fun _ _ => by simp [terminalResponse, hπ]⟩

/-- Passage du raffinement des lectures de chemin à celui des réponses. -/
theorem refines_path_of (M : ExecModel Φ Ex) {ω₁ : Ex → 𝒴₁} {ω₂ : Ex → 𝒴₂} {π : 𝒴₂ → 𝒴₁}
    (hπ : ω₁ = π ∘ ω₂) : Refines (pathResponse M ω₁) (pathResponse M ω₂) :=
  ⟨π, fun _ _ => by simp [pathResponse, hπ]⟩

/-- Passage du raffinement des lectures ancrées à celui des réponses ancrées, à préfixe fixé. -/
theorem refines_anchored_of (M : ExecModel Φ Ex) {ω₁ : SplitExec M → 𝒴₁}
    {ω₂ : SplitExec M → 𝒴₂} {π : 𝒴₂ → 𝒴₁} (hπ : ω₁ = π ∘ ω₂) (H₀ : FreeMonoid E) :
    Refines (fun X H => anchoredResponse M ω₁ X H₀ H)
      (fun X H => anchoredResponse M ω₂ X H₀ H) :=
  ⟨π, fun _ _ => by simp [anchoredResponse, hπ]⟩

/-- Le raffinement des lectures de chemin passe à leurs ancrages compatibles au suffixe. -/
theorem suffixAnchoring_comp (M : ExecModel Φ Ex) (ω₂ : Ex → 𝒴₂) (π : 𝒴₂ → 𝒴₁) :
    suffixAnchoring M (π ∘ ω₂) = π ∘ suffixAnchoring M ω₂ := rfl

end IWS.AnnexG
