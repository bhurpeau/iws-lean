import IWS.AnnexG.Readouts

/-!
# Annexe H, HK1b : cadre, regraine, extinction exacte et suffisance comportementale

Référence : `Volume_I/Annexes/IWS_ANNEXE_H.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
sections `annexe-H-cadre` et `annexe-H-hypotheses`, `eq:annexe-H-regraine`,
`eq:annexe-H-etat-reduit`, `eq:annexe-H-definition-omega`. Dossier de conception :
`docs/HIJK/HK0_conception.md`, § 2 et § 15 (arbitrages A-4, A-6).

## Traduction sur trois niveaux

L'état est `Y × P × S × O` : configuration mécanique `y`, variables non survivantes `p`
(regroupant `(p, χ, θ)`), contenu `s`, et variables internes **omises** du résumé `o` (comme
`ssc`), que le manuscrit évoque dans (E3) sans les nommer. Le résumé est `hproj X = (y, p, s)`.

* **N1, structure et dynamique** :
  - (E1) `IsRegraine Φ g y₀` : l'épisode de regraine `g` impose `y₀` et préserve `(p, s)`, sans
    contrainte sur `o` ;
  - (E2) `Extinct` : le **régime** d'extinction exacte `p = 0`, ensemble d'états. Son
    **accessibilité effective** par une histoire donnée est une hypothèse séparée de chaque
    énoncé (`histMap Φ 𝒜 X₀ ∈ Extinct`) ; aucune existence générale n'est affirmée ;
  - (E3) dynamique `E3Dyn Φ Ψ` : la partie `(y, p, s)` des transitions ne lit pas `o`. C'est
    l'**autonomie dynamique du résumé**, condition **suffisante** de (E3), non équivalente.
* **N3, observation** : (E3) littérale `E3Resp R 𝔓 y₀`, **suffisance comportementale** relative à
  une **classe déclarée de sondes** `𝔓` : sur les états regrainés éteints, la réponse à toute
  sonde de `𝔓` ne dépend pas des variables omises.

`omegaH` est la construction **explicite** de `eq:annexe-H-definition-omega`, avec la valeur de
référence `o₀` des variables omises rendue visible (précision PD-H1) ; elle ne dépend pas de `o₀`
sous (E3) (`omegaH_indep`). Aucun choix (G9) n'intervient.

O1 (déterminisme) est porté par le typage de G.
-/

namespace IWS.AnnexH

open IWS.AnnexG

variable {E Y P S O 𝒴 : Type*}

/-- Résidu non survivant `p` de l'état `(y, p, s, o)`. -/
def residual (X : Y × P × S × O) : P := X.2.1

/-- Contenu `s` de l'état `(y, p, s, o)`. -/
def content (X : Y × P × S × O) : S := X.2.2.1

/-- Résumé `(y, p, s)` de l'état `(y, p, s, o)`. -/
def hproj (X : Y × P × S × O) : Y × P × S := (X.1, X.2.1, X.2.2.1)

@[simp] theorem residual_mk (y : Y) (p : P) (s : S) (o : O) : residual (y, p, s, o) = p := rfl
@[simp] theorem content_mk (y : Y) (p : P) (s : S) (o : O) : content (y, p, s, o) = s := rfl
@[simp] theorem hproj_mk (y : Y) (p : P) (s : S) (o : O) : hproj (y, p, s, o) = (y, p, s) := rfl

/-- **(E1), regraine canonique** (`eq:annexe-H-regraine`), au niveau des transitions : l'épisode
`g` impose l'état mécanique `y₀` et préserve `(p, s)`. Aucune contrainte sur `o`. -/
def IsRegraine (Φ : E → Y × P × S × O → Y × P × S × O) (g : E) (y₀ : Y) : Prop :=
  ∀ X, hproj (Φ g X) = (y₀, residual X, content X)

/-- **(E2), régime d'extinction exacte** : les variables non survivantes sont nulles. -/
def Extinct [Zero P] : Set (Y × P × S × O) := {X | residual X = 0}

/-- **(E3), forme littérale (N3)** : sur les états regrainés éteints `(y₀, 0, s, o)`, la réponse à
toute sonde de la classe déclarée `𝔓` ne dépend pas des variables omises. -/
def E3Resp [Zero P] (R : Y × P × S × O → FreeMonoid E → 𝒴) (𝔓 : Set (FreeMonoid E)) (y₀ : Y) :
    Prop :=
  ∀ Pr ∈ 𝔓, ∀ (s : S) (o o' : O), R (y₀, 0, s, o) Pr = R (y₀, 0, s, o') Pr

/-- **(E3), forme dynamique (N1)** : autonomie dynamique du résumé ; la partie `(y, p, s)` de
chaque transition est une fonction `Ψ e` du seul résumé. -/
def E3Dyn (Φ : E → Y × P × S × O → Y × P × S × O) (Ψ : E → Y × P × S → Y × P × S) : Prop :=
  ∀ e X, hproj (Φ e X) = Ψ e (hproj X)

/-- **Carte de réponse de la sonde nue** (`eq:annexe-H-definition-omega`) :
`Ω_Pr(s) := 𝓡_{(y₀, 0, s, o₀)}(Pr)`, avec la référence `o₀` des variables omises explicite. -/
def omegaH [Zero P] (R : Y × P × S × O → FreeMonoid E → 𝒴) (y₀ : Y) (o₀ : O) (Pr : FreeMonoid E)
    (s : S) : 𝒴 :=
  R (y₀, 0, s, o₀) Pr

/-- **PD-H1.** Sous (E3), la carte de réponse ne dépend pas de la référence `o₀`, pour toute sonde
de la classe déclarée. -/
theorem omegaH_indep [Zero P] {R : Y × P × S × O → FreeMonoid E → 𝒴} {𝔓 : Set (FreeMonoid E)}
    {y₀ : Y} (hE3 : E3Resp R 𝔓 y₀) (o₀ o₁ : O) {Pr : FreeMonoid E} (hPr : Pr ∈ 𝔓) :
    omegaH R y₀ o₀ Pr = omegaH R y₀ o₁ Pr :=
  funext fun s => hE3 Pr hPr s o₀ o₁

/-- Sous (E1), si l'état est éteint, l'état regrainé est l'état réduit `(y₀, 0, s, o')`
(`eq:annexe-H-etat-reduit`), pour une valeur `o'` des variables omises que (E1) ne contrôle pas. -/
theorem regraine_eq_reduced [Zero P] {Φ : E → Y × P × S × O → Y × P × S × O} {g : E} {y₀ : Y}
    (hE1 : IsRegraine Φ g y₀) {X : Y × P × S × O} (hX : X ∈ Extinct) :
    Φ g X = (y₀, 0, content X, (Φ g X).2.2.2) := by
  have h := hE1 X
  rw [show residual X = 0 from hX] at h
  have key : ∀ Z : Y × P × S × O, hproj Z = (y₀, 0, content X) →
      Z = (y₀, 0, content X, Z.2.2.2) := by
    rintro ⟨y, p, s, o⟩ hZ
    simp only [hproj_mk, Prod.mk.injEq] at hZ
    obtain ⟨rfl, rfl, rfl⟩ := hZ
    rfl
  exact key _ h

/-- Sous (E3) dynamique, la projection d'une histoire est l'histoire de la dynamique résumée. -/
theorem hproj_histMap {Φ : E → Y × P × S × O → Y × P × S × O} {Ψ : E → Y × P × S → Y × P × S}
    (h : E3Dyn Φ Ψ) (H : FreeMonoid E) (X : Y × P × S × O) :
    hproj (histMap Φ H X) = histMap Ψ H (hproj X) := by
  simp only [histMap]
  induction H.toList generalizing X with
  | nil => rfl
  | cons e l ih => simp only [List.foldl_cons]; rw [ih, h]

/-- **Pont N1 → N3, lectures terminales.** (E3) dynamique entraîne (E3) littérale pour toute
lecture terminale **qui se factorise par le résumé** (`τ ∘ hproj`), sur toute classe de sondes.
La condition de factorisation de la lecture est requise par ce pont. -/
theorem e3Resp_of_e3Dyn [Zero P] {Φ : E → Y × P × S × O → Y × P × S × O}
    {Ψ : E → Y × P × S → Y × P × S} (h : E3Dyn Φ Ψ) (τ : Y × P × S → 𝒴)
    (𝔓 : Set (FreeMonoid E)) (y₀ : Y) :
    E3Resp (terminalResponse Φ (τ ∘ hproj)) 𝔓 y₀ := by
  intro Pr _ s o o'
  simp only [terminalResponse, Function.comp_apply, hproj_histMap h, hproj_mk]

/-- **Pont N1 → N3, lectures de chemin.** L'égalité **intégrale** des exécutions sur `𝔓` est une
condition **suffisante**, potentiellement forte, de (E3) ; elle n'est pas exigée en général. -/
theorem e3Resp_of_exec_eq [Zero P] {Φ : E → Y × P × S × O → Y × P × S × O} {Ex : Type*}
    (M : ExecModel Φ Ex) (ω : Ex → 𝒴) (𝔓 : Set (FreeMonoid E)) (y₀ : Y)
    (h : ∀ Pr ∈ 𝔓, ∀ (s : S) (o o' : O), M.Exec Pr (y₀, 0, s, o) = M.Exec Pr (y₀, 0, s, o')) :
    E3Resp (pathResponse M ω) 𝔓 y₀ := by
  intro Pr hPr s o o'
  simp only [pathResponse, h Pr hPr s o o']

end IWS.AnnexH
