import IWS.AnnexG.Histories
import Mathlib.Order.Setoid.Basic

/-!
# Annexe G, G3 : application globale de réponse, équivalence et quotient d'observation

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
section `annexe-histoires-equivalence`, `eq:annexe-G-equivalence`. Dossier de conception :
`docs/AnnexG/G0_conception.md`, § 2 (G3).

## Couche réponse

Ce module ne porte que sur une famille de réponses `R : 𝔛 → 𝔐 → 𝒴`, `R X 𝓗 = 𝓡_X^𝔯(𝓗)`, et sur
une classe déclarée `𝔅`. Il n'importe ni `Executions` ni `Readouts` et n'utilise ni `Φ` ni
`Exec` : aucune hypothèse dynamique n'intervient. Les réponses terminales, de chemin ou ancrées à
préfixe fixé de G2 en sont des instances.

* `globalResponse R 𝔅 = 𝓡^{𝔅,𝔯} : 𝔛 → (𝔅 → 𝒴)`, application globale de réponse, à valeurs dans
  l'ensemble des applications de `𝔅` dans `𝒴`, sans structure supplémentaire.
* `ObsEquiv R 𝔅 X Y` : `X ∼_{𝔅,𝔯} Y` (`eq:annexe-G-equivalence`), égalité des réponses sur `𝔅`.
* `obsSetoid R 𝔅` : noyau de `globalResponse R 𝔅` (`Setoid.ker`).
* `ObsQuotient R 𝔅 = 𝔛/∼_{𝔅,𝔯}`, `obsMk R 𝔅 X = [X]_{𝔅,𝔯}` (projection canonique).
* `ObsQuotient.response` : factorisation injective de `𝓡^{𝔅,𝔯}` par le quotient, et
  `obsQuotientEquivRange` : bijection **ensembliste** canonique du quotient sur l'**image** de
  `𝓡^{𝔅,𝔯}` (et non sur le codomaine entier `𝔅 → 𝒴` : une famille de réponses quelconque n'est
  pas supposée réalisée).

## Ce qui n'est pas supposé

* Aucune fermeture de `𝔅` (préfixes, continuation), aucune non-vacuité. Pour `𝔅 = ∅`, toutes les
  réalisations sont équivalentes et le quotient a au plus un élément (`obsEquiv_empty`,
  `obsQuotient_subsingleton_empty`).
* Aucune structure topologique, métrique ou algébrique sur `𝒴`, sur `𝔅 → 𝒴` ni sur le quotient.
* `R` est totale sur `𝔐` (choix technique T2 du dossier) ; ses valeurs hors de `𝔅` ne sont
  jamais lues (`obsEquiv_congr`). Cela ne dit rien de l'exécutabilité hors de `𝔅`.
* L'équivalence est **relative au couple** `(𝔅, 𝔯)`, représenté par `(𝔅, R)` : une même paire
  peut être confondue pour un couple et séparée pour un autre (`obsEquiv_relative`).
* `𝔛` reste un domaine déclaré quelconque, et `𝔅` une classe **commune** (signalement COL-EQ-01,
  non résolu : aucune clause d'égalité de domaines individuels).
* Aucun résultat de transport, d'équivalence ancrée (G4), de Nerode (G5), de monotonie (G6) ni de
  système inverse (G7) n'est établi ici. Le vocabulaire « quotient de Nerode » n'est pas employé.
-/

namespace IWS.AnnexG

variable {E 𝔛 𝒴 : Type*}

/-- **Application globale de réponse** `𝓡^{𝔅,𝔯} : 𝔛 → (𝒴_𝔯)^𝔅`,
`X ↦ (𝓡_X^𝔯(𝓗))_{𝓗 ∈ 𝔅}`. Le but est l'ensemble des applications de `𝔅` dans `𝒴`, sans structure
supplémentaire. -/
def globalResponse (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) : 𝔛 → (𝔅 → 𝒴) :=
  fun X H => R X H

/-- **`eq:annexe-G-equivalence`** : `X ∼_{𝔅,𝔯} Y` si les réponses coïncident sur toute la classe
`𝔅`. -/
def ObsEquiv (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) (X Y : 𝔛) : Prop :=
  ∀ H ∈ 𝔅, R X H = R Y H

variable {R R' : 𝔛 → FreeMonoid E → 𝒴} {𝔅 : Set (FreeMonoid E)} {X Y Z : 𝔛}

@[simp] theorem globalResponse_apply (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E))
    (X : 𝔛) (H : 𝔅) : globalResponse R 𝔅 X H = R X H := rfl

/-- `X ∼_{𝔅,𝔯} Y ⇔ 𝓡^{𝔅,𝔯}(X) = 𝓡^{𝔅,𝔯}(Y)`. -/
theorem obsEquiv_iff_globalResponse_eq :
    ObsEquiv R 𝔅 X Y ↔ globalResponse R 𝔅 X = globalResponse R 𝔅 Y := by
  constructor
  · intro h; funext H; exact h H H.2
  · intro h H hH; exact congrFun h ⟨H, hH⟩

/-! ## Relation d'équivalence -/

@[refl] theorem ObsEquiv.refl (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) (X : 𝔛) :
    ObsEquiv R 𝔅 X X :=
  fun _ _ => rfl

theorem ObsEquiv.symm (h : ObsEquiv R 𝔅 X Y) : ObsEquiv R 𝔅 Y X :=
  fun H hH => (h H hH).symm

theorem ObsEquiv.trans (h₁ : ObsEquiv R 𝔅 X Y) (h₂ : ObsEquiv R 𝔅 Y Z) : ObsEquiv R 𝔅 X Z :=
  fun H hH => (h₁ H hH).trans (h₂ H hH)

/-- `∼_{𝔅,𝔯}` est une relation d'équivalence : c'est l'égalité de deux fonctions sur un même
domaine. -/
theorem obsEquiv_equivalence (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) :
    Equivalence (ObsEquiv R 𝔅) :=
  ⟨ObsEquiv.refl R 𝔅, ObsEquiv.symm, ObsEquiv.trans⟩

/-! ## Setoïde, quotient d'observation et projection canonique -/

/-- Le setoïde d'observation : **noyau** de l'application globale de réponse. -/
def obsSetoid (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) : Setoid 𝔛 :=
  Setoid.ker (globalResponse R 𝔅)

/-- La relation du setoïde d'observation est `∼_{𝔅,𝔯}`. -/
theorem obsSetoid_r_iff : (obsSetoid R 𝔅) X Y ↔ ObsEquiv R 𝔅 X Y := by
  rw [obsSetoid, Setoid.ker_def, obsEquiv_iff_globalResponse_eq]

/-- **Quotient d'observation** `𝔛/∼_{𝔅,𝔯}`. -/
abbrev ObsQuotient (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) : Type _ :=
  Quotient (obsSetoid R 𝔅)

/-- **Projection canonique** `X ↦ [X]_{𝔅,𝔯}`. -/
def obsMk (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) (X : 𝔛) : ObsQuotient R 𝔅 :=
  Quotient.mk (obsSetoid R 𝔅) X

/-- La projection canonique est surjective. -/
theorem obsMk_surjective (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) :
    Function.Surjective (obsMk R 𝔅) :=
  Quotient.mk_surjective

/-- `[X]_{𝔅,𝔯} = [Y]_{𝔅,𝔯} ⇔ X ∼_{𝔅,𝔯} Y`. -/
theorem obsMk_eq_iff : obsMk R 𝔅 X = obsMk R 𝔅 Y ↔ ObsEquiv R 𝔅 X Y := by
  rw [obsMk, obsMk, Quotient.eq, obsSetoid_r_iff]

/-- Récurrence sur le quotient : toute classe est la classe d'une réalisation. -/
@[elab_as_elim]
theorem ObsQuotient.ind {p : ObsQuotient R 𝔅 → Prop} (h : ∀ X, p (obsMk R 𝔅 X))
    (q : ObsQuotient R 𝔅) : p q :=
  Quotient.ind h q

/-- La réponse globale, définie sur le quotient : `[X]_{𝔅,𝔯} ↦ 𝓡^{𝔅,𝔯}(X)`. -/
def ObsQuotient.response (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) :
    ObsQuotient R 𝔅 → (𝔅 → 𝒴) :=
  Quotient.lift (globalResponse R 𝔅) (fun _ _ h => h)

/-- `𝓡^{𝔅,𝔯}` se factorise par la projection canonique. -/
@[simp] theorem ObsQuotient.response_obsMk (X : 𝔛) :
    ObsQuotient.response R 𝔅 (obsMk R 𝔅 X) = globalResponse R 𝔅 X := rfl

theorem ObsQuotient.response_comp_obsMk :
    ObsQuotient.response R 𝔅 ∘ obsMk R 𝔅 = globalResponse R 𝔅 := rfl

/-- La factorisation de `𝓡^{𝔅,𝔯}` par le quotient est injective : deux classes distinctes ont
des réponses globales distinctes. -/
theorem ObsQuotient.response_injective (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) :
    Function.Injective (ObsQuotient.response R 𝔅) := by
  intro q q' h
  induction q using ObsQuotient.ind
  induction q' using ObsQuotient.ind
  exact Quotient.sound h

/-- Bijection **ensembliste** canonique entre le quotient d'observation et l'**image**
`Set.range 𝓡^{𝔅,𝔯}`, qui envoie `[X]_{𝔅,𝔯}` sur `𝓡^{𝔅,𝔯}(X)`.

Portée :
* l'image est en général une partie stricte du codomaine `𝔅 → 𝒴` ; rien n'affirme qu'une
  famille de réponses quelconque est réalisée par un élément de `𝔛` ;
* c'est une équivalence de types (`≃`), sans structure : aucune topologie, métrique ni
  structure algébrique n'est conférée au quotient ou à l'image.

Dépendance axiomatique : `Classical.choice` (autorisé), héritée de
`Setoid.quotientKerEquivRange` de Mathlib, qui choisit un antécédent pour construire la
réciproque. Elle est propre à cette déclaration : la projection canonique, sa surjectivité et
l'injectivité de `ObsQuotient.response` n'en dépendent pas. -/
noncomputable def obsQuotientEquivRange (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) :
    ObsQuotient R 𝔅 ≃ Set.range (globalResponse R 𝔅) :=
  Setoid.quotientKerEquivRange (globalResponse R 𝔅)

/-! ## Dépendance en la classe et en les réponses -/

/-- L'équivalence ne dépend que des réponses sur `𝔅` : les valeurs de `R` hors de `𝔅` ne sont
jamais lues. -/
theorem obsEquiv_congr (h : ∀ X, ∀ H ∈ 𝔅, R X H = R' X H) : ObsEquiv R 𝔅 = ObsEquiv R' 𝔅 := by
  funext X Y
  apply propext
  constructor
  · intro hXY H hH; rw [← h X H hH, ← h Y H hH]; exact hXY H hH
  · intro hXY H hH; rw [h X H hH, h Y H hH]; exact hXY H hH

/-- **Budget vide** : pour `𝔅 = ∅`, toutes les réalisations sont équivalentes. -/
theorem obsEquiv_empty (R : 𝔛 → FreeMonoid E → 𝒴) (X Y : 𝔛) : ObsEquiv R ∅ X Y :=
  fun _ hH => hH.elim

/-- Pour `𝔅 = ∅`, le quotient d'observation a au plus un élément. -/
theorem obsQuotient_subsingleton_empty (R : 𝔛 → FreeMonoid E → 𝒴) :
    Subsingleton (ObsQuotient R (∅ : Set (FreeMonoid E))) :=
  ⟨fun q q' => by
    induction q using ObsQuotient.ind with | h X => ?_
    induction q' using ObsQuotient.ind with | h Y => ?_
    exact obsMk_eq_iff.2 (obsEquiv_empty R X Y)⟩

/-- Équivalence sur une réunion de classes : `∼_{⋃ 𝔅ₖ}` est l'intersection des `∼_{𝔅ₖ}`. -/
theorem obsEquiv_iUnion {ι : Sort*} (𝔅 : ι → Set (FreeMonoid E)) :
    ObsEquiv R (⋃ k, 𝔅 k) X Y ↔ ∀ k, ObsEquiv R (𝔅 k) X Y := by
  constructor
  · intro h k H hH; exact h H (Set.mem_iUnion.2 ⟨k, hH⟩)
  · intro h H hH
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hH
    exact h k H hk

/-- **Caractère relatif de l'équivalence au couple `(𝔅, 𝔯)`.** Une même paire de réalisations
peut être confondue relativement à un couple et séparée relativement à un autre : ici
`false` et `true` sont confondues par une lecture constante et séparées par la lecture
`X ↦ X` sur `𝔐` ; elles sont aussi confondues par cette dernière lecture sur la classe vide. -/
theorem obsEquiv_relative :
    ObsEquiv (fun (_ : Bool) (_ : FreeMonoid E) => ()) Set.univ false true ∧
      ¬ ObsEquiv (fun (X : Bool) (_ : FreeMonoid E) => X) Set.univ false true ∧
      ObsEquiv (fun (X : Bool) (_ : FreeMonoid E) => X) ∅ false true := by
  refine ⟨fun _ _ => rfl, fun h => ?_, obsEquiv_empty _ _ _⟩
  exact Bool.noConfusion (h 1 (Set.mem_univ _))

end IWS.AnnexG
