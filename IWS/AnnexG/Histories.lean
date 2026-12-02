import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Order.Basic
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Annexe G, G1 : histoires, action chronologique, classes admissibles et budgets

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (IWS,
`6ec4905`), sections `annexe-histoires-monoide`, `annexe-histoires-admissibilite`
(`annexe-histoires-fermetures`, `annexe-histoires-continuations-prefixe`) et
`annexe-histoires-budgets`. Dossier de conception : `docs/AnnexG/G0_conception.md`, § 2 (G1).

## Contenu

* **Histoires.** `𝔐 = 𝓔*` est le monoïde libre `FreeMonoid E` ; l'histoire vide `ε` est `1`,
  la concaténation `𝓗₁ · 𝓗₂` est `H₁ * H₂`.
* **Action chronologique à droite.** `histMap Φ H = Φ_𝓗`, avec
  `Φ_{e₁⋯eₙ} = Φ_{eₙ} ∘ ⋯ ∘ Φ_{e₁}` et `Φ_ε = id` ; `histMap_mul` est
  `eq:annexe-G-composition`.
* **Classes déclarées.** Une classe d'histoires est un `Set (FreeMonoid E)`, sans hypothèse
  (classe minimale). Les deux autres niveaux sont `IsPrefixClosed` et `IsContinuationClosed`.
* **Continuations après un préfixe.** `contClass H₀ 𝔅 = 𝓗₀⁻¹𝔅`
  (`eq:annexe-G-quotient-gauche`).
* **Budgets.** `budget c b = 𝔅_𝐛`, ensemble inférieur d'une complexité `c` à valeurs dans un
  préordre (`eq:annexe-G-budget-vectoriel`) ; budgets vectoriels par l'ordre produit (`Pi`).

## Ce qui n'est pas supposé

* Le domaine `𝔛` des réalisations est un type quelconque : il n'est identifié à aucun espace
  d'états hybride, et aucune structure n'y est requise.
* Les transformations `Φ_e`, et donc `Φ_𝓗`, ne sont supposées ni injectives, ni surjectives, ni
  inversibles, ni distinctes. Pour certaines actions, deux histoires distinctes induisent la
  même transformation (`histMap_eq_of_ne` exhibe une telle action ; ce n'est pas une propriété
  de toutes les actions) : les histoires sont des mots, et ne sont jamais identifiées par leur
  effet.
* L'histoire vide n'appartient pas nécessairement à une classe. Pour une classe préfixe-fermée
  non vide, c'est une **conséquence** (`one_mem_of_isPrefixClosed`), non une hypothèse.
* Fermeture par préfixes et stabilité par continuation sont distinctes : aucune n'implique
  l'autre (`not_isContinuationClosed_budget_length_le_one`, `not_isPrefixClosed_nonempty`).
* La notation `𝓗₀⁻¹𝔅` est ensembliste : `contClass` ne présuppose aucune inversibilité des
  histoires ni des transformations.
* Les délais et regraines sont des lettres de `E` comme les autres (décision D-06, A-H1) ; la
  décomposition `𝓔 = 𝓔_act ∪ 𝒟` n'est utilisée par aucun résultat de G et n'est portée par
  aucun objet. Le monoïde libre n'identifie pas `d_s · d_t` et `d_{s+t}`.

Ce module n'importe que Mathlib : aucune dépendance vers le noyau hybride, les exécutions, les
lectures ni les quotients observationnels.
-/

open Set

namespace IWS.AnnexG

variable {E 𝔛 : Type*}

/-! ## Action chronologique à droite -/

section Action

/-- `Φ_𝓗` : transformation associée à l'histoire `𝓗`, pour l'action chronologique à droite
(section `annexe-histoires-monoide`). Pour `𝓗 = e₁ ⋯ eₙ`, `histMap Φ 𝓗 = Φ_{eₙ} ∘ ⋯ ∘ Φ_{e₁}` :
l'histoire se lit de gauche à droite dans l'ordre chronologique. -/
def histMap (Φ : E → 𝔛 → 𝔛) (H : FreeMonoid E) (X : 𝔛) : 𝔛 :=
  H.toList.foldl (fun x e => Φ e x) X

variable (Φ : E → 𝔛 → 𝔛)

/-- `Φ_ε = Id_𝔛`. -/
@[simp] theorem histMap_one : histMap Φ 1 = id := rfl

@[simp] theorem histMap_one_apply (X : 𝔛) : histMap Φ 1 X = X := rfl

/-- L'histoire réduite à un épisode agit par sa transition : `Φ_{(e)} = Φ_e`. -/
@[simp] theorem histMap_of (e : E) : histMap Φ (FreeMonoid.of e) = Φ e := rfl

/-- **`eq:annexe-G-composition`**, forme ponctuelle :
`Φ_{𝓗₁·𝓗₂}(X) = Φ_{𝓗₂}(Φ_{𝓗₁}(X))`. -/
theorem histMap_mul_apply (H₁ H₂ : FreeMonoid E) (X : 𝔛) :
    histMap Φ (H₁ * H₂) X = histMap Φ H₂ (histMap Φ H₁ X) := by
  simp [histMap, FreeMonoid.toList_mul, List.foldl_append]

/-- **`eq:annexe-G-composition`** : `Φ_{𝓗₁·𝓗₂} = Φ_{𝓗₂} ∘ Φ_{𝓗₁}`. -/
theorem histMap_mul (H₁ H₂ : FreeMonoid E) :
    histMap Φ (H₁ * H₂) = histMap Φ H₂ ∘ histMap Φ H₁ :=
  funext (histMap_mul_apply Φ H₁ H₂)

/-- Ajout d'un épisode en tête : `Φ_{e·𝓗} = Φ_𝓗 ∘ Φ_e`. -/
theorem histMap_of_mul (e : E) (H : FreeMonoid E) :
    histMap Φ (FreeMonoid.of e * H) = histMap Φ H ∘ Φ e := by
  rw [histMap_mul, histMap_of]

/-- Ajout d'un épisode en queue : `Φ_{𝓗·e} = Φ_e ∘ Φ_𝓗`. -/
theorem histMap_mul_of (H : FreeMonoid E) (e : E) :
    histMap Φ (H * FreeMonoid.of e) = Φ e ∘ histMap Φ H := by
  rw [histMap_mul, histMap_of]

/-- Composition de trois histoires, dans l'ordre chronologique. -/
theorem histMap_mul_mul_apply (H₁ H₂ H₃ : FreeMonoid E) (X : 𝔛) :
    histMap Φ (H₁ * H₂ * H₃) X = histMap Φ H₃ (histMap Φ H₂ (histMap Φ H₁ X)) := by
  rw [histMap_mul_apply, histMap_mul_apply]

end Action

/-- **Possibilité de non-injectivité de `𝓗 ↦ Φ_𝓗`.** Il existe des actions pour lesquelles deux
histoires distinctes induisent la même transformation : pour des transitions toutes égales à
l'identité, l'histoire `(e)` et l'histoire vide sont distinctes mais ont la même transformation.

Portée exacte : c'est un **exemple** d'action, et non une propriété de toutes les actions. Il
certifie seulement que la formalisation n'identifie pas deux histoires parce qu'elles induisent
la même transformation ; pour d'autres actions, `𝓗 ↦ Φ_𝓗` peut être injective. -/
theorem histMap_eq_of_ne (e : E) :
    FreeMonoid.of e ≠ (1 : FreeMonoid E) ∧
      histMap (fun _ : E => (id : 𝔛 → 𝔛)) (FreeMonoid.of e) =
        histMap (fun _ : E => (id : 𝔛 → 𝔛)) 1 :=
  ⟨FreeMonoid.of_ne_one e, rfl⟩

/-! ## Niveaux de fermeture des classes déclarées -/

section Closure

/-- **Classe préfixe-fermée** (`annexe-histoires-fermetures`) : pour toute décomposition
`𝓗₁ · 𝓗₂ ∈ 𝔅`, on a `𝓗₁ ∈ 𝔅`. -/
def IsPrefixClosed (𝔅 : Set (FreeMonoid E)) : Prop :=
  ∀ H₁ H₂ : FreeMonoid E, H₁ * H₂ ∈ 𝔅 → H₁ ∈ 𝔅

/-- **Classe stable par continuation** (`annexe-histoires-fermetures`) : pour tous
`𝓗₀, 𝓗 ∈ 𝔅`, `𝓗₀ · 𝓗 ∈ 𝔅`. -/
def IsContinuationClosed (𝔅 : Set (FreeMonoid E)) : Prop :=
  ∀ H₀ ∈ 𝔅, ∀ H ∈ 𝔅, H₀ * H ∈ 𝔅

/-- Une classe préfixe-fermée **non vide** contient l'histoire vide. C'est une conséquence de la
fermeture par préfixes, et non une hypothèse sur les classes. -/
theorem one_mem_of_isPrefixClosed {𝔅 : Set (FreeMonoid E)} (h𝔅 : IsPrefixClosed 𝔅)
    (hne : 𝔅.Nonempty) : (1 : FreeMonoid E) ∈ 𝔅 := by
  obtain ⟨H, hH⟩ := hne
  exact h𝔅 1 H (by simpa using hH)

theorem isPrefixClosed_univ : IsPrefixClosed (univ : Set (FreeMonoid E)) :=
  fun _ _ _ => mem_univ _

theorem isPrefixClosed_empty : IsPrefixClosed (∅ : Set (FreeMonoid E)) :=
  fun _ _ h => h

theorem IsPrefixClosed.inter {𝔅 𝔅' : Set (FreeMonoid E)} (h : IsPrefixClosed 𝔅)
    (h' : IsPrefixClosed 𝔅') : IsPrefixClosed (𝔅 ∩ 𝔅') :=
  fun H₁ H₂ hH => ⟨h H₁ H₂ hH.1, h' H₁ H₂ hH.2⟩

theorem isPrefixClosed_iInter {ι : Sort*} {𝔅 : ι → Set (FreeMonoid E)}
    (h : ∀ i, IsPrefixClosed (𝔅 i)) : IsPrefixClosed (⋂ i, 𝔅 i) :=
  fun H₁ H₂ hH => mem_iInter.2 fun i => h i H₁ H₂ (mem_iInter.1 hH i)

/-- Lorsque `𝔅 = 𝔐`, la stabilité par continuation est automatique. -/
theorem isContinuationClosed_univ : IsContinuationClosed (univ : Set (FreeMonoid E)) :=
  fun _ _ _ _ => mem_univ _

theorem isContinuationClosed_empty : IsContinuationClosed (∅ : Set (FreeMonoid E)) :=
  fun _ h => h.elim

theorem IsContinuationClosed.inter {𝔅 𝔅' : Set (FreeMonoid E)} (h : IsContinuationClosed 𝔅)
    (h' : IsContinuationClosed 𝔅') : IsContinuationClosed (𝔅 ∩ 𝔅') :=
  fun H₀ hH₀ H hH => ⟨h H₀ hH₀.1 H hH.1, h' H₀ hH₀.2 H hH.2⟩

end Closure

/-! ## Classe des continuations après un préfixe -/

section Continuations

/-- **`eq:annexe-G-quotient-gauche`** : `𝓗₀⁻¹𝔅 = {𝓗 ∈ 𝔐 | 𝓗₀ · 𝓗 ∈ 𝔅}`, classe des
continuations admissibles après le préfixe `𝓗₀`. La notation `⁻¹` est ensembliste : aucune
inversibilité des histoires ni des transformations n'est présupposée. -/
def contClass (H₀ : FreeMonoid E) (𝔅 : Set (FreeMonoid E)) : Set (FreeMonoid E) :=
  {H | H₀ * H ∈ 𝔅}

variable {H₀ H₁ H : FreeMonoid E} {𝔅 𝔅' : Set (FreeMonoid E)}

@[simp] theorem mem_contClass : H ∈ contClass H₀ 𝔅 ↔ H₀ * H ∈ 𝔅 := Iff.rfl

/-- `ε⁻¹𝔅 = 𝔅`. -/
@[simp] theorem contClass_one (𝔅 : Set (FreeMonoid E)) : contClass 1 𝔅 = 𝔅 := by
  ext H; simp

/-- `(𝓗₀·𝓗₁)⁻¹𝔅 = 𝓗₁⁻¹(𝓗₀⁻¹𝔅)`. -/
theorem contClass_mul (H₀ H₁ : FreeMonoid E) (𝔅 : Set (FreeMonoid E)) :
    contClass (H₀ * H₁) 𝔅 = contClass H₁ (contClass H₀ 𝔅) := by
  ext H; simp [mul_assoc]

@[simp] theorem contClass_univ (H₀ : FreeMonoid E) :
    contClass H₀ (univ : Set (FreeMonoid E)) = univ := rfl

@[simp] theorem contClass_empty (H₀ : FreeMonoid E) :
    contClass H₀ (∅ : Set (FreeMonoid E)) = ∅ := rfl

theorem contClass_mono (h : 𝔅 ⊆ 𝔅') : contClass H₀ 𝔅 ⊆ contClass H₀ 𝔅' :=
  fun _ hH => h hH

theorem contClass_inter (H₀ : FreeMonoid E) (𝔅 𝔅' : Set (FreeMonoid E)) :
    contClass H₀ (𝔅 ∩ 𝔅') = contClass H₀ 𝔅 ∩ contClass H₀ 𝔅' := rfl

theorem contClass_iInter {ι : Sort*} (H₀ : FreeMonoid E) (𝔅 : ι → Set (FreeMonoid E)) :
    contClass H₀ (⋂ i, 𝔅 i) = ⋂ i, contClass H₀ (𝔅 i) := by
  ext H; simp

/-- L'histoire vide est une continuation admissible après `𝓗₀` si et seulement si `𝓗₀ ∈ 𝔅`. -/
@[simp] theorem one_mem_contClass : (1 : FreeMonoid E) ∈ contClass H₀ 𝔅 ↔ H₀ ∈ 𝔅 := by
  simp

/-- La fermeture par préfixes passe aux classes de continuations. -/
theorem IsPrefixClosed.contClass (h : IsPrefixClosed 𝔅) (H₀ : FreeMonoid E) :
    IsPrefixClosed (contClass H₀ 𝔅) := fun H₁ H₂ hH =>
  h (H₀ * H₁) H₂ (by simpa [mul_assoc] using hH)

/-- Pour une classe préfixe-fermée, l'existence d'une continuation admissible après `𝓗₀`
(`𝓗₀⁻¹𝔅 ≠ ∅`) entraîne `𝓗₀ ∈ 𝔅`. -/
theorem mem_of_contClass_nonempty (h : IsPrefixClosed 𝔅) (hne : (contClass H₀ 𝔅).Nonempty) :
    H₀ ∈ 𝔅 := by
  obtain ⟨H, hH⟩ := hne
  exact h H₀ H hH

/-- **Stabilité par continuation et continuations.** Si `𝔅` est stable par continuation et
`𝓗₀ ∈ 𝔅`, alors `𝔅 ⊆ 𝓗₀⁻¹𝔅`. -/
theorem subset_contClass (h : IsContinuationClosed 𝔅) (hH₀ : H₀ ∈ 𝔅) :
    𝔅 ⊆ contClass H₀ 𝔅 :=
  fun H hH => h H₀ hH₀ H hH

/-- Caractérisation de la stabilité par continuation par les classes de continuations. -/
theorem isContinuationClosed_iff_subset_contClass :
    IsContinuationClosed 𝔅 ↔ ∀ H₀ ∈ 𝔅, 𝔅 ⊆ contClass H₀ 𝔅 :=
  Iff.rfl

end Continuations

/-! ## Budgets et graduations -/

section Budgets

variable {V : Type*}

/-- **`eq:annexe-G-budget-vectoriel`** : budget `𝔅_𝐛 = {𝓗 ∈ 𝔐 | 𝐜(𝓗) ⪯ 𝐛}`, ensemble
inférieur d'une complexité `c` à valeurs dans un préordre `V`. Le cas scalaire et le cas
vectoriel (ordre produit, `eq:annexe-G-complexite-vectorielle`) sont deux instances. Aucune
compensation entre composantes n'est imposée. -/
def budget [Preorder V] (c : FreeMonoid E → V) (b : V) : Set (FreeMonoid E) :=
  {H | c H ≤ b}

/-- Complexité **croissante par préfixe** : `c(𝓗₁) ⪯ c(𝓗₁ · 𝓗₂)`. -/
def IsPrefixMonotone [Preorder V] (c : FreeMonoid E → V) : Prop :=
  ∀ H₁ H₂ : FreeMonoid E, c H₁ ≤ c (H₁ * H₂)

@[simp] theorem mem_budget [Preorder V] {c : FreeMonoid E → V} {b : V} {H : FreeMonoid E} :
    H ∈ budget c b ↔ c H ≤ b := Iff.rfl

/-- Les budgets sont croissants en la borne. -/
theorem budget_mono [Preorder V] (c : FreeMonoid E → V) {b b' : V} (hb : b ≤ b') :
    budget c b ⊆ budget c b' :=
  fun _ hH => le_trans hH hb

/-- **`annexe-histoires-fermetures`** : un budget défini comme ensemble inférieur d'une
complexité croissante par préfixe est préfixe-fermé. -/
theorem isPrefixClosed_budget [Preorder V] {c : FreeMonoid E → V} (hc : IsPrefixMonotone c)
    (b : V) : IsPrefixClosed (budget c b) :=
  fun H₁ H₂ hH => le_trans (hc H₁ H₂) hH

/-! ### Budgets vectoriels : ordre produit -/

section Vector

variable {ι : Type*} {W : ι → Type*} [∀ i, Preorder (W i)]

/-- Un budget vectoriel `𝔅_𝐛 = {𝓗 | 𝐜(𝓗) ⪯ 𝐛}`, défini par une borne `𝐛` pour l'ordre
produit (c'est-à-dire par des bornes composante par composante), est l'intersection des budgets
élémentaires de ses composantes : aucune compensation entre composantes n'intervient.

Portée : la décomposition concerne les seuls budgets de la forme `budget c b`. Elle ne s'étend
pas aux ensembles inférieurs quelconques d'un espace produit, qui ne sont pas en général
des intersections de contraintes par composante (ni même de la forme `{v | v ≤ b}`). -/
theorem budget_pi (c : FreeMonoid E → ∀ i, W i) (b : ∀ i, W i) :
    budget c b = ⋂ i, budget (fun H => c H i) (b i) := by
  ext H; simp [Pi.le_def]

/-- Une complexité vectorielle est croissante par préfixe, pour l'ordre produit, si et
seulement si chacune de ses composantes l'est. -/
theorem isPrefixMonotone_pi_iff (c : FreeMonoid E → ∀ i, W i) :
    IsPrefixMonotone c ↔ ∀ i, IsPrefixMonotone (fun H => c H i) := by
  simp only [IsPrefixMonotone, Pi.le_def]
  exact ⟨fun h i H₁ H₂ => h H₁ H₂ i, fun h H₁ H₂ i => h i H₁ H₂⟩

/-- Le couple de deux complexités (ordre produit sur `V₁ × V₂`) est croissant par préfixe dès
que chacune l'est. -/
theorem IsPrefixMonotone.prod {V₁ V₂ : Type*} [Preorder V₁] [Preorder V₂]
    {c₁ : FreeMonoid E → V₁} {c₂ : FreeMonoid E → V₂} (h₁ : IsPrefixMonotone c₁)
    (h₂ : IsPrefixMonotone c₂) : IsPrefixMonotone (fun H => (c₁ H, c₂ H)) :=
  fun H₁ H₂ => ⟨h₁ H₁ H₂, h₂ H₁ H₂⟩

/-- Variante de `budget_pi` pour un couple : un budget défini par une borne `(b₁, b₂)` pour
l'ordre produit est l'intersection des deux budgets élémentaires. Même portée que `budget_pi`. -/
theorem budget_prod {V₁ V₂ : Type*} [Preorder V₁] [Preorder V₂]
    (c₁ : FreeMonoid E → V₁) (c₂ : FreeMonoid E → V₂) (b₁ : V₁) (b₂ : V₂) :
    budget (fun H => (c₁ H, c₂ H)) (b₁, b₂) = budget c₁ b₁ ∩ budget c₂ b₂ := by
  ext H; simp [Prod.le_def]

end Vector

/-! ### Complexités cumulatives -/

section Cumulative

variable [AddCommMonoid V]

/-- Complexité **cumulative** de poids `w : 𝓔 → V` : `𝓗 = e₁⋯eₙ ↦ w(e₁) + ⋯ + w(eₙ)`.
Le nombre d'épisodes (`w = 1`), une durée totale ou active (`w(e)` = durée de `e`, nulle pour un
épisode non compté) et une dose `∑ g_k T_k` (`w(e) = g T` pour un épisode d'intensité `g` et de
durée `T`) sont de cette forme.

La définition ne demande que `[AddCommMonoid V]` et donne l'additivité (`cumulative_mul`).
L'additivité **seule** n'entraîne pas la croissance par préfixe
(`not_isPrefixMonotone_cumulative_neg`) : celle-ci exige en plus la non-négativité des
contributions, soit par le type (`isPrefixMonotone_cumulative`, `V` canoniquement ordonné :
`ℕ`, `ℝ≥0`), soit par hypothèse explicite (`isPrefixMonotone_cumulative_of_nonneg`, par exemple
`V = ℝ` avec des durées et des doses `≥ 0`). -/
def cumulative (w : E → V) (H : FreeMonoid E) : V :=
  (H.toList.map w).sum

@[simp] theorem cumulative_one (w : E → V) : cumulative w 1 = 0 := rfl

@[simp] theorem cumulative_of (w : E → V) (e : E) : cumulative w (FreeMonoid.of e) = w e := by
  simp [cumulative]

theorem cumulative_mul (w : E → V) (H₁ H₂ : FreeMonoid E) :
    cumulative w (H₁ * H₂) = cumulative w H₁ + cumulative w H₂ := by
  simp [cumulative, FreeMonoid.toList_mul]

/-- Une complexité cumulative est positive dès que ses contributions le sont. -/
theorem cumulative_nonneg [PartialOrder V] [IsOrderedAddMonoid V] {w : E → V}
    (hw : ∀ e, 0 ≤ w e) (H : FreeMonoid E) : 0 ≤ cumulative w H :=
  List.sum_nonneg (by simpa using fun e _ => hw e)

/-- **`annexe-histoires-fermetures`**, contributions non négatives par hypothèse : dans un monoïde
additif ordonné (par exemple `ℝ`), une complexité cumulative de poids `w ≥ 0` est croissante par
préfixe. L'hypothèse `hw` est nécessaire (`not_isPrefixMonotone_cumulative_neg`). -/
theorem isPrefixMonotone_cumulative_of_nonneg [PartialOrder V] [IsOrderedAddMonoid V]
    {w : E → V} (hw : ∀ e, 0 ≤ w e) : IsPrefixMonotone (cumulative w) :=
  fun H₁ H₂ => by
    rw [cumulative_mul]; exact le_add_of_nonneg_right (cumulative_nonneg hw H₂)

theorem isPrefixClosed_budget_cumulative_of_nonneg [PartialOrder V] [IsOrderedAddMonoid V]
    {w : E → V} (hw : ∀ e, 0 ≤ w e) (b : V) : IsPrefixClosed (budget (cumulative w) b) :=
  isPrefixClosed_budget (isPrefixMonotone_cumulative_of_nonneg hw) b

variable [PartialOrder V] [CanonicallyOrderedAdd V]

/-- **`annexe-histoires-fermetures`**, contributions non négatives par le type : si `V` est
canoniquement ordonné (`a ≤ a + b` pour tous `a, b`, comme dans `ℕ` ou `ℝ≥0`), toute complexité
cumulative est croissante par préfixe. Les budgets cumulatifs usuels (nombre d'épisodes, durée,
dose) sont donc préfixe-fermés. -/
theorem isPrefixMonotone_cumulative (w : E → V) : IsPrefixMonotone (cumulative w) :=
  fun H₁ H₂ => by rw [cumulative_mul]; exact le_self_add

theorem isPrefixClosed_budget_cumulative (w : E → V) (b : V) :
    IsPrefixClosed (budget (cumulative w) b) :=
  isPrefixClosed_budget (isPrefixMonotone_cumulative w) b

end Cumulative

/-- **L'additivité seule ne suffit pas.** Une complexité cumulative de poids négatif (ici
`w = -1` dans `ℤ`) n'est pas croissante par préfixe dès que l'alphabet est non vide. -/
theorem not_isPrefixMonotone_cumulative_neg (e : E) :
    ¬ IsPrefixMonotone (cumulative (fun _ : E => (-1 : ℤ))) := by
  intro h
  have := h 1 (FreeMonoid.of e)
  rw [one_mul, cumulative_one, cumulative_of] at this
  omega

/-- Le nombre d'épisodes `|𝓗|_ep` est la complexité cumulative de poids `1`. -/
theorem cumulative_one_eq_length (H : FreeMonoid E) :
    cumulative (fun _ : E => (1 : ℕ)) H = H.toList.length := by
  simp [cumulative]

end Budgets

/-! ## Les deux niveaux de fermeture sont distincts -/

section Distinct

/-- Le budget « au plus un épisode » est préfixe-fermé (`isPrefixClosed_budget_cumulative`) mais
n'est pas stable par continuation dès que l'alphabet est non vide. -/
theorem not_isContinuationClosed_budget_length_le_one (e : E) :
    ¬ IsContinuationClosed (budget (cumulative (fun _ : E => (1 : ℕ))) 1) := by
  intro h
  have he : FreeMonoid.of e ∈ budget (cumulative (fun _ : E => (1 : ℕ))) 1 := by
    rw [mem_budget, cumulative_of]
  have := h _ he _ he
  rw [mem_budget, cumulative_mul, cumulative_of] at this
  omega

/-- La classe des histoires non vides est stable par continuation mais n'est pas préfixe-fermée
dès que l'alphabet est non vide (elle ne contient pas `ε`, préfixe de toute histoire). -/
theorem isContinuationClosed_nonempty :
    IsContinuationClosed {H : FreeMonoid E | H ≠ 1} := by
  intro H₀ hH₀ H _ h
  apply hH₀
  have h' := congrArg FreeMonoid.toList h
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_one, List.append_eq_nil_iff] at h'
  exact FreeMonoid.ext h'.1

theorem not_isPrefixClosed_nonempty (e : E) :
    ¬ IsPrefixClosed {H : FreeMonoid E | H ≠ 1} := by
  intro h
  have : (1 : FreeMonoid E) ∈ {H : FreeMonoid E | H ≠ 1} :=
    h 1 (FreeMonoid.of e) (by simp)
  exact this rfl

end Distinct

end IWS.AnnexG
