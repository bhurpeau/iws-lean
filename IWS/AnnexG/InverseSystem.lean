import IWS.AnnexG.Monotonicity

/-!
# Annexe G, G7 : système inverse des quotients d'observation

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
section `annexe-histoires-systeme-inverse` : `eq:annexe-G-ordre-produit`,
`eq:annexe-G-projection-quotients`, relation `q₃₁ = q₂₁ ∘ q₃₂`, limite projective comme famille
cohérente de classes. Dossier de conception : `docs/AnnexG/G0_conception.md`, § 5 (G7).

## Contenu

1. **Projections entre quotients.** `quotProj h : 𝔛/∼₂ → 𝔛/∼₁`, définie à partir de la seule
   inclusion de setoïdes `h : obsSetoid R₂ 𝔅₂ ≤ obsSetoid R₁ 𝔅₁` (`Quot.factor`). Elle ne dépend
   d'**aucune** projection de lecture `π` : aucune n'est choisie, et (O4) n'est pas utilisée.
   Valeur sur les représentants, bonne définition, surjectivité, identité, composition.
   L'injectivité n'est pas supposée : elle est caractérisée (`quotProj_injective_iff`).
2. **Niveaux déclarés.** Une famille de budgets `𝔅 : κ → Set 𝔐` et une famille de résolutions
   `R : ∀ i, 𝔛 → 𝔐 → 𝒴 i` (codomaines dépendants). Les niveaux sont les couples `(k, i)`
   (`ObsLevel 𝔅 R`), préordonnés par l'ordre produit `eq:annexe-G-ordre-produit`. Ni
   antisymétrie, ni structure dirigée, ni borne supérieure commune, ni niveau maximal, ni
   treillis, ni non-vacuité de `κ` ou de `ι`.
3. **Limite projective.** `ObsLimit 𝔅 R` : type des familles cohérentes de classes. Application
   canonique `toLimit` et caractérisation de son noyau.

## Ce qui n'est pas affirmé

* Ni l'injectivité ni la surjectivité de `toLimit`. En particulier, la surjectivité des
  projections `levelProj` n'entraîne pas celle de `toLimit` : la **cohérence** d'une famille
  (appartenance à `ObsLimit`) est distincte de sa **réalisation** par un élément de `𝔛`
  (appartenance à `Set.range toLimit`).
* La limite n'est pas identifiée au quotient comportemental complet. Seul le noyau de `toLimit`
  est comparé à `∼_{𝔐,𝔯ᵢ}`, sous l'hypothèse explicite `⋃ₖ 𝔅ₖ = 𝔐`.
* Le système n'est pas « dirigé » au sens restrictif de certaines conventions : l'ensemble des
  indices est un préordre quelconque.
* Aucune topologie, métrique, compacité ni complétude ; aucune extension aux quotients ancrés.
-/

namespace IWS.AnnexG

/-! ## Projections entre quotients d'observation -/

section Proj

variable {E 𝔛 𝒴 𝒴₁ 𝒴₂ 𝒴₃ : Type*}

/-- **`q₂₁`** (`eq:annexe-G-projection-quotients`) : projection naturelle d'un quotient fin vers
un quotient plus grossier, définie à partir de la seule inclusion des setoïdes. -/
def quotProj {R₁ : 𝔛 → FreeMonoid E → 𝒴₁} {R₂ : 𝔛 → FreeMonoid E → 𝒴₂}
    {𝔅₁ 𝔅₂ : Set (FreeMonoid E)} (h : obsSetoid R₂ 𝔅₂ ≤ obsSetoid R₁ 𝔅₁) :
    ObsQuotient R₂ 𝔅₂ → ObsQuotient R₁ 𝔅₁ :=
  Quot.factor _ _ fun _ _ hXY => h hXY

variable {R₁ : 𝔛 → FreeMonoid E → 𝒴₁} {R₂ : 𝔛 → FreeMonoid E → 𝒴₂}
  {R₃ : 𝔛 → FreeMonoid E → 𝒴₃} {𝔅₁ 𝔅₂ 𝔅₃ : Set (FreeMonoid E)}

/-- Valeur sur les représentants : `q₂₁([X]₂) = [X]₁`. -/
@[simp] theorem quotProj_mk (h : obsSetoid R₂ 𝔅₂ ≤ obsSetoid R₁ 𝔅₁) (X : 𝔛) :
    quotProj h (obsMk R₂ 𝔅₂ X) = obsMk R₁ 𝔅₁ X :=
  rfl

/-- **Bonne définition** : deux représentants d'une même classe fine ont même classe grossière. -/
theorem quotProj_wellDefined (h : obsSetoid R₂ 𝔅₂ ≤ obsSetoid R₁ 𝔅₁) {X Y : 𝔛}
    (hXY : obsMk R₂ 𝔅₂ X = obsMk R₂ 𝔅₂ Y) : obsMk R₁ 𝔅₁ X = obsMk R₁ 𝔅₁ Y := by
  rw [← quotProj_mk h, hXY, quotProj_mk]

/-- La projection entre quotients est surjective. -/
theorem quotProj_surjective (h : obsSetoid R₂ 𝔅₂ ≤ obsSetoid R₁ 𝔅₁) :
    Function.Surjective (quotProj h) := by
  intro C
  induction C using ObsQuotient.ind with
  | h X => exact ⟨obsMk R₂ 𝔅₂ X, rfl⟩

/-- La projection associée à un même niveau est l'identité. -/
theorem quotProj_refl {R : 𝔛 → FreeMonoid E → 𝒴} {𝔅 : Set (FreeMonoid E)} :
    quotProj (le_refl (obsSetoid R 𝔅)) = id := by
  funext C
  induction C using ObsQuotient.ind with
  | h X => rfl

/-- **Cohérence par composition** : `q₃₁ = q₂₁ ∘ q₃₂`. -/
theorem quotProj_comp (h₂₁ : obsSetoid R₂ 𝔅₂ ≤ obsSetoid R₁ 𝔅₁)
    (h₃₂ : obsSetoid R₃ 𝔅₃ ≤ obsSetoid R₂ 𝔅₂) :
    quotProj h₂₁ ∘ quotProj h₃₂ = quotProj (h₃₂.trans h₂₁) := by
  funext C
  induction C using ObsQuotient.ind with
  | h X => rfl

/-- **L'injectivité n'est pas générale** : `q₂₁` est injective si et seulement si les deux
équivalences coïncident, c'est-à-dire si l'enrichissement ne scinde aucune classe. G3
(`obsEquiv_relative`) montre qu'une scission est possible. L'injectivité entre **deux** niveaux
ne garantit aucune stabilisation définitive du système inverse : un niveau ultérieur peut encore
scinder des classes. -/
theorem quotProj_injective_iff (h : obsSetoid R₂ 𝔅₂ ≤ obsSetoid R₁ 𝔅₁) :
    Function.Injective (quotProj h) ↔ obsSetoid R₁ 𝔅₁ ≤ obsSetoid R₂ 𝔅₂ := by
  constructor
  · intro hinj X Y hXY
    have : quotProj h (obsMk R₂ 𝔅₂ X) = quotProj h (obsMk R₂ 𝔅₂ Y) := by
      rw [quotProj_mk, quotProj_mk]; exact Quotient.sound hXY
    exact Quotient.exact (hinj this)
  · intro hle C D hCD
    induction C using ObsQuotient.ind with
    | h X =>
    induction D using ObsQuotient.ind with
    | h Y =>
    rw [quotProj_mk, quotProj_mk] at hCD
    exact Quotient.sound (hle (Quotient.exact hCD))

end Proj

/-! ## Niveaux d'observation déclarés -/

section Levels

variable {E 𝔛 κ ι : Type*} {𝒴 : ι → Type*}

/-- **Niveau d'observation** : un couple (budget déclaré `𝔅 k`, résolution déclarée `R i`). Les
paramètres `𝔅` et `R` fixent la famille déclarée ; ils servent à porter le préordre. -/
@[ext] structure ObsLevel (𝔅 : κ → Set (FreeMonoid E)) (R : ∀ i, 𝔛 → FreeMonoid E → 𝒴 i) where
  /-- Indice du budget. -/
  budget : κ
  /-- Indice de la résolution. -/
  res : ι

variable {𝔅 : κ → Set (FreeMonoid E)} {R : ∀ i, 𝔛 → FreeMonoid E → 𝒴 i}

/-- **`eq:annexe-G-ordre-produit`** : `(𝔅₁, 𝔯₁) ⪯ (𝔅₂, 𝔯₂) ⇔ 𝔅₁ ⊆ 𝔅₂ ∧ 𝔯₁ ⪯ 𝔯₂`. C'est un
**préordre** : ni antisymétrie, ni directivité, ni bornes supérieures ne sont imposées. -/
instance : Preorder (ObsLevel 𝔅 R) where
  le a b := 𝔅 a.budget ⊆ 𝔅 b.budget ∧ Refines (R a.res) (R b.res)
  le_refl a := ⟨fun _ hH => hH, Refines.refl _⟩
  le_trans _ _ _ h₁ h₂ := ⟨fun _ hH => h₂.1 (h₁.1 hH), h₁.2.trans h₂.2⟩

theorem ObsLevel.le_def {a b : ObsLevel 𝔅 R} :
    a ≤ b ↔ 𝔅 a.budget ⊆ 𝔅 b.budget ∧ Refines (R a.res) (R b.res) :=
  Iff.rfl

/-- Quotient d'observation au niveau `a`. -/
abbrev LevelQuotient (a : ObsLevel 𝔅 R) : Type _ :=
  ObsQuotient (R a.res) (𝔅 a.budget)

/-- **Projection entre niveaux** `q_{ba}`, issue de la monotonie (G6, `obsSetoid_mono`). -/
def levelProj {a b : ObsLevel 𝔅 R} (h : a ≤ b) : LevelQuotient b → LevelQuotient a :=
  quotProj (obsSetoid_mono h.1 h.2)

@[simp] theorem levelProj_mk {a b : ObsLevel 𝔅 R} (h : a ≤ b) (X : 𝔛) :
    levelProj h (obsMk (R b.res) (𝔅 b.budget) X) = obsMk (R a.res) (𝔅 a.budget) X :=
  rfl

theorem levelProj_surjective {a b : ObsLevel 𝔅 R} (h : a ≤ b) :
    Function.Surjective (levelProj h) :=
  quotProj_surjective _

theorem levelProj_refl (a : ObsLevel 𝔅 R) : levelProj (le_refl a) = id :=
  quotProj_refl

/-- **`q₃₁ = q₂₁ ∘ q₃₂`** pour trois niveaux emboîtés. -/
theorem levelProj_comp {a b c : ObsLevel 𝔅 R} (hab : a ≤ b) (hbc : b ≤ c) :
    levelProj hab ∘ levelProj hbc = levelProj (hab.trans hbc) :=
  quotProj_comp _ _

end Levels

/-! ## Limite projective et application canonique -/

section Limit

variable {E 𝔛 κ ι : Type*} {𝒴 : ι → Type*}

/-- **Limite projective** : type des familles **cohérentes** de classes, indexées par tous les
niveaux déclarés. La cohérence n'implique pas la réalisation par un élément de `𝔛`. -/
def ObsLimit (𝔅 : κ → Set (FreeMonoid E)) (R : ∀ i, 𝔛 → FreeMonoid E → 𝒴 i) : Type _ :=
  {C : ∀ a : ObsLevel 𝔅 R, LevelQuotient a //
    ∀ (a b : ObsLevel 𝔅 R) (h : a ≤ b), levelProj h (C b) = C a}

variable {𝔅 : κ → Set (FreeMonoid E)} {R : ∀ i, 𝔛 → FreeMonoid E → 𝒴 i}

@[ext] theorem ObsLimit.ext {C D : ObsLimit 𝔅 R} (h : ∀ a, C.1 a = D.1 a) : C = D :=
  Subtype.ext (funext h)

variable (𝔅 R) in
/-- **Application canonique** `ι : 𝔛 → lim 𝔛/∼`, `X ↦ ([X]_a)_a`. -/
def toLimit (X : 𝔛) : ObsLimit 𝔅 R :=
  ⟨fun a => obsMk (R a.res) (𝔅 a.budget) X, fun _ _ _ => rfl⟩

@[simp] theorem toLimit_apply (X : 𝔛) (a : ObsLevel 𝔅 R) :
    (toLimit 𝔅 R X).1 a = obsMk (R a.res) (𝔅 a.budget) X :=
  rfl

/-- **Noyau de l'application canonique** : `ι(X) = ι(Y)` si et seulement si `X` et `Y` sont
équivalents à chaque niveau déclaré. -/
theorem toLimit_eq_iff {X Y : 𝔛} :
    toLimit 𝔅 R X = toLimit 𝔅 R Y ↔ ∀ a : ObsLevel 𝔅 R, ObsEquiv (R a.res) (𝔅 a.budget) X Y := by
  constructor
  · intro h a
    exact obsMk_eq_iff.1 (congrArg (fun C : ObsLimit 𝔅 R => C.1 a) h)
  · intro h
    ext a
    exact obsMk_eq_iff.2 (h a)

/-- Le noyau de `toLimit` est l'intersection des setoïdes d'observation des niveaux déclarés. -/
theorem ker_toLimit :
    Setoid.ker (toLimit 𝔅 R) = ⨅ a : ObsLevel 𝔅 R, obsSetoid (R a.res) (𝔅 a.budget) := by
  ext X Y
  rw [Setoid.ker_def, toLimit_eq_iff, iInf, Setoid.sInf_iff, Set.forall_mem_range]
  simp only [obsSetoid_r_iff]

/-- Forme par résolution : comme les niveaux sont **tous** les couples `(k, i)`, le noyau de
`toLimit` est `∀ i, ∼_{⋃ₖ 𝔅ₖ, 𝔯ᵢ}`. -/
theorem toLimit_eq_iff_iUnion {X Y : 𝔛} :
    toLimit 𝔅 R X = toLimit 𝔅 R Y ↔ ∀ i, ObsEquiv (R i) (⋃ k, 𝔅 k) X Y := by
  rw [toLimit_eq_iff]
  simp only [obsEquiv_iUnion]
  exact ⟨fun h i k => h ⟨k, i⟩, fun h a => h a.res a.budget⟩

/-- **Énoncé conditionnel** : si les budgets déclarés recouvrent `𝔐`, le noyau de `toLimit` est
l'intersection des équivalences complètes `∼_{𝔐,𝔯ᵢ}`. Cela ne compare que des **noyaux** : la
limite n'est pas identifiée au quotient comportemental complet. -/
theorem toLimit_eq_iff_of_iUnion_eq_univ (hcov : ⋃ k, 𝔅 k = Set.univ) {X Y : 𝔛} :
    toLimit 𝔅 R X = toLimit 𝔅 R Y ↔ ∀ i, ObsEquiv (R i) Set.univ X Y := by
  rw [toLimit_eq_iff_iUnion, hcov]

end Limit

end IWS.AnnexG
