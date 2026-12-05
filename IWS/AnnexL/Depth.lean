import IWS.AnnexG.SeparationDepth
import Mathlib.Order.WellFoundedSet

/-!
# Annexe L, L1 : profondeur de séparabilité et filtration

Référence : `Volume_I/Annexes/IWS_ANNEXE_L.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
`annexe-L-separateurs`, `def:L-profondeur-separabilite`, `prop:L-inegalite-ultrametrique`,
`annexe-L-filtration`, `cor:L-boules-budgets` (forme profondeur), `annexe-L-arbre`
(seuil de séparation). Dossier : `docs/AnnexL/L0_conception.md` ; correction candidate
**CN-L-arbre** : `docs/AnnexL/L0_propositions.md`.

## Traduction

* La profondeur `ℓ_{c,𝔅,𝔯}` est **celle de G8**, `IWS.AnnexG.sepDepth`, à valeurs dans `ℝ≥0∞`,
  pour une complexité `c : FreeMonoid E → ℝ≥0` (valeurs finies, non négatives). Elle n'est pas
  redéfinie.
* Budget strict `𝔅^c_{<b}` : `budgetLT c 𝔅 b = {H ∈ 𝔅 | c H < b}`, pour `b ∈ [0, +∞]`.
* Relation `≡_b` : `ObsEquiv R (budgetLT c 𝔅 b)`, l'équivalence observationnelle de G3 sur le
  budget strict.

## Résultats

* Non-séparation sous la profondeur (`eq_of_lt_sepDepth`).
* **`prop:L-inegalite-ultrametrique`** : `min_sepDepth_le`.
* Budgets stricts : inclusion, monotonie, cas `b = 0` et `b = +∞`.
* **Caractérisation** `X ≡_b Y ⇔ b ≤ ℓ(X,Y)` (`obsEquiv_budgetLT_iff`), et sa négation
  `¬ X ≡_b Y ⇔ ℓ(X,Y) < b`.
* **Seuil de séparation** (CN-L-arbre) : pour une profondeur `a`, équivalence au budget strict `b`
  si `b ≤ a`, séparation si `a < b`. **Sans** infimum atteint.
* Filtration décroissante de relations d'équivalence (`obsSetoid_budgetLT_anti`).
* **Intersection** : `∼_{𝔅,𝔯} = ⋂_b ≡_b` (`obsEquiv_iff_forall_budgetLT`).
* Cas limites : profondeur infinie, profondeur nulle, coût nul, budget vide.
* **Cas discret** : sous **non-vacuité** de l'ensemble séparateur, l'infimum est atteint si
  l'ensemble des coûts séparateurs est bien fondé (`exists_sepDepth_eq_of_isWF`), en
  particulier s'il est fini, ou si les coûts sont entiers.
* **Infimum non atteint** : un témoin dont la profondeur est **nulle** et dont aucune histoire
  séparatrice n'a ce coût (`Witness`).

## Ce qui n'est pas affirmé

* Aucune jauge, aucune structure métrique, aucune dépendance envers K (jalons L2 et L3).
* L'infimum n'est pas supposé atteint en dehors du cas discret déclaré.
* Aucun type d'arbre ou de dendrogramme.
* `c` n'est supposée ni additive, ni croissante par préfixe, ni strictement positive ; le budget
  peut être vide ou infini.
-/

open scoped ENNReal NNReal
open Set IWS.AnnexG

namespace IWS.AnnexL

variable {E 𝔛 𝒴 : Type*} {c : FreeMonoid E → ℝ≥0} {R : 𝔛 → FreeMonoid E → 𝒴}
  {𝔅 : Set (FreeMonoid E)} {X Y Z : 𝔛}

/-! ## Non-séparation sous la profondeur et inégalité forte -/

/-- **Non-séparation sous la profondeur** : une histoire de `𝔅` de coût strictement inférieur à
`ℓ(X,Y)` ne sépare pas `X` et `Y`. -/
theorem eq_of_lt_sepDepth {H : FreeMonoid E} (hH : H ∈ 𝔅)
    (hlt : (c H : ℝ≥0∞) < sepDepth c R 𝔅 X Y) : R X H = R Y H := by
  by_contra hne
  exact absurd (sepDepth_le hH hne) (not_le.2 hlt)

/-- **`prop:L-inegalite-ultrametrique`, `eq:annexe-L-ell-forte`** :
`ℓ(X,Z) ≥ min(ℓ(X,Y), ℓ(Y,Z))`. Aucune hypothèse sur les histoires (concaténation), la
dynamique ou les sorties : seule la transitivité de l'égalité des réponses est utilisée. -/
theorem min_sepDepth_le (X Y Z : 𝔛) :
    min (sepDepth c R 𝔅 X Y) (sepDepth c R 𝔅 Y Z) ≤ sepDepth c R 𝔅 X Z := by
  refine le_sepDepth fun H hH hne => ?_
  by_contra hlt
  rw [not_le, lt_min_iff] at hlt
  exact hne ((eq_of_lt_sepDepth hH hlt.1).trans (eq_of_lt_sepDepth hH hlt.2))

/-! ## Budgets stricts -/

/-- **Budget strict** `𝔅^c_{<b} = {H ∈ 𝔅 | c(H) < b}`, pour `b ∈ [0, +∞]`. -/
def budgetLT (c : FreeMonoid E → ℝ≥0) (𝔅 : Set (FreeMonoid E)) (b : ℝ≥0∞) :
    Set (FreeMonoid E) :=
  {H | H ∈ 𝔅 ∧ (c H : ℝ≥0∞) < b}

theorem mem_budgetLT {b : ℝ≥0∞} {H : FreeMonoid E} :
    H ∈ budgetLT c 𝔅 b ↔ H ∈ 𝔅 ∧ (c H : ℝ≥0∞) < b :=
  Iff.rfl

theorem budgetLT_subset (b : ℝ≥0∞) : budgetLT c 𝔅 b ⊆ 𝔅 :=
  fun _ hH => hH.1

/-- **Monotonie des budgets** : `b₁ ≤ b₂ ⇒ 𝔅^c_{<b₁} ⊆ 𝔅^c_{<b₂}`. -/
theorem budgetLT_mono {b₁ b₂ : ℝ≥0∞} (h : b₁ ≤ b₂) : budgetLT c 𝔅 b₁ ⊆ budgetLT c 𝔅 b₂ :=
  fun _ hH => ⟨hH.1, hH.2.trans_le h⟩

/-- Budget strict de niveau `0` : vide (les coûts sont non négatifs). -/
theorem budgetLT_zero : budgetLT c 𝔅 0 = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hH => (not_lt_zero hH.2).elim

/-- Budget strict de niveau `+∞` : toute la classe (les coûts sont finis). -/
theorem budgetLT_top : budgetLT c 𝔅 ⊤ = 𝔅 :=
  Subset.antisymm (budgetLT_subset ⊤) fun _ hH => ⟨hH, ENNReal.coe_lt_top⟩

/-- La classe est la réunion des budgets stricts de niveau fini. -/
theorem iUnion_budgetLT : ⋃ b : ℝ≥0, budgetLT c 𝔅 b = 𝔅 := by
  refine Subset.antisymm (iUnion_subset fun b => budgetLT_subset b) fun H hH => ?_
  exact mem_iUnion.2 ⟨c H + 1, hH, by exact_mod_cast lt_add_one (c H)⟩

/-! ## Caractérisation par la profondeur et seuil de séparation -/

/-- **`cor:L-boules-budgets`, forme profondeur** : `X ≡_b Y ⇔ ℓ(X,Y) ≥ b`. L'infimum n'est pas
supposé atteint. -/
theorem obsEquiv_budgetLT_iff {b : ℝ≥0∞} :
    ObsEquiv R (budgetLT c 𝔅 b) X Y ↔ b ≤ sepDepth c R 𝔅 X Y := by
  constructor
  · intro h
    refine le_sepDepth fun H hH hne => ?_
    by_contra hlt
    exact hne (h H ⟨hH, not_le.1 hlt⟩)
  · intro h H hH
    exact eq_of_lt_sepDepth hH.1 (hH.2.trans_le h)

/-- Forme négative : `X` et `Y` sont séparés au budget strict `b` si et seulement si
`ℓ(X,Y) < b`. -/
theorem not_obsEquiv_budgetLT_iff {b : ℝ≥0∞} :
    ¬ ObsEquiv R (budgetLT c 𝔅 b) X Y ↔ sepDepth c R 𝔅 X Y < b := by
  rw [obsEquiv_budgetLT_iff, not_le]

/-- **Seuil de séparation (CN-L-arbre).** Pour la profondeur `a = ℓ(X,Y)`, la paire est
équivalente à tout budget strict `b ≤ a` et séparée à tout budget strict `b > a`. Aucune
histoire séparatrice de coût `a` n'est requise : l'infimum n'est pas supposé atteint. -/
theorem sepThreshold {a : ℝ≥0∞} (ha : sepDepth c R 𝔅 X Y = a) :
    (∀ b, b ≤ a → ObsEquiv R (budgetLT c 𝔅 b) X Y) ∧
      (∀ b, a < b → ¬ ObsEquiv R (budgetLT c 𝔅 b) X Y) := by
  subst ha
  exact ⟨fun _ hb => obsEquiv_budgetLT_iff.2 hb, fun _ hb => not_obsEquiv_budgetLT_iff.2 hb⟩

/-! ## Filtration décroissante -/

/-- **Filtration** (`annexe-L-filtration`) : `b₁ ≤ b₂ ⇒ ≡_{b₂} ⊆ ≡_{b₁}`. -/
theorem obsEquiv_budgetLT_anti {b₁ b₂ : ℝ≥0∞} (h : b₁ ≤ b₂)
    (h₂ : ObsEquiv R (budgetLT c 𝔅 b₂) X Y) : ObsEquiv R (budgetLT c 𝔅 b₁) X Y :=
  obsEquiv_mono_budget (budgetLT_mono h) h₂

/-- **Filtration décroissante de relations d'équivalence**, au niveau des setoïdes de G3 : la
relation de niveau supérieur est la plus fine. -/
theorem obsSetoid_budgetLT_anti {b₁ b₂ : ℝ≥0∞} (h : b₁ ≤ b₂) :
    obsSetoid R (budgetLT c 𝔅 b₂) ≤ obsSetoid R (budgetLT c 𝔅 b₁) :=
  obsSetoid_mono_budget (budgetLT_mono h)

/-- Au niveau `0`, la relation est totale. -/
theorem obsEquiv_budgetLT_zero (X Y : 𝔛) : ObsEquiv R (budgetLT c 𝔅 0) X Y := by
  rw [budgetLT_zero]; exact obsEquiv_empty R X Y

/-- Au niveau `+∞`, la relation est `∼_{𝔅,𝔯}`. -/
theorem obsEquiv_budgetLT_top : ObsEquiv R (budgetLT c 𝔅 ⊤) X Y ↔ ObsEquiv R 𝔅 X Y := by
  rw [budgetLT_top]

/-- **Intersection de la filtration** : `∼_{𝔅,𝔯} = ⋂_{b ∈ [0,+∞)} ≡_b`. -/
theorem obsEquiv_iff_forall_budgetLT :
    ObsEquiv R 𝔅 X Y ↔ ∀ b : ℝ≥0, ObsEquiv R (budgetLT c 𝔅 b) X Y := by
  conv_lhs => rw [← iUnion_budgetLT (c := c) (𝔅 := 𝔅)]
  exact obsEquiv_iUnion _

/-! ## Cas limites -/

/-- **Profondeur infinie** ⇔ équivalence à tout budget strict fini. -/
theorem sepDepth_eq_top_iff_forall_budgetLT :
    sepDepth c R 𝔅 X Y = ⊤ ↔ ∀ b : ℝ≥0, ObsEquiv R (budgetLT c 𝔅 b) X Y := by
  rw [sepDepth_eq_top_iff, obsEquiv_iff_forall_budgetLT]

/-- **Profondeur nulle** ⇔ séparation à tout budget strict de niveau positif. -/
theorem sepDepth_eq_zero_iff_forall_budgetLT :
    sepDepth c R 𝔅 X Y = 0 ↔ ∀ b : ℝ≥0∞, 0 < b → ¬ ObsEquiv R (budgetLT c 𝔅 b) X Y := by
  simp only [not_obsEquiv_budgetLT_iff]
  constructor
  · intro h b hb; rwa [h]
  · intro h
    by_contra hne
    exact lt_irrefl _ (h _ (pos_iff_ne_zero.2 hne))

/-- **Coût nul** : une histoire séparatrice de coût nul donne une profondeur nulle. -/
theorem sepDepth_eq_zero_of_cost {H : FreeMonoid E} (hH : H ∈ 𝔅) (hne : R X H ≠ R Y H)
    (h0 : c H = 0) : sepDepth c R 𝔅 X Y = 0 :=
  nonpos_iff_eq_zero.1 (by simpa [h0] using sepDepth_le (c := c) hH hne)

/-- **Budget vide** : toutes les relations de la filtration sont totales. -/
theorem obsEquiv_budgetLT_empty (b : ℝ≥0∞) (X Y : 𝔛) : ObsEquiv R (budgetLT c ∅ b) X Y :=
  fun _ hH => hH.1.elim

/-! ## Cas discret : atteinte de l'infimum sous non-vacuité -/

/-- Une profondeur atteinte par une histoire suppose l'ensemble séparateur non vide : sans
séparateur, `ℓ = +∞` n'est le coût d'aucune histoire. -/
theorem sepSet_nonempty_of_attained {H : FreeMonoid E} (hH : H ∈ sepSet R 𝔅 X Y) :
    (sepSet R 𝔅 X Y).Nonempty :=
  ⟨H, hH⟩

/-- **Cas discret, forme bien fondée.** Si l'ensemble séparateur est **non vide** et si
l'ensemble des coûts séparateurs est bien fondé, l'infimum est atteint : il existe une histoire
séparatrice de coût exactement `ℓ(X,Y)`. -/
theorem exists_sepDepth_eq_of_isWF (hne : (sepSet R 𝔅 X Y).Nonempty)
    (hwf : (c '' sepSet R 𝔅 X Y).IsWF) :
    ∃ H ∈ sepSet R 𝔅 X Y, sepDepth c R 𝔅 X Y = c H := by
  obtain ⟨H, hH, hHmin⟩ := hwf.min_mem (hne.image c)
  refine ⟨H, hH, le_antisymm (sepDepth_le hH.1 hH.2) (le_sepDepth fun H' hH' hne' => ?_)⟩
  have := hwf.min_le (hne.image c) ⟨H', ⟨hH', hne'⟩, rfl⟩
  rw [← hHmin] at this
  exact_mod_cast this

/-- **Cas discret, budget fini.** Si la classe `𝔅` est finie et l'ensemble séparateur non vide,
l'infimum est atteint. -/
theorem exists_sepDepth_eq_of_finite (h𝔅 : 𝔅.Finite) (hne : (sepSet R 𝔅 X Y).Nonempty) :
    ∃ H ∈ sepSet R 𝔅 X Y, sepDepth c R 𝔅 X Y = c H :=
  exists_sepDepth_eq_of_isWF hne
    ((h𝔅.subset fun _ (hH : _ ∈ sepSet R 𝔅 X Y) => hH.1).image c).isWF

/-- **Cas discret, coûts entiers** (par exemple le nombre d'épisodes). Si l'ensemble séparateur
est non vide et si tout coût est un entier, l'infimum est atteint. -/
theorem exists_sepDepth_eq_of_nat (hc : ∀ H, ∃ n : ℕ, c H = n)
    (hne : (sepSet R 𝔅 X Y).Nonempty) :
    ∃ H ∈ sepSet R 𝔅 X Y, sepDepth c R 𝔅 X Y = c H := by
  classical
  have hex : ∃ k : ℕ, ∃ H ∈ sepSet R 𝔅 X Y, c H = k := by
    obtain ⟨H, hH⟩ := hne
    obtain ⟨n, hn⟩ := hc H
    exact ⟨n, H, hH, hn⟩
  obtain ⟨H, hH, hHk⟩ := Nat.find_spec hex
  refine ⟨H, hH, le_antisymm (sepDepth_le hH.1 hH.2) (le_sepDepth fun H' hH' hne' => ?_)⟩
  obtain ⟨m, hm⟩ := hc H'
  have : Nat.find hex ≤ m := Nat.find_min' hex ⟨H', ⟨hH', hne'⟩, hm⟩
  rw [hHk, hm]
  exact_mod_cast this

/-! ## Témoin : infimum non atteint, profondeur nulle -/

namespace Witness

/-- Coût `1/(n+1)` d'une histoire de `n` épisodes, sur un alphabet à un épisode. -/
noncomputable def cInv (H : FreeMonoid Unit) : ℝ≥0 := 1 / ((FreeMonoid.toList H).length + 1)

/-- Réponse constante égale à l'état : toute histoire sépare `true` et `false`. -/
def Rid (X : Bool) (_ : FreeMonoid Unit) : Bool := X

theorem sepSet_eq_univ : sepSet Rid univ true false = univ :=
  eq_univ_of_forall fun _ => ⟨mem_univ _, by simp [Rid]⟩

/-- **Profondeur nulle.** -/
theorem depth_zero : sepDepth cInv Rid univ true false = 0 := by
  refine nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense fun ε hε => le_of_lt ?_)
  rcases eq_or_ne ε ⊤ with rfl | hε'
  · exact lt_of_le_of_lt (sepDepth_le (c := cInv) (R := Rid) (mem_univ (1 : FreeMonoid Unit))
      (by simp [Rid])) ENNReal.coe_lt_top
  · lift ε to ℝ≥0 using hε'
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.coe_pos.1 hε)
    refine lt_of_le_of_lt (sepDepth_le (c := cInv) (R := Rid)
      (mem_univ (FreeMonoid.ofList (List.replicate n ()))) (by simp [Rid])) ?_
    rw [ENNReal.coe_lt_coe]
    simpa [cInv] using hn

/-- **Infimum non atteint** : aucune histoire séparatrice n'a le coût de la profondeur. -/
theorem not_attained : ¬ ∃ H ∈ sepSet Rid univ true false,
    sepDepth cInv Rid univ true false = cInv H := by
  rintro ⟨H, -, hH⟩
  rw [depth_zero] at hH
  have : (0 : ℝ≥0) < cInv H := by unfold cInv; positivity
  exact absurd (ENNReal.coe_eq_zero.1 hH.symm) this.ne'

/-- Le seuil de séparation est néanmoins exact : équivalence au niveau `0`, séparation à tout
niveau positif. -/
theorem threshold :
    ObsEquiv Rid (budgetLT cInv univ 0) true false ∧
      ∀ b : ℝ≥0∞, 0 < b → ¬ ObsEquiv Rid (budgetLT cInv univ b) true false :=
  ⟨obsEquiv_budgetLT_zero true false, sepDepth_eq_zero_iff_forall_budgetLT.1 depth_zero⟩

end Witness

end IWS.AnnexL
