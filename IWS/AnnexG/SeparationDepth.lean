import IWS.AnnexG.Monotonicity
import Mathlib.Basic.ENNReal.Basic

/-!
# Annexe G, G8 : complexité et profondeur de séparabilité

Référence : `Volume_I/Annexes/IWS_ANNEXE_G.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
section `annexe-histoires-c-independance` : `prop:G-c-independance-quotient`,
`eq:annexe-G-longueur-separation`, convention `ℓ = +∞`. Dossier de conception :
`docs/AnnexG/G0_conception.md`, § 5 (G8) et § 7 (P5).

## Contenu

* **Ensemble séparateur** `sepSet R 𝔅 X Y = {H ∈ 𝔅 | R X H ≠ R Y H}`. Il ne dépend pas de `c`.
* **Profondeur de séparabilité** `sepDepth c R 𝔅 X Y = ⨅ H ∈ sepSet R 𝔅 X Y, c H` dans `ℝ≥0∞`,
  pour une complexité scalaire `c : 𝔐 → ℝ≥0` (valeurs finies, non négatives). La convention
  `ℓ = +∞` en l'absence d'histoire séparatrice est celle de l'infimum vide.
* **`c`-indépendance du quotient** (`prop:G-c-independance-quotient`, première partie). Elle est
  **métathéorique** : `ObsEquiv R 𝔅` ne prend pas `c` en argument. Son ombre formelle est
  `sepDepth_eq_top_iff` (pour toute `c`) et `sepDepth_eq_top_iff_indep`.
* **Dépendance de la profondeur vis-à-vis de `c`** (seconde partie) : `exists_sepDepth_ne`, à
  ensemble séparateur identique.
* **Dépendance indirecte du quotient** lorsque le budget est défini par `c` :
  `exists_budget_quotient_depends`.
* **Antitonie** de la profondeur sous enrichissement observationnel, à `c` fixée.

## Hypothèses non requises

`c` n'est supposée ni additive, ni croissante par préfixe, ni strictement positive. Le budget peut
être vide. Aucune hypothèse sur `𝔛`, `E`, `𝒴`.

## Ce qui n'est pas affirmé

* L'infimum n'est pas supposé atteint.
* Une paire non équivalente peut avoir une profondeur **nulle** (`exists_sepDepth_eq_zero`) :
  aucune positivité stricte n'est déduite.
* Aucune structure métrique ou ultramétrique (la distance de l'annexe L est hors périmètre).
* `sepDepth` est un **infimum de complexité**. Ce n'est pas la profondeur événementielle du
  volume II (`≡_k^𝓗`, comptée en nombre de Kairos).
-/

open scoped ENNReal NNReal

namespace IWS.AnnexG

variable {E 𝔛 𝒴 𝒴₁ 𝒴₂ : Type*}

/-! ## Ensemble séparateur -/

/-- **Histoires séparatrices** de `X` et `Y` dans `𝔅` pour la résolution `R`. -/
def sepSet (R : 𝔛 → FreeMonoid E → 𝒴) (𝔅 : Set (FreeMonoid E)) (X Y : 𝔛) :
    Set (FreeMonoid E) :=
  {H | H ∈ 𝔅 ∧ R X H ≠ R Y H}

section SepSet

variable {R : 𝔛 → FreeMonoid E → 𝒴} {𝔅 : Set (FreeMonoid E)} {X Y : 𝔛}

theorem mem_sepSet {H : FreeMonoid E} : H ∈ sepSet R 𝔅 X Y ↔ H ∈ 𝔅 ∧ R X H ≠ R Y H :=
  Iff.rfl

/-- L'ensemble séparateur est vide si et seulement si `X ∼_{𝔅,𝔯} Y`. -/
theorem sepSet_eq_empty_iff : sepSet R 𝔅 X Y = ∅ ↔ ObsEquiv R 𝔅 X Y := by
  constructor
  · intro h H hH
    by_contra hne
    have : H ∈ sepSet R 𝔅 X Y := ⟨hH, hne⟩
    rw [h] at this
    exact this
  · intro h
    ext H
    exact ⟨fun ⟨hH, hne⟩ => (hne (h H hH)).elim, fun hH => hH.elim⟩

/-- Budget vide : aucun séparateur. -/
theorem sepSet_empty : sepSet R ∅ X Y = ∅ :=
  sepSet_eq_empty_iff.2 (obsEquiv_empty R X Y)

end SepSet

/-! ## Profondeur de séparabilité -/

/-- **`ℓ_{c,𝔅,𝔯}(X,Y)`** (`eq:annexe-G-longueur-separation`) : infimum des complexités des
histoires séparatrices, dans `ℝ≥0∞`, égal à `⊤` (`+∞`) si aucune histoire de `𝔅` ne sépare la
paire. C'est un infimum de complexité, distinct de la profondeur événementielle du volume II.
L'infimum n'est pas supposé atteint. -/
noncomputable def sepDepth (c : FreeMonoid E → ℝ≥0) (R : 𝔛 → FreeMonoid E → 𝒴)
    (𝔅 : Set (FreeMonoid E)) (X Y : 𝔛) : ℝ≥0∞ :=
  ⨅ H ∈ sepSet R 𝔅 X Y, (c H : ℝ≥0∞)

section Depth

variable {c : FreeMonoid E → ℝ≥0} {R : 𝔛 → FreeMonoid E → 𝒴} {𝔅 : Set (FreeMonoid E)}
  {X Y : 𝔛}

/-- Toute histoire séparatrice majore la profondeur. -/
theorem sepDepth_le {H : FreeMonoid E} (hH : H ∈ 𝔅) (hne : R X H ≠ R Y H) :
    sepDepth c R 𝔅 X Y ≤ c H :=
  iInf₂_le H ⟨hH, hne⟩

/-- Minoration : un minorant commun des complexités séparatrices minore la profondeur. -/
theorem le_sepDepth {r : ℝ≥0∞} (h : ∀ H ∈ 𝔅, R X H ≠ R Y H → r ≤ c H) :
    r ≤ sepDepth c R 𝔅 X Y :=
  le_iInf₂ fun H hH => h H hH.1 hH.2

/-- **Profondeur infinie ⇔ absence de séparation** : `ℓ = +∞ ↔ X ∼_{𝔅,𝔯} Y`, pour **toute**
complexité `c` à valeurs finies. -/
theorem sepDepth_eq_top_iff : sepDepth c R 𝔅 X Y = ⊤ ↔ ObsEquiv R 𝔅 X Y := by
  rw [sepDepth, iInf₂_eq_top, ← sepSet_eq_empty_iff, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h H hH => ENNReal.coe_ne_top (h H hH), fun h H hH => (h H hH).elim⟩

/-- Forme contraposée : une paire non équivalente a une profondeur finie. -/
theorem sepDepth_lt_top_iff : sepDepth c R 𝔅 X Y < ⊤ ↔ ¬ ObsEquiv R 𝔅 X Y := by
  rw [lt_top_iff_ne_top, Ne, sepDepth_eq_top_iff]

/-- **Ombre formelle de la `c`-indépendance du quotient** : le caractère infini de la profondeur
ne dépend pas de la complexité choisie. -/
theorem sepDepth_eq_top_iff_indep (c' : FreeMonoid E → ℝ≥0) :
    sepDepth c R 𝔅 X Y = ⊤ ↔ sepDepth c' R 𝔅 X Y = ⊤ := by
  rw [sepDepth_eq_top_iff, sepDepth_eq_top_iff]

/-- Budget vide : profondeur infinie. -/
theorem sepDepth_empty : sepDepth c R ∅ X Y = ⊤ :=
  sepDepth_eq_top_iff.2 (obsEquiv_empty R X Y)

theorem sepDepth_self : sepDepth c R 𝔅 X X = ⊤ :=
  sepDepth_eq_top_iff.2 fun _ _ => rfl

theorem sepDepth_comm : sepDepth c R 𝔅 X Y = sepDepth c R 𝔅 Y X := by
  have : sepSet R 𝔅 X Y = sepSet R 𝔅 Y X := by
    ext H; exact and_congr_right fun _ => ne_comm
  rw [sepDepth, sepDepth, this]

end Depth

/-! ## Antitonie sous enrichissement observationnel, à complexité fixée -/

section Anti

variable {c : FreeMonoid E → ℝ≥0} {X Y : 𝔛}

/-- Un budget plus grand contient plus de séparateurs. -/
theorem sepSet_mono_budget {R : 𝔛 → FreeMonoid E → 𝒴} {𝔅₁ 𝔅₂ : Set (FreeMonoid E)}
    (h𝔅 : 𝔅₁ ⊆ 𝔅₂) : sepSet R 𝔅₁ X Y ⊆ sepSet R 𝔅₂ X Y :=
  fun _ hH => ⟨h𝔅 hH.1, hH.2⟩

/-- Une résolution plus fine sépare au moins les mêmes histoires. -/
theorem sepSet_mono_refines {R₁ : 𝔛 → FreeMonoid E → 𝒴₁} {R₂ : 𝔛 → FreeMonoid E → 𝒴₂}
    {𝔅 : Set (FreeMonoid E)} (hρ : Refines R₁ R₂) : sepSet R₁ 𝔅 X Y ⊆ sepSet R₂ 𝔅 X Y := by
  obtain ⟨π, hπ⟩ := hρ
  intro H ⟨hH, hne⟩
  refine ⟨hH, fun heq => hne ?_⟩
  rw [hπ X H, hπ Y H, heq]

/-- Inclusion des séparateurs ⇒ profondeur plus petite. -/
theorem sepDepth_anti_of_sepSet_subset {R₁ : 𝔛 → FreeMonoid E → 𝒴₁}
    {R₂ : 𝔛 → FreeMonoid E → 𝒴₂} {𝔅₁ 𝔅₂ : Set (FreeMonoid E)}
    (h : sepSet R₁ 𝔅₁ X Y ⊆ sepSet R₂ 𝔅₂ X Y) : sepDepth c R₂ 𝔅₂ X Y ≤ sepDepth c R₁ 𝔅₁ X Y :=
  biInf_mono h

/-- Cas particulier « budget seul » : `𝔅₁ ⊆ 𝔅₂ ⇒ ℓ_{c,𝔅₂,𝔯} ≤ ℓ_{c,𝔅₁,𝔯}`. -/
theorem sepDepth_anti_budget {R : 𝔛 → FreeMonoid E → 𝒴} {𝔅₁ 𝔅₂ : Set (FreeMonoid E)}
    (h𝔅 : 𝔅₁ ⊆ 𝔅₂) : sepDepth c R 𝔅₂ X Y ≤ sepDepth c R 𝔅₁ X Y :=
  sepDepth_anti_of_sepSet_subset (sepSet_mono_budget h𝔅)

/-- Cas particulier « résolution seule » : `𝔯₁ ⪯ 𝔯₂ ⇒ ℓ_{c,𝔅,𝔯₂} ≤ ℓ_{c,𝔅,𝔯₁}`. -/
theorem sepDepth_anti_refines {R₁ : 𝔛 → FreeMonoid E → 𝒴₁} {R₂ : 𝔛 → FreeMonoid E → 𝒴₂}
    {𝔅 : Set (FreeMonoid E)} (hρ : Refines R₁ R₂) :
    sepDepth c R₂ 𝔅 X Y ≤ sepDepth c R₁ 𝔅 X Y :=
  sepDepth_anti_of_sepSet_subset (sepSet_mono_refines hρ)

/-- **Antitonie conjointe** : si `𝔅₁ ⊆ 𝔅₂` et `𝔯₁ ⪯ 𝔯₂`, alors `ℓ_{c,𝔅₂,𝔯₂} ≤ ℓ_{c,𝔅₁,𝔯₁}`. -/
theorem sepDepth_anti {R₁ : 𝔛 → FreeMonoid E → 𝒴₁} {R₂ : 𝔛 → FreeMonoid E → 𝒴₂}
    {𝔅₁ 𝔅₂ : Set (FreeMonoid E)} (h𝔅 : 𝔅₁ ⊆ 𝔅₂) (hρ : Refines R₁ R₂) :
    sepDepth c R₂ 𝔅₂ X Y ≤ sepDepth c R₁ 𝔅₁ X Y :=
  sepDepth_anti_of_sepSet_subset ((sepSet_mono_refines hρ).trans (sepSet_mono_budget h𝔅))

end Anti

/-! ## Exemples -/

/-- Réponse d'exemple sur `𝔛 = Bool`, `E = Unit` : l'histoire vide ne sépare rien, toute
histoire non vide lit l'état. -/
private def exResp (X : Bool) (H : FreeMonoid Unit) : Bool :=
  X || H.toList.isEmpty

private theorem exResp_one (X : Bool) : exResp X 1 = true := by
  simp [exResp]

private theorem exResp_of (X : Bool) : exResp X (FreeMonoid.of ()) = X := by
  simp [exResp]

private theorem exResp_sep : exResp true (FreeMonoid.of ()) ≠ exResp false (FreeMonoid.of ()) := by
  rw [exResp_of, exResp_of]; decide

/-- **Seconde partie de `prop:G-c-independance-quotient`** : à classe, résolution et paire fixées
(donc à ensemble séparateur identique), la profondeur dépend de `c`. Ici `c ≡ 0` donne `0` et
`c' ≡ 1` donne `1`. Un changement de `c` **peut** modifier la profondeur, mais ne la modifie pas
nécessairement (par exemple, `ℓ = ⊤` pour toute `c` lorsque la paire est équivalente). -/
theorem exists_sepDepth_ne :
    ∃ (c c' : FreeMonoid Unit → ℝ≥0) (R : Bool → FreeMonoid Unit → Bool)
      (𝔅 : Set (FreeMonoid Unit)) (X Y : Bool),
      sepDepth c R 𝔅 X Y ≠ sepDepth c' R 𝔅 X Y := by
  refine ⟨fun _ => 0, fun _ => 1, exResp, Set.univ, true, false, ?_⟩
  have h0 : sepDepth (fun _ => 0) exResp Set.univ true false = 0 :=
    le_antisymm (by simpa using sepDepth_le (c := fun _ => 0) (Set.mem_univ _) exResp_sep)
      zero_le
  have h1 : sepDepth (fun _ => 1) exResp Set.univ true false = 1 := by
    refine le_antisymm (by simpa using sepDepth_le (c := fun _ => 1) (Set.mem_univ _) exResp_sep)
      (le_sepDepth fun _ _ _ => by simp)
  rw [h0, h1]
  exact zero_ne_one

/-- **Aucune positivité stricte** : une paire **non équivalente** peut avoir une profondeur nulle
(une histoire séparatrice de complexité nulle). -/
theorem exists_sepDepth_eq_zero :
    ∃ (c : FreeMonoid Unit → ℝ≥0) (R : Bool → FreeMonoid Unit → Bool)
      (𝔅 : Set (FreeMonoid Unit)) (X Y : Bool),
      ¬ ObsEquiv R 𝔅 X Y ∧ sepDepth c R 𝔅 X Y = 0 := by
  refine ⟨fun _ => 0, exResp, Set.univ, true, false, fun h => exResp_sep (h _ (Set.mem_univ _)),
    le_antisymm ?_ zero_le⟩
  simpa using sepDepth_le (c := fun _ => 0) (Set.mem_univ _) exResp_sep

/-- **Dépendance indirecte du quotient** (`prop:G-c-independance-quotient`, second alinéa) :
lorsque le budget est défini par la complexité, `𝔅_b^c = {H | c H ≤ b}`, changer `c` peut changer
le quotient. Le changement passe par la classe admissible, non par la définition de `∼`.
Ici `c = longueur`, `c' ≡ 0`, `b = 0` : `𝔅_0^c = {ε}` ne sépare pas, `𝔅_0^{c'} = 𝔐` sépare. -/
theorem exists_budget_quotient_depends :
    ∃ (c c' : FreeMonoid Unit → ℝ≥0) (b : ℝ≥0) (R : Bool → FreeMonoid Unit → Bool) (X Y : Bool),
      ObsEquiv R (budget c b) X Y ∧ ¬ ObsEquiv R (budget c' b) X Y := by
  refine ⟨fun H => (H.toList.length : ℝ≥0), fun _ => 0, 0, exResp, true, false, ?_, ?_⟩
  · intro H hH
    have hlen : H.toList.length = 0 := by
      have : (H.toList.length : ℝ≥0) ≤ 0 := hH
      exact_mod_cast le_antisymm this zero_le
    have hH1 : H = 1 := FreeMonoid.ext (List.eq_nil_of_length_eq_zero hlen)
    rw [hH1, exResp_one, exResp_one]
  · intro h
    exact exResp_sep (h _ (show (0 : ℝ≥0) ≤ 0 from le_rfl))

end IWS.AnnexG
