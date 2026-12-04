import IWS.AnnexI.Framework
import Mathlib.Basic.Real.Basic

/-!
# Annexe I, HK2 : modèles jouets

Modèles finis-dimensionnels **ad hoc**, sans prétention sur le modèle canonique de l'annexe I
(`annexe-I-verification-canonique`, hors périmètre de HK2).

## Modèle positif non dégénéré

État `(y, a, b, s, c) ∈ ℝ⁵` : `y` variable rapide, `a, b` deux canaux appariés, `s` contenu lent,
`c` variable omise (compteur d'activations). Épisodes :
* `drive u` : `y, a, b += u`, `s += (a + b)/2`, `c += 1` ;
* `relax` : `a, b := a/2, b/2` ;
* `regr` (regraine) : `y := 0`.

La symétrie `σ` échange `a` et `b` ; `ℳ_al = Fix σ = {a = b}`. Lecture `𝟏[1 ≤ s + a]`.
Résumé lent `z = (p, s)`, injection `ι (p, s) c = (0, p, p, s, c)`.

* (A2) par la voie structurelle : équivariance ⇒ invariance de `Fix σ` (`toy_alignedInvariant`) ;
* (A3) par la voie structurelle : le résumé `κ = (y, a, b, s)` est autonome et `κ ∘ ι` ne dépend
  pas de `c` (`toy_A3`), pour **toute** classe de sondes ;
* (A4) : `toy_regraine` ;
* plusieurs réponses (`toy_omegaHat_values`), réduction effective (`ℝ⁵ → ℝ²`, les deux
  coordonnées de `z` étant actives : `toy_both_coordinates_matter`) ;
* indépendance observationnelle vis-à-vis de `c` bien que `c` diffère effectivement
  (`toy_omitted_differs_same_response`, `toy_history_indep`).

## Contre-exemple : invariance sans suffisance

`drive'` couple la variable omise aux canaux (`a, b += c`). L'équivariance, donc (A2), est
conservée (`toyBad_alignedInvariant`), mais (A3) échoue pour une sonde explicite
(`toyBad_not_A3`) : l'invariance alignée n'implique pas la suffisance observationnelle.
-/

namespace IWS.AnnexI.Toy

open Set IWS.AnnexG

/-- État du modèle jouet. -/
@[ext] structure St where
  y : ℝ
  a : ℝ
  b : ℝ
  s : ℝ
  c : ℝ

/-- Épisodes. -/
inductive Ep
  | drive (u : ℝ)
  | relax
  | regr

/-- Transitions du modèle positif. -/
noncomputable def Φ : Ep → St → St
  | .drive u, x => ⟨x.y + u, x.a + u, x.b + u, x.s + (x.a + x.b) / 2, x.c + 1⟩
  | .relax, x => ⟨x.y, x.a / 2, x.b / 2, x.s, x.c⟩
  | .regr, x => ⟨0, x.a, x.b, x.s, x.c⟩

/-- Symétrie d'échange des canaux. -/
def σ (x : St) : St := ⟨x.y, x.b, x.a, x.s, x.c⟩

/-- Sous-espace aligné `ℳ_al = Fix σ`. -/
def Mal : Set St := Function.fixedPoints σ

theorem mem_Mal_iff {x : St} : x ∈ Mal ↔ x.a = x.b := by
  constructor
  · intro h
    exact (congrArg St.a h).symm
  · intro h
    show σ x = x
    ext <;> simp [σ, h]

/-- Lecture binaire. -/
noncomputable def τ (x : St) : Bool := decide (1 ≤ x.s + x.a)

/-- Résumé lent `z = (p, s)` et injection `ι`. -/
def ι (z : ℝ × ℝ) (c : ℝ) : St := ⟨0, z.1, z.1, z.2, c⟩

def ζ (x : St) : ℝ × ℝ := (x.a, x.s)

def ω (x : St) : ℝ := x.c

/-- Réponse terminale du modèle. -/
noncomputable abbrev R : St → FreeMonoid Ep → Bool := terminalResponse Φ τ

theorem toy_equivariant : IsEquivariant σ Φ := by
  intro e x
  cases e <;> ext <;> simp [Φ, σ, add_comm]

/-- **(A2)** par la voie structurelle (équivariance). -/
theorem toy_alignedInvariant : IsAlignedInvariant Φ Mal :=
  mapsTo_fixedPoints_of_equivariant toy_equivariant

/-- Résumé autonome `κ = (y, a, b, s)`, qui oublie `c`. -/
def κ (x : St) : ℝ × ℝ × ℝ × ℝ := (x.y, x.a, x.b, x.s)

noncomputable def Ψ : Ep → ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ
  | .drive u, (y, a, b, s) => (y + u, a + u, b + u, s + (a + b) / 2)
  | .relax, (y, a, b, s) => (y, a / 2, b / 2, s)
  | .regr, (_, a, b, s) => (0, a, b, s)

theorem toy_autonomous : SummaryAutonomous Φ κ Ψ := by
  intro e x
  cases e <;> rfl

theorem τ_eq : τ = (fun w : ℝ × ℝ × ℝ × ℝ => decide (1 ≤ w.2.2.2 + w.2.1)) ∘ κ := rfl

/-- **(A3)** par la voie structurelle, pour toute classe de sondes. -/
theorem toy_A3 (𝔓 : Set (FreeMonoid Ep)) : A3Resp R 𝔓 ι := by
  have := a3Resp_of_autonomous toy_autonomous (ι := ι) (fun _ _ _ => rfl)
    (fun w : ℝ × ℝ × ℝ × ℝ => decide (1 ≤ w.2.2.2 + w.2.1)) 𝔓
  rwa [← τ_eq] at this

/-- **(A4)** : sur `ℳ_al`, la regraine produit `ι (ζ x) (ω x)`. -/
theorem toy_regraine : IsAlignedRegraine Φ .regr Mal ι ζ ω := by
  intro x hx
  rw [mem_Mal_iff] at hx
  ext <;> simp [Φ, ι, ζ, ω, hx]

/-- Valeur explicite de `Ω̂` pour la sonde `relax`. -/
theorem toy_omegaHat_relax (c₀ : ℝ) (p s : ℝ) :
    omegaHat R ι c₀ (FreeMonoid.of .relax) (p, s) = decide (1 ≤ s + p / 2) := by
  simp [omegaHat, R, terminalResponse, Φ, ι, τ]
  congr

/-- **Plusieurs réponses.** `Ω̂` n'est pas constante. -/
theorem toy_omegaHat_values (c₀ : ℝ) :
    omegaHat R ι c₀ (FreeMonoid.of .relax) (0, 0) = false ∧
      omegaHat R ι c₀ (FreeMonoid.of .relax) (0, 2) = true := by
  simp only [toy_omegaHat_relax]
  norm_num

/-- **Les deux coordonnées du résumé sont actives** pour la sonde `relax` : la réduction
`ℝ⁵ → ℝ²` ne peut pas être poursuivie en oubliant `p` ou `s`. -/
theorem toy_both_coordinates_matter (c₀ : ℝ) :
    omegaHat R ι c₀ (FreeMonoid.of .relax) (0, 0) ≠ omegaHat R ι c₀ (FreeMonoid.of .relax) (2, 0) ∧
      omegaHat R ι c₀ (FreeMonoid.of .relax) (0, 0) ≠
        omegaHat R ι c₀ (FreeMonoid.of .relax) (0, 2) := by
  simp only [toy_omegaHat_relax]
  norm_num

/-- **Indépendance observationnelle vis-à-vis de la variable omise.** Les états `ι z 0` et
`ι z 1` sont distincts, mais aucune sonde ne les distingue. -/
theorem toy_omitted_differs_same_response (z : ℝ × ℝ) :
    ι z 0 ≠ ι z 1 ∧ ∀ Pr, R (ι z 0) Pr = R (ι z 1) Pr := by
  refine ⟨fun h => by simpa [ι] using congrArg St.c h, fun Pr => toy_A3 univ Pr (mem_univ _) z 0 1⟩

/-- **Après une histoire.** Deux états initiaux alignés qui ne diffèrent que par `c` donnent la
même réponse à `𝒜 · regr · 𝒫`, pour toute histoire `𝒜` et toute sonde `𝒫`, et cette réponse est
`Ω̂ (ζ (Φ_𝒜 X))`. -/
theorem toy_history_indep (p s : ℝ) (A Pr : FreeMonoid Ep) :
    R ⟨0, p, p, s, 0⟩ (A * FreeMonoid.of .regr * Pr) =
        omegaHat R ι 0 Pr (ζ (histMap Φ A ⟨0, p, p, s, 0⟩)) ∧
      R ⟨0, p, p, s, 0⟩ (A * FreeMonoid.of .regr * Pr) =
        R ⟨0, p, p, s, 7⟩ (A * FreeMonoid.of .regr * Pr) := by
  have hX : ∀ c : ℝ, (⟨0, p, p, s, c⟩ : St) ∈ Mal := fun c => mem_Mal_iff.2 rfl
  have h0 := terminal_history_eq_omegaHat toy_alignedInvariant toy_regraine (toy_A3 univ) 0
    (hX 0) A (mem_univ Pr)
  have h7 := terminal_history_eq_omegaHat toy_alignedInvariant toy_regraine (toy_A3 univ) 0
    (hX 7) A (mem_univ Pr)
  have hz : ζ (histMap Φ A ⟨0, p, p, s, 0⟩) = ζ (histMap Φ A ⟨0, p, p, s, 7⟩) := by
    have e0 := histMap_semiconj toy_autonomous A ⟨0, p, p, s, 0⟩
    have e7 := histMap_semiconj toy_autonomous A ⟨0, p, p, s, 7⟩
    have hk : κ ⟨0, p, p, s, 0⟩ = κ ⟨0, p, p, s, 7⟩ := rfl
    rw [hk, ← e7] at e0
    simp only [ζ]
    exact Prod.ext (congrArg (fun w => w.2.1) e0) (congrArg (fun w => w.2.2.2) e0)
  refine ⟨h0, ?_⟩
  show terminalResponse Φ τ _ _ = terminalResponse Φ τ _ _
  rw [h0, h7, hz]

/-! ## Contre-exemple : invariance alignée sans suffisance -/

/-- Transitions où la variable omise est couplée aux canaux. -/
noncomputable def Φbad : Ep → St → St
  | .drive u, x => ⟨x.y + u, x.a + u + x.c, x.b + u + x.c, x.s + (x.a + x.b) / 2, x.c + 1⟩
  | .relax, x => ⟨x.y, x.a / 2, x.b / 2, x.s, x.c⟩
  | .regr, x => ⟨0, x.a, x.b, x.s, x.c⟩

theorem toyBad_equivariant : IsEquivariant σ Φbad := by
  intro e x
  cases e <;> ext <;> simp [Φbad, σ, add_comm]

/-- (A2) est conservée. -/
theorem toyBad_alignedInvariant : IsAlignedInvariant Φbad Mal :=
  mapsTo_fixedPoints_of_equivariant toyBad_equivariant

/-- **(A3) échoue** pour la classe réduite à la sonde `drive 0`. -/
theorem toyBad_not_A3 : ¬ A3Resp (terminalResponse Φbad τ) {FreeMonoid.of (.drive 0)} ι := by
  intro h
  have := h _ rfl (0, 0) 0 1
  simp only [terminalResponse, histMap_of, Φbad, ι, τ] at this
  norm_num at this
  exact absurd this (by norm_num : ¬ (1 : ℝ) ≤ 0)

end IWS.AnnexI.Toy
