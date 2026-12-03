import IWS.AnnexD.ForcedSystem
import IWS.Analysis.ODEExistence

/-!
# Annexe G, G10a, palier P1a : existence sous forçage constant sur tout intervalle fini

Instanciation scalaire de l'annexe G sur le système de l'annexe D (`field p`, `ℝ³`). Ce module
établit l'**existence** de courbes intégrales du champ autonome `field p` sur **tout intervalle
déclaré** `[a, b]`, depuis **tout état** de `ℝ³`, pour **tous** les paramètres vérifiant
`0 ≤ p.lam`. Le forçage constant `u` est un champ de `p` : aucune hypothèse n'est faite sur lui.

Dossier : `docs/AnnexG/G10a_faisabilite.md` (O5c) ; rapport : `docs/AnnexG/G10a_P1a_rapport.md`.

## Stratégie (sans circularité)

1. **Bornes a priori** (`norm_le_aprioriBound`) pour les courbes intégrales du champ **composé**
   `z ↦ field p (ρ z)`, pour **toute** application `ρ` qui réduit chaque coordonnée en valeur
   absolue (`|ρ z i| ≤ |z i|`). Le cas `ρ = id` (vraies solutions) et le cas du rabot
   `ρ = coordClamp R` (solutions tronquées) sont couverts par **le même** énoncé, avec **la même**
   borne, indépendante de `R` :
   - contrôle de `θ` : `|θ̇| ≤ |β|·|θ| + |α| + |u|`, Grönwall ;
   - contrôle de l'état complet, sachant `|θ| ≤ Θ` : `‖ż‖ ≤ (3 + |γ₀| + |γ₁|·|c|·Θ + |β|)·‖z‖ +
     |α| + |u| + |ζ|`, Grönwall. On utilise `0 ≤ mpar ≤ 1` (pour `λ ≥ 0`) et `|tanh| ≤ 1`.
2. **Troncature** : `field p ∘ coordClamp R` est globalement lipschitzien et borné ; Picard–Lindelöf
   donne une solution tronquée sur `[a, b]`.
3. **Sortie impossible** : la borne a priori s'applique **directement** à la solution tronquée
   (étape 1 avec `ρ = coordClamp R`). Pour `R` strictement supérieur à cette borne, la solution
   reste dans le cube où le rabot est l'identité ; c'est donc une solution du champ d'origine.
   Cet argument remplace l'argument de première sortie : il n'exige ni borne supérieure d'un
   ensemble de temps ni continuité au temps de sortie, et la borne n'est jamais appliquée à une
   courbe dont on ignorerait encore qu'elle est solution du champ considéré.

## Distinctions

* **Existence sur un intervalle déclaré** : `exists_isIntegralCurveOn_field` (tout `[a, b]`,
  `a ≤ b`). L'existence **locale** en est un cas particulier. L'existence **globale** sur
  `[0, +∞)` n'est **pas** énoncée ici (palier 2) ; elle n'est pas déduite de l'unicité seule.
* **Durée nulle** (`a = b`) : couverte par l'énoncé général, et traitée explicitement par
  `isIntegralCurveOn_field_Icc_self` (toute courbe convient sur `[a, a]`).
* **Unicité** : établie en annexe D / `Analysis` ; elle est seulement **combinée** ici
  (`existsUnique_isIntegralCurveOn_field`).

Le champ `field p` n'est **en général** pas globalement lipschitzien (produit `γ₁·c·|θ|·v`,
coefficient `mpar λ (c·θ)·x`) ; la troncature est donc nécessaire dans le cas général.
-/

open Set Real
open IWS.AnnexC IWS.AnnexD IWS.Analysis

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace IWS.AnnexG.ScalarInstance

/-! ## Le coefficient de rappel est dans `[0, 1]` -/

lemma mpar_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (r : ℝ) : 0 ≤ mpar lam r :=
  div_nonneg (by positivity) (mpar_den_pos hlam r).le

lemma mpar_le_one {lam : ℝ} (hlam : 0 ≤ lam) (r : ℝ) : mpar lam r ≤ 1 := by
  rw [mpar, div_le_one (mpar_den_pos hlam r)]
  nlinarith [sq_nonneg r, mul_nonneg hlam (sq_nonneg r)]

private lemma abs_mul_tanh_le (k x : ℝ) : |k * tanh x| ≤ |k| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg k) (abs_tanh_lt_one x).le

private lemma abs_apply_le_norm (z : ℝ³) (i : Fin 3) : |z i| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i

/-! ## Majorations du champ -/

/-- Composante `θ` du champ. -/
lemma abs_field_two_le (p : ScalarParams) (w : ℝ³) :
    |field p w 2| ≤ |p.β| * |w 2| + (|p.α| + |p.u|) := by
  have h : field p w 2 = p.α * tanh (w 0) + p.u - p.β * w 2 := by simp [field]
  rw [h]
  have h1 := abs_le.1 (abs_mul_tanh_le p.α (w 0))
  have h2 := abs_le.1 (le_refl |p.u|)
  have h3 : |p.β * w 2| = |p.β| * |w 2| := abs_mul _ _
  have h3' := abs_le.1 h3.le
  rw [abs_le]
  constructor <;> linarith [neg_abs_le p.u, le_abs_self p.u, h1.1, h1.2, h3'.1, h3'.2]

/-- Majoration affine du champ en un point `w` dont les coordonnées sont dominées par celles de
`z`, sachant `|z 2| ≤ Θ`. -/
lemma norm_field_le (p : ScalarParams) (hlam : 0 ≤ p.lam) {w z : ℝ³}
    (hwz : ∀ i, |w i| ≤ |z i|) {Θ : ℝ} (hΘ : |z 2| ≤ Θ) :
    ‖field p w‖ ≤ (3 + |p.γ₀| + |p.γ₁| * |p.c| * Θ + |p.β|) * ‖z‖ +
      (|p.α| + |p.u| + |p.ζ|) := by
  have hz0 := (hwz 0).trans (abs_apply_le_norm z 0)
  have hz1 := (hwz 1).trans (abs_apply_le_norm z 1)
  have hw2 := (hwz 2).trans hΘ
  have hz2 := (hwz 2).trans (abs_apply_le_norm z 2)
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans hΘ
  -- composante 0
  have c0 : |field p w 0| ≤ ‖z‖ := by simpa [field] using hz1
  -- composante 1
  have e1 : field p w 1 = -(p.γ₀ + p.γ₁ * (p.c * |w 2|)) * w 1 - mpar p.lam (p.c * w 2) * w 0
      + p.ζ * tanh (w 0) := by simp [field]
  have hdamp : |p.γ₀ + p.γ₁ * (p.c * |w 2|)| ≤ |p.γ₀| + |p.γ₁| * |p.c| * Θ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_abs, ← mul_assoc]
    gcongr
  have hA : |(p.γ₀ + p.γ₁ * (p.c * |w 2|)) * w 1| ≤ (|p.γ₀| + |p.γ₁| * |p.c| * Θ) * ‖z‖ := by
    rw [abs_mul]
    exact mul_le_mul hdamp hz1 (abs_nonneg _) (by positivity)
  have hB : |mpar p.lam (p.c * w 2) * w 0| ≤ ‖z‖ := by
    rw [abs_mul, abs_of_nonneg (mpar_nonneg hlam _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mpar_le_one hlam _)).trans hz0
  have hC := abs_mul_tanh_le p.ζ (w 0)
  have c1 : |field p w 1| ≤ (|p.γ₀| + |p.γ₁| * |p.c| * Θ) * ‖z‖ + ‖z‖ + |p.ζ| := by
    rw [e1]
    have hA' := abs_le.1 hA
    have hB' := abs_le.1 hB
    have hC' := abs_le.1 hC
    have hneg : -(p.γ₀ + p.γ₁ * (p.c * |w 2|)) * w 1 = -((p.γ₀ + p.γ₁ * (p.c * |w 2|)) * w 1) := by
      ring
    rw [hneg, abs_le]
    constructor <;> linarith [hA'.1, hA'.2, hB'.1, hB'.2, hC'.1, hC'.2]
  -- composante 2
  have c2 : |field p w 2| ≤ |p.β| * ‖z‖ + (|p.α| + |p.u|) :=
    (abs_field_two_le p w).trans (by gcongr)
  -- somme
  have hsum := norm_le_sum_abs (field p w)
  rw [Fin.sum_univ_three] at hsum
  have hγ : 0 ≤ |p.γ₁| * |p.c| * Θ * ‖z‖ := by positivity
  nlinarith [abs_nonneg p.γ₀, abs_nonneg p.β]

/-! ## Bornes a priori -/

/-- Borne a priori sur `|θ|` sur un horizon `T`, depuis un état de norme au plus `δ`. -/
noncomputable def thetaBound (p : ScalarParams) (δ T : ℝ) : ℝ :=
  gronwallBound δ (|p.β| + 1) (|p.α| + |p.u|) T

/-- Borne a priori sur la norme de l'état sur un horizon `T`, depuis un état de norme au plus
`δ`. -/
noncomputable def aprioriBound (p : ScalarParams) (δ T : ℝ) : ℝ :=
  gronwallBound δ (3 + |p.γ₀| + |p.γ₁| * |p.c| * thetaBound p δ T + |p.β|)
    (|p.α| + |p.u| + |p.ζ|) T

lemma thetaBound_nonneg (p : ScalarParams) {δ T : ℝ} (hδ : 0 ≤ δ) (hT : 0 ≤ T) :
    0 ≤ thetaBound p δ T :=
  gronwallBound_nonneg (by positivity) hδ (by positivity) hT

lemma aprioriBound_nonneg (p : ScalarParams) {δ T : ℝ} (hδ : 0 ≤ δ) (hT : 0 ≤ T) :
    0 ≤ aprioriBound p δ T := by
  have := thetaBound_nonneg p hδ hT
  exact gronwallBound_nonneg (by positivity) hδ (by positivity) hT

/-- **Bornes a priori** pour les courbes intégrales sur `[a, b]` du champ `z ↦ field p (ρ z)`,
pour toute application `ρ` réduisant chaque coordonnée en valeur absolue. La borne ne dépend que
de `p`, de `‖γ a‖` et de `b − a` : ni de `ρ`, ni de la courbe. -/
theorem norm_le_aprioriBound (p : ScalarParams) (hlam : 0 ≤ p.lam) {ρ : ℝ³ → ℝ³}
    (hρ : ∀ z i, |ρ z i| ≤ |z i|) {γ : ℝ → ℝ³} {a b : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ z => field p (ρ z)) (Icc a b)) :
    ∀ t ∈ Icc a b, ‖γ t‖ ≤ aprioriBound p ‖γ a‖ (b - a) := by
  intro t ht
  have hab : 0 ≤ b - a := sub_nonneg.2 (ht.1.trans ht.2)
  have hδ : 0 ≤ ‖γ a‖ := norm_nonneg _
  -- contrôle de θ
  have hθ : ∀ s ∈ Icc a b, ‖γ s 2‖ ≤ thetaBound p ‖γ a‖ (b - a) := by
    refine norm_le_of_hasDerivWithinAt_Icc (f := fun s => γ s 2)
      (f' := fun s => field p (ρ (γ s)) 2) (by positivity) hδ (by positivity) (fun s hs => ?_)
      (by simpa [Real.norm_eq_abs] using abs_apply_le_norm (γ a) 2) (fun s _ => ?_)
    · have := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt s
        (hγ s hs)
      simpa [Function.comp_def] using this
    · simp only [Real.norm_eq_abs]
      refine (abs_field_two_le p _).trans ?_
      have := hρ (γ s) 2
      nlinarith [abs_nonneg p.β, abs_nonneg (ρ (γ s) 2), abs_nonneg (γ s 2)]
  -- contrôle de l'état complet
  have hΘ0 := thetaBound_nonneg p hδ hab
  refine norm_le_of_hasDerivWithinAt_Icc (f := γ) (f' := fun s => field p (ρ (γ s)))
    (by positivity) hδ (by positivity) (fun s hs => hγ s hs) le_rfl (fun s hs => ?_) t ht
  exact norm_field_le p hlam (hρ (γ s)) (by simpa [Real.norm_eq_abs] using hθ s hs)

/-- Bornes a priori pour les vraies solutions (`ρ = id`). -/
theorem norm_le_aprioriBound_field (p : ScalarParams) (hlam : 0 ≤ p.lam) {γ : ℝ → ℝ³}
    {a b : ℝ} (hγ : IsIntegralCurveOn γ (fun _ => field p) (Icc a b)) :
    ∀ t ∈ Icc a b, ‖γ t‖ ≤ aprioriBound p ‖γ a‖ (b - a) :=
  norm_le_aprioriBound p hlam (ρ := id) (fun _ _ => le_rfl) hγ

/-! ## Existence sur tout intervalle déclaré -/

/-- **Durée nulle.** Sur `[a, a]`, toute courbe est une courbe intégrale de `field p`. -/
theorem isIntegralCurveOn_field_Icc_self (p : ScalarParams) (γ : ℝ → ℝ³) (a : ℝ) :
    IsIntegralCurveOn γ (fun _ => field p) (Icc a a) :=
  isIntegralCurveOn_Icc_self γ _ a

/-- **Existence sous forçage constant sur tout intervalle déclaré** (O5c). Pour tous paramètres
avec `0 ≤ p.lam`, tout état initial `z ∈ ℝ³` et tout intervalle `[a, b]` (`a ≤ b`, y compris
`a = b`), il existe une courbe intégrale de `field p` sur `[a, b]` issue de `z` en `a`. -/
theorem exists_isIntegralCurveOn_field (p : ScalarParams) (hlam : 0 ≤ p.lam) (z : ℝ³)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ γ : ℝ → ℝ³, γ a = z ∧ IsIntegralCurveOn γ (fun _ => field p) (Icc a b) := by
  have hT : 0 ≤ b - a := sub_nonneg.2 hab
  set M := aprioriBound p ‖z‖ (b - a) with hMdef
  have hM : 0 ≤ M := aprioriBound_nonneg p (norm_nonneg z) hT
  have hR : 0 ≤ M + 1 := by linarith
  obtain ⟨K, L, hK, hL⟩ := exists_lipschitzWith_comp_of_locallyLipschitz
    (locallyLipschitz_field p hlam) (lipschitzWith_coordClamp (ι := Fin 3) (M + 1))
    (norm_coordClamp_le hR)
  obtain ⟨γ, h0, hγ⟩ := exists_isIntegralCurveOn_Icc_of_lipschitzWith hK hL z hab
  have hb := norm_le_aprioriBound p hlam (ρ := coordClamp (M + 1))
    (fun w i => abs_coordClamp_apply_le hR w i) hγ
  rw [h0] at hb
  refine ⟨γ, h0, fun t ht => ?_⟩
  have hfix : coordClamp (M + 1) (γ t) = γ t :=
    coordClamp_eq_self fun i => (abs_apply_le_norm (γ t) i).trans ((hb t ht).trans (by linarith))
  have := hγ t ht
  simp only [hfix] at this
  exact this

/-- Forme sur `[0, T]`, utilisée pour les épisodes (palier P1b). -/
theorem exists_isIntegralCurveOn_field_Icc_zero (p : ScalarParams) (hlam : 0 ≤ p.lam) (z : ℝ³)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ γ : ℝ → ℝ³, γ 0 = z ∧ IsIntegralCurveOn γ (fun _ => field p) (Icc 0 T) :=
  exists_isIntegralCurveOn_field p hlam z hT

/-- **Existence et unicité sur `[a, b]`** : une solution existe, et toute solution issue de `z`
coïncide avec elle sur `[a, b]`. L'unicité est celle de `Analysis/ODEUniqueness` ; elle ne
porte que sur `[a, b]` (hors de l'intervalle, les courbes ne sont pas contraintes). -/
theorem existsUnique_isIntegralCurveOn_field (p : ScalarParams) (hlam : 0 ≤ p.lam) (z : ℝ³)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ γ : ℝ → ℝ³, γ a = z ∧ IsIntegralCurveOn γ (fun _ => field p) (Icc a b) ∧
      ∀ γ' : ℝ → ℝ³, γ' a = z → IsIntegralCurveOn γ' (fun _ => field p) (Icc a b) →
        EqOn γ' γ (Icc a b) := by
  obtain ⟨γ, h0, hγ⟩ := exists_isIntegralCurveOn_field p hlam z hab
  exact ⟨γ, h0, hγ, fun γ' h0' hγ' =>
    eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz (locallyLipschitz_field p hlam) hγ' hγ
      (h0'.trans h0.symm)⟩

end IWS.AnnexG.ScalarInstance
