import IWS.AnnexL.Invariance

/-!
# Annexe L, L3 : modèles jouets et limites de portée

Référence : `Volume_I/Annexes/IWS_ANNEXE_L.tex` au tag `iws-notations-v1.0` (IWS, `6ec4905`),
`annexe-L-exemple`, `annexe-L-limites`. Dossier : `docs/AnnexL/L0_conception.md` (V-L1, V-L6,
V-L7) ; PD-L-ex, PR-L-c, PR-L-stoch : `docs/AnnexL/L0_propositions.md`.

Alphabet `Unit` ; une histoire est une liste de `n` épisodes ; `len H = n`.

## Contenu

* **Triplet reconstitué** (PD-L-ex) : `ℓ(a,b) = 2`, `ℓ(a,c) = ℓ(b,c) = 1` ; classes aux budgets
  stricts ; distances exponentielles `e^{-2} < e^{-1}`. Ce triplet est une **reconstitution** :
  le manuscrit ne définit pas le triplet de `annexe-L-exemple`.
* **Complexité non canonique** : sur le même triplet, un autre coût donne le même quotient mais
  un autre ordre des profondeurs.
* **Regraduation discontinue** (PR-L-c) : `g` croissante, `g(+∞) = +∞`, sans continuité au point
  de profondeur, ne regradue pas la profondeur. Réutilise le témoin d'infimum non atteint de L1
  (`Witness`).
* **Critère non transitif** (PR-L-stoch) : une tolérance `|u − v| ≤ 1` viole l'inégalité forte
  sur une instance. Il n'est pas affirmé que toute non-transitivité produise cet échec.
* **Budgets non emboîtés** : aucune comparaison monotone des profondeurs dans un sens ou dans
  l'autre ; le cadre englobant (réunion) minore les deux.

Aucun type d'arbre, aucune théorie probabiliste.
-/

open scoped ENNReal NNReal
open Set IWS.AnnexG

namespace IWS.AnnexL.Toy

/-- Nombre d'épisodes. -/
def len (H : FreeMonoid Unit) : ℝ≥0 := (FreeMonoid.toList H).length

/-- Histoire de `n` épisodes. -/
def hist (n : ℕ) : FreeMonoid Unit := FreeMonoid.ofList (List.replicate n ())

theorem length_hist (n : ℕ) : (FreeMonoid.toList (hist n)).length = n := by
  simp [hist]

/-! ## Triplet reconstitué (PD-L-ex) -/

/-- Systèmes `a = 0`, `b = 1`, `c = 2` : `c` répond dès un épisode, `b` dès deux, `a` jamais. -/
def R3 (X : Fin 3) (H : FreeMonoid Unit) : Bool :=
  if X = 2 then decide (1 ≤ (FreeMonoid.toList H).length)
  else if X = 1 then decide (2 ≤ (FreeMonoid.toList H).length) else false

theorem depth_ab : sepDepth len R3 univ 0 1 = 2 := by
  refine le_antisymm ?_ (le_sepDepth fun H _ hne => ?_)
  · have := sepDepth_le (c := len) (R := R3) (mem_univ (hist 2)) (X := 0) (Y := 1)
      (by simp [R3, length_hist])
    simpa [len, length_hist] using this
  · simp only [R3] at hne
    have : 2 ≤ (FreeMonoid.toList H).length := by
      by_contra h; simp_all
    simpa [len] using (Nat.cast_le (α := ℝ≥0∞)).2 this

theorem depth_ac : sepDepth len R3 univ 0 2 = 1 := by
  refine le_antisymm ?_ (le_sepDepth fun H _ hne => ?_)
  · have := sepDepth_le (c := len) (R := R3) (mem_univ (hist 1)) (X := 0) (Y := 2)
      (by simp [R3, length_hist])
    simpa [len, length_hist] using this
  · simp only [R3] at hne
    have : 1 ≤ (FreeMonoid.toList H).length := by
      by_contra h; simp_all
    simpa [len] using (Nat.cast_le (α := ℝ≥0∞)).2 this

theorem depth_bc : sepDepth len R3 univ 1 2 = 1 := by
  refine le_antisymm ?_ (le_sepDepth fun H _ hne => ?_)
  · have := sepDepth_le (c := len) (R := R3) (mem_univ (hist 1)) (X := 1) (Y := 2)
      (by simp [R3, length_hist])
    simpa [len, length_hist] using this
  · simp only [R3] at hne
    have : 1 ≤ (FreeMonoid.toList H).length := by
      by_contra h; simp_all
    simpa [len] using (Nat.cast_le (α := ℝ≥0∞)).2 this

/-- **Classes aux budgets stricts**, niveau `b ≤ 1` : les trois systèmes sont équivalents. -/
theorem classes_le_one {b : ℝ≥0∞} (hb : b ≤ 1) :
    ObsEquiv R3 (budgetLT len univ b) 0 1 ∧ ObsEquiv R3 (budgetLT len univ b) 0 2 ∧
      ObsEquiv R3 (budgetLT len univ b) 1 2 := by
  simp only [obsEquiv_budgetLT_iff, depth_ab, depth_ac, depth_bc]
  exact ⟨hb.trans (by norm_num), hb, hb⟩

/-- Niveau `1 < b ≤ 2` : `a` et `b` restent groupés, `c` est séparé des deux. -/
theorem classes_one_two {b : ℝ≥0∞} (h1 : 1 < b) (h2 : b ≤ 2) :
    ObsEquiv R3 (budgetLT len univ b) 0 1 ∧ ¬ ObsEquiv R3 (budgetLT len univ b) 0 2 ∧
      ¬ ObsEquiv R3 (budgetLT len univ b) 1 2 := by
  simp only [obsEquiv_budgetLT_iff, not_le, depth_ab, depth_ac, depth_bc]
  exact ⟨h2, h1, h1⟩

/-- Niveau `b > 2` : les trois systèmes sont séparés deux à deux. -/
theorem classes_gt_two {b : ℝ≥0∞} (h2 : 2 < b) :
    ¬ ObsEquiv R3 (budgetLT len univ b) 0 1 ∧ ¬ ObsEquiv R3 (budgetLT len univ b) 0 2 ∧
      ¬ ObsEquiv R3 (budgetLT len univ b) 1 2 := by
  simp only [obsEquiv_budgetLT_iff, not_le, depth_ab, depth_ac, depth_bc]
  exact ⟨h2, lt_trans (by norm_num) h2, lt_trans (by norm_num) h2⟩

/-- **Distances exponentielles** : `d(a,b) = e^{-2} < d(a,c) = d(b,c) = e^{-1}` (triangle
isocèle à base courte). -/
theorem dist_triplet :
    sepDist Gauge.expNeg len R3 univ 0 1 = Real.exp (-2) ∧
      sepDist Gauge.expNeg len R3 univ 0 2 = Real.exp (-1) ∧
      sepDist Gauge.expNeg len R3 univ 1 2 = Real.exp (-1) ∧ Real.exp (-2) < Real.exp (-1) := by
  have h2 : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := rfl
  have h1 : ((1 : ℝ≥0) : ℝ≥0∞) = 1 := rfl
  refine ⟨?_, ?_, ?_, Real.exp_lt_exp.2 (by norm_num)⟩
  · rw [sepDist, depth_ab, ← h2, Gauge.expNeg_coe]; norm_num
  · rw [sepDist, depth_ac, ← h1, Gauge.expNeg_coe]; norm_num
  · rw [sepDist, depth_bc, ← h1, Gauge.expNeg_coe]; norm_num

/-! ## Complexité non canonique -/

/-- Autre coût : `3` pour une histoire d'un épisode, `1` sinon. -/
def cAlt (H : FreeMonoid Unit) : ℝ≥0 := if (FreeMonoid.toList H).length = 1 then 3 else 1

theorem alt_ab : sepDepth cAlt R3 univ 0 1 = 1 := by
  refine le_antisymm ?_ (le_sepDepth fun H _ hne => ?_)
  · have := sepDepth_le (c := cAlt) (R := R3) (mem_univ (hist 2)) (X := 0) (Y := 1)
      (by simp [R3, length_hist])
    simpa [cAlt, length_hist] using this
  · unfold cAlt; split_ifs <;> norm_num

theorem alt_ac : sepDepth cAlt R3 univ 0 2 = 1 := by
  refine le_antisymm ?_ (le_sepDepth fun H _ hne => ?_)
  · have := sepDepth_le (c := cAlt) (R := R3) (mem_univ (hist 2)) (X := 0) (Y := 2)
      (by simp [R3, length_hist])
    simpa [cAlt, length_hist] using this
  · unfold cAlt; split_ifs <;> norm_num

theorem alt_bc : sepDepth cAlt R3 univ 1 2 = 3 := by
  refine le_antisymm ?_ (le_sepDepth fun H _ hne => ?_)
  · have := sepDepth_le (c := cAlt) (R := R3) (mem_univ (hist 1)) (X := 1) (Y := 2)
      (by simp [R3, length_hist])
    simpa [cAlt, length_hist] using this
  · simp only [R3] at hne
    have : (FreeMonoid.toList H).length = 1 := by
      by_contra h; simp_all; omega
    simp [cAlt, this]

/-- **Même quotient, autre géométrie** : les deux coûts séparent les mêmes paires (profondeurs
finies), mais l'ordre des profondeurs diffère : avec `len`, `(a,b)` est la paire la plus
profonde ; avec `cAlt`, c'est `(b,c)`. -/
theorem noncanonical :
    sepDepth len R3 univ 1 2 < sepDepth len R3 univ 0 1 ∧
      sepDepth cAlt R3 univ 0 1 < sepDepth cAlt R3 univ 1 2 := by
  rw [depth_ab, depth_bc, alt_ab, alt_bc]; norm_num

/-! ## Regraduation discontinue (PR-L-c) -/

/-- `g(0) = 0`, `g(r) = r + 1` sinon : croissante, `g(+∞) = +∞`, discontinue en `0`. -/
noncomputable def gJump (r : ℝ≥0∞) : ℝ≥0∞ := if r = 0 then 0 else r + 1

theorem gJump_monotone : Monotone gJump := by
  intro r s h
  unfold gJump
  by_cases hr : r = 0
  · simp [hr]
  · have hs : s ≠ 0 := fun hs => hr (le_antisymm (hs ▸ h) bot_le)
    simp only [hr, hs, ite_false]
    gcongr

theorem gJump_top : gJump ⊤ = ⊤ := by simp [gJump]

/-- Coût regradué `c' = g ∘ cInv = cInv + 1` (les coûts `cInv` sont non nuls). -/
noncomputable def cJump (H : FreeMonoid Unit) : ℝ≥0 := Witness.cInv H + 1

theorem cJump_eq (H : FreeMonoid Unit) : (cJump H : ℝ≥0∞) = gJump (Witness.cInv H) := by
  have : (Witness.cInv H : ℝ≥0∞) ≠ 0 := by
    rw [Ne, ENNReal.coe_eq_zero]; unfold Witness.cInv; positivity
  simp [cJump, gJump, this]

/-- **La monotonie seule ne regradue pas** : `ℓ_{g∘c} ≠ g(ℓ_c)`. -/
theorem regrade_fails :
    sepDepth cJump Witness.Rid univ true false ≠
      gJump (sepDepth Witness.cInv Witness.Rid univ true false) := by
  rw [Witness.depth_zero]
  have h1 : (1 : ℝ≥0∞) ≤ sepDepth cJump Witness.Rid univ true false :=
    le_sepDepth fun H _ _ => by simp [cJump]
  simp only [gJump, ite_true]
  exact fun h => absurd (h ▸ h1) (by norm_num)

/-- Par contraposée de `sepDepth_comp_of_continuousAt`, `gJump` n'est pas continue au point de
profondeur `0`. -/
theorem not_continuousAt_gJump : ¬ ContinuousAt gJump 0 := by
  intro hc
  rw [← Witness.depth_zero] at hc
  exact regrade_fails (sepDepth_comp_of_continuousAt gJump_monotone gJump_top cJump_eq hc)

/-! ## Critère non transitif (PR-L-stoch) -/

/-- Tolérance `|u − v| ≤ 1` sur `ℤ` : réflexive, symétrique, non transitive. -/
def tol (u v : ℤ) : Prop := |u - v| ≤ 1

/-- Réponse indépendante de l'histoire : `X ↦ X`. -/
def Rtol (X : Fin 3) (_ : FreeMonoid Unit) : ℤ := (X : ℕ)

theorem not_transitive_tol : tol 0 1 ∧ tol 1 2 ∧ ¬ tol 0 2 := by
  simp [tol]

theorem critDepth_tol_01 : critDepth len tol Rtol univ 0 1 = ⊤ := by
  refine iInf₂_eq_top.2 fun H hH => (hH.2 ?_).elim
  simp [tol, Rtol]

theorem critDepth_tol_12 : critDepth len tol Rtol univ 1 2 = ⊤ := by
  refine iInf₂_eq_top.2 fun H hH => (hH.2 ?_).elim
  simp [tol, Rtol]

theorem critDepth_tol_02 : critDepth len tol Rtol univ 0 2 = 0 := by
  have hsep : hist 0 ∈ critSepSet tol Rtol univ 0 2 := by
    refine ⟨mem_univ _, ?_⟩
    simp only [tol, Rtol]
    norm_num
  have hlen : len (hist 0) = 0 := by
    simp [len, hist]
  have := iInf₂_le (f := fun H (_ : H ∈ critSepSet tol Rtol univ 0 2) => (len H : ℝ≥0∞))
    (hist 0) hsep
  rw [hlen] at this
  exact nonpos_iff_eq_zero.1 (by simpa [critDepth] using this)

/-- **Violation de l'inégalité forte** pour la tolérance. -/
theorem tol_violates :
    ¬ min (critDepth len tol Rtol univ 0 1) (critDepth len tol Rtol univ 1 2) ≤
      critDepth len tol Rtol univ 0 2 := by
  rw [critDepth_tol_01, critDepth_tol_12, critDepth_tol_02]; simp

/-! ## Budgets non emboîtés -/

/-- Systèmes `Bool × Bool` : l'histoire d'un épisode lit la première composante, les autres la
seconde. -/
def Rpair (X : Bool × Bool) (H : FreeMonoid Unit) : Bool :=
  if (FreeMonoid.toList H).length = 1 then X.1 else X.2

/-- Budgets incomparables `{h₁}` et `{h₂}`. -/
def B₁ : Set (FreeMonoid Unit) := {hist 1}
def B₂ : Set (FreeMonoid Unit) := {hist 2}

theorem depth_B₁_X : sepDepth len Rpair B₁ (false, false) (true, false) = 1 := by
  refine le_antisymm ?_ (le_sepDepth fun H hH _ => ?_)
  · have := sepDepth_le (c := len) (R := Rpair) (mem_singleton (hist 1)) (X := (false, false))
      (Y := (true, false)) (by simp [Rpair, length_hist])
    simpa [len, length_hist, B₁] using this
  · rw [hH]; simp [len, length_hist]

theorem depth_B₂_X : sepDepth len Rpair B₂ (false, false) (true, false) = ⊤ := by
  refine iInf₂_eq_top.2 fun H hH => (hH.2 ?_).elim
  rw [hH.1]; simp [Rpair, length_hist]

theorem depth_B₁_Z : sepDepth len Rpair B₁ (false, false) (false, true) = ⊤ := by
  refine iInf₂_eq_top.2 fun H hH => (hH.2 ?_).elim
  rw [hH.1]; simp [Rpair, length_hist]

theorem depth_B₂_Z : sepDepth len Rpair B₂ (false, false) (false, true) = 2 := by
  refine le_antisymm ?_ (le_sepDepth fun H hH _ => ?_)
  · have := sepDepth_le (c := len) (R := Rpair) (mem_singleton (hist 2)) (X := (false, false))
      (Y := (false, true)) (by simp [Rpair, length_hist])
    simpa [len, length_hist, B₂] using this
  · rw [hH]; simp [len, length_hist]

/-- **Aucune monotonie directe** entre budgets non emboîtés : la comparaison des profondeurs
change de sens selon la paire. -/
theorem nonnested :
    ¬ (∀ X Y, sepDepth len Rpair B₁ X Y ≤ sepDepth len Rpair B₂ X Y) ∧
      ¬ (∀ X Y, sepDepth len Rpair B₂ X Y ≤ sepDepth len Rpair B₁ X Y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h (false, false) (false, true)
    rw [depth_B₁_Z, depth_B₂_Z] at this; simp at this
  · have := h (false, false) (true, false)
    rw [depth_B₁_X, depth_B₂_X] at this; simp at this

/-- **Cadre englobant** : la réunion des budgets minore les deux profondeurs. -/
theorem union_le (X Y : Bool × Bool) :
    sepDepth len Rpair (B₁ ∪ B₂) X Y ≤ min (sepDepth len Rpair B₁ X Y) (sepDepth len Rpair B₂ X Y) :=
  le_min (sepDepth_anti_budget subset_union_left) (sepDepth_anti_budget subset_union_right)

end IWS.AnnexL.Toy
