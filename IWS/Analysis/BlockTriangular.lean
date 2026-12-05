import IWS.Analysis.BlockDiagonalization

/-!
# Spectre d'une matrice triangulaire inférieure par blocs (E1b)

Pour `M = [[A, 0], [C, D]]` (`fromBlocks A 0 C D`), les valeurs propres complexes de `M` sont
exactement celles de `A` et celles de `D` (`eigen_fromBlocks_lower_iff`). On en déduit :

* `isHurwitz_fromBlocks_lower_iff` : `M` est Hurwitz si et seulement si `A` et `D` le sont ;
* `hasEigenvalueRePos_fromBlocks_lower_iff` : `M` a une valeur propre de partie réelle
  strictement positive si et seulement si `A` ou `D` en a une.

Ces énoncés complètent `isHurwitz_fromBlocks_zero_iff` et `HasEigenvalueRePos.fromBlocks_*` de
`BlockDiagonalization`, qui ne couvrent que le cas diagonal par blocs (`C = 0`). Ils servent au
système couplé de l'interface R1 (Annexe E), dont la jacobienne est triangulaire : la
perméabilité `q` agit sur le receveur, mais le receveur n'agit pas sur `q`.

**Méthode.** Comme dans `BlockDiagonalization`, on travaille sur les vecteurs propres de la
complexifiée. Le seul point non immédiat est qu'une valeur propre `μ` de `A` est valeur propre de
`M` : si `μ` n'est pas valeur propre de `D`, la matrice `μ - D` est inversible (son noyau est
trivial), et l'on complète un vecteur propre `x` de `A` par `y = (μ - D)⁻¹ C x`.
-/

open Matrix

namespace IWS

variable {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] [Fintype n] in
private lemma complexify_fromBlocks_lower (A : Matrix m m ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) :
    (fromBlocks A 0 C D).complexify = fromBlocks A.complexify 0 C.complexify D.complexify := by
  simp only [complexify_eq_map, fromBlocks_map]
  congr 1

/-- Les vecteurs propres de `[[A, 0], [C, D]]` se lisent bloc par bloc. -/
private lemma fromBlocks_lower_eigen_iff (A : Matrix m m ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) (μ : ℂ) (w : m ⊕ n → ℂ) :
    (fromBlocks A 0 C D).complexify *ᵥ w = μ • w ↔
      A.complexify *ᵥ (w ∘ Sum.inl) = μ • (w ∘ Sum.inl) ∧
        C.complexify *ᵥ (w ∘ Sum.inl) + D.complexify *ᵥ (w ∘ Sum.inr) = μ • (w ∘ Sum.inr) := by
  rw [complexify_fromBlocks_lower, fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero]
  constructor
  · intro h
    exact ⟨funext fun i => by simpa using congrFun h (Sum.inl i),
      funext fun j => by simpa using congrFun h (Sum.inr j)⟩
  · rintro ⟨h₁, h₂⟩
    funext k
    cases k with
    | inl i => simpa using congrFun h₁ i
    | inr j => simpa using congrFun h₂ j

/-- **Spectre d'une matrice triangulaire inférieure par blocs.** `μ` est valeur propre de
`[[A, 0], [C, D]]` si et seulement si elle est valeur propre de `A` ou de `D`. -/
theorem eigen_fromBlocks_lower_iff (A : Matrix m m ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (μ : ℂ) :
    (∃ w : m ⊕ n → ℂ, w ≠ 0 ∧ (fromBlocks A 0 C D).complexify *ᵥ w = μ • w) ↔
      (∃ x : m → ℂ, x ≠ 0 ∧ A.complexify *ᵥ x = μ • x) ∨
        (∃ y : n → ℂ, y ≠ 0 ∧ D.complexify *ᵥ y = μ • y) := by
  classical
  constructor
  · rintro ⟨w, hw, heig⟩
    rw [fromBlocks_lower_eigen_iff] at heig
    by_cases h₁ : w ∘ Sum.inl = 0
    · right
      refine ⟨w ∘ Sum.inr, fun h₂ => hw (funext fun k => ?_), ?_⟩
      · cases k with
        | inl i => simpa using congrFun h₁ i
        | inr j => simpa using congrFun h₂ j
      · simpa [h₁] using heig.2
    · exact Or.inl ⟨_, h₁, heig.1⟩
  · rintro (⟨x, hx, heig⟩ | ⟨y, hy, heig⟩)
    · by_cases hD : ∃ y : n → ℂ, y ≠ 0 ∧ D.complexify *ᵥ y = μ • y
      · obtain ⟨y, hy, heigD⟩ := hD
        refine ⟨Sum.elim 0 y, fun h => hy (funext fun j => by simpa using congrFun h (Sum.inr j)),
          ?_⟩
        rw [fromBlocks_lower_eigen_iff]
        exact ⟨by simp, by simpa using heigD⟩
      · -- `μ - D` est inversible : son noyau est trivial.
        set N : Matrix n n ℂ := μ • (1 : Matrix n n ℂ) - D.complexify with hN
        have hdet : N.det ≠ 0 := by
          intro h0
          obtain ⟨y, hy, hNy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
          refine hD ⟨y, hy, ?_⟩
          rw [hN, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hNy
          exact hNy.symm
        have hunit : IsUnit N.det := isUnit_iff_ne_zero.mpr hdet
        set y : n → ℂ := N⁻¹ *ᵥ (C.complexify *ᵥ x) with hy
        have hNy : N *ᵥ y = C.complexify *ᵥ x := by
          rw [hy, mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
        refine ⟨Sum.elim x y, fun h => hx (funext fun i => by simpa using congrFun h (Sum.inl i)),
          ?_⟩
        rw [fromBlocks_lower_eigen_iff]
        refine ⟨by simpa using heig, ?_⟩
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
        rw [hN, sub_mulVec, smul_mulVec, one_mulVec] at hNy
        rw [← hNy]
        abel
    · refine ⟨Sum.elim 0 y, fun h => hy (funext fun j => by simpa using congrFun h (Sum.inr j)),
        ?_⟩
      rw [fromBlocks_lower_eigen_iff]
      exact ⟨by simp, by simpa using heig⟩

/-- `[[A, 0], [C, D]]` est Hurwitz si et seulement si `A` et `D` le sont. -/
theorem isHurwitz_fromBlocks_lower_iff (A : Matrix m m ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) :
    LinearSystems.IsHurwitz (fromBlocks A 0 C D) ↔
      LinearSystems.IsHurwitz A ∧ LinearSystems.IsHurwitz D := by
  constructor
  · intro h
    exact ⟨fun μ x hx heig => h μ _ ((eigen_fromBlocks_lower_iff A C D μ).mpr
        (Or.inl ⟨x, hx, heig⟩)).choose_spec.1
        ((eigen_fromBlocks_lower_iff A C D μ).mpr (Or.inl ⟨x, hx, heig⟩)).choose_spec.2,
      fun μ y hy heig => h μ _ ((eigen_fromBlocks_lower_iff A C D μ).mpr
        (Or.inr ⟨y, hy, heig⟩)).choose_spec.1
        ((eigen_fromBlocks_lower_iff A C D μ).mpr (Or.inr ⟨y, hy, heig⟩)).choose_spec.2⟩
  · rintro ⟨hA, hD⟩ μ w hw heig
    rcases (eigen_fromBlocks_lower_iff A C D μ).mp ⟨w, hw, heig⟩ with
      ⟨x, hx, hex⟩ | ⟨y, hy, hey⟩
    · exact hA μ x hx hex
    · exact hD μ y hy hey

/-- `[[A, 0], [C, D]]` a une valeur propre de partie réelle strictement positive si et seulement
si `A` ou `D` en a une. -/
theorem hasEigenvalueRePos_fromBlocks_lower_iff (A : Matrix m m ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) :
    HasEigenvalueRePos (fromBlocks A 0 C D) ↔ HasEigenvalueRePos A ∨ HasEigenvalueRePos D := by
  constructor
  · rintro ⟨μ, w, hw, heig, hre⟩
    rcases (eigen_fromBlocks_lower_iff A C D μ).mp ⟨w, hw, heig⟩ with
      ⟨x, hx, hex⟩ | ⟨y, hy, hey⟩
    · exact Or.inl ⟨μ, x, hx, hex, hre⟩
    · exact Or.inr ⟨μ, y, hy, hey, hre⟩
  · rintro (⟨μ, x, hx, hex, hre⟩ | ⟨μ, y, hy, hey, hre⟩)
    · obtain ⟨w, hw, heig⟩ := (eigen_fromBlocks_lower_iff A C D μ).mpr (Or.inl ⟨x, hx, hex⟩)
      exact ⟨μ, w, hw, heig, hre⟩
    · obtain ⟨w, hw, heig⟩ := (eigen_fromBlocks_lower_iff A C D μ).mpr (Or.inr ⟨y, hy, hey⟩)
      exact ⟨μ, w, hw, heig, hre⟩

end IWS
