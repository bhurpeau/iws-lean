import LeanForControl.LinearSystems.Stability.DefsStability
import LeanForControl.MatrixAlgebra.Complexify
import Mathlib.Data.Matrix.Block

/-!
# Similitude, réindexation et blocs diagonaux pour `IsHurwitz` (C2)

Dans l'Annexe C, la jacobienne `6 × 6` d'un équilibre diagonal (`d = 2`) se met sous forme
diagonale par blocs, `S⁻¹ J S = diag(J₊, J₋)`, avec `e₊ = (1,1)/√2` et `e₋ = (1,-1)/√2`.
Le bloc `J₊` est longitudinal et le bloc `J₋` décrit le désaccord interne. Ce module fournit
les trois outils qui ramènent les spectres `6 × 6` à deux spectres `3 × 3` :

* `isHurwitz_conj_iff` : `Q A P` est Hurwitz si et seulement si `A` l'est, dès que `Q P = 1` ;
* `isHurwitz_reindex_iff` : la propriété est invariante par renumérotation des coordonnées,
  par exemple `Fin 6 ≃ Fin 3 ⊕ Fin 3` ;
* `isHurwitz_fromBlocks_zero_iff` : `diag(A, D)` est Hurwitz si et seulement si `A` et `D` le
  sont.

Les mêmes transports valent pour l'existence d'une valeur propre de partie réelle
strictement positive (`HasEigenvalueRePos`), c'est-à-dire l'hypothèse `hunstable` de
`unstable_of_exists_complex_eigenvalue_re_pos`. Une valeur propre instable d'un seul bloc rend
donc instable la matrice entière.

Le travail se fait sur les vecteurs propres de la complexifiée, conformément à la définition
de `IsHurwitz` dans LeanForControl. Aucune factorisation de polynôme caractéristique n'est
nécessaire.
-/

open Matrix

namespace IWS

variable {X X' m n : Type*} [Fintype X] [Fintype X'] [Fintype m] [Fintype n]

/-- La matrice réelle `A` a une valeur propre complexe de partie réelle strictement positive.
C'est la forme exacte de l'hypothèse `hunstable` de
`unstable_of_exists_complex_eigenvalue_re_pos`. -/
def HasEigenvalueRePos (A : Matrix X X ℝ) : Prop :=
  ∃ (μ : ℂ) (v : X → ℂ), v ≠ 0 ∧ A.complexify *ᵥ v = μ • v ∧ 0 < μ.re

/-! ## Similitude -/

/-- Si `Q P = 1`, un vecteur propre `v` de `A` donne le vecteur propre `Q v` de `Q A P`, pour la
même valeur propre. -/
theorem eigenpair_conj [DecidableEq X] {A P Q : Matrix X X ℝ} (hQP : Q * P = 1) {μ : ℂ} {v : X → ℂ}
    (hv : v ≠ 0) (heig : A.complexify *ᵥ v = μ • v) :
    Q.complexify *ᵥ v ≠ 0 ∧
      (Q * A * P).complexify *ᵥ (Q.complexify *ᵥ v) = μ • (Q.complexify *ᵥ v) := by
  have hPQ : P * Q = 1 := mul_eq_one_comm.mp hQP
  have hPQc : P.complexify * Q.complexify = 1 := by rw [← complexify_mul, hPQ, complexify_one]
  have hQPc : Q.complexify * P.complexify = 1 := by rw [← complexify_mul, hQP, complexify_one]
  refine ⟨fun h => hv ?_, ?_⟩
  · have := congrArg (P.complexify *ᵥ ·) h
    simpa [mulVec_mulVec, hPQc] using this
  · rw [complexify_mul, complexify_mul, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hPQc,
      Matrix.mul_one, ← mulVec_mulVec, heig, mulVec_smul]

/-- `Q A P` est Hurwitz si et seulement si `A` l'est, dès que `Q P = 1`. -/
theorem isHurwitz_conj_iff [DecidableEq X] {A P Q : Matrix X X ℝ} (hQP : Q * P = 1) :
    LinearSystems.IsHurwitz (Q * A * P) ↔ LinearSystems.IsHurwitz A := by
  have hPQ : P * Q = 1 := mul_eq_one_comm.mp hQP
  have hback : P * (Q * A * P) * Q = A := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul, Matrix.mul_assoc, hPQ,
      Matrix.mul_one]
  constructor
  · intro h μ v hv heig
    obtain ⟨hv', heig'⟩ := eigenpair_conj hQP hv heig
    exact h μ _ hv' heig'
  · intro h μ v hv heig
    obtain ⟨hv', heig'⟩ := eigenpair_conj hPQ hv heig
    rw [hback] at heig'
    exact h μ _ hv' heig'

/-- Transport de `HasEigenvalueRePos` par similitude. -/
theorem hasEigenvalueRePos_conj_iff [DecidableEq X] {A P Q : Matrix X X ℝ} (hQP : Q * P = 1) :
    HasEigenvalueRePos (Q * A * P) ↔ HasEigenvalueRePos A := by
  have hPQ : P * Q = 1 := mul_eq_one_comm.mp hQP
  have hback : P * (Q * A * P) * Q = A := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.one_mul, Matrix.mul_assoc, hPQ,
      Matrix.mul_one]
  constructor
  · rintro ⟨μ, v, hv, heig, hre⟩
    obtain ⟨hv', heig'⟩ := eigenpair_conj hPQ hv heig
    rw [hback] at heig'
    exact ⟨μ, _, hv', heig', hre⟩
  · rintro ⟨μ, v, hv, heig, hre⟩
    obtain ⟨hv', heig'⟩ := eigenpair_conj hQP hv heig
    exact ⟨μ, _, hv', heig', hre⟩

/-! ## Réindexation -/

/-- Un vecteur propre `v` de `A` donne le vecteur propre `v ∘ e⁻¹` de `reindex e e A`. -/
theorem eigenpair_reindex (e : X ≃ X') {A : Matrix X X ℝ} {μ : ℂ} {v : X → ℂ}
    (hv : v ≠ 0) (heig : A.complexify *ᵥ v = μ • v) :
    v ∘ e.symm ≠ 0 ∧ (reindex e e A).complexify *ᵥ (v ∘ e.symm) = μ • (v ∘ e.symm) := by
  refine ⟨fun h => hv ?_, ?_⟩
  · funext x
    simpa using congrFun h (e x)
  · have hc : (reindex e e A).complexify = A.complexify.submatrix e.symm e.symm := by
      ext i j; simp
    have hcomp : (v ∘ e.symm) ∘ e.symm.symm = v := by funext x; simp
    rw [hc, submatrix_mulVec_equiv, hcomp]
    funext i
    simpa using congrFun heig (e.symm i)

/-- La propriété Hurwitz est invariante par renumérotation des coordonnées. -/
theorem isHurwitz_reindex_iff (e : X ≃ X') {A : Matrix X X ℝ} :
    LinearSystems.IsHurwitz (reindex e e A) ↔ LinearSystems.IsHurwitz A := by
  constructor
  · intro h μ v hv heig
    obtain ⟨hv', heig'⟩ := eigenpair_reindex e hv heig
    exact h μ _ hv' heig'
  · intro h μ v hv heig
    obtain ⟨hv', heig'⟩ := eigenpair_reindex e.symm hv heig
    rw [show reindex e.symm e.symm (reindex e e A) = A by simp] at heig'
    exact h μ _ hv' heig'

/-- `HasEigenvalueRePos` est invariante par renumérotation des coordonnées. -/
theorem hasEigenvalueRePos_reindex_iff (e : X ≃ X') {A : Matrix X X ℝ} :
    HasEigenvalueRePos (reindex e e A) ↔ HasEigenvalueRePos A := by
  constructor
  · rintro ⟨μ, v, hv, heig, hre⟩
    obtain ⟨hv', heig'⟩ := eigenpair_reindex e.symm hv heig
    rw [show reindex e.symm e.symm (reindex e e A) = A by simp] at heig'
    exact ⟨μ, _, hv', heig', hre⟩
  · rintro ⟨μ, v, hv, heig, hre⟩
    obtain ⟨hv', heig'⟩ := eigenpair_reindex e hv heig
    exact ⟨μ, _, hv', heig', hre⟩

/-! ## Blocs diagonaux -/

omit [Fintype m] [Fintype n] in
private lemma complexify_fromBlocks_zero (A : Matrix m m ℝ) (D : Matrix n n ℝ) :
    (fromBlocks A 0 0 D).complexify = fromBlocks A.complexify 0 0 D.complexify := by
  simp only [complexify_eq_map, fromBlocks_map]
  congr 1

/-- Les vecteurs propres de `diag(A, D)` se lisent bloc par bloc. -/
private lemma fromBlocks_zero_eigen_iff (A : Matrix m m ℝ) (D : Matrix n n ℝ) (μ : ℂ)
    (w : m ⊕ n → ℂ) :
    (fromBlocks A 0 0 D).complexify *ᵥ w = μ • w ↔
      A.complexify *ᵥ (w ∘ Sum.inl) = μ • (w ∘ Sum.inl) ∧
        D.complexify *ᵥ (w ∘ Sum.inr) = μ • (w ∘ Sum.inr) := by
  rw [complexify_fromBlocks_zero, fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero, zero_add]
  constructor
  · intro h
    exact ⟨funext fun i => by simpa using congrFun h (Sum.inl i),
      funext fun j => by simpa using congrFun h (Sum.inr j)⟩
  · rintro ⟨h₁, h₂⟩
    funext k
    cases k with
    | inl i => simpa using congrFun h₁ i
    | inr j => simpa using congrFun h₂ j

omit [Fintype m] [Fintype n] in
private lemma sum_elim_ne_zero_left {v : m → ℂ} (hv : v ≠ 0) :
    (Sum.elim v (0 : n → ℂ)) ≠ 0 := fun h =>
  hv (funext fun i => by simpa using congrFun h (Sum.inl i))

omit [Fintype m] [Fintype n] in
private lemma sum_elim_ne_zero_right {v : n → ℂ} (hv : v ≠ 0) :
    (Sum.elim (0 : m → ℂ) v) ≠ 0 := fun h =>
  hv (funext fun j => by simpa using congrFun h (Sum.inr j))

/-- `diag(A, D)` est Hurwitz si et seulement si `A` et `D` le sont. -/
theorem isHurwitz_fromBlocks_zero_iff (A : Matrix m m ℝ) (D : Matrix n n ℝ) :
    LinearSystems.IsHurwitz (fromBlocks A 0 0 D) ↔
      LinearSystems.IsHurwitz A ∧ LinearSystems.IsHurwitz D := by
  constructor
  · intro h
    refine ⟨fun μ v hv heig => h μ (Sum.elim v 0) (sum_elim_ne_zero_left hv) ?_,
      fun μ v hv heig => h μ (Sum.elim 0 v) (sum_elim_ne_zero_right hv) ?_⟩
    · rw [fromBlocks_zero_eigen_iff]
      exact ⟨by simpa using heig, by simp⟩
    · rw [fromBlocks_zero_eigen_iff]
      exact ⟨by simp, by simpa using heig⟩
  · rintro ⟨hA, hD⟩ μ w hw heig
    rw [fromBlocks_zero_eigen_iff] at heig
    by_cases h₁ : w ∘ Sum.inl = 0
    · have h₂ : w ∘ Sum.inr ≠ 0 := fun h₂ => hw (funext fun k => by
        cases k with
        | inl i => simpa using congrFun h₁ i
        | inr j => simpa using congrFun h₂ j)
      exact hD μ _ h₂ heig.2
    · exact hA μ _ h₁ heig.1

/-- Une valeur propre instable du bloc `A` est une valeur propre instable de `diag(A, D)`. -/
theorem HasEigenvalueRePos.fromBlocks_left {A : Matrix m m ℝ} (D : Matrix n n ℝ)
    (h : HasEigenvalueRePos A) : HasEigenvalueRePos (fromBlocks A 0 0 D) := by
  obtain ⟨μ, v, hv, heig, hre⟩ := h
  refine ⟨μ, Sum.elim v 0, sum_elim_ne_zero_left hv, ?_, hre⟩
  rw [fromBlocks_zero_eigen_iff]
  exact ⟨by simpa using heig, by simp⟩

/-- Une valeur propre instable du bloc `D` est une valeur propre instable de `diag(A, D)`. -/
theorem HasEigenvalueRePos.fromBlocks_right (A : Matrix m m ℝ) {D : Matrix n n ℝ}
    (h : HasEigenvalueRePos D) : HasEigenvalueRePos (fromBlocks A 0 0 D) := by
  obtain ⟨μ, v, hv, heig, hre⟩ := h
  refine ⟨μ, Sum.elim 0 v, sum_elim_ne_zero_right hv, ?_, hre⟩
  rw [fromBlocks_zero_eigen_iff]
  exact ⟨by simp, by simpa using heig⟩

end IWS
