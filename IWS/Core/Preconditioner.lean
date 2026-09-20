import IWS.Core.State
set_option linter.style.header false

/-!
# Préconditionneur : `Q(τ)` et ses propriétés spectrales

Formalisation d'Annexe A, §« Préconditionneur : formule et bornes spectrales » — première
moitié : la matrice `Q(τ)`, avant l'application de la formule de Sherman--Morrison pour obtenir
`M(τ) = Q(τ)⁻¹`, qui fera l'objet d'un incrément séparé (`IWS/Core/ShermanMorrison.lean` est déjà
disponible pour cette suite).

On représente `τ` par `Fin d → ℝ` (et non `InternalVec d = EuclideanSpace ℝ (Fin d)`), et l'on
travaille directement avec la somme de carrés `∑ k, τ k ^ 2` plutôt qu'avec `‖τ‖^2` : la norme
par défaut sur `Fin d → ℝ` est la norme `sup` (et non la norme euclidienne), ce qui rendrait la
notation `‖τ‖` ambiguë ou trompeuse ici. Ce choix ne change rien au contenu mathématique du
.tex, qui ne manipule que `‖τ‖^2 = τ^\top τ = ∑_k τ_k^2`, et permet d'interfacer directement `Q`
et `M` (une fois construite) avec le lemme `sherman_morrison` de
`IWS/Core/ShermanMorrison.lean`, qui travaille sur `Matrix (Fin d) (Fin d) ℝ` agissant sur
`Fin d → ℝ` par `mulVec`.
-/

namespace IWS

variable {d : ℕ}

/-- Annexe A, §« Préconditionneur » : `Q(τ) = I_d + (λ/(1+‖τ‖²)) τ τᵀ`, avec `λ ≥ 0`. -/
noncomputable def Qmat (lam : ℝ) (tau : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 + (lam / (1 + ∑ k, tau k ^ 2)) • Matrix.of (fun i j => tau i * tau j)

/-- Le produit matrice-vecteur de la matrice de rang un `ττᵀ` (représentée par `Matrix.of`) avec
`z` vaut `⟨τ,z⟩ τ`. Étape intermédiaire, implicite dans le calcul du .tex. -/
lemma outer_mulVec (tau z : Fin d → ℝ) :
    (Matrix.of (fun i j : Fin d => tau i * tau j)) *ᵥ z = (∑ j, tau j * z j) • tau := by
  funext i
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- La matrice de rang un `ττᵀ` est symétrique. -/
lemma outer_isSymm (tau : Fin d → ℝ) :
    (Matrix.of (fun i j : Fin d => tau i * tau j)).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [Matrix.of_apply]
  ring

/-- Action de `Q(τ)` sur un vecteur quelconque, sous forme explicite (utile pour établir les cas
particuliers `z ⊥ τ` et `z = τ` du .tex). -/
lemma Qmat_mulVec (lam : ℝ) (tau z : Fin d → ℝ) :
    (Qmat lam tau) *ᵥ z
      = z + (lam / (1 + ∑ k, tau k ^ 2)) • ((∑ j, tau j * z j) • tau) := by
  unfold Qmat
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, outer_mulVec]

/-- Annexe A : « Si `z ⊥ τ`, alors `Q(τ)z = z` » (`z ⊥ τ` au sens `∑_k τ_k z_k = 0`). -/
lemma Qmat_mulVec_orth (lam : ℝ) (tau z : Fin d → ℝ) (hz : ∑ j, tau j * z j = 0) :
    (Qmat lam tau) *ᵥ z = z := by
  rw [Qmat_mulVec, hz]
  simp

/-- Annexe A : « Dans la direction de `τ`, `Q(τ)τ = (1 + λ‖τ‖²/(1+‖τ‖²)) τ` », i.e.
`Q(τ) τ = q∥(τ) τ`. -/
lemma Qmat_mulVec_tau (lam : ℝ) (tau : Fin d → ℝ) :
    (Qmat lam tau) *ᵥ tau
      = (1 + lam * (∑ k, tau k ^ 2) / (1 + ∑ k, tau k ^ 2)) • tau := by
  have hdot : (∑ j, tau j * tau j) = ∑ k, tau k ^ 2 :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [Qmat_mulVec, hdot, smul_smul]
  have hcoef :
      (1 : ℝ) + lam / (1 + ∑ k, tau k ^ 2) * (∑ k, tau k ^ 2)
        = 1 + lam * (∑ k, tau k ^ 2) / (1 + ∑ k, tau k ^ 2) := by
    ring
  calc tau + (lam / (1 + ∑ k, tau k ^ 2) * ∑ k, tau k ^ 2) • tau
      = (1 + lam / (1 + ∑ k, tau k ^ 2) * ∑ k, tau k ^ 2) • tau := by
        rw [add_smul, one_smul]
    _ = (1 + lam * (∑ k, tau k ^ 2) / (1 + ∑ k, tau k ^ 2)) • tau := by rw [hcoef]

/-- Annexe A : « En particulier, `1 ≤ q∥(τ)` », valable pour tout `λ ≥ 0`. -/
lemma one_le_qpar (lam : ℝ) (tau : Fin d → ℝ) (hlam : 0 ≤ lam) :
    (1 : ℝ) ≤ 1 + lam * (∑ k, tau k ^ 2) / (1 + ∑ k, tau k ^ 2) := by
  have hpos : (0 : ℝ) < 1 + ∑ k, tau k ^ 2 := by positivity
  have hnum : (0 : ℝ) ≤ ∑ k, tau k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hterm : (0 : ℝ) ≤ lam * (∑ k, tau k ^ 2) / (1 + ∑ k, tau k ^ 2) :=
    div_nonneg (mul_nonneg hlam hnum) hpos.le
  linarith

/-- Annexe A : « ... `< 1+λ` ». Le .tex écrit l'inégalité stricte sans restreindre `λ`, mais à
`λ=0` on a `q∥(τ)=1=1+λ`, une égalité et non une inégalité stricte : l'énoncé du .tex suppose
donc implicitement `λ>0`. On rend cette hypothèse explicite plutôt que d'affaiblir la borne. -/
lemma qpar_lt_one_add_lam (lam : ℝ) (tau : Fin d → ℝ) (hlam : 0 < lam) :
    1 + lam * (∑ k, tau k ^ 2) / (1 + ∑ k, tau k ^ 2) < 1 + lam := by
  have hpos : (0 : ℝ) < 1 + ∑ k, tau k ^ 2 := by positivity
  have hstep : lam * (∑ k, tau k ^ 2) / (1 + ∑ k, tau k ^ 2) < lam := by
    rw [div_lt_iff₀ hpos]
    have hexp : lam * (1 + ∑ k, tau k ^ 2) = lam * (∑ k, tau k ^ 2) + lam := by ring
    linarith [hexp]
  linarith

/-- Annexe A : « La matrice `Q(τ)` est symétrique ... ». -/
lemma Qmat_isSymm (lam : ℝ) (tau : Fin d → ℝ) : (Qmat lam tau).IsSymm := by
  unfold Qmat
  exact Matrix.isSymm_one.add ((outer_isSymm tau).smul _)

/-- Annexe A : « ... et définie positive et donc inversible ». On formalise le caractère défini
positif directement par `zᵀQ(τ)z > 0` pour `z ≠ 0`, plutôt que via `Matrix.PosDef` : dans cette
version de mathlib, `Matrix.PosDef` est défini à l'aide de `Finsupp` (pensé pour des index
potentiellement infinis), une contrainte d'API sans rapport avec le contenu mathématique du
.tex — ce choix de représentation n'est donc pas un raccourci mathématique. -/
lemma Qmat_posDef (lam : ℝ) (tau : Fin d → ℝ) (hlam : 0 ≤ lam)
    (z : Fin d → ℝ) (hz : z ≠ 0) :
    0 < ∑ i, z i * (Qmat lam tau *ᵥ z) i := by
  have hpt : ∀ i, z i * (Qmat lam tau *ᵥ z) i
      = z i ^ 2
        + (lam / (1 + ∑ k, tau k ^ 2)) * (tau i * z i) * (∑ j, tau j * z j) := by
    intro i
    rw [Qmat_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsum :
      ∑ i, z i * (Qmat lam tau *ᵥ z) i
        = (∑ i, z i ^ 2)
          + (lam / (1 + ∑ k, tau k ^ 2)) * (∑ j, tau j * z j) * (∑ i, tau i * z i) := by
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  have hSS : (∑ j, tau j * z j) * (∑ i, tau i * z i) = (∑ j, tau j * z j) ^ 2 := by ring
  rw [hSS]
  have hpos1 : 0 < ∑ i, z i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_iff.mpr hi⟩
  have hcpos : 0 ≤ lam / (1 + ∑ k, tau k ^ 2) := by
    have hp : (0 : ℝ) < 1 + ∑ k, tau k ^ 2 := by positivity
    exact div_nonneg hlam hp.le
  have hpos2 : 0 ≤ (lam / (1 + ∑ k, tau k ^ 2)) * (∑ j, tau j * z j) ^ 2 :=
    mul_nonneg hcpos (sq_nonneg _)
  linarith

end IWS
