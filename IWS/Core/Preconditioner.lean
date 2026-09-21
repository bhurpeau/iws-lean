import IWS.Core.State
import IWS.Core.ShermanMorrison
set_option linter.style.header false

namespace IWS

open scoped Matrix

variable {d : ℕ}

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
  have hpos1 : 0 < ∑ i, z i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_iff.mpr hi⟩
  have hcpos : 0 ≤ lam / (1 + ∑ k, tau k ^ 2) := by
    have hp : (0 : ℝ) < 1 + ∑ k, tau k ^ 2 := by positivity
    exact div_nonneg hlam hp.le
  -- Le terme croisé du membre de droite de `hsum` est `(c * S) * S'`, où `S` et `S'` sont
  -- syntaxiquement le même terme (`∑ j, tau j * z j` et `∑ i, tau i * z i` ne diffèrent que
  -- par le nom de la variable muette). `nlinarith` normalise ce produit lui-même : on lui
  -- fournit juste `0 ≤ c * S^2` comme fait auxiliaire, plus sûr qu'un `rw` qui exigerait une
  -- correspondance syntaxique exacte avec l'associativité du terme.
  nlinarith [hpos1, mul_nonneg hcpos (sq_nonneg (∑ j, tau j * z j))]

/-! ## De `Q(τ)` à `M(τ) = Q(τ)⁻¹` par la formule de Sherman--Morrison -/

/-- Annexe A, formule encadrée : `M(τ) = I_d - (λ/(1+(1+λ)‖τ‖²)) τ τᵀ`. -/
noncomputable def Mmat (lam : ℝ) (tau : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (lam / (1 + (1 + lam) * ∑ k, tau k ^ 2)) • Matrix.of (fun i j => tau i * tau j)

/-- Annexe A : « En appliquant la formule de Sherman--Morrison, on obtient `M(τ) = Q(τ)⁻¹` ».
On applique le lemme `sherman_morrison` de `IWS/Core/ShermanMorrison.lean` à
`Q(τ) = I_d + u τᵀ` avec `u = c τ`, `c = λ/(1+‖τ‖²)` (voir `hB_eq` ci-dessous), exactement la
mise en forme utilisée par PART_I.tex, §« Calcul de `M(τ)` ». -/
theorem Mmat_eq_inv_Qmat (lam : ℝ) (tau : Fin d → ℝ) (hlam : 0 ≤ lam) :
    Mmat lam tau = (Qmat lam tau)⁻¹ := by
  set c : ℝ := lam / (1 + ∑ k, tau k ^ 2) with hc_def
  set u : Fin d → ℝ := fun i => c * tau i with hu_def
  have hp : (0 : ℝ) < 1 + ∑ k, tau k ^ 2 := by positivity
  have hnum : (0 : ℝ) ≤ ∑ k, tau k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hp2 : (0 : ℝ) < 1 + (1 + lam) * ∑ k, tau k ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + lam) hnum]
  have hcpos : 0 ≤ c := by
    rw [hc_def]; exact div_nonneg hlam hp.le
  have hA1 : IsUnit (1 : Matrix (Fin d) (Fin d) ℝ).det := by
    rw [Matrix.det_one]; exact isUnit_one
  -- Forme "nue" (sans `⁻¹`) de la somme `∑ i, v i * (A⁻¹.mulVec u) i`, valable une fois `A⁻¹`
  -- simplifié en `1` via `inv_one`. Utile deux fois : pour `h1` (exigé par
  -- `sherman_morrison`, après avoir simplifié son `A⁻¹` avec `inv_one`), et pour simplifier
  -- la conclusion `hBinv` plus bas — `sherman_morrison` produit `A⁻¹` littéralement (donc
  -- `(1 : Matrix _ _ ℝ)⁻¹`, jamais réduit automatiquement à `1`), pas seulement dans ce
  -- scalaire mais aussi dans les sommes ligne/colonne `∑ k, A⁻¹ i k * u k` etc.
  have hscalar_bare :
      (∑ i, tau i * ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec u) i) = c * ∑ k, tau k ^ 2 := by
    rw [Matrix.one_mulVec]
    have hpt : ∀ i, tau i * u i = c * tau i ^ 2 := by intro i; rw [hu_def]; ring
    calc (∑ i, tau i * u i) = ∑ i, c * tau i ^ 2 := Finset.sum_congr rfl fun i _ => hpt i
      _ = c * ∑ k, tau k ^ 2 := (Finset.mul_sum _ _ _).symm
  have h1 :
      1 + (∑ i, tau i * ((1 : Matrix (Fin d) (Fin d) ℝ)⁻¹.mulVec u) i) ≠ 0 := by
    rw [inv_one, hscalar_bare]
    have : (0 : ℝ) < 1 + c * ∑ k, tau k ^ 2 := by nlinarith [mul_nonneg hcpos hnum]
    exact this.ne'
  obtain ⟨hBunit, hBinv⟩ := sherman_morrison (1 : Matrix (Fin d) (Fin d) ℝ) u tau hA1 h1
  have houter_smul :
      Matrix.of (fun i j : Fin d => u i * tau j)
        = c • Matrix.of (fun i j : Fin d => tau i * tau j) := by
    funext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hu_def]
    ring
  have hB_eq : (1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.of (fun i j => u i * tau j)
      = Qmat lam tau := by
    rw [houter_smul]
    unfold Qmat
    rw [hc_def]
  have hrow : ∀ i, (∑ k, (1 : Matrix (Fin d) (Fin d) ℝ) i k * u k) = u i := by
    intro i
    have h := congrFun (Matrix.one_mulVec u) i
    rwa [Matrix.mulVec_apply_eq_sum] at h
  have hcol : ∀ j, (∑ l, tau l * (1 : Matrix (Fin d) (Fin d) ℝ) l j) = tau j := by
    intro j
    have h := congrFun (Matrix.vecMul_one tau) j
    rwa [Matrix.vecMul_apply_eq_sum] at h
  have houter :
      Matrix.of (fun i j : Fin d =>
          (∑ k, (1 : Matrix (Fin d) (Fin d) ℝ) i k * u k)
            * (∑ l, tau l * (1 : Matrix (Fin d) (Fin d) ℝ) l j))
        = Matrix.of (fun i j : Fin d => u i * tau j) := by
    congr 1
    funext i j
    rw [hrow i, hcol j]
  -- `inv_one` d'abord : `sherman_morrison` produit `A⁻¹` littéralement (donc `(1 : ...)⁻¹`),
  -- jamais réduit automatiquement à `1`, dans les trois occurrences (le terme isolé, le
  -- scalaire, et les sommes ligne/colonne) ; on les simplifie toutes en une fois avant de
  -- pouvoir faire correspondre `hscalar_bare`/`houter`, énoncés avec `1` nu.
  rw [inv_one, hscalar_bare, hB_eq, houter, houter_smul, smul_smul] at hBinv
  have hstep : (1 : ℝ) + c * ∑ k, tau k ^ 2
      = (1 + (1 + lam) * ∑ k, tau k ^ 2) / (1 + ∑ k, tau k ^ 2) := by
    rw [hc_def]
    field_simp
    ring
  have hfinal : (1 + c * ∑ k, tau k ^ 2)⁻¹ * c = lam / (1 + (1 + lam) * ∑ k, tau k ^ 2) := by
    rw [hstep, hc_def]
    field_simp
  unfold Mmat
  rw [hBinv, hfinal]

/-! ## Action de `M(τ)`, valeurs propres et bornes -/

/-- Action de `M(τ)` sur un vecteur quelconque, sous forme explicite. -/
lemma Mmat_mulVec (lam : ℝ) (tau z : Fin d → ℝ) :
    (Mmat lam tau) *ᵥ z
      = z - (lam / (1 + (1 + lam) * ∑ k, tau k ^ 2)) • ((∑ j, tau j * z j) • tau) := by
  unfold Mmat
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, outer_mulVec]

/-- Annexe A : « Les valeurs propres de `M(τ)` sont `1` dans les directions orthogonales à
`τ` ... » : si `z ⊥ τ`, alors `M(τ)z = z`. -/
lemma Mmat_mulVec_orth (lam : ℝ) (tau z : Fin d → ℝ) (hz : ∑ j, tau j * z j = 0) :
    (Mmat lam tau) *ᵥ z = z := by
  rw [Mmat_mulVec, hz]
  simp

/-- Annexe A : « ... et `m∥(τ) = (1+‖τ‖²)/(1+(1+λ)‖τ‖²)` dans la direction de `τ` ». -/
lemma Mmat_mulVec_tau (lam : ℝ) (tau : Fin d → ℝ) (hlam : 0 ≤ lam) :
    (Mmat lam tau) *ᵥ tau
      = ((1 + ∑ k, tau k ^ 2) / (1 + (1 + lam) * ∑ k, tau k ^ 2)) • tau := by
  have hdot : (∑ j, tau j * tau j) = ∑ k, tau k ^ 2 :=
    Finset.sum_congr rfl fun j _ => by ring
  have hnum : (0 : ℝ) ≤ ∑ k, tau k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hp2 : (0 : ℝ) < 1 + (1 + lam) * ∑ k, tau k ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + lam) hnum]
  rw [Mmat_mulVec, hdot, smul_smul]
  have hcoef :
      (1 : ℝ) - lam / (1 + (1 + lam) * ∑ k, tau k ^ 2) * (∑ k, tau k ^ 2)
        = (1 + ∑ k, tau k ^ 2) / (1 + (1 + lam) * ∑ k, tau k ^ 2) := by
    field_simp
    ring
  calc tau - (lam / (1 + (1 + lam) * ∑ k, tau k ^ 2) * ∑ k, tau k ^ 2) • tau
      = (1 - lam / (1 + (1 + lam) * ∑ k, tau k ^ 2) * (∑ k, tau k ^ 2)) • tau := by
        rw [sub_smul, one_smul]
    _ = ((1 + ∑ k, tau k ^ 2) / (1 + (1 + lam) * ∑ k, tau k ^ 2)) • tau := by rw [hcoef]

/-- Annexe A : « Comme `1/(1+λ) ≤ m∥(τ) ≤ 1` » — borne inférieure `m₀ := 1/(1+λ)`. -/
lemma one_div_one_add_lam_le_mpar (lam : ℝ) (tau : Fin d → ℝ) (hlam : 0 ≤ lam) :
    1 / (1 + lam) ≤ (1 + ∑ k, tau k ^ 2) / (1 + (1 + lam) * ∑ k, tau k ^ 2) := by
  have hnum : (0 : ℝ) ≤ ∑ k, tau k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hp2 : (0 : ℝ) < 1 + (1 + lam) * ∑ k, tau k ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + lam) hnum]
  have hplam : (0 : ℝ) < 1 + lam := by linarith
  rw [div_le_div_iff₀ hplam hp2]
  nlinarith [mul_nonneg hlam hnum]

/-- Annexe A : « ... ≤ 1 » — borne supérieure. -/
lemma mpar_le_one (lam : ℝ) (tau : Fin d → ℝ) (hlam : 0 ≤ lam) :
    (1 + ∑ k, tau k ^ 2) / (1 + (1 + lam) * ∑ k, tau k ^ 2) ≤ 1 := by
  have hnum : (0 : ℝ) ≤ ∑ k, tau k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hp2 : (0 : ℝ) < 1 + (1 + lam) * ∑ k, tau k ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + lam) hnum]
  rw [div_le_one hp2]
  nlinarith [mul_nonneg hlam hnum]

end IWS
