import IWS.Core.State
import IWS.Vendor.ShermanMorrison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Group.Continuity
set_option linter.style.header false

namespace IWS

open scoped Matrix

variable {d : ℕ}

/-! ## `Q(τ)` : définition et action

`τ` est de type `InternalVec d := EuclideanSpace ℝ (Fin d)`, exactement le type de la
composante `tau` de `ContinuousState` (voir `IWS/Core/State.lean`), et `‖τ‖` désigne la norme
euclidienne de cet espace — pas une norme "faite main" via `∑ τ_k²`. Ce choix aligne ce fichier
sur les conventions déjà utilisées dans `IWS/Core/Relational.lean` (`norm_inf_2`, `blockTanh`,
`matMul`). L'application `tau i` (et l'accès `tau i * tau j`, etc.) passe par la coercion
`CoeFun` de `PiLp`/`EuclideanSpace` vers `Fin d → ℝ`, transparente à l'élaboration ; en revanche,
passer `tau` lui-même comme argument d'une fonction attendant `Fin d → ℝ` (typiquement
`Matrix.mulVec`) exige la coercion explicite `⇑tau`. -/

noncomputable def Qmat (lam : ℝ) (tau : InternalVec d) : Matrix (Fin d) (Fin d) ℝ :=
  1 + (lam / (1 + ‖tau‖ ^ 2)) • Matrix.of (fun i j => tau i * tau j)

/-- Le produit matrice-vecteur de la matrice de rang un `ττᵀ` (représentée par `Matrix.of`) avec
`z` vaut `⟨τ,z⟩ τ`. Étape intermédiaire, implicite dans le calcul du .tex. Lemme purement
matriciel, à dessein énoncé avec des vecteurs "nus" `Fin d → ℝ` (utilisé en l'appliquant à
`⇑tau`, `⇑z` depuis les lemmes publics ci-dessous). -/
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
lemma Qmat_mulVec (lam : ℝ) (tau z : InternalVec d) :
    (Qmat lam tau) *ᵥ (⇑z : Fin d → ℝ)
      = (⇑z : Fin d → ℝ) + (lam / (1 + ‖tau‖ ^ 2)) • ((∑ j, tau j * z j) • (⇑tau : Fin d → ℝ)) := by
  unfold Qmat
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, outer_mulVec]

/-- Annexe A : « Si `z ⊥ τ`, alors `Q(τ)z = z` » (`z ⊥ τ` au sens `∑_k τ_k z_k = 0`). -/
lemma Qmat_mulVec_orth (lam : ℝ) (tau z : InternalVec d) (hz : ∑ j, tau j * z j = 0) :
    (Qmat lam tau) *ᵥ (⇑z : Fin d → ℝ) = ⇑z := by
  rw [Qmat_mulVec, hz]
  simp

/-- Annexe A : « Dans la direction de `τ`, `Q(τ)τ = (1 + λ‖τ‖²/(1+‖τ‖²)) τ` », i.e.
`Q(τ) τ = q∥(τ) τ`. -/
lemma Qmat_mulVec_tau (lam : ℝ) (tau : InternalVec d) :
    (Qmat lam tau) *ᵥ (⇑tau : Fin d → ℝ)
      = (1 + lam * ‖tau‖ ^ 2 / (1 + ‖tau‖ ^ 2)) • (⇑tau : Fin d → ℝ) := by
  have hdot : (∑ j, tau j * tau j) = ‖tau‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Qmat_mulVec, hdot, smul_smul]
  have hcoef :
      (1 : ℝ) + lam / (1 + ‖tau‖ ^ 2) * ‖tau‖ ^ 2
        = 1 + lam * ‖tau‖ ^ 2 / (1 + ‖tau‖ ^ 2) := by
    ring
  calc (⇑tau : Fin d → ℝ) + (lam / (1 + ‖tau‖ ^ 2) * ‖tau‖ ^ 2) • (⇑tau : Fin d → ℝ)
      = (1 + lam / (1 + ‖tau‖ ^ 2) * ‖tau‖ ^ 2) • (⇑tau : Fin d → ℝ) := by
        rw [add_smul, one_smul]
    _ = (1 + lam * ‖tau‖ ^ 2 / (1 + ‖tau‖ ^ 2)) • (⇑tau : Fin d → ℝ) := by rw [hcoef]

/-- Annexe A : « En particulier, `1 ≤ q∥(τ)` », valable pour tout `λ ≥ 0`. -/
lemma one_le_qpar (lam : ℝ) (tau : InternalVec d) (hlam : 0 ≤ lam) :
    (1 : ℝ) ≤ 1 + lam * ‖tau‖ ^ 2 / (1 + ‖tau‖ ^ 2) := by
  have hpos : (0 : ℝ) < 1 + ‖tau‖ ^ 2 := by positivity
  have hnum : (0 : ℝ) ≤ ‖tau‖ ^ 2 := sq_nonneg _
  have hterm : (0 : ℝ) ≤ lam * ‖tau‖ ^ 2 / (1 + ‖tau‖ ^ 2) :=
    div_nonneg (mul_nonneg hlam hnum) hpos.le
  linarith

/-- Annexe A : « ... `< 1+λ` ». Le .tex écrit l'inégalité stricte sans restreindre `λ`, mais à
`λ=0` on a `q∥(τ)=1=1+λ`, une égalité et non une inégalité stricte : l'énoncé du .tex suppose
donc implicitement `λ>0`. On rend cette hypothèse explicite plutôt que d'affaiblir la borne. -/
lemma qpar_lt_one_add_lam (lam : ℝ) (tau : InternalVec d) (hlam : 0 < lam) :
    1 + lam * ‖tau‖ ^ 2 / (1 + ‖tau‖ ^ 2) < 1 + lam := by
  have hpos : (0 : ℝ) < 1 + ‖tau‖ ^ 2 := by positivity
  have hstep : lam * ‖tau‖ ^ 2 / (1 + ‖tau‖ ^ 2) < lam := by
    rw [div_lt_iff₀ hpos]
    have hexp : lam * (1 + ‖tau‖ ^ 2) = lam * ‖tau‖ ^ 2 + lam := by ring
    linarith [hexp]
  linarith

/-- Annexe A : « La matrice `Q(τ)` est symétrique ... ». -/
lemma Qmat_isSymm (lam : ℝ) (tau : InternalVec d) : (Qmat lam tau).IsSymm := by
  unfold Qmat
  exact Matrix.isSymm_one.add ((outer_isSymm ⇑tau).smul _)

/-- Annexe A : « ... et définie positive et donc inversible ». On formalise le caractère défini
positif directement par `zᵀQ(τ)z > 0` pour `z ≠ 0`, plutôt que via `Matrix.PosDef` : dans cette
version de mathlib, `Matrix.PosDef` est défini à l'aide de `Finsupp` (pensé pour des index
potentiellement infinis), une contrainte d'API sans rapport avec le contenu mathématique du
.tex — ce choix de représentation n'est donc pas un raccourci mathématique. -/
lemma Qmat_posDef (lam : ℝ) (tau : InternalVec d) (hlam : 0 ≤ lam)
    (z : InternalVec d) (hz : z ≠ 0) :
    0 < ∑ i, z i * (Qmat lam tau *ᵥ (⇑z : Fin d → ℝ)) i := by
  have hpt : ∀ i, z i * (Qmat lam tau *ᵥ (⇑z : Fin d → ℝ)) i
      = z i ^ 2
        + (lam / (1 + ‖tau‖ ^ 2)) * (tau i * z i) * (∑ j, tau j * z j) := by
    intro i
    rw [Qmat_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsum :
      ∑ i, z i * (Qmat lam tau *ᵥ (⇑z : Fin d → ℝ)) i
        = (∑ i, z i ^ 2)
          + (lam / (1 + ‖tau‖ ^ 2)) * (∑ j, tau j * z j) * (∑ i, tau i * z i) := by
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  have hpos1 : 0 < ∑ i, z i ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_pos (norm_pos_iff.mpr hz) 2
  have hcpos : 0 ≤ lam / (1 + ‖tau‖ ^ 2) := by
    have hp : (0 : ℝ) < 1 + ‖tau‖ ^ 2 := by positivity
    exact div_nonneg hlam hp.le
  -- Le terme croisé du membre de droite de `hsum` est `(c * S) * S'`, où `S` et `S'` sont
  -- syntaxiquement le même terme (`∑ j, tau j * z j` et `∑ i, tau i * z i` ne diffèrent que
  -- par le nom de la variable muette). `nlinarith` normalise ce produit lui-même : on lui
  -- fournit juste `0 ≤ c * S^2` comme fait auxiliaire, plus sûr qu'un `rw` qui exigerait une
  -- correspondance syntaxique exacte avec l'associativité du terme.
  nlinarith [hpos1, mul_nonneg hcpos (sq_nonneg (∑ j, tau j * z j))]

/-! ## De `Q(τ)` à `M(τ) = Q(τ)⁻¹` par la formule de Sherman--Morrison -/

/-- Annexe A, formule encadrée : `M(τ) = I_d - (λ/(1+(1+λ)‖τ‖²)) τ τᵀ`. -/
noncomputable def Mmat (lam : ℝ) (tau : InternalVec d) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (lam / (1 + (1 + lam) * ‖tau‖ ^ 2)) • Matrix.of (fun i j => tau i * tau j)

/-- Action « propre » de `M(τ)` sur un vecteur `y : InternalVec d` (même espace, norme
euclidienne), sans le mélange explicite de coercions
`(EuclideanSpace.equiv (Fin d) ℝ).symm (Mmat lam tau *ᵥ (⇑y : Fin d → ℝ))` répété partout
ci-dessous. Introduit pour l'écriture du champ de vecteurs `F_A` (`IWS/Core/VectorField.lean`) ;
les énoncés déjà établis (`Mmat_mulVec_norm_le`, etc.) restent sous leur forme originelle, `rfl`
faisant le pont avec cette nouvelle notation si besoin. -/
noncomputable def Mmat_apply (lam : ℝ) (tau y : InternalVec d) : InternalVec d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (Mmat lam tau *ᵥ (⇑y : Fin d → ℝ))

/-- `Mmat_apply` est linéaire en son second argument (le vecteur) : `M(τ)H-M(τ)K=M(τ)(H-K)`.
Utilisé pour décomposer `M(τ)H-M(σ)K` (§annexe-existence-lipschitz, `IWS/Core/VectorField.lean`)
en `M(τ)(H-K) + (M(τ)K-M(σ)K)`. -/
lemma Mmat_apply_sub (lam : ℝ) (tau H K : InternalVec d) :
    Mmat_apply lam tau H - Mmat_apply lam tau K = Mmat_apply lam tau (H - K) := by
  ext i
  show (∑ j, Mmat lam tau i j * H j) - (∑ j, Mmat lam tau i j * K j)
    = ∑ j, Mmat lam tau i j * (H j - K j)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- Annexe A : « En appliquant la formule de Sherman--Morrison, on obtient `M(τ) = Q(τ)⁻¹` ».
On applique le lemme `sherman_morrison` de `IWS/Vendor/ShermanMorrison.lean` à
`Q(τ) = I_d + u τᵀ` avec `u = c τ`, `c = λ/(1+‖τ‖²)` (voir `hB_eq` ci-dessous), exactement la
mise en forme utilisée par PART_I.tex, §« Calcul de `M(τ)` ». Toute l'algèbre interne reste en
forme "somme" (`∑ k, tau k ^ 2`, comme avant le passage à `InternalVec d`) ; le pont
`hS : ‖tau‖ ^ 2 = ∑ k, tau k ^ 2` (`EuclideanSpace.real_norm_sq_eq`) n'est utilisé qu'aux deux
points où `Qmat`/`Mmat` sont dépliées, puisque ce sont les seuls endroits où `‖τ‖²` (plutôt que
la somme) apparaît désormais. -/
theorem Mmat_eq_inv_Qmat (lam : ℝ) (tau : InternalVec d) (hlam : 0 ≤ lam) :
    Mmat lam tau = (Qmat lam tau)⁻¹ := by
  have hS : ‖tau‖ ^ 2 = ∑ k, tau k ^ 2 := EuclideanSpace.real_norm_sq_eq tau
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
  obtain ⟨hBunit, hBinv⟩ := sherman_morrison (1 : Matrix (Fin d) (Fin d) ℝ) u (⇑tau) hA1 h1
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
    rw [hS, hc_def]
  have hrow : ∀ i, (∑ k, (1 : Matrix (Fin d) (Fin d) ℝ) i k * u k) = u i := by
    intro i
    have h := congrFun (Matrix.one_mulVec u) i
    rwa [Matrix.mulVec_apply_eq_sum] at h
  have hcol : ∀ j, (∑ l, tau l * (1 : Matrix (Fin d) (Fin d) ℝ) l j) = tau j := by
    intro j
    have h := congrFun (Matrix.vecMul_one (⇑tau : Fin d → ℝ)) j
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
  rw [hS, hBinv, hfinal]

/-! ## Action de `M(τ)`, valeurs propres et bornes -/

/-- Action de `M(τ)` sur un vecteur quelconque, sous forme explicite. -/
lemma Mmat_mulVec (lam : ℝ) (tau z : InternalVec d) :
    (Mmat lam tau) *ᵥ (⇑z : Fin d → ℝ)
      = (⇑z : Fin d → ℝ)
        - (lam / (1 + (1 + lam) * ‖tau‖ ^ 2)) • ((∑ j, tau j * z j) • (⇑tau : Fin d → ℝ)) := by
  unfold Mmat
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, outer_mulVec]

/-- Annexe A : « Les valeurs propres de `M(τ)` sont `1` dans les directions orthogonales à
`τ` ... » : si `z ⊥ τ`, alors `M(τ)z = z`. -/
lemma Mmat_mulVec_orth (lam : ℝ) (tau z : InternalVec d) (hz : ∑ j, tau j * z j = 0) :
    (Mmat lam tau) *ᵥ (⇑z : Fin d → ℝ) = ⇑z := by
  rw [Mmat_mulVec, hz]
  simp

/-- Annexe A : « ... et `m∥(τ) = (1+‖τ‖²)/(1+(1+λ)‖τ‖²)` dans la direction de `τ` ». -/
lemma Mmat_mulVec_tau (lam : ℝ) (tau : InternalVec d) (hlam : 0 ≤ lam) :
    (Mmat lam tau) *ᵥ (⇑tau : Fin d → ℝ)
      = ((1 + ‖tau‖ ^ 2) / (1 + (1 + lam) * ‖tau‖ ^ 2)) • (⇑tau : Fin d → ℝ) := by
  have hdot : (∑ j, tau j * tau j) = ‖tau‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hnum : (0 : ℝ) ≤ ‖tau‖ ^ 2 := sq_nonneg _
  have hp2 : (0 : ℝ) < 1 + (1 + lam) * ‖tau‖ ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + lam) hnum]
  rw [Mmat_mulVec, hdot, smul_smul]
  have hcoef :
      (1 : ℝ) - lam / (1 + (1 + lam) * ‖tau‖ ^ 2) * ‖tau‖ ^ 2
        = (1 + ‖tau‖ ^ 2) / (1 + (1 + lam) * ‖tau‖ ^ 2) := by
    field_simp
    ring
  calc (⇑tau : Fin d → ℝ) - (lam / (1 + (1 + lam) * ‖tau‖ ^ 2) * ‖tau‖ ^ 2) • (⇑tau : Fin d → ℝ)
      = (1 - lam / (1 + (1 + lam) * ‖tau‖ ^ 2) * ‖tau‖ ^ 2) • (⇑tau : Fin d → ℝ) := by
        rw [sub_smul, one_smul]
    _ = ((1 + ‖tau‖ ^ 2) / (1 + (1 + lam) * ‖tau‖ ^ 2)) • (⇑tau : Fin d → ℝ) := by rw [hcoef]

/-- Annexe A : « Comme `1/(1+λ) ≤ m∥(τ) ≤ 1` » — borne inférieure `m₀ := 1/(1+λ)`. -/
lemma one_div_one_add_lam_le_mpar (lam : ℝ) (tau : InternalVec d) (hlam : 0 ≤ lam) :
    1 / (1 + lam) ≤ (1 + ‖tau‖ ^ 2) / (1 + (1 + lam) * ‖tau‖ ^ 2) := by
  have hnum : (0 : ℝ) ≤ ‖tau‖ ^ 2 := sq_nonneg _
  have hp2 : (0 : ℝ) < 1 + (1 + lam) * ‖tau‖ ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + lam) hnum]
  have hplam : (0 : ℝ) < 1 + lam := by linarith
  rw [div_le_div_iff₀ hplam hp2]
  nlinarith [mul_nonneg hlam hnum]

/-- Annexe A : « ... ≤ 1 » — borne supérieure. -/
lemma mpar_le_one (lam : ℝ) (tau : InternalVec d) (hlam : 0 ≤ lam) :
    (1 + ‖tau‖ ^ 2) / (1 + (1 + lam) * ‖tau‖ ^ 2) ≤ 1 := by
  have hnum : (0 : ℝ) ≤ ‖tau‖ ^ 2 := sq_nonneg _
  have hp2 : (0 : ℝ) < 1 + (1 + lam) * ‖tau‖ ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + lam) hnum]
  rw [div_le_one hp2]
  nlinarith [mul_nonneg hlam hnum]

/-! ## Forme quadratique : `m₀‖y‖² ≤ yᵀM(τ)y ≤ ‖y‖²`

Annexe A : « Comme `1/(1+λ) ≤ m∥(τ) ≤ 1`, on a, pour tout `y ∈ ℝ^d`, `m₀‖y‖₂² ≤ yᵀM(τ)y ≤
‖y‖₂², m₀:=1/(1+λ)` ». On décompose `y` en sa composante parallèle à `τ` (`parComp`) et sa
composante orthogonale (`orthComp`), exactement le raisonnement implicite du .tex : `M(τ)`
agit comme l'identité sur la composante orthogonale (`Mmat_mulVec_orth`) et comme `m∥(τ)` sur
la composante parallèle (`Mmat_mulVec_tau`), et les deux bornes de valeurs propres déjà
établies (`one_div_one_add_lam_le_mpar`, `mpar_le_one`) se répercutent alors sur `yᵀM(τ)y`. La
décomposition est définie sans disjonction de cas sur `τ = 0` (division par `‖τ‖²` avec la
convention `x/0=0` de Lean : quand `τ=0`, `‖τ‖²=0` et `parComp` vaut alors `0` de toute façon,
puisque `(·/0) • τ = (·/0) • 0`). `parComp`/`orthComp` sont désormais des opérations purement
vectorielles sur `InternalVec d` (`•`, `-`), sans passer par `Matrix.mulVec`. -/

/-- Composante de `y` parallèle à `τ`. -/
noncomputable def parComp (tau y : InternalVec d) : InternalVec d :=
  ((∑ k, tau k * y k) / ‖tau‖ ^ 2) • tau

/-- Composante de `y` orthogonale à `τ`. -/
noncomputable def orthComp (tau y : InternalVec d) : InternalVec d :=
  y - parComp tau y

lemma orthComp_add_parComp (tau y : InternalVec d) :
    orthComp tau y + parComp tau y = y := by
  ext i
  simp only [orthComp, PiLp.add_apply, PiLp.sub_apply]
  ring

/-- `τ` est orthogonal à `orthComp tau y` (au sens `∑_k τ_k (orthComp)_k = 0`), y compris
quand `τ = 0` (cas trivial : `orthComp tau y = y` et `∑ τ_k y_k = 0` puisque `τ_k = 0` pour
tout `k`). -/
lemma tau_dot_orthComp (tau y : InternalVec d) :
    ∑ k, tau k * (orthComp tau y) k = 0 := by
  by_cases hS : ‖tau‖ ^ 2 = 0
  · have htau0 : tau = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hS)
    simp [htau0]
  · have hdot2 : (∑ k, tau k * tau k) = ‖tau‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hpt : ∀ k, tau k * (orthComp tau y) k
        = tau k * y k - ((∑ j, tau j * y j) / ‖tau‖ ^ 2) * (tau k * tau k) := by
      intro k
      simp only [orthComp, parComp, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    calc ∑ k, tau k * (orthComp tau y) k
        = ∑ k, (tau k * y k
            - ((∑ j, tau j * y j) / ‖tau‖ ^ 2) * (tau k * tau k)) :=
          Finset.sum_congr rfl fun k _ => hpt k
      _ = (∑ k, tau k * y k)
          - ((∑ j, tau j * y j) / ‖tau‖ ^ 2) * (∑ k, tau k * tau k) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = (∑ k, tau k * y k) - ((∑ j, tau j * y j) / ‖tau‖ ^ 2) * ‖tau‖ ^ 2 := by
        rw [hdot2]
      _ = 0 := by
        have hnorm : ‖tau‖ ≠ 0 := by
          intro h0
          exact hS (by simp [h0])
        have hpow : ‖tau‖ ^ 2 ≠ 0 := hS
        field_simp [hpow, hnorm]
        ring

/-- `M(τ)` agit comme l'identité sur `orthComp tau y`. -/
lemma Mmat_mulVec_orthComp (lam : ℝ) (tau y : InternalVec d) :
    Mmat lam tau *ᵥ (⇑(orthComp tau y) : Fin d → ℝ) = ⇑(orthComp tau y) :=
  Mmat_mulVec_orth lam tau (orthComp tau y) (tau_dot_orthComp tau y)

/-- `M(τ)` agit comme `m∥(τ)` sur `parComp tau y`. -/
lemma Mmat_mulVec_parComp (lam : ℝ) (tau y : InternalVec d) (hlam : 0 ≤ lam) :
    Mmat lam tau *ᵥ (⇑(parComp tau y) : Fin d → ℝ)
      = ((1 + ‖tau‖ ^ 2) / (1 + (1 + lam) * ‖tau‖ ^ 2)) • (⇑(parComp tau y) : Fin d → ℝ) := by
  have hcoe : (⇑(parComp tau y) : Fin d → ℝ)
      = ((∑ k, tau k * y k) / ‖tau‖ ^ 2) • (⇑tau : Fin d → ℝ) := by
    funext i
    simp only [parComp, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [hcoe, Matrix.mulVec_smul, Mmat_mulVec_tau lam tau hlam, smul_smul, smul_smul]
  congr 1
  ring

/-- Les composantes parallèle et orthogonale sont `∑`-orthogonales entre elles. -/
lemma orthComp_dot_parComp (tau y : InternalVec d) :
    ∑ i, (orthComp tau y) i * (parComp tau y) i = 0 := by
  have hpt : ∀ i, (orthComp tau y) i * (parComp tau y) i
      = ((∑ k, tau k * y k) / ‖tau‖ ^ 2) * (tau i * (orthComp tau y) i) := by
    intro i
    simp only [parComp, PiLp.smul_apply, smul_eq_mul]
    ring
  calc ∑ i, (orthComp tau y) i * (parComp tau y) i
      = ∑ i, ((∑ k, tau k * y k) / ‖tau‖ ^ 2) * (tau i * (orthComp tau y) i) :=
        Finset.sum_congr rfl fun i _ => hpt i
    _ = ((∑ k, tau k * y k) / ‖tau‖ ^ 2) * (∑ i, tau i * (orthComp tau y) i) := by
        rw [Finset.mul_sum]
    _ = ((∑ k, tau k * y k) / ‖tau‖ ^ 2) * 0 := by rw [tau_dot_orthComp]
    _ = 0 := by ring

/-- Annexe A, formule encadrée : `m₀‖y‖₂² ≤ yᵀM(τ)y ≤ ‖y‖₂²`, `m₀ := 1/(1+λ)`, pour tout
`y ∈ ℝ^d`. `‖y‖` est la norme euclidienne de `InternalVec d` ; l'algèbre interne travaille en
somme (`∑ i, y i ^ 2`) via le pont `EuclideanSpace.real_norm_sq_eq`, exactement comme avant le
passage à `InternalVec d`. -/
theorem Mmat_quadratic_bounds (lam : ℝ) (tau y : InternalVec d) (hlam : 0 ≤ lam) :
    (1 / (1 + lam)) * ‖y‖ ^ 2 ≤ ∑ i, y i * (Mmat lam tau *ᵥ (⇑y : Fin d → ℝ)) i
      ∧ ∑ i, y i * (Mmat lam tau *ᵥ (⇑y : Fin d → ℝ)) i ≤ ‖y‖ ^ 2 := by
  have hynorm : ‖y‖ ^ 2 = ∑ i, y i ^ 2 := EuclideanSpace.real_norm_sq_eq y
  rw [hynorm]
  -- Dérivé directement de la définition de `orthComp` (plutôt que via
  -- `orthComp_add_parComp`/`rw [← hy_eq]`) : `y` apparaît aussi *à l'intérieur* de
  -- `orthComp tau y`/`parComp tau y`, donc `rw [← hy_eq]` le réécrit partout, y compris dans
  -- ces sous-termes, ce qui boucle au lieu de ne toucher que le `y i` isolé.
  have hy_apply : ∀ i, y i = (orthComp tau y) i + (parComp tau y) i := by
    intro i
    simp only [orthComp, PiLp.sub_apply]
    ring
  have hMorth : Mmat lam tau *ᵥ (⇑(orthComp tau y) : Fin d → ℝ) = ⇑(orthComp tau y) :=
    Mmat_mulVec_orthComp lam tau y
  have hMpar := Mmat_mulVec_parComp lam tau y hlam
  have hy_eq' : (⇑y : Fin d → ℝ)
      = (⇑(orthComp tau y) : Fin d → ℝ) + (⇑(parComp tau y) : Fin d → ℝ) := by
    funext i
    rw [Pi.add_apply]
    exact hy_apply i
  have hMy : Mmat lam tau *ᵥ (⇑y : Fin d → ℝ)
      = (⇑(orthComp tau y) : Fin d → ℝ)
        + ((1 + ‖tau‖ ^ 2) / (1 + (1 + lam) * ‖tau‖ ^ 2)) • (⇑(parComp tau y) : Fin d → ℝ) := by
    rw [hy_eq', Matrix.mulVec_add, hMorth, hMpar]
  have hMy_apply : ∀ i, (Mmat lam tau *ᵥ (⇑y : Fin d → ℝ)) i
      = (orthComp tau y) i
        + ((1 + ‖tau‖ ^ 2) / (1 + (1 + lam) * ‖tau‖ ^ 2)) * (parComp tau y) i := by
    intro i
    have h := congrFun hMy i
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
  have hcross : ∑ i, (orthComp tau y) i * (parComp tau y) i = 0 := orthComp_dot_parComp tau y
  have hpt : ∀ i, y i * (Mmat lam tau *ᵥ (⇑y : Fin d → ℝ)) i
      = (orthComp tau y) i ^ 2
        + ((1 + ‖tau‖ ^ 2) / (1 + (1 + lam) * ‖tau‖ ^ 2)) * (parComp tau y) i ^ 2
        + (1 + ((1 + ‖tau‖ ^ 2) / (1 + (1 + lam) * ‖tau‖ ^ 2)))
          * ((orthComp tau y) i * (parComp tau y) i) := by
    intro i
    rw [hy_apply i, hMy_apply i]
    ring
  have hsum_eq :
      ∑ i, y i * (Mmat lam tau *ᵥ (⇑y : Fin d → ℝ)) i
        = (∑ i, (orthComp tau y) i ^ 2)
          + ((1 + ‖tau‖ ^ 2) / (1 + (1 + lam) * ‖tau‖ ^ 2))
            * (∑ i, (parComp tau y) i ^ 2)
          + (1 + ((1 + ‖tau‖ ^ 2) / (1 + (1 + lam) * ‖tau‖ ^ 2)))
            * (∑ i, (orthComp tau y) i * (parComp tau y) i) := by
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  have hfinal_eq :
      ∑ i, y i * (Mmat lam tau *ᵥ (⇑y : Fin d → ℝ)) i
        = (∑ i, (orthComp tau y) i ^ 2)
          + ((1 + ‖tau‖ ^ 2) / (1 + (1 + lam) * ‖tau‖ ^ 2))
            * (∑ i, (parComp tau y) i ^ 2) := by
    rw [hsum_eq, hcross]
    ring
  have hpt2 : ∀ i, y i ^ 2
      = (orthComp tau y) i ^ 2 + (parComp tau y) i ^ 2
        + 2 * ((orthComp tau y) i * (parComp tau y) i) := by
    intro i; rw [hy_apply i]; ring
  have hpyth : ∑ i, y i ^ 2
      = (∑ i, (orthComp tau y) i ^ 2) + (∑ i, (parComp tau y) i ^ 2) := by
    calc ∑ i, y i ^ 2
        = ∑ i, ((orthComp tau y) i ^ 2 + (parComp tau y) i ^ 2
            + 2 * ((orthComp tau y) i * (parComp tau y) i)) :=
          Finset.sum_congr rfl fun i _ => hpt2 i
      _ = (∑ i, (orthComp tau y) i ^ 2) + (∑ i, (parComp tau y) i ^ 2)
            + 2 * (∑ i, (orthComp tau y) i * (parComp tau y) i) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ i, (orthComp tau y) i ^ 2) + (∑ i, (parComp tau y) i ^ 2) + 2 * 0 := by rw [hcross]
      _ = (∑ i, (orthComp tau y) i ^ 2) + (∑ i, (parComp tau y) i ^ 2) := by ring
  have hnn_o : (0 : ℝ) ≤ ∑ i, (orthComp tau y) i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnn_p : (0 : ℝ) ≤ ∑ i, (parComp tau y) i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hlam1 : (0 : ℝ) < 1 + lam := by linarith
  have h1le : (1 : ℝ) / (1 + lam) ≤ 1 := by
    rw [div_le_one hlam1]; linarith
  constructor
  · have hb1 := one_div_one_add_lam_le_mpar lam tau hlam
    rw [hfinal_eq, hpyth]
    nlinarith [mul_le_mul_of_nonneg_right hb1 hnn_p, mul_le_mul_of_nonneg_right h1le hnn_o]
  · have hb2 := mpar_le_one lam tau hlam
    rw [hfinal_eq, hpyth]
    nlinarith [mul_le_mul_of_nonneg_right hb2 hnn_p]

/-! ## Ordre de Löwner et borne d'opérateur : `m₀I_d ⪯ M(τ) ⪯ I_d` et `‖M(τ)‖_op ≤ 1`

Annexe A : « En notation matricielle, `m₀I_d ⪯ M(τ) ⪯ I_d`. Il en résulte notamment
`‖M(τ)‖_op ≤ 1` ». L'ordre de Löwner `A ⪯ B` se formalise via `Matrix.PosSemidef (B - A)`,
l'API standard de mathlib pour cet ordre ; les deux bornes découlent directement de
`Mmat_quadratic_bounds` en reconditionnant le produit scalaire bilinéaire déjà établi sous la
forme `star x ⬝ᵥ (M *ᵥ x)` attendue par `Matrix.PosSemidef.of_dotProduct_mulVec_nonneg`. Pour la
borne d'opérateur, on évite `ContinuousLinearMap.opNorm` (qui demanderait de reconstruire
`M(τ)` comme application linéaire continue sur `EuclideanSpace ℝ (Fin d)` — un détour d'API,
pas une simplification mathématique) et on formule directement son contenu exact : `M(τ)` est
non expansif pour la norme euclidienne de `InternalVec d`. -/

/-- Annexe A : « La matrice `M(τ)` est symétrique ... » (implicite, utilisé pour l'ordre de
Löwner ci-dessous). -/
lemma Mmat_isSymm (lam : ℝ) (tau : InternalVec d) : (Mmat lam tau).IsSymm := by
  unfold Mmat
  exact Matrix.isSymm_one.sub ((outer_isSymm ⇑tau).smul _)

/-- Annexe A, borne inférieure de l'ordre de Löwner : `M(τ) - m₀I_d ⪰ 0`, `m₀ := 1/(1+λ)`. -/
theorem Mmat_sub_smul_one_posSemidef (lam : ℝ) (tau : InternalVec d) (hlam : 0 ≤ lam) :
    (Mmat lam tau - (1 / (1 + lam)) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr ((Mmat_isSymm lam tau).sub (Matrix.isSymm_one.smul _)))
    fun x => ?_
  set y : InternalVec d := (EuclideanSpace.equiv (Fin d) ℝ).symm x with hy_def
  have hyx : (⇑y : Fin d → ℝ) = x := rfl
  have hbound := (Mmat_quadratic_bounds lam tau y hlam).1
  rw [hyx] at hbound
  have hynorm : ‖y‖ ^ 2 = ∑ i, x i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [hyx]
  rw [hynorm] at hbound
  have hpt : ∀ i,
      star x i * ((Mmat lam tau - (1 / (1 + lam)) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x) i
        = x i * (Mmat lam tau *ᵥ x) i - (1 / (1 + lam)) * x i ^ 2 := by
    intro i
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_trivial]
    ring
  have heq :
      star x ⬝ᵥ ((Mmat lam tau - (1 / (1 + lam)) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x)
        = (∑ i, x i * (Mmat lam tau *ᵥ x) i) - (1 / (1 + lam)) * (∑ i, x i ^ 2) := by
    unfold dotProduct
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib, Finset.mul_sum]
  rw [heq]
  linarith [hbound]

/-- Annexe A, borne supérieure de l'ordre de Löwner : `I_d - M(τ) ⪰ 0`. -/
theorem one_sub_Mmat_posSemidef (lam : ℝ) (tau : InternalVec d) (hlam : 0 ≤ lam) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) - Mmat lam tau).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub (Mmat_isSymm lam tau)))
    fun x => ?_
  set y : InternalVec d := (EuclideanSpace.equiv (Fin d) ℝ).symm x with hy_def
  have hyx : (⇑y : Fin d → ℝ) = x := rfl
  have hbound := (Mmat_quadratic_bounds lam tau y hlam).2
  rw [hyx] at hbound
  have hynorm : ‖y‖ ^ 2 = ∑ i, x i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [hyx]
  rw [hynorm] at hbound
  have hpt : ∀ i, star x i * (((1 : Matrix (Fin d) (Fin d) ℝ) - Mmat lam tau) *ᵥ x) i
      = x i ^ 2 - x i * (Mmat lam tau *ᵥ x) i := by
    intro i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, star_trivial]
    ring
  have heq : star x ⬝ᵥ (((1 : Matrix (Fin d) (Fin d) ℝ) - Mmat lam tau) *ᵥ x)
      = (∑ i, x i ^ 2) - (∑ i, x i * (Mmat lam tau *ᵥ x) i) := by
    unfold dotProduct
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib]
  rw [heq]
  linarith [hbound]

/-- Annexe A, formule encadrée : « `m₀I_d ⪯ M(τ) ⪯ I_d` », `m₀ := 1/(1+λ)`. -/
theorem Mmat_loewner_bounds (lam : ℝ) (tau : InternalVec d) (hlam : 0 ≤ lam) :
    (Mmat lam tau - (1 / (1 + lam)) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef
      ∧ ((1 : Matrix (Fin d) (Fin d) ℝ) - Mmat lam tau).PosSemidef :=
  ⟨Mmat_sub_smul_one_posSemidef lam tau hlam, one_sub_Mmat_posSemidef lam tau hlam⟩

/-- Annexe A, conséquence : « `‖M(τ)‖_op ≤ 1` ». Formalisé directement comme la non-expansivité
de `M(τ)` pour la norme euclidienne de `InternalVec d` (contenu exact de la borne d'opérateur),
en reconstruisant `M(τ)y` comme élément de `InternalVec d` via `EuclideanSpace.equiv`, exactement
le procédé déjà utilisé par `blockTanh` dans `IWS/Core/Relational.lean`. -/
theorem Mmat_mulVec_norm_le (lam : ℝ) (tau y : InternalVec d) (hlam : 0 ≤ lam) :
    ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Mmat lam tau *ᵥ (⇑y : Fin d → ℝ))‖ ≤ ‖y‖ := by
  set My : InternalVec d :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm (Mmat lam tau *ᵥ (⇑y : Fin d → ℝ)) with hMy_def
  set c : ℝ := (1 + ‖tau‖ ^ 2) / (1 + (1 + lam) * ‖tau‖ ^ 2) with hc_def
  have hy_apply : ∀ i, y i = (orthComp tau y) i + (parComp tau y) i := by
    intro i
    simp only [orthComp, PiLp.sub_apply]
    ring
  have hMorth : Mmat lam tau *ᵥ (⇑(orthComp tau y) : Fin d → ℝ) = ⇑(orthComp tau y) :=
    Mmat_mulVec_orthComp lam tau y
  have hMpar : Mmat lam tau *ᵥ (⇑(parComp tau y) : Fin d → ℝ)
      = c • (⇑(parComp tau y) : Fin d → ℝ) :=
    Mmat_mulVec_parComp lam tau y hlam
  have hy_eq' : (⇑y : Fin d → ℝ)
      = (⇑(orthComp tau y) : Fin d → ℝ) + (⇑(parComp tau y) : Fin d → ℝ) := by
    funext i
    rw [Pi.add_apply]
    exact hy_apply i
  have hMyeq : Mmat lam tau *ᵥ (⇑y : Fin d → ℝ)
      = (⇑(orthComp tau y) : Fin d → ℝ) + c • (⇑(parComp tau y) : Fin d → ℝ) := by
    rw [hy_eq', Matrix.mulVec_add, hMorth, hMpar]
  have hMy_apply : ∀ i, My i = (orthComp tau y) i + c * (parComp tau y) i := by
    intro i
    have h := congrFun hMyeq i
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hMy_def] using h
  have hcross : ∑ i, (orthComp tau y) i * (parComp tau y) i = 0 := orthComp_dot_parComp tau y
  have hc0 : 0 ≤ c := by
    rw [hc_def]; positivity
  have hc1 : c ≤ 1 := mpar_le_one lam tau hlam
  have hc2le1 : c ^ 2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hc1 hc0]
  have hMynormsq : ‖My‖ ^ 2 = ∑ i, (My i) ^ 2 := EuclideanSpace.real_norm_sq_eq My
  have hpt : ∀ i, (My i) ^ 2
      = (orthComp tau y) i ^ 2 + c ^ 2 * (parComp tau y) i ^ 2
        + 2 * c * ((orthComp tau y) i * (parComp tau y) i) := by
    intro i
    rw [hMy_apply i]
    ring
  have hMysum : ∑ i, (My i) ^ 2
      = (∑ i, (orthComp tau y) i ^ 2) + c ^ 2 * (∑ i, (parComp tau y) i ^ 2)
        + 2 * c * (∑ i, (orthComp tau y) i * (parComp tau y) i) := by
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  have hMyfinal : ‖My‖ ^ 2
      = (∑ i, (orthComp tau y) i ^ 2) + c ^ 2 * (∑ i, (parComp tau y) i ^ 2) := by
    rw [hMynormsq, hMysum, hcross]; ring
  have hpt2 : ∀ i, y i ^ 2
      = (orthComp tau y) i ^ 2 + (parComp tau y) i ^ 2
        + 2 * ((orthComp tau y) i * (parComp tau y) i) := by
    intro i; rw [hy_apply i]; ring
  have hynormsq : ‖y‖ ^ 2
      = (∑ i, (orthComp tau y) i ^ 2) + (∑ i, (parComp tau y) i ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_congr rfl (fun i _ => hpt2 i),
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross]
    ring
  have hnn_o : (0 : ℝ) ≤ ∑ i, (orthComp tau y) i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnn_p : (0 : ℝ) ≤ ∑ i, (parComp tau y) i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsq_le : ‖My‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [hMyfinal, hynormsq]
    nlinarith [mul_le_mul_of_nonneg_right hc2le1 hnn_p]
  calc ‖My‖ = Real.sqrt (‖My‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖y‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = ‖y‖ := Real.sqrt_sq (norm_nonneg _)

/- ===================================================================
   Régularité et dérivée de M — Incrément 1 : Da(τ)[h] et DM(τ)[h]

   On pose c = 1+λ et a(τ) = λ/(1+c‖τ‖²), de sorte que
   M(τ) = I_d - a(τ)ττᵀ.

   Pour une direction h,
     Da(τ)[h] = -2λc(τ·h) / (1+c‖τ‖²)²
     DM(τ)[h] = (2λc(τ·h)/(1+c‖τ‖²)²) ττᵀ - a(τ)(hτᵀ+τhᵀ).

   On formalise ces dérivées directionnelles via `HasDerivAt` le long de la
   droite t ↦ τ+th, évaluée en t=0, en suivant l'idiome déjà utilisé dans
   Relational.lean (`norm_tau_le_max_of_variationOfConstants`).
   =================================================================== -/

/-- Identité algébrique : `‖τ+th‖² = ‖τ‖² + 2t(τ·h) + t²‖h‖²`. -/
lemma normSq_add_smul (tau h : InternalVec d) (t : ℝ) :
    ‖tau + t • h‖ ^ 2 = ‖tau‖ ^ 2 + 2 * t * (∑ k, tau k * h k) + t ^ 2 * ‖h‖ ^ 2 := by
  have hT : ‖tau‖ ^ 2 = ∑ k, tau k ^ 2 := EuclideanSpace.real_norm_sq_eq _
  have hH : ‖h‖ ^ 2 = ∑ k, h k ^ 2 := EuclideanSpace.real_norm_sq_eq _
  have hpt : ∀ k, (tau + t • h) k ^ 2 = tau k ^ 2 + 2 * t * (tau k * h k) + t ^ 2 * h k ^ 2 := by
    intro k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  calc ‖tau + t • h‖ ^ 2
      = ∑ k, (tau + t • h) k ^ 2 := EuclideanSpace.real_norm_sq_eq _
    _ = ∑ k, (tau k ^ 2 + 2 * t * (tau k * h k) + t ^ 2 * h k ^ 2) :=
        Finset.sum_congr rfl (fun k _ => hpt k)
    _ = (∑ k, tau k ^ 2) + 2 * t * (∑ k, tau k * h k) + t ^ 2 * (∑ k, h k ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = ‖tau‖ ^ 2 + 2 * t * (∑ k, tau k * h k) + t ^ 2 * ‖h‖ ^ 2 := by rw [hT, hH]

/-- Dérivée de `t ↦ ‖τ+th‖²` (fonction quadratique en `t`), en tout point `t0`. -/
lemma hasDerivAt_normSq_add_smul (tau h : InternalVec d) (t0 : ℝ) :
    HasDerivAt (fun t : ℝ => ‖tau + t • h‖ ^ 2)
      (2 * (∑ k, tau k * h k) + 2 * t0 * ‖h‖ ^ 2) t0 := by
  have heqfun : (fun t : ℝ => ‖tau + t • h‖ ^ 2)
      = fun t : ℝ => ‖tau‖ ^ 2 + 2 * t * (∑ k, tau k * h k) + t ^ 2 * ‖h‖ ^ 2 := by
    funext t; exact normSq_add_smul tau h t
  -- Ré-écrit `t^2` en `t*t` pour éviter tout souci de cast d'entier dans la formule de
  -- dérivée de `HasDerivAt.pow`, et construit chaque brique via des combinateurs `HasDerivAt`
  -- en ne fermant les écarts de valeur qu'avec `rw`/`ring`, jamais `simp`/`simpa` sur un terme
  -- `HasDerivAt` (source probable du conflit d'instance `Module ℝ ℝ` observé précédemment) —
  -- style repris de celui, déjà validé, de `norm_tau_le_max_of_variationOfConstants` dans
  -- `Relational.lean`.
  have heqfun2 : (fun t : ℝ => ‖tau‖ ^ 2 + 2 * t * (∑ k, tau k * h k) + t ^ 2 * ‖h‖ ^ 2)
      = fun t : ℝ => ‖tau‖ ^ 2 + 2 * t * (∑ k, tau k * h k) + t * t * ‖h‖ ^ 2 := by
    funext t; ring
  rw [heqfun, heqfun2]
  have hA : HasDerivAt (fun _ : ℝ => ‖tau‖ ^ 2) (0 : ℝ) t0 := hasDerivAt_const t0 (‖tau‖ ^ 2)
  have hB0 := (hasDerivAt_id t0).const_mul (2 : ℝ)
  have hB0eq : (2 * 1 : ℝ) = 2 := by ring
  rw [hB0eq] at hB0
  have hB := hB0.mul_const (∑ k, tau k * h k)
  have hC0 := (hasDerivAt_id t0).mul (hasDerivAt_id t0)
  have hC0eq : (1 * id t0 + id t0 * 1 : ℝ) = 2 * t0 := by
    show (1 * t0 + t0 * 1 : ℝ) = 2 * t0
    ring
  rw [hC0eq] at hC0
  have hC := hC0.mul_const (‖h‖ ^ 2)
  have hABC := (hA.add hB).add hC
  have hval : (0 + 2 * (∑ k, tau k * h k) + 2 * t0 * ‖h‖ ^ 2 : ℝ)
      = 2 * (∑ k, tau k * h k) + 2 * t0 * ‖h‖ ^ 2 := by ring
  rw [hval] at hABC
  exact hABC

/-- **Da(τ)[h]** : dérivée directionnelle de `a(τ) = λ/(1+(1+λ)‖τ‖²)` en direction `h`,
    au point `t=0` le long de `t ↦ τ+th`. Formule identique à celle du .tex :
    `Da(τ)[h] = -2λ(1+λ)(τ·h) / (1+(1+λ)‖τ‖²)²`. -/
lemma hasDerivAt_afun (lam : ℝ) (tau h : InternalVec d) (hlam : 0 ≤ lam) :
    HasDerivAt (fun t : ℝ => lam / (1 + (1 + lam) * ‖tau + t • h‖ ^ 2))
      (-(2 * lam * (1 + lam) * (∑ k, tau k * h k)) / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2) 0 := by
  have hnum : HasDerivAt (fun _ : ℝ => lam) (0 : ℝ) 0 := hasDerivAt_const (0 : ℝ) lam
  have hnsq : HasDerivAt (fun t : ℝ => ‖tau + t • h‖ ^ 2)
      (2 * (∑ k, tau k * h k) + 2 * (0 : ℝ) * ‖h‖ ^ 2) 0 :=
    hasDerivAt_normSq_add_smul tau h 0
  have hden : HasDerivAt (fun t : ℝ => 1 + (1 + lam) * ‖tau + t • h‖ ^ 2)
      (0 + (1 + lam) * (2 * (∑ k, tau k * h k) + 2 * (0 : ℝ) * ‖h‖ ^ 2)) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hnsq.const_mul (1 + lam))
  have hden0ne : (1 : ℝ) + (1 + lam) * ‖tau + (0 : ℝ) • h‖ ^ 2 ≠ 0 := by
    simp only [zero_smul, add_zero]
    positivity
  have hdiv := hnum.fun_div hden hden0ne
  have heq : (-(2 * lam * (1 + lam) * (∑ k, tau k * h k)) / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2)
      = ((0 : ℝ) * (1 + (1 + lam) * ‖tau + (0 : ℝ) • h‖ ^ 2)
          - lam * (0 + (1 + lam) * (2 * (∑ k, tau k * h k) + 2 * (0 : ℝ) * ‖h‖ ^ 2)))
        / (1 + (1 + lam) * ‖tau + (0 : ℝ) • h‖ ^ 2) ^ 2 := by
    simp only [zero_smul, add_zero, zero_add, mul_zero]
    ring
  rw [heq]
  exact hdiv

/-- Dérivée de `t ↦ (τ+th) i` (coordonnée `i`), au point `t=0` : c'est `h i`. -/
lemma hasDerivAt_apply_add_smul_zero (tau h : InternalVec d) (i : Fin d) :
    HasDerivAt (fun t : ℝ => (tau + t • h) i) (h i) 0 := by
  have heqfun : (fun t : ℝ => (tau + t • h) i) = fun t : ℝ => tau i + t * h i := by
    funext t
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [heqfun]
  have h1 := (hasDerivAt_id (0 : ℝ)).mul_const (h i)
  have h1eq : (1 * h i : ℝ) = h i := by ring
  rw [h1eq] at h1
  have h2 := h1.const_add (tau i)
  exact h2

/-- Dérivée du terme `(τ+th) i * (τ+th) j` (coefficient `(i,j)` de `(τ+th)(τ+th)ᵀ`), en
    `t=0` : c'est `h i * τ j + τ i * h j` (coefficient `(i,j)` de `hτᵀ+τhᵀ`). -/
lemma hasDerivAt_Mmat_offdiag_term (tau h : InternalVec d) (i j : Fin d) :
    HasDerivAt (fun t : ℝ => (tau + t • h) i * (tau + t • h) j)
      (h i * tau j + tau i * h j) 0 := by
  have hi := hasDerivAt_apply_add_smul_zero tau h i
  have hj := hasDerivAt_apply_add_smul_zero tau h j
  have hdiv := hi.mul hj
  have heq : h i * tau j + tau i * h j
      = h i * (tau + (0 : ℝ) • h) j + (tau + (0 : ℝ) • h) i * h j := by
    simp
  rw [heq]
  exact hdiv

/-- **DM(τ)[h]**, coefficient par coefficient : dérivée directionnelle de
    `(τ,t) ↦ M(τ+th) i j` en `t=0`, en direction `h`. Formule identique à celle du .tex :
    `DM(τ)[h] = (2λ(1+λ)(τ·h)/(1+(1+λ)‖τ‖²)²) ττᵀ - (λ/(1+(1+λ)‖τ‖²))(hτᵀ+τhᵀ)`,
    lue coefficient par coefficient. -/
theorem hasDerivAt_Mmat_entry (lam : ℝ) (tau h : InternalVec d) (hlam : 0 ≤ lam) (i j : Fin d) :
    HasDerivAt (fun t : ℝ => Mmat lam (tau + t • h) i j)
      ((2 * lam * (1 + lam) * (∑ k, tau k * h k) / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2)
          * (tau i * tau j)
        - (lam / (1 + (1 + lam) * ‖tau‖ ^ 2)) * (h i * tau j + tau i * h j)) 0 := by
  have heqfun : (fun t : ℝ => Mmat lam (tau + t • h) i j)
      = fun t : ℝ => (1 : Matrix (Fin d) (Fin d) ℝ) i j
          - (lam / (1 + (1 + lam) * ‖tau + t • h‖ ^ 2))
            * ((tau + t • h) i * (tau + t • h) j) := by
    funext t
    unfold Mmat
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [heqfun]
  have hconst : HasDerivAt (fun _ : ℝ => (1 : Matrix (Fin d) (Fin d) ℝ) i j) (0 : ℝ) 0 :=
    hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin d) (Fin d) ℝ) i j)
  have ha := hasDerivAt_afun lam tau h hlam
  have hp := hasDerivAt_Mmat_offdiag_term tau h i j
  have hmul := ha.mul hp
  have hsub := hconst.sub hmul
  have heqval :
      (2 * lam * (1 + lam) * (∑ k, tau k * h k) / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2)
          * (tau i * tau j)
        - (lam / (1 + (1 + lam) * ‖tau‖ ^ 2)) * (h i * tau j + tau i * h j)
      = (0 : ℝ) -
        ((-(2 * lam * (1 + lam) * (∑ k, tau k * h k)) / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2)
            * ((tau + (0 : ℝ) • h) i * (tau + (0 : ℝ) • h) j)
          + (lam / (1 + (1 + lam) * ‖tau + (0 : ℝ) • h‖ ^ 2)) * (h i * tau j + tau i * h j)) := by
    simp only [zero_smul, add_zero]
    ring
  rw [heqval]
  exact hsub

/- ===================================================================
   Régularité et dérivée de M — Incrément 2 : borne ‖DM(τ)[h]‖_op ≤ L_M(λ)‖h‖

   Annexe A : en notant c := 1+λ et en décomposant DM(τ)[h] en ses deux termes
   (celui en ττᵀ et celui en hτᵀ+τhᵀ), on majore chaque terme séparément :
     - terme en hτᵀ+τhᵀ : via `sup_{r≥0} r/(1+cr²) = 1/(2√c)` (AM-GM) ;
     - terme en ττᵀ : via le changement de variable `y=√c·r` qui ramène au calcul
       de `sup_{y≥0} y³/(1+y²)² = 3√3/16` (maximum atteint en `y=√3`).
   On formalise la borne d'opérateur, comme pour `Mmat_mulVec_norm_le`, sous forme
   d'une borne sur l'action de `DM(τ)[h]` sur un vecteur `w` quelconque :
   `‖DM(τ)[h]w‖ ≤ L_M(λ)‖h‖‖w‖`.
   =================================================================== -/

/-- Action de la matrice `hτᵀ+τhᵀ` sur un vecteur quelconque : `(hτᵀ+τhᵀ)z = (τ·z)h + (h·z)τ`.
Analogue de `outer_mulVec` pour la partie « croisée » de `DM(τ)[h]`. -/
lemma outer_sum_mulVec (tau h z : Fin d → ℝ) :
    (Matrix.of (fun i j : Fin d => h i * tau j + tau i * h j)) *ᵥ z
      = (∑ j, tau j * z j) • h + (∑ j, h j * z j) • tau := by
  funext i
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **DM(τ)[h]**, sous forme matricielle assemblée. Coefficient par coefficient, cette matrice
coïncide avec la dérivée directionnelle calculée dans l'Incrément 1 (voir
`hasDerivAt_Mmat_entry_eq_DMmat` ci-dessous). Formule du .tex :
`DM(τ)[h] = (2λ(1+λ)(τ·h)/(1+(1+λ)‖τ‖²)²) ττᵀ - a(τ)(hτᵀ+τhᵀ)`, `a(τ) := λ/(1+(1+λ)‖τ‖²)`. -/
noncomputable def DMmat (lam : ℝ) (tau h : InternalVec d) : Matrix (Fin d) (Fin d) ℝ :=
  (2 * lam * (1 + lam) * (∑ k, tau k * h k) / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2)
      • Matrix.of (fun i j => tau i * tau j)
    - (lam / (1 + (1 + lam) * ‖tau‖ ^ 2)) • Matrix.of (fun i j => h i * tau j + tau i * h j)

/-- Coefficient `(i,j)` de `DMmat lam tau h`, sous forme explicite. -/
lemma DMmat_apply (lam : ℝ) (tau h : InternalVec d) (i j : Fin d) :
    DMmat lam tau h i j
      = (2 * lam * (1 + lam) * (∑ k, tau k * h k) / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2)
          * (tau i * tau j)
        - (lam / (1 + (1 + lam) * ‖tau‖ ^ 2)) * (h i * tau j + tau i * h j) := by
  unfold DMmat
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

/-- Pont avec l'Incrément 1 : `DMmat lam tau h` est bien, coefficient par coefficient, la
dérivée directionnelle `HasDerivAt` de `t ↦ M(τ+th)` en `t=0` calculée précédemment. -/
theorem hasDerivAt_Mmat_entry_eq_DMmat (lam : ℝ) (tau h : InternalVec d) (hlam : 0 ≤ lam)
    (i j : Fin d) :
    HasDerivAt (fun t : ℝ => Mmat lam (tau + t • h) i j) (DMmat lam tau h i j) 0 := by
  rw [DMmat_apply]
  exact hasDerivAt_Mmat_entry lam tau h hlam i j

/-- Action de `DMmat lam tau h` sur un vecteur `w` quelconque, sous forme explicite (obtenue en
réutilisant `outer_mulVec` et `outer_sum_mulVec`, exactement comme `Mmat_mulVec` réutilise
`outer_mulVec`). -/
lemma DMmat_mulVec (lam : ℝ) (tau h w : InternalVec d) :
    (DMmat lam tau h) *ᵥ (⇑w : Fin d → ℝ)
      = (2 * lam * (1 + lam) * (∑ k, tau k * h k) / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2)
          • ((∑ j, tau j * w j) • (⇑tau : Fin d → ℝ))
        - (lam / (1 + (1 + lam) * ‖tau‖ ^ 2))
          • ((∑ j, tau j * w j) • (⇑h : Fin d → ℝ) + (∑ j, h j * w j) • (⇑tau : Fin d → ℝ)) := by
  unfold DMmat
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, outer_mulVec, outer_sum_mulVec]

/-! ### Inégalité de Cauchy-Schwarz discrète (sans passer par l'API `InnerProductSpace`) -/

/-- `|∑ x_k y_k| ≤ ‖x‖‖y‖` (Cauchy-Schwarz), obtenue directement via l'inégalité de
Cauchy-Schwarz discrète `Finset.sum_mul_sq_le_sq_mul_sq` (purement algébrique, sans passer par
l'API `⟪·,·⟫` d'`InnerProductSpace`, pour éviter tout conflit d'instance analogue à celui déjà
rencontré dans l'Incrément 1). -/
lemma abs_sum_mul_le (x y : InternalVec d) :
    |∑ k, x k * y k| ≤ ‖x‖ * ‖y‖ := by
  have hsq : (∑ k, x k * y k) ^ 2
      ≤ (∑ k, (⇑x : Fin d → ℝ) k ^ 2) * (∑ k, (⇑y : Fin d → ℝ) k ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (⇑x : Fin d → ℝ) (⇑y : Fin d → ℝ)
  have hxnorm : ‖x‖ ^ 2 = ∑ k, x k ^ 2 := EuclideanSpace.real_norm_sq_eq x
  have hynorm : ‖y‖ ^ 2 = ∑ k, y k ^ 2 := EuclideanSpace.real_norm_sq_eq y
  have hrhs0 : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  apply abs_le_of_sq_le_sq _ hrhs0
  rw [mul_pow, hxnorm, hynorm]
  exact hsq

/-! ### Les deux bornes réelles élémentaires (Annexe A) -/

/-- AM-GM, forme polynomiale : `2√c·r ≤ 1+c·r²` pour `c>0`, `r≥0`, i.e. le maximum de
`r/(1+cr²)` sur `r≥0` vaut `1/(2√c)`. Utilisée pour majorer le terme `hτᵀ+τhᵀ` de `DM(τ)[h]`. -/
lemma two_sqrt_mul_le_one_add_mul_sq (c r : ℝ) (hc : 0 < c) (_hr : 0 ≤ r) :
    2 * Real.sqrt c * r ≤ 1 + c * r ^ 2 := by
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hexpand : (Real.sqrt c * r - 1) ^ 2 = c * r ^ 2 - 2 * Real.sqrt c * r + 1 := by
    linear_combination r ^ 2 * hsq
  nlinarith [sq_nonneg (Real.sqrt c * r - 1), hexpand]

/-- `16y³ ≤ 3√3(1+y²)²` pour `y≥0`, i.e. le maximum de `y³/(1+y²)²` sur `y≥0` vaut `3√3/16`
(atteint en `y=√3`). Certificat SOS : en posant `s:=√3`,
`9s·(3s(1+y²)²-16y³) = (y-s)²·((9y+s)²+24)`, vérifié via `linear_combination` puis positivité.
Utilisée, après le changement de variable `y=√(1+λ)·‖τ‖`, pour majorer le terme `ττᵀ`
de `DM(τ)[h]`. -/
lemma y_cubed_poly_le (y : ℝ) (hy : 0 ≤ y) :
    16 * y ^ 3 ≤ 3 * Real.sqrt 3 * (1 + y ^ 2) ^ 2 := by
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hident : 9 * Real.sqrt 3 * (3 * Real.sqrt 3 * (1 + y ^ 2) ^ 2 - 16 * y ^ 3)
      = (y - Real.sqrt 3) ^ 2 * ((9 * y + Real.sqrt 3) ^ 2 + 24) := by
    linear_combination
      (-(Real.sqrt 3) ^ 2 - 16 * Real.sqrt 3 * y + 27 * y ^ 4 + 8 * y ^ 2) * hs2
  have hrhs_nonneg : 0 ≤ (y - Real.sqrt 3) ^ 2 * ((9 * y + Real.sqrt 3) ^ 2 + 24) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hE_nonneg : 0 ≤ 3 * Real.sqrt 3 * (1 + y ^ 2) ^ 2 - 16 * y ^ 3 := by
    nlinarith [hident, hrhs_nonneg, mul_pos (by norm_num : (0:ℝ) < 9) hspos]
  linarith [hE_nonneg]

/-- Constante de Lipschitz `L_M(λ)` de `DM(τ)[·]`, uniforme en `τ` : `L_M(λ) = (λ/√(1+λ))(1+3√3/8)`
(Annexe A), obtenue en combinant les deux bornes ci-dessus. -/
noncomputable def L_M (lam : ℝ) : ℝ :=
  (lam / Real.sqrt (1 + lam)) * (1 + 3 * Real.sqrt 3 / 8)

/-- **Borne de l'Incrément 2** : `‖DM(τ)[h]‖_op ≤ L_M(λ)‖h‖`, formalisée comme pour
`Mmat_mulVec_norm_le` par l'action sur un vecteur `w` quelconque. -/
theorem DMmat_mulVec_norm_le (lam : ℝ) (tau h w : InternalVec d) (hlam : 0 ≤ lam) :
    ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (DMmat lam tau h *ᵥ (⇑w : Fin d → ℝ))‖
      ≤ L_M lam * ‖h‖ * ‖w‖ := by
  have h1lam : (0:ℝ) < 1 + lam := by linarith
  set c1 : ℝ := 2 * lam * (1 + lam) * (∑ k, tau k * h k) / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2
    with hc1_def
  set c2 : ℝ := lam / (1 + (1 + lam) * ‖tau‖ ^ 2) with hc2_def
  set V : InternalVec d :=
      c1 • ((∑ j, tau j * w j) • tau)
        - c2 • ((∑ j, tau j * w j) • h + (∑ j, h j * w j) • tau) with hV_def
  -- Étape 1 : `(equiv).symm (DMmat *ᵥ w) = V`, par identification coefficient par coefficient.
  have hVeq : (EuclideanSpace.equiv (Fin d) ℝ).symm (DMmat lam tau h *ᵥ (⇑w : Fin d → ℝ)) = V := by
    have hmv := DMmat_mulVec lam tau h w
    have hcoe : (⇑((EuclideanSpace.equiv (Fin d) ℝ).symm (DMmat lam tau h *ᵥ (⇑w : Fin d → ℝ)))
        : Fin d → ℝ) = DMmat lam tau h *ᵥ (⇑w : Fin d → ℝ) := rfl
    ext i
    rw [hcoe, hmv]
    simp only [hV_def, hc1_def, hc2_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  rw [hVeq]
  -- Étape 2 : majoration triangulaire de `‖V‖` via Cauchy-Schwarz.
  have hCS_tw : |∑ j, tau j * w j| ≤ ‖tau‖ * ‖w‖ := abs_sum_mul_le tau w
  have hCS_hw : |∑ j, h j * w j| ≤ ‖h‖ * ‖w‖ := abs_sum_mul_le h w
  have hCS_th : |∑ k, tau k * h k| ≤ ‖tau‖ * ‖h‖ := abs_sum_mul_le tau h
  have hc2_nonneg : 0 ≤ c2 := by rw [hc2_def]; positivity
  have hVbound : ‖V‖
      ≤ |c1| * (‖tau‖ * ‖w‖ * ‖tau‖) + c2 * (‖tau‖ * ‖w‖ * ‖h‖ + ‖h‖ * ‖w‖ * ‖tau‖) := by
    have hstep1 : ‖V‖
        ≤ ‖c1 • ((∑ j, tau j * w j) • tau)‖
          + ‖c2 • ((∑ j, tau j * w j) • h + (∑ j, h j * w j) • tau)‖ := by
      rw [hV_def]; exact norm_sub_le _ _
    have hstep2 : ‖c1 • ((∑ j, tau j * w j) • tau)‖ = |c1| * (|∑ j, tau j * w j| * ‖tau‖) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hstep3 : ‖c2 • ((∑ j, tau j * w j) • h + (∑ j, h j * w j) • tau)‖
        ≤ c2 * (|∑ j, tau j * w j| * ‖h‖ + |∑ j, h j * w j| * ‖tau‖) := by
      have heq2 : ‖c2 • ((∑ j, tau j * w j) • h + (∑ j, h j * w j) • tau)‖
          = c2 * ‖(∑ j, tau j * w j) • h + (∑ j, h j * w j) • tau‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc2_nonneg]
      rw [heq2]
      apply mul_le_mul_of_nonneg_left _ hc2_nonneg
      calc ‖(∑ j, tau j * w j) • h + (∑ j, h j * w j) • tau‖
          ≤ ‖(∑ j, tau j * w j) • h‖ + ‖(∑ j, h j * w j) • tau‖ := norm_add_le _ _
        _ = |∑ j, tau j * w j| * ‖h‖ + |∑ j, h j * w j| * ‖tau‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hbound1 : |c1| * (|∑ j, tau j * w j| * ‖tau‖) ≤ |c1| * (‖tau‖ * ‖w‖ * ‖tau‖) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg c1)
      exact mul_le_mul_of_nonneg_right hCS_tw (norm_nonneg _)
    have hbound2 : c2 * (|∑ j, tau j * w j| * ‖h‖ + |∑ j, h j * w j| * ‖tau‖)
        ≤ c2 * (‖tau‖ * ‖w‖ * ‖h‖ + ‖h‖ * ‖w‖ * ‖tau‖) := by
      apply mul_le_mul_of_nonneg_left _ hc2_nonneg
      exact add_le_add (mul_le_mul_of_nonneg_right hCS_tw (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hCS_hw (norm_nonneg _))
    calc ‖V‖
        ≤ ‖c1 • ((∑ j, tau j * w j) • tau)‖
            + ‖c2 • ((∑ j, tau j * w j) • h + (∑ j, h j * w j) • tau)‖ := hstep1
      _ ≤ |c1| * (|∑ j, tau j * w j| * ‖tau‖)
            + c2 * (|∑ j, tau j * w j| * ‖h‖ + |∑ j, h j * w j| * ‖tau‖) := by
          rw [hstep2]; exact add_le_add (le_refl _) hstep3
      _ ≤ |c1| * (‖tau‖ * ‖w‖ * ‖tau‖) + c2 * (‖tau‖ * ‖w‖ * ‖h‖ + ‖h‖ * ‖w‖ * ‖tau‖) :=
          add_le_add hbound1 hbound2
  have hVbound3 : ‖V‖ ≤ (|c1| * ‖tau‖ ^ 2) * ‖w‖ + (2 * c2 * ‖tau‖ * ‖h‖) * ‖w‖ := by
    calc ‖V‖ ≤ |c1| * (‖tau‖ * ‖w‖ * ‖tau‖) + c2 * (‖tau‖ * ‖w‖ * ‖h‖ + ‖h‖ * ‖w‖ * ‖tau‖) :=
          hVbound
      _ = (|c1| * ‖tau‖ ^ 2) * ‖w‖ + (2 * c2 * ‖tau‖ * ‖h‖) * ‖w‖ := by ring
  -- Étape 3 : borne sur `|c1|` via Cauchy-Schwarz (`τ·h`).
  have hA_nonneg : 0 ≤ 2 * lam * (1 + lam) := by positivity
  have hc1abs : |c1| ≤ 2 * lam * (1 + lam) * (‖tau‖ * ‖h‖) / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2 := by
    rw [hc1_def, abs_div, abs_of_pos (by positivity : (0:ℝ) < (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_mul, abs_of_nonneg hA_nonneg]
    exact mul_le_mul_of_nonneg_left hCS_th hA_nonneg
  -- Étape 4 : borne sur le terme en `ττᵀ`, via le changement de variable `y=√(1+λ)‖τ‖`.
  have hterm1 : |c1| * ‖tau‖ ^ 2
      ≤ lam * ((3 * Real.sqrt 3 / 8) / Real.sqrt (1 + lam)) * ‖h‖ := by
    have hstep : |c1| * ‖tau‖ ^ 2
        ≤ (2 * lam * (1 + lam) * ‖tau‖ ^ 3 / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2) * ‖h‖ := by
      have hmul := mul_le_mul_of_nonneg_right hc1abs (sq_nonneg ‖tau‖)
      calc |c1| * ‖tau‖ ^ 2
          ≤ (2 * lam * (1 + lam) * (‖tau‖ * ‖h‖) / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2) * ‖tau‖ ^ 2 :=
            hmul
        _ = (2 * lam * (1 + lam) * ‖tau‖ ^ 3 / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2) * ‖h‖ := by ring
    have hcore : 2 * (1 + lam) * ‖tau‖ ^ 3 / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2
        ≤ (3 * Real.sqrt 3 / 8) / Real.sqrt (1 + lam) := by
      have hspos : 0 < Real.sqrt (1 + lam) := Real.sqrt_pos.mpr h1lam
      rw [div_le_div_iff₀ (by positivity) hspos]
      have hs2 : Real.sqrt (1 + lam) ^ 2 = 1 + lam := Real.sq_sqrt h1lam.le
      have hnum_eq : 2 * (1 + lam) * ‖tau‖ ^ 3 * Real.sqrt (1 + lam)
          = 2 * (Real.sqrt (1 + lam) * ‖tau‖) ^ 3 := by
        linear_combination (-2 * ‖tau‖ ^ 3 * Real.sqrt (1 + lam)) * hs2
      have hden_eq : (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2
          = (1 + (Real.sqrt (1 + lam) * ‖tau‖) ^ 2) ^ 2 := by
        linear_combination
          (-‖tau‖ ^ 2 * ((1 + (1 + lam) * ‖tau‖ ^ 2) + (1 + (Real.sqrt (1 + lam) * ‖tau‖) ^ 2)))
            * hs2
      rw [hnum_eq, hden_eq]
      have hcube := y_cubed_poly_le (Real.sqrt (1 + lam) * ‖tau‖)
        (mul_nonneg hspos.le (norm_nonneg _))
      linarith [hcube]
    calc |c1| * ‖tau‖ ^ 2
        ≤ (2 * lam * (1 + lam) * ‖tau‖ ^ 3 / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2) * ‖h‖ := hstep
      _ = lam * (2 * (1 + lam) * ‖tau‖ ^ 3 / (1 + (1 + lam) * ‖tau‖ ^ 2) ^ 2) * ‖h‖ := by ring
      _ ≤ lam * ((3 * Real.sqrt 3 / 8) / Real.sqrt (1 + lam)) * ‖h‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hcore hlam
  -- Étape 5 : borne sur le terme en `hτᵀ+τhᵀ` (AM-GM).
  have hterm2 : 2 * c2 * ‖tau‖ ≤ lam / Real.sqrt (1 + lam) := by
    have hspos : 0 < Real.sqrt (1 + lam) := Real.sqrt_pos.mpr h1lam
    have hLHS_eq : 2 * c2 * ‖tau‖ = (2 * lam * ‖tau‖) / (1 + (1 + lam) * ‖tau‖ ^ 2) := by
      rw [hc2_def]; ring
    rw [hLHS_eq, div_le_div_iff₀ (by positivity) hspos]
    have hpoly := two_sqrt_mul_le_one_add_mul_sq (1 + lam) ‖tau‖ h1lam (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hpoly hlam]
  -- Étape 6 : assemblage final.
  calc ‖V‖
      ≤ (|c1| * ‖tau‖ ^ 2) * ‖w‖ + (2 * c2 * ‖tau‖ * ‖h‖) * ‖w‖ := hVbound3
    _ ≤ (lam * ((3 * Real.sqrt 3 / 8) / Real.sqrt (1 + lam)) * ‖h‖) * ‖w‖
          + ((lam / Real.sqrt (1 + lam)) * ‖h‖) * ‖w‖ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hterm1 (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hterm2 (norm_nonneg _)) (norm_nonneg _)
    _ = L_M lam * ‖h‖ * ‖w‖ := by unfold L_M; ring


/- ===================================================================
   Régularité et dérivée de M — Incrément 3 : M(τ) est L_M(λ)-lipschitzienne

   Annexe A : « Cette borne [sur DM(τ)[h]] est conservative, mais elle montre que M est
   globalement lipschitzienne. » On formalise cet énoncé via le théorème des accroissements
   finis (forme vectorielle `norm_image_sub_le_of_norm_deriv_right_le_segment`), appliqué le
   long du segment t ↦ σ+t(τ-σ), t∈[0,1], en réutilisant en chaque point du segment la borne
   uniforme de l'Incrément 2 (`DMmat_mulVec_norm_le`).
   =================================================================== -/

/-- Généralisation de `hasDerivAt_Mmat_entry_eq_DMmat` (Incréments 1-2, énoncée en `t=0`) à un
point de base `t=t₀` quelconque, par un simple changement de variable (translation) le long de
la droite `t ↦ σ+th` : si `s ↦ M(τ₀+sh) ij` a pour dérivée `DM(τ₀)[h] ij` en `s=0` pour
`τ₀:=σ+t₀h` (fait déjà établi), alors `t ↦ M(σ+th) ij` a pour dérivée `DM(σ+t₀h)[h] ij` en
`t=t₀`, puisque `σ+th = τ₀+(t-t₀)h`. -/
lemma hasDerivAt_Mmat_entry_general (lam : ℝ) (sigma h0 : InternalVec d) (hlam : 0 ≤ lam)
    (i j : Fin d) (t0 : ℝ) :
    HasDerivAt (fun t : ℝ => Mmat lam (sigma + t • h0) i j)
      (DMmat lam (sigma + t0 • h0) h0 i j) t0 := by
  have hbase := hasDerivAt_Mmat_entry_eq_DMmat lam (sigma + t0 • h0) h0 hlam i j
  have hbase' : HasDerivAt (fun s : ℝ => Mmat lam ((sigma + t0 • h0) + s • h0) i j)
      (DMmat lam (sigma + t0 • h0) h0 i j) (t0 - t0) := by
    rw [sub_self]; exact hbase
  have hshift := hbase'.comp_sub_const t0 t0
  have heqfun : (fun x : ℝ => Mmat lam ((sigma + t0 • h0) + (x - t0) • h0) i j)
      = fun t : ℝ => Mmat lam (sigma + t • h0) i j := by
    funext x
    have hscalar : t0 + (x - t0) = x := by ring
    rw [add_assoc, ← add_smul, hscalar]
  rw [heqfun] at hshift
  exact hshift

/-- Dérivée d'une coordonnée de `t ↦ M(σ+th)y`, en un point `t=t₀` quelconque. -/
lemma hasDerivAt_Mmat_mulVec_apply (lam : ℝ) (sigma h0 y : InternalVec d) (hlam : 0 ≤ lam)
    (t0 : ℝ) (i : Fin d) :
    HasDerivAt (fun t : ℝ => (Mmat lam (sigma + t • h0) *ᵥ (⇑y : Fin d → ℝ)) i)
      ((DMmat lam (sigma + t0 • h0) h0 *ᵥ (⇑y : Fin d → ℝ)) i) t0 := by
  show HasDerivAt (fun t : ℝ => ∑ j, Mmat lam (sigma + t • h0) i j * y j)
    (∑ j, DMmat lam (sigma + t0 • h0) h0 i j * y j) t0
  exact HasDerivAt.fun_sum fun j _ =>
    (hasDerivAt_Mmat_entry_general lam sigma h0 hlam i j t0).mul_const (y j)

/-- Dérivée, à valeurs dans `Fin d → ℝ` (pas encore ré-identifiée à `InternalVec d`), de
`t ↦ M(σ+th)y`, obtenue en assemblant `hasDerivAt_Mmat_mulVec_apply` coordonnée par coordonnée
via `hasDerivAt_pi`. -/
lemma hasDerivAt_Mmat_mulVec_raw (lam : ℝ) (sigma h0 y : InternalVec d) (hlam : 0 ≤ lam)
    (t0 : ℝ) :
    HasDerivAt (fun t : ℝ => (Mmat lam (sigma + t • h0) *ᵥ (⇑y : Fin d → ℝ) : Fin d → ℝ))
      (DMmat lam (sigma + t0 • h0) h0 *ᵥ (⇑y : Fin d → ℝ)) t0 :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_Mmat_mulVec_apply lam sigma h0 y hlam t0 i

/-- Dérivée, à valeurs dans `InternalVec d` (norme euclidienne), de `t ↦ M(σ+th)y`, obtenue en
composant `hasDerivAt_Mmat_mulVec_raw` avec l'application linéaire continue
`(EuclideanSpace.equiv (Fin d) ℝ).symm` (dont la propre dérivée, en tout point, est elle-même). -/
lemma hasDerivAt_Mmat_mulVec_equiv (lam : ℝ) (sigma h0 y : InternalVec d) (hlam : 0 ≤ lam)
    (t0 : ℝ) :
    HasDerivAt
      (fun t : ℝ => (EuclideanSpace.equiv (Fin d) ℝ).symm
        (Mmat lam (sigma + t • h0) *ᵥ (⇑y : Fin d → ℝ)))
      ((EuclideanSpace.equiv (Fin d) ℝ).symm
        (DMmat lam (sigma + t0 • h0) h0 *ᵥ (⇑y : Fin d → ℝ))) t0 :=
  ((EuclideanSpace.equiv (Fin d) ℝ).symm.hasFDerivAt).comp_hasDerivAt t0
    (hasDerivAt_Mmat_mulVec_raw lam sigma h0 y hlam t0)

/-- **`M` est globalement `L_M(λ)`-lipschitzienne** (Annexe A : « elle montre que M est
globalement lipschitzienne »), sous la forme de son action sur un vecteur `y` quelconque —
exactement comme pour `Mmat_mulVec_norm_le` et `DMmat_mulVec_norm_le`. Preuve par le théorème
des accroissements finis le long du segment `t ↦ σ+t(τ-σ)`, `t∈[0,1]`, en réutilisant en chaque
point du segment la borne uniforme de l'Incrément 2 (`DMmat_mulVec_norm_le`). -/
theorem Mmat_mulVec_sub_norm_le (lam : ℝ) (tau sigma y : InternalVec d) (hlam : 0 ≤ lam) :
    ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (Mmat lam tau *ᵥ (⇑y : Fin d → ℝ))
        - (EuclideanSpace.equiv (Fin d) ℝ).symm (Mmat lam sigma *ᵥ (⇑y : Fin d → ℝ))‖
      ≤ L_M lam * ‖tau - sigma‖ * ‖y‖ := by
  set h0 : InternalVec d := tau - sigma with hh0_def
  set f : ℝ → InternalVec d := fun t =>
    (EuclideanSpace.equiv (Fin d) ℝ).symm (Mmat lam (sigma + t • h0) *ᵥ (⇑y : Fin d → ℝ))
    with hf_def
  have hderiv : ∀ t : ℝ, HasDerivAt f
      ((EuclideanSpace.equiv (Fin d) ℝ).symm (DMmat lam (sigma + t • h0) h0 *ᵥ (⇑y : Fin d → ℝ)))
      t := by
    intro t
    rw [hf_def]
    exact hasDerivAt_Mmat_mulVec_equiv lam sigma h0 y hlam t
  have hbound : ∀ t : ℝ,
      ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (DMmat lam (sigma + t • h0) h0 *ᵥ (⇑y : Fin d → ℝ))‖
        ≤ L_M lam * ‖h0‖ * ‖y‖ :=
    fun t => DMmat_mulVec_norm_le lam (sigma + t • h0) h0 y hlam
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    fun t _ => (hderiv t).continuousAt.continuousWithinAt
  have hf' : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt f
      ((EuclideanSpace.equiv (Fin d) ℝ).symm (DMmat lam (sigma + t • h0) h0 *ᵥ (⇑y : Fin d → ℝ)))
      (Set.Ici t) t :=
    fun t _ => (hderiv t).hasDerivWithinAt
  have hMVT := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hf'
    (fun t _ => hbound t) 1 (Set.mem_Icc.mpr ⟨zero_le_one, le_refl 1⟩)
  have hf1 : f 1 = (EuclideanSpace.equiv (Fin d) ℝ).symm (Mmat lam tau *ᵥ (⇑y : Fin d → ℝ)) := by
    have harg : sigma + (1 : ℝ) • h0 = tau := by
      rw [hh0_def, one_smul]; abel
    simp only [hf_def, harg]
  have hf0 : f 0 = (EuclideanSpace.equiv (Fin d) ℝ).symm (Mmat lam sigma *ᵥ (⇑y : Fin d → ℝ)) := by
    have harg : sigma + (0 : ℝ) • h0 = sigma := by
      rw [zero_smul, add_zero]
    simp only [hf_def, harg]
  rw [hf1, hf0] at hMVT
  have hval : L_M lam * ‖h0‖ * ‖y‖ * (1 - 0) = L_M lam * ‖h0‖ * ‖y‖ := by ring
  rw [hval] at hMVT
  exact hMVT

/-- **Corollaire (constante `μ`)** : Annexe A, juste après la borne globale sur `DM` — « Comme
`‖τ̇_i‖₂≤α√d+βτ̄`, elle donne aussi `‖Ṁ(τ_i)‖_op≤L_M(λ)(α√d+βτ̄)` » (c'est la constante notée `μ`
dans l'annexe consacrée à l'énergie). Version algébrique directe, fidèle à la substitution que
fait le .tex à cet endroit : corollaire immédiat de `DMmat_mulVec_norm_le` (Incrément 2) par
substitution de `h` et monotonie, SANS invoquer une trajectoire `τ(t)` réelle ni l'EDO de `τ̇`
(`IWS/Core/Relational.lean`) — cette dernière étape (relier `Ṁ(τ_i)` à la vraie dérivée en temps
le long de l'EDO) est laissée aux sections ultérieures, qui en auront besoin explicitement. -/
theorem DMmat_mulVec_norm_le_of_le (lam alpha beta taubar : ℝ) (tau h y : InternalVec d)
    (hlam : 0 ≤ lam) (_halpha : 0 ≤ alpha) (_hbeta : 0 ≤ beta) (_htaubar : 0 ≤ taubar)
    (hh : ‖h‖ ≤ alpha * Real.sqrt d + beta * taubar) :
    ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (DMmat lam tau h *ᵥ (⇑y : Fin d → ℝ))‖
      ≤ L_M lam * (alpha * Real.sqrt d + beta * taubar) * ‖y‖ := by
  have hbase := DMmat_mulVec_norm_le lam tau h y hlam
  have hLM : 0 ≤ L_M lam := by
    have h1 : 0 ≤ Real.sqrt (1 + lam) := Real.sqrt_nonneg _
    have h3 : 0 ≤ lam / Real.sqrt (1 + lam) := div_nonneg hlam h1
    have h2 : (0:ℝ) ≤ 1 + 3 * Real.sqrt 3 / 8 := by positivity
    show 0 ≤ (lam / Real.sqrt (1 + lam)) * (1 + 3 * Real.sqrt 3 / 8)
    exact mul_nonneg h3 h2
  have hy : 0 ≤ ‖y‖ := norm_nonneg _
  calc ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (DMmat lam tau h *ᵥ (⇑y : Fin d → ℝ))‖
      ≤ L_M lam * ‖h‖ * ‖y‖ := hbase
    _ ≤ L_M lam * (alpha * Real.sqrt d + beta * taubar) * ‖y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hLM) hy

/- ===================================================================
   Régularité de la friction (Annexe A, §annexe-existence-friction)

   La friction Γ(τ)=γ₀+γ₁‖τ‖₂ est globalement lipschitzienne, par l'inégalité triangulaire
   inverse |‖τ‖₂-‖σ‖₂| ≤ ‖τ-σ‖₂ (`abs_norm_sub_norm_le`). Le .tex note aussi que Γ n'est pas
   différentiable en τ=0 lorsque γ₁>0, mais précise explicitement que la différentiabilité n'est
   pas nécessaire à l'existence et à l'unicité des solutions — cette remarque négative n'est donc
   pas formalisée : rien en aval ne s'appuie dessus.
   =================================================================== -/

/-- La friction `Γ(τ)=γ₀+γ₁‖τ‖₂` (Annexe A, §annexe-existence-friction). -/
noncomputable def Gamma (gamma0 gamma1 : ℝ) (tau : InternalVec d) : ℝ :=
  gamma0 + gamma1 * ‖tau‖

/-- **`Γ` est globalement lipschitzienne** : `|Γ(τ)-Γ(σ)| ≤ γ₁‖τ-σ‖₂`, par l'inégalité
triangulaire inverse sur la norme euclidienne. -/
theorem abs_Gamma_sub_le (gamma0 gamma1 : ℝ) (tau sigma : InternalVec d)
    (hgamma1 : 0 ≤ gamma1) :
    |Gamma gamma0 gamma1 tau - Gamma gamma0 gamma1 sigma| ≤ gamma1 * ‖tau - sigma‖ := by
  have heq : Gamma gamma0 gamma1 tau - Gamma gamma0 gamma1 sigma
      = gamma1 * (‖tau‖ - ‖sigma‖) := by
    show (gamma0 + gamma1 * ‖tau‖) - (gamma0 + gamma1 * ‖sigma‖) = gamma1 * (‖tau‖ - ‖sigma‖)
    ring
  rw [heq, abs_mul, abs_of_nonneg hgamma1]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le tau sigma) hgamma1

/-! ## Continuité globale (brique pour la théorie de Carathéodory, §annexe-existence-locale)

Les bornes de type Lipschitz ci-dessus (`abs_Gamma_sub_le`, et celles de
`IWS/Core/VectorField.lean` pour `Mmat_apply`) ne sont valables que sur des boules (la
« constante » y croît avec le rayon) : c'est précisément pourquoi l'existence-unicité de la
trajectoire est *locale* (§annexe-existence-locale du .tex), pas globale. La CONTINUITÉ, en
revanche, est globale — `Gamma`, `Mmat`, `Mmat_apply` sont des compositions de fonctions
continues sur tout l'espace (le dénominateur de `Mmat` ne s'annule jamais pour `λ≥0`). C'est
cette continuité globale qu'exploite `IsCaratheodory.comp_continuous`
(`IWS/Vendor/Caratheodory.lean`) pour la mesurabilité en `t` de `t↦f(t,γ(t))`. -/

/-- `Γ` est continue en `τ` (composition affine de la norme, continue). -/
theorem continuous_Gamma (gamma0 gamma1 : ℝ) :
    Continuous (fun tau : InternalVec d => Gamma gamma0 gamma1 tau) := by
  show Continuous (fun tau : InternalVec d => gamma0 + gamma1 * ‖tau‖)
  exact continuous_const.add (continuous_const.mul continuous_norm)

/-- `M(τ)` est continue en `τ`, pour `λ≥0` fixé : le dénominateur `1+(1+λ)‖τ‖²` ne s'annule
jamais (il est `≥1`). -/
theorem continuous_Mmat (lam : ℝ) (hlam : 0 ≤ lam) :
    Continuous (fun tau : InternalVec d => Mmat lam tau) := by
  have hdenom_pos : ∀ tau : InternalVec d, (0 : ℝ) < 1 + (1 + lam) * ‖tau‖ ^ 2 := by
    intro tau
    have h1 : (0 : ℝ) ≤ (1 + lam) * ‖tau‖ ^ 2 := by positivity
    linarith
  have hdenom_ne : ∀ tau : InternalVec d, (1 + (1 + lam) * ‖tau‖ ^ 2 : ℝ) ≠ 0 :=
    fun tau => (hdenom_pos tau).ne'
  have hdenom_cont : Continuous (fun tau : InternalVec d => (1 : ℝ) + (1 + lam) * ‖tau‖ ^ 2) :=
    continuous_const.add (continuous_const.mul (continuous_norm.pow 2))
  have hfrac_cont : Continuous (fun tau : InternalVec d => lam / (1 + (1 + lam) * ‖tau‖ ^ 2)) :=
    continuous_const.div hdenom_cont hdenom_ne
  have hmat_cont : Continuous (fun tau : InternalVec d => Matrix.of (fun i j => tau i * tau j)) :=
    continuous_matrixOf.mpr
      (continuous_pi fun i => continuous_pi fun j =>
        (PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin d => ℝ) i).mul
          (PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin d => ℝ) j))
  show Continuous (fun tau : InternalVec d =>
    1 - (lam / (1 + (1 + lam) * ‖tau‖ ^ 2)) • Matrix.of (fun i j => tau i * tau j))
  exact continuous_const.sub (hfrac_cont.smul hmat_cont)

/-- `M(τ)·y` est continue conjointement en `(τ,y)`, pour `λ≥0` fixé. -/
theorem continuous_Mmat_apply (lam : ℝ) (hlam : 0 ≤ lam) :
    Continuous (fun p : InternalVec d × InternalVec d => Mmat_apply lam p.1 p.2) := by
  have hA : Continuous (fun p : InternalVec d × InternalVec d => Mmat lam p.1) :=
    (continuous_Mmat lam hlam).comp continuous_fst
  have hB : Continuous (fun p : InternalVec d × InternalVec d => (⇑p.2 : Fin d → ℝ)) :=
    continuous_pi fun i =>
      (PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin d => ℝ) i).comp continuous_snd
  have hmulVec : Continuous
      (fun p : InternalVec d × InternalVec d => Mmat lam p.1 *ᵥ (⇑p.2 : Fin d → ℝ)) :=
    Continuous.matrix_mulVec hA hB
  show Continuous (fun p : InternalVec d × InternalVec d =>
    (EuclideanSpace.equiv (Fin d) ℝ).symm (Mmat lam p.1 *ᵥ (⇑p.2 : Fin d → ℝ)))
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hmulVec

end IWS
