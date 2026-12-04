import IWS.AnnexJ.Relative
import IWS.Analysis.RelativeFrontier
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Annexe J, HK3b : pli cellulaire, correction CN-J4, condition différentielle suffisante

Référence : `Volume_I/Annexes/IWS_ANNEXE_J.tex` au tag `iws-notations-v1.0`,
`annexe-J-reponse-cellule` (observable pré-binaire `g_C`) et `prop:J-pli-couture` (1) et
hypothèse (4). Corrections : CN-J4, CD-J2, PD-J2 (`docs/HIJK/HK0_propositions.md`).

## Contenu

* **Lecture au signe** déclarée : `SignReading Ω C g` (`Ω̂(q) = 1 ⟺ g(q) > 0` sur `C`).
* **Résultat fondamental, raccord avec la frontière observable** : sur l'intérieur relatif
  `int_{D_r} C`, la trace de `Σ` est `{g = 0} ∩ adh{g > 0}`, adhérence relative à l'intérieur
  (`respFront_interior_eq`, via `frontier_interior_cell` (HK3a) et `frontier_pos_eq` (HK1a)).
* **CN-J4, condition minimale nécessaire et suffisante** : la trace de `Σ` est le niveau zéro si
  et seulement si tout zéro est adhérent à la région positive (`respFront_interior_eq_zero_iff`).
  L'accessibilité des deux signes stricts n'est pas exigée.
* **Condition différentielle suffisante, non nécessaire** : si le domaine contient un voisinage
  ambiant du zéro, que `g` est **différentiable au seul point** et que sa différentielle est non
  nulle, le zéro est adhérent à la région positive (`mem_closure_pos_of_hasFDerivAt`). Aucune
  hypothèse `C¹` sur un voisinage. Corollaires : `frontier_pos_eq_zero_of_hasFDerivAt`,
  `respFront_interior_eq_zero_of_hasFDerivAt`.
* **Contre-exemple du demi-plan** (`halfplane`) : différentielle ambiante non nulle partout, mais
  `Σ ∩ C = ∅ ≠ {g = 0} ∩ C` ; le domaine ne contient aucun voisinage ambiant du zéro.
* **CD-J2, portée de l'absence de plateau** : l'accessibilité de la région positive entraîne
  l'absence de plateau (`no_plateau_of_accessible`) ; la réciproque est fausse
  (`IWS.Analysis.neg_sq_frontier_pos`, HK1a).

Le théorème des fonctions implicites et l'hypersurface locale ne sont pas formalisés (PR-J3).
-/

namespace IWS.AnnexJ

open Set Filter Topology IWS.Analysis

section Sign

variable {X : Type*} [TopologicalSpace X]

/-- **Lecture au signe** (`annexe-J-reponse-cellule`), hypothèse déclarée sur `C` :
`Ω̂(q) = 1 ⟺ g_C(q) > 0`. -/
def SignReading (Ω : X → Bool) (C : Set X) (g : X → ℝ) : Prop :=
  ∀ q ∈ C, Ω q = true ↔ 0 < g q

/-- **Pli cellulaire, résultat fondamental.** Sous la lecture au signe sur `C` et la continuité de
`g` sur `int_{D_r} C`, la trace de `Σ` sur l'intérieur relatif est
`{g = 0} ∩ adh_{int C}{g > 0}`. -/
theorem respFront_interior_eq {Ω : X → Bool} {C : Set X} {g : X → ℝ} (hs : SignReading Ω C g)
    (hg : ContinuousOn g (interior C)) :
    ((↑) ⁻¹' respFront Ω : Set (interior C)) =
      {q : interior C | g q = 0} ∩ closure {q : interior C | 0 < g q} := by
  have hpre : ((↑) ⁻¹' (Ω ⁻¹' {true}) : Set (interior C)) = {q : interior C | 0 < g q} := by
    ext q
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    exact hs q (interior_subset q.2)
  rw [← frontier_interior_cell, hpre]
  exact frontier_pos_eq (g := fun q : interior C => g q) hg.domRestrict

/-- **CN-J4, condition minimale nécessaire et suffisante.** La trace de `Σ` sur l'intérieur relatif
est le niveau zéro si et seulement si tout zéro est adhérent, dans l'intérieur relatif, à la région
positive. -/
theorem respFront_interior_eq_zero_iff {Ω : X → Bool} {C : Set X} {g : X → ℝ}
    (hs : SignReading Ω C g) (hg : ContinuousOn g (interior C)) :
    ((↑) ⁻¹' respFront Ω : Set (interior C)) = {q : interior C | g q = 0} ↔
      ∀ q : interior C, g q = 0 → q ∈ closure {q : interior C | 0 < g q} := by
  rw [respFront_interior_eq hs hg, inter_eq_left]
  rfl

end Sign

/-- **CD-J2, portée de l'absence de plateau.** Si tout zéro de `g` est adhérent à `{g > 0}`, `g`
ne s'annule identiquement sur aucun ouvert non vide. La réciproque est fausse
(`IWS.Analysis.neg_sq_frontier_pos` : `g = −x²`). -/
theorem no_plateau_of_accessible {Y : Type*} [TopologicalSpace Y] {g : Y → ℝ}
    (h : ∀ z, g z = 0 → z ∈ closure {x | 0 < g x}) :
    ∀ U : Set Y, IsOpen U → U.Nonempty → ∃ x ∈ U, g x ≠ 0 := by
  rintro U hU ⟨x, hx⟩
  by_cases h0 : g x = 0
  · obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 (h x h0) U hU hx
    exact ⟨y, hyU, (show 0 < g y from hy).ne'⟩
  · exact ⟨x, hx, h0⟩

section Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Condition différentielle suffisante (CN-J4 (4)).** Si `S` contient un voisinage ambiant de
`z`, `g z = 0`, `g` est différentiable **au point** `z` de différentielle non nulle, alors `z` est
adhérent à `{g > 0} ∩ S`. Aucune régularité sur un voisinage. -/
theorem mem_closure_pos_of_hasFDerivAt {S : Set E} {g : E → ℝ} {g' : E →L[ℝ] ℝ} {z : E}
    (hS : S ∈ 𝓝 z) (hz : g z = 0) (hg : HasFDerivAt g g' z) (hg' : g' ≠ 0) :
    z ∈ closure ({x | 0 < g x} ∩ S) := by
  obtain ⟨v, hv⟩ : ∃ v, 0 < g' v := by
    by_contra hcon
    push Not at hcon
    apply hg'
    ext w
    have h1 := hcon w
    have h2 := hcon (-w)
    rw [map_neg] at h2
    simp only [zero_apply]
    linarith
  have hlin : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id' (x := (0 : ℝ))).smul_const v
    simpa using h1.const_add z
  have hg0 : HasFDerivAt g g' ((fun t : ℝ => z + t • v) 0) := by
    simp only [zero_smul, add_zero]
    exact hg
  have hline : HasDerivAt (g ∘ fun t : ℝ => z + t • v) (g' v) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) hg0 hlin
  have hev := hline.tendsto_slope_zero_right.eventually (lt_mem_nhds hv)
  have hpath : Tendsto (fun t : ℝ => z + t • v) (𝓝[>] 0) (𝓝 z) := by
    have hcont : Continuous (fun t : ℝ => z + t • v) := by fun_prop
    exact (hcont.tendsto' 0 z (by simp)).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto hpath
  filter_upwards [hev, self_mem_nhdsWithin, hpath.eventually hS] with t ht htpos htS
  refine ⟨?_, htS⟩
  have htpos' : (0 : ℝ) < t := htpos
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, hz, sub_zero,
    smul_eq_mul] at ht
  show 0 < g (z + t • v)
  by_contra hneg
  push Not at hneg
  have := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 htpos'.le) hneg
  linarith

/-- Forme relative : pour `z ∈ S`, adhérence dans le sous-espace `S`. -/
theorem mem_closure_pos_subtype_of_hasFDerivAt {S : Set E} {g : E → ℝ} {g' : E →L[ℝ] ℝ} {z : E}
    (hzS : z ∈ S) (hS : S ∈ 𝓝 z) (hz : g z = 0) (hg : HasFDerivAt g g' z) (hg' : g' ≠ 0) :
    (⟨z, hzS⟩ : S) ∈ closure {q : S | 0 < g q} := by
  rw [closure_subtype]
  have himg : ((↑) : S → E) '' {q : S | 0 < g q} = {x | 0 < g x} ∩ S := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq, q.2⟩
    · rintro ⟨hx, hxS⟩
      exact ⟨⟨x, hxS⟩, hx, rfl⟩
  rw [himg]
  exact mem_closure_pos_of_hasFDerivAt hS hz hg hg'

/-- **Corollaire, égalité avec le niveau zéro.** Si `g` est continue sur `S` et si, en chaque zéro,
`S` est un voisinage ambiant et `g` est différentiable de différentielle non nulle, alors
`∂_S{g > 0} = {g = 0}`. Condition suffisante, non nécessaire (`g = x²` vérifie l'égalité,
`IWS.Analysis.sq_zero_accessible_not_twoSided`, avec différentielle nulle en `0`). -/
theorem frontier_pos_eq_zero_of_hasFDerivAt {S : Set E} {g : E → ℝ} (hg : ContinuousOn g S)
    (h : ∀ z ∈ S, g z = 0 → S ∈ 𝓝 z ∧ ∃ g' : E →L[ℝ] ℝ, HasFDerivAt g g' z ∧ g' ≠ 0) :
    frontier {q : S | 0 < g q} = {q : S | g q = 0} :=
  (frontier_pos_eq_zero_iff (g := fun q : S => g q) hg.domRestrict).2 fun q hq => by
    obtain ⟨hS, g', hd, hne⟩ := h q q.2 hq
    exact mem_closure_pos_subtype_of_hasFDerivAt q.2 hS hq hd hne

omit [NormedSpace ℝ E] in
/-- Si le domaine réalisable `D_r` est un voisinage ambiant de `z` et `z` est dans un ouvert `U`
de `D_r`, l'image de `U` est un voisinage ambiant de `z`. -/
theorem image_val_mem_nhds {Dr : Set E} {U : Set Dr} (hU : IsOpen U) {z : Dr} (hz : z ∈ U)
    (hDr : Dr ∈ 𝓝 (z : E)) : ((↑) '' U : Set E) ∈ 𝓝 (z : E) := by
  obtain ⟨O, hO, hpre⟩ := isOpen_induced_iff.1 hU
  have hzO : (z : E) ∈ O := by
    have : z ∈ ((↑) : Dr → E) ⁻¹' O := by rw [hpre]; exact hz
    exact this
  refine Filter.mem_of_superset (inter_mem (hO.mem_nhds hzO) hDr) ?_
  rintro x ⟨hxO, hxD⟩
  refine ⟨⟨x, hxD⟩, ?_, rfl⟩
  rw [← hpre]
  exact hxO

/-- **CN-J4 (4) sur une cellule.** `D_r ⊆ E`, lecture au signe par `g ∘ ↑` sur `C`, `g`
continue sur l'intérieur relatif. Si, en chaque zéro de l'intérieur relatif, **`D_r` contient un
voisinage ambiant** et `g` est différentiable au point de différentielle non nulle, la trace de `Σ`
sur `int_{D_r} C` est exactement le niveau zéro. -/
theorem respFront_interior_eq_zero_of_hasFDerivAt {Dr : Set E} {Ω : Dr → Bool} {C : Set Dr}
    {g : E → ℝ} (hs : SignReading Ω C (g ∘ (↑))) (hg : ContinuousOn (g ∘ (↑)) (interior C))
    (h : ∀ q : interior C, g (q : Dr) = 0 →
      Dr ∈ 𝓝 ((q : Dr) : E) ∧ ∃ g' : E →L[ℝ] ℝ, HasFDerivAt g g' ((q : Dr) : E) ∧ g' ≠ 0) :
    ((↑) ⁻¹' respFront Ω : Set (interior C)) = {q : interior C | g (q : Dr) = 0} := by
  show _ = {q : interior C | (g ∘ (↑)) (q : Dr) = 0}
  rw [respFront_interior_eq_zero_iff hs hg]
  intro q hq
  obtain ⟨hDr, g', hd, hne⟩ := h q hq
  have hU := image_val_mem_nhds isOpen_interior q.2 hDr
  rw [closure_subtype, closure_subtype, image_image]
  have himg : (fun x : interior C => ((x : Dr) : E)) ''
      {q : interior C | 0 < (g ∘ Subtype.val) (q : Dr)} =
      {x | 0 < g x} ∩ ((↑) '' interior C) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp, ⟨p, p.2, rfl⟩⟩
    · rintro ⟨hx, ⟨p, hp, rfl⟩⟩
      exact ⟨⟨p, hp⟩, hx, rfl⟩
  rw [himg]
  exact mem_closure_pos_of_hasFDerivAt hU hq hd hne

end Differential

/-! ## Contre-exemple du demi-plan (CN-J4) -/

section Halfplane

/-- `D_r = {y ≤ 0} ⊆ ℝ²`. -/
def Hp : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Iic 0

/-- Signature constante. -/
def κHp : Hp → Unit := fun _ => ()

/-- Lecture au signe de `g = y`. -/
noncomputable def ΩHp : Hp → Bool := fun q => decide (0 < (q : ℝ × ℝ).2)

/-- Le point `(0, 0)` de `D_r`. -/
def oHp : Hp := ⟨(0, 0), by simp [Hp]⟩

/-- **CN-J4, contre-exemple du demi-plan.** `C = D_r = {y ≤ 0}` est une cellule (connexe, de
signature constante) ; la lecture est au signe de `g = y` ; `g` a une différentielle ambiante
non nulle en tout point ; pourtant `Σ = ∅`, alors que le niveau zéro `{y = 0}` rencontre `C`.
Le domaine n'est pas un voisinage ambiant de `(0, 0)`. -/
theorem halfplane :
    IsCellOf κHp () univ ∧ SignReading ΩHp univ (fun q => (q : ℝ × ℝ).2) ∧
      (∀ z : ℝ × ℝ, HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z) ∧
      ContinuousLinearMap.snd ℝ ℝ ℝ ≠ 0 ∧
      respFront ΩHp = ∅ ∧ (oHp : ℝ × ℝ).2 = 0 ∧ Hp ∉ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
  have hsig : sigOpen κHp () = univ := by simp [sigOpen, κHp]
  have hconn : PreconnectedSpace Hp :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_univ.prod isPreconnected_Iic)
  refine ⟨⟨oHp, by rw [hsig]; exact mem_univ _, by
      rw [hsig, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]⟩,
    fun q _ => by simp [ΩHp], fun z => hasFDerivAt_snd, fun h => ?_, ?_, rfl, fun h => ?_⟩
  · have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L ((0 : ℝ), (1 : ℝ))) h
    simp at this
  · have : ΩHp ⁻¹' {true} = ∅ := by
      ext ⟨q, hq⟩
      simp only [Hp, mem_prod, mem_univ, mem_Iic, true_and] at hq
      simp [ΩHp, not_lt.2 hq]
    rw [respFront, this, frontier_empty]
  · have hc : Tendsto (fun s : ℝ => ((0 : ℝ), s)) (𝓝[>] 0) (𝓝 ((0 : ℝ), (0 : ℝ))) :=
      ((continuous_const.prodMk continuous_id).tendsto' 0 _ rfl).mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hpos⟩ := ((hc.eventually h).and self_mem_nhdsWithin).exists
    have hpos' : (0 : ℝ) < s := hpos
    simp only [mem_univ, mem_Iic, true_and] at hs
    linarith

end Halfplane

end IWS.AnnexJ
