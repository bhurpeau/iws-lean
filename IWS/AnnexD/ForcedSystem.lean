import IWS.AnnexC.ScalarSystem
import IWS.Analysis.ODEUniqueness

/-!
# Annexe D, D0 : le système réduit forcé

Annexe D, § « Système réduit forcé ». Le système source `A` est fixé sur son puits positif, et
sa projection sur le système receveur `B` vaut `w = tanh(x_A) > 0`. Sur la diagonale interne de
`B` (`r = √2 |θ|`), la dynamique forcée est

  `ẋ = v`,  `v̇ = -Γ(r) v - m(r) x + ζ tanh x`,  `θ̇ = α tanh x + g w - β θ`.

C'est **exactement** le système scalaire `field` de l'Annexe C avec `c = √2` et l'écriture
constante `u = g w` dans la trace (`forcedParams`). On réutilise donc `ScalarParams` et `field`
sans redéfinir le champ.

**Modélisation.** Le forçage de l'Annexe D agit sur la **trace**. L'entrée `uᵢ(t)` de
l'Annexe A agit sur la **vitesse**. Le système forcé n'est donc pas une spécialisation du réseau
de l'Annexe A, et aucun raccord réseau → système forcé n'est formalisé : comme le manuscrit, on
travaille au niveau du système réduit.

## Résultats

* `locallyLipschitz_field` : `field` est localement lipschitzien (pour `λ ≥ 0`), y compris en
  `ϑ = 0` où il n'est pas différentiable. On écrit `field = Φ ∘ (z ↦ (z, |ϑ|))` avec `Φ` lisse.
* `eqOn_of_isTrajectoryOn_field` : unicité des trajectoires sur un segment.
-/

open Real Set

namespace IWS.AnnexD

open IWS.AnnexC

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Les paramètres du système forcé : `c = √2` et `u = g w`. -/
noncomputable def forcedParams (lam γ₀ γ₁ α β ζ g w : ℝ) : ScalarParams :=
  ⟨lam, γ₀, γ₁, α, β, ζ, √2, g * w⟩

@[simp] lemma forcedParams_c (lam γ₀ γ₁ α β ζ g w : ℝ) :
    (forcedParams lam γ₀ γ₁ α β ζ g w).c = √2 := rfl

@[simp] lemma forcedParams_u (lam γ₀ γ₁ α β ζ g w : ℝ) :
    (forcedParams lam γ₀ γ₁ α β ζ g w).u = g * w := rfl

/-- `field` où `|ϑ|` est remplacé par une variable indépendante `n`. -/
private noncomputable def fieldAux (p : ScalarParams) (q : ℝ³ × ℝ) : ℝ³ :=
  !₂[q.1 1,
    -(p.γ₀ + p.γ₁ * (p.c * q.2)) * q.1 1 - mpar p.lam (p.c * q.1 2) * q.1 0 + p.ζ * tanh (q.1 0),
    p.α * tanh (q.1 0) + p.u - p.β * q.1 2]

private lemma field_eq_fieldAux (p : ScalarParams) :
    field p = fieldAux p ∘ (fun z => (id z, |z 2|)) := rfl

private lemma contDiff_fieldAux (p : ScalarParams) (hlam : 0 ≤ p.lam) :
    ContDiff ℝ 1 (fieldAux p) := by
  rw [contDiff_piLp]
  have hc : ∀ i : Fin 3, ContDiff ℝ 1 (fun q : ℝ³ × ℝ => q.1 i) := fun i =>
    ((contDiff_piLp _).mp contDiff_id i).comp contDiff_fst
  have hn : ContDiff ℝ 1 (fun q : ℝ³ × ℝ => q.2) := contDiff_snd
  have hm : ContDiff ℝ 1 (fun q : ℝ³ × ℝ => mpar p.lam (p.c * q.1 2)) :=
    (contDiff_mpar hlam).comp (contDiff_const.mul (hc 2))
  have ht : ContDiff ℝ 1 (fun q : ℝ³ × ℝ => tanh (q.1 0)) := Real.contDiff_tanh.comp (hc 0)
  intro i
  fin_cases i
  · exact hc 1
  · exact (((contDiff_const.add (contDiff_const.mul (contDiff_const.mul hn))).neg.mul
      (hc 1)).sub (hm.mul (hc 0))).add (contDiff_const.mul ht)
  · exact ((contDiff_const.mul ht).add contDiff_const).sub (contDiff_const.mul (hc 2))

private lemma lipschitzWith_abs_coord : LipschitzWith 1 (fun z : ℝ³ => |z 2|) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
  calc |(|x 2| - |y 2|)| ≤ |x 2 - y 2| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |(x - y) 2| := by simp
    _ ≤ ‖x - y‖ := by simpa using PiLp.norm_apply_le (x - y) 2

/-- **`field` est localement lipschitzien** (pour `λ ≥ 0`), y compris en `ϑ = 0`. -/
theorem locallyLipschitz_field (p : ScalarParams) (hlam : 0 ≤ p.lam) :
    LocallyLipschitz (field p) := by
  rw [field_eq_fieldAux]
  exact (contDiff_fieldAux p hlam).locallyLipschitz.comp
    (LocallyLipschitz.id.prodMk lipschitzWith_abs_coord.locallyLipschitz)

/-- Une trajectoire au sens de LeanForControl est une courbe intégrale de `field`. -/
lemma isIntegralCurveOn_field_of_isTrajectoryOn {p : ScalarParams} {Y : Type*}
    {sys : ContinuousSystem ℝ³ Unit Y} (hF : ∀ t z, sys.F t z () = field p z)
    {γ : ℝ → ℝ³} {I : Set ℝ} (h : sys.IsTrajectoryOn (fun _ => ()) γ I) :
    IsIntegralCurveOn γ (fun _ => field p) I := by
  intro t ht
  simpa [ContinuousSystem.vectorField, hF] using h t ht

/-- **Unicité des trajectoires du système scalaire** (forcé ou non) sur un segment. -/
theorem eqOn_of_isTrajectoryOn_field (p : ScalarParams) (hlam : 0 ≤ p.lam) {Y : Type*}
    {sys : ContinuousSystem ℝ³ Unit Y} (hF : ∀ t z, sys.F t z () = field p z)
    {γ₁ γ₂ : ℝ → ℝ³} {a b : ℝ} (h₁ : sys.IsTrajectoryOn (fun _ => ()) γ₁ (Icc a b))
    (h₂ : sys.IsTrajectoryOn (fun _ => ()) γ₂ (Icc a b)) (ha : γ₁ a = γ₂ a) :
    EqOn γ₁ γ₂ (Icc a b) :=
  IWS.Analysis.eqOn_Icc_of_isIntegralCurveOn_of_locallyLipschitz (locallyLipschitz_field p hlam)
    (isIntegralCurveOn_field_of_isTrajectoryOn hF h₁)
    (isIntegralCurveOn_field_of_isTrajectoryOn hF h₂) ha

end IWS.AnnexD
