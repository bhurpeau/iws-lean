import LeanForControl.Stability.Continuous.Linearization
import IWS.Analysis.BlockDiagonalization

/-!
# Méthode indirecte de Lyapunov sous différentiabilité ponctuelle (C3)

Le théorème `hurwitz_linearization_locally_exponentially_stable` de LeanForControl suppose que
le champ `f` est `ContDiff ℝ 1` sur **tout** l'espace. Or sa démonstration ne se sert de cette
hypothèse que pour une chose : obtenir la différentiabilité de Fréchet de `f` au point
d'équilibre, c'est-à-dire `f(x_eq + h) = A h + o(‖h‖)`. Le reste de l'argument utilise des
résultats publics de LeanForControl :

1. l'équation de Lyapunov `AᵀP + PA = -I` admet une solution `P` définie positive, puisque `A`
   est Hurwitz (`IsHurwitz.exists_posDef_unique_solution_continuous_lyapunov`) ;
2. la forme quadratique `W(x) = (x - x_eq)ᵀ P (x - x_eq)` vérifie `DW(x)[A(x - x_eq)] = -‖x - x_eq‖²`
   (`fderiv_centeredQuadraticForm_linear`) ;
3. le reste `e = f(x) - A(x - x_eq)` perturbe `DW(x)[f(x)]` d'au plus `2‖P‖‖x - x_eq‖‖e‖`
   (`abs_fderiv_centeredQuadraticForm_le`). Comme `e = o(‖x - x_eq‖)`, ce terme est inférieur à
   `½‖x - x_eq‖²` sur une petite boule ;
4. `W` est donc une fonction de Lyapunov exponentielle sur cette boule, ce qui donne la
   stabilité exponentielle locale (`IsExponentialLyapunovFunction.locallyExponentiallyStable`).

Ce module refait cette chaîne en remplaçant `ContDiff ℝ 1 f` par la seule hypothèse
`HasFDerivAt f A x_eq`.

**Pourquoi c'est nécessaire pour IWS.** Le champ réduit contient le terme `γ₁‖θ‖v`. Il n'est
`C¹` sur aucun voisinage de l'origine, car `‖·‖` n'est pas différentiable en `θ = 0` quand
`v ≠ 0`. En revanche, il est Fréchet-différentiable à l'origine, car
`‖ ‖θ‖v ‖ ≤ ½(‖θ‖² + ‖v‖²)`.

**Provenance.** La preuve est une adaptation des théorèmes privés
`exists_centeredQuadraticForm_decay` et
`isExponentialLyapunovFunction_of_continuousLyapunovEquation`, ainsi que du lemme public
`Matrix.exists_abs_fderiv_centeredQuadraticForm_remainder_le`, tous du fichier
`LeanForControl/Stability/Continuous/Linearization.lean`
(AnandGokhale/LeanForControl, Apache-2.0, commit `21cb162`). La seule différence est
l'hypothèse de régularité. C'est un bon candidat de contribution en amont.

## Résultats principaux

* `exists_abs_fderiv_centeredQuadraticForm_remainder_le_of_hasFDerivAt` : le contrôle du reste
  sous `HasFDerivAt`.
* `isExponentialLyapunovFunction_of_hasFDerivAt` : la forme quadratique de Lyapunov est une
  fonction de Lyapunov exponentielle sur une petite boule.
* `locallyExponentiallyStable_of_hasFDerivAt_of_isHurwitz` : **la branche stable de la méthode
  indirecte, sous différentiabilité ponctuelle**.
* `stable_of_eq_on_ball` : **la stabilité est locale**. Deux systèmes dont les champs coïncident
  sur une boule autour de l'équilibre ont la même stabilité, par un argument de premier
  instant de sortie.
* `contDiff_smul_of_contDiffOn_of_tsupport_subset` : un champ `C¹` sur un ouvert `U`,
  multiplié par une fonction plateau à support dans `U`, est `C¹` sur tout l'espace.
* `unstable_of_contDiffOn_ball_of_hasEigenvalueRePos` : **branche instable sous régularité
  `C¹` locale**. On se ramène au théorème de LeanForControl, qui exige `C¹` global, par
  prolongement plateau puis localisation.

Pour la branche instable, l'hypothèse de différentiabilité ponctuelle ne suffit pas. Le
théorème de Chetaev doit exhiber une trajectoire qui s'échappe, et LeanForControl l'obtient par
existence locale de solutions (Picard–Lindelöf), donc par une régularité sur un voisinage. Le
champ d'IWS est `C¹` près des équilibres où `θ ≠ 0`, ce qui couvre les points d'axe de
l'Annexe C.
-/

open Filter Set Topology Matrix LinearSystems

namespace IWS

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- **Contrôle du reste sous différentiabilité ponctuelle.** Si `f` est Fréchet-différentiable
en `x_eq`, de différentielle `A`, alors pour tout `c > 0` il existe une boule autour de `x_eq`
sur laquelle le reste de linéarisation perturbe la dérivée d'une forme quadratique centrée
d'au plus `c ‖x - x_eq‖²`. -/
theorem exists_abs_fderiv_centeredQuadraticForm_remainder_le_of_hasFDerivAt
    {f : ℝⁿ → ℝⁿ} {x_eq : ℝⁿ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (hderiv : HasFDerivAt f (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A) x_eq)
    {c : ℝ} (hc : 0 < c) :
    ∃ r > 0, ∀ x : ℝⁿ, ‖x - x_eq‖ < r →
      |fderiv ℝ (centeredQuadraticForm M x_eq) x (f x - f x_eq - A • (x - x_eq))| ≤
        c * ‖x - x_eq‖ ^ 2 := by
  let p : ℝⁿ →L[ℝ] ℝⁿ := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M
  let η : ℝ := c / (4 * (‖p‖ + 1))
  have hp_nonneg : 0 ≤ ‖p‖ := norm_nonneg p
  have hη_pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨r, hr, hrem⟩ := Metric.eventually_nhds_iff.mp (hderiv.isLittleO.bound hη_pos)
  refine ⟨r, hr, fun x hx => ?_⟩
  let y : ℝⁿ := x - x_eq
  let e : ℝⁿ := f x - f x_eq - A • y
  have he_norm : ‖e‖ ≤ η * ‖y‖ := hrem (by rwa [dist_eq_norm])
  have herror_abs : |fderiv ℝ (centeredQuadraticForm M x_eq) x e| ≤ 2 * ‖p‖ * ‖y‖ * ‖e‖ := by
    simpa [p, y] using abs_fderiv_centeredQuadraticForm_le M x_eq x e
  have hcoef : 2 * ‖p‖ * η ≤ c := by
    dsimp [η]
    rw [show 2 * ‖p‖ * (c / (4 * (‖p‖ + 1))) = (2 * ‖p‖ * c) / (4 * (‖p‖ + 1)) by ring,
      div_le_iff₀ (by positivity)]
    nlinarith
  calc |fderiv ℝ (centeredQuadraticForm M x_eq) x e| ≤ 2 * ‖p‖ * ‖y‖ * ‖e‖ := herror_abs
    _ ≤ 2 * ‖p‖ * ‖y‖ * (η * ‖y‖) :=
      mul_le_mul_of_nonneg_left he_norm (by positivity)
    _ = (2 * ‖p‖ * η) * ‖y‖ ^ 2 := by ring
    _ ≤ c * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖y‖)

/-- **Décroissance quadratique près de l'équilibre.** Sous `HasFDerivAt f A x_eq` et
`f x_eq = 0`, si `P` résout `AᵀP + PA = -I`, la dérivée de `W` le long de `f` est au plus
`-½‖x - x_eq‖²` sur une petite boule. -/
theorem exists_centeredQuadraticForm_decay_of_hasFDerivAt
    {f : ℝⁿ → ℝⁿ} {x_eq : ℝⁿ} (A P : Matrix (Fin n) (Fin n) ℝ)
    (hderiv : HasFDerivAt f (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A) x_eq)
    (heq : f x_eq = 0) (hLyap : ContinuousLyapunovEquation A P 1) :
    ∃ r > 0, ∀ x : ℝⁿ, ‖x - x_eq‖ < r →
      fderiv ℝ (centeredQuadraticForm P x_eq) x (f x) ≤ -(1 / 2 : ℝ) * ‖x - x_eq‖ ^ 2 := by
  obtain ⟨r, hr, hrem⟩ :=
    exists_abs_fderiv_centeredQuadraticForm_remainder_le_of_hasFDerivAt A P hderiv
      (c := 1 / 2) (by norm_num)
  refine ⟨r, hr, fun x hx => ?_⟩
  let y : ℝⁿ := x - x_eq
  let e : ℝⁿ := f x - f x_eq - A • y
  have herror : fderiv ℝ (centeredQuadraticForm P x_eq) x e ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 :=
    (le_abs_self _).trans (hrem x hx)
  have hf_split : f x = A • y + e := by
    dsimp [e]; rw [heq]; abel
  rw [hf_split, map_add]
  calc fderiv ℝ (centeredQuadraticForm P x_eq) x (A • y) +
        fderiv ℝ (centeredQuadraticForm P x_eq) x e
        ≤ -‖y‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
          rw [fderiv_centeredQuadraticForm_linear hLyap]
          simpa [y] using add_le_add_left herror (-‖y‖ ^ 2)
    _ = -(1 / 2 : ℝ) * ‖x - x_eq‖ ^ 2 := by ring

/-- **Fonction de Lyapunov exponentielle sous différentiabilité ponctuelle.** Sous
`HasFDerivAt f A x_eq` et `f x_eq = 0`, si `P` est définie positive et résout `AᵀP + PA = -I`,
alors `W(x) = (x - x_eq)ᵀ P (x - x_eq)` est une fonction de Lyapunov exponentielle d'exposant
`2` pour `ẋ = f(x)` sur une boule autour de `x_eq`. -/
theorem isExponentialLyapunovFunction_of_hasFDerivAt
    (hn : 0 < n) {Y : Type*} {sys : ContinuousSystem ℝⁿ Unit Y} {f : ℝⁿ → ℝⁿ}
    (hF : ∀ t x, sys.F t x () = f x) {x_eq : ℝⁿ} (A P : Matrix (Fin n) (Fin n) ℝ)
    (hderiv : HasFDerivAt f (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A) x_eq)
    (heq : f x_eq = 0) (hP : P.PosDef) (hLyap : ContinuousLyapunovEquation A P 1) :
    ∃ r > 0, sys.IsExponentialLyapunovFunction (fun _ => centeredQuadraticForm P x_eq) x_eq
      (Metric.ball x_eq r) 2 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨r, hr, hdecay⟩ := exists_centeredQuadraticForm_decay_of_hasFDerivAt A P hderiv heq hLyap
  obtain ⟨m, hm, hm_lower⟩ := exists_pos_mul_norm_sq_le_quadraticForm P hP
  let p : ℝⁿ →L[ℝ] ℝⁿ := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) P
  have hV : ContDiff ℝ 1 (centeredQuadraticForm P x_eq) :=
    (centeredQuadraticForm_contDiff P x_eq).of_le (by norm_num)
  refine ⟨r, hr, Metric.ball_mem_nhds x_eq hr,
    fun t _ x _ => (hV.differentiable one_ne_zero x).comp (t, x) differentiableAt_snd,
    two_pos, m, hm, ‖p‖ + 1, by positivity, 1 / 2, by norm_num,
    fun t _ x hx => ⟨?_, ?_, ?_⟩⟩
  · rw [Real.rpow_two]
    simpa [centeredQuadraticForm] using hm_lower (x - x_eq)
  · rw [Real.rpow_two]
    calc centeredQuadraticForm P x_eq x ≤ ‖p‖ * ‖x - x_eq‖ ^ 2 := by
          simpa [centeredQuadraticForm, p] using quadraticForm_le_opNorm_mul_norm_sq P (x - x_eq)
      _ ≤ (‖p‖ + 1) * ‖x - x_eq‖ ^ 2 := by gcongr; linarith
  · rw [Real.rpow_two, ContinuousSystem.lieDerivative,
      lieDerivative_const ((hV.differentiable one_ne_zero) x)]
    simp only [hF]
    linarith [hdecay x (by simpa [Metric.mem_ball, dist_eq_norm] using hx)]

/-- **Méthode indirecte de Lyapunov, branche stable, sous différentiabilité ponctuelle.**
Soit `f : ℝⁿ → ℝⁿ` avec `f x_eq = 0`, Fréchet-différentiable en `x_eq` de jacobienne `A`.
Si `A` est Hurwitz, alors `x_eq` est localement exponentiellement stable pour tout système
d'équation d'état `ẋ = f(x)`.

Aucune régularité n'est demandée hors du point `x_eq`, pas même la continuité. Cette dernière
n'intervient qu'à travers les trajectoires considérées, dont l'existence n'est pas supposée
ici. -/
theorem locallyExponentiallyStable_of_hasFDerivAt_of_isHurwitz {Y : Type*}
    {sys : ContinuousSystem ℝⁿ Unit Y} {f : ℝⁿ → ℝⁿ} (hF : ∀ t x, sys.F t x () = f x)
    {x_eq : ℝⁿ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hderiv : HasFDerivAt f (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A) x_eq)
    (heq : f x_eq = 0) (hA : IsHurwitz A) :
    sys.LocallyExponentiallyStable x_eq := by
  by_cases hn0 : n = 0
  · subst n
    refine ⟨1, one_pos, 1, one_pos, 1, one_pos, fun t₀ _ t₁ φ _ _ t _ => ?_⟩
    rw [Subsingleton.elim (φ t) x_eq, Subsingleton.elim (φ t₀) x_eq]
    simp
  · obtain ⟨P, hP, hLyap, _⟩ := hA.exists_posDef_unique_solution_continuous_lyapunov 1 PosDef.one
    obtain ⟨r, -, hV⟩ := isExponentialLyapunovFunction_of_hasFDerivAt
      (Nat.pos_of_ne_zero hn0) hF A P hderiv heq hP hLyap
    exact hV.locallyExponentiallyStable

/-! ## Localisation de la stabilité -/

/-- **La stabilité est locale.** Si les champs de `s` et `s'` coïncident sur la boule ouverte
`B(x_eq, ρ)`, la stabilité de `x_eq` pour `s` entraîne sa stabilité pour `s'`.

Preuve : on prend `ε' = min ε (ρ/2)`. Si une trajectoire de `s'` issue de `B(x_eq, δ)`
atteignait la distance `ε'`, son premier instant d'atteinte `τ` existerait, car la trajectoire
est continue. Sur `[t₀, τ]`, elle reste dans la boule fermée `B̄(x_eq, ε')`, où les deux champs
coïncident. C'est donc une trajectoire de `s` sur `[t₀, τ]`, et la stabilité de `s` donne
`‖η τ - x_eq‖ < ε'`, ce qui contredit la définition de `τ`. -/
theorem stable_of_eq_on_ball {E Y Y' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ContinuousSystem E Unit Y} {s' : ContinuousSystem E Unit Y'} {x_eq : E} {ρ : ℝ}
    (hρ : 0 < ρ) (hagree : ∀ t x, ‖x - x_eq‖ < ρ → s'.F t x () = s.F t x ())
    (h : s.Stable x_eq) : s'.Stable x_eq := by
  intro ε hε t₀ ht₀
  set ε' := min ε (ρ / 2) with hε'def
  have hε' : 0 < ε' := lt_min hε (half_pos hρ)
  have hε'ρ : ε' < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  obtain ⟨δ, hδ, hstab⟩ := h ε' hε' t₀ ht₀
  refine ⟨min δ ε', lt_min hδ hε', fun t₁ η hη h0 t ht => ?_⟩
  have hηc : ContinuousOn η (Icc t₀ t₁) := fun t ht => (hη t ht).continuousWithinAt
  have hnorm : ContinuousOn (fun t => ‖η t - x_eq‖) (Icc t₀ t₁) :=
    (hηc.sub continuousOn_const).norm
  suffices key : ∀ t ∈ Icc t₀ t₁, ‖η t - x_eq‖ < ε' from (key t ht).trans_le (min_le_left _ _)
  by_contra hcon
  push Not at hcon
  set S := Icc t₀ t₁ ∩ (fun t => ‖η t - x_eq‖) ⁻¹' Ici ε' with hSdef
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, hle⟩ := hcon
    exact ⟨t, ht, hle⟩
  have hSclosed : IsClosed S := hnorm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSbdd : BddBelow S := ⟨t₀, fun t ht => ht.1.1⟩
  set τ := sInf S with hτdef
  have hτS : τ ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hτ0 : t₀ < τ := by
    refine lt_of_le_of_ne hτS.1.1 fun heq => ?_
    have hS2 : ε' ≤ ‖η τ - x_eq‖ := hτS.2
    rw [← heq] at hS2
    linarith [lt_of_lt_of_le h0 (min_le_right δ ε')]
  have hbefore : ∀ t ∈ Ico t₀ τ, ‖η t - x_eq‖ < ε' := by
    intro t ht
    by_contra hge
    push Not at hge
    have : τ ≤ t := csInf_le hSbdd ⟨⟨ht.1, ht.2.le.trans hτS.1.2⟩, hge⟩
    exact absurd ht.2 (not_lt.mpr this)
  have hτle : ‖η τ - x_eq‖ ≤ ε' := by
    have : NeBot (𝓝[Ico t₀ τ] τ) := right_nhdsWithin_Ico_neBot hτ0
    exact le_of_tendsto ((hnorm τ hτS.1).mono (Ico_subset_Icc_self.trans
        (Icc_subset_Icc_right hτS.1.2)))
      (eventually_nhdsWithin_of_forall fun t ht => (hbefore t ht).le)
  have hin : ∀ t ∈ Icc t₀ τ, ‖η t - x_eq‖ < ρ := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with htτ | htτ
    · rw [htτ]; exact hτle.trans_lt hε'ρ
    · exact (hbefore t ⟨ht.1, htτ⟩).trans hε'ρ
  have htraj : s.IsTrajectoryOn (fun _ => ()) η (Icc t₀ τ) := by
    intro t ht
    have hd := (hη t ⟨ht.1, ht.2.trans hτS.1.2⟩).mono (Icc_subset_Icc_right hτS.1.2)
    simpa [ContinuousSystem.vectorField, hagree t (η t) (hin t ht)] using hd
  have hlt := hstab τ η htraj (lt_of_lt_of_le h0 (min_le_left _ _)) τ ⟨hτ0.le, le_rfl⟩
  exact absurd hτS.2 (not_le.mpr hlt)

/-- **L'instabilité est locale.** C'est la contraposée de `stable_of_eq_on_ball`. -/
theorem unstable_of_eq_on_ball {E Y Y' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ContinuousSystem E Unit Y} {s' : ContinuousSystem E Unit Y'} {x_eq : E} {ρ : ℝ}
    (hρ : 0 < ρ) (hagree : ∀ t x, ‖x - x_eq‖ < ρ → s'.F t x () = s.F t x ())
    (h : s'.Unstable x_eq) : s.Unstable x_eq :=
  fun hs => h (stable_of_eq_on_ball hρ hagree hs)

/-! ## Prolongement plateau -/

/-- Un champ `C¹` sur un ouvert `U`, multiplié par une fonction `C¹` à support topologique
dans `U`, est `C¹` sur tout l'espace. -/
theorem contDiff_smul_of_contDiffOn_of_tsupport_subset {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {χ : E → ℝ} {f : E → F} (hχ : ContDiff ℝ 1 χ)
    (hf : ContDiffOn ℝ 1 f U) (hsupp : tsupport χ ⊆ U) :
    ContDiff ℝ 1 (fun x => χ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · have hxs : x ∉ tsupport χ := fun h => hx (hsupp h)
    have hzero : (fun x => χ x • f x) =ᶠ[𝓝 x] fun _ => (0 : F) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxs] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

/-! ## Branche instable sous régularité locale -/

/-- **Méthode indirecte de Lyapunov, branche instable, sous régularité `C¹` locale.**
Soit `f` de classe `C¹` sur une boule `B(x_eq, ρ)`, avec `f x_eq = 0` et `fderiv f x_eq = A`.
Si `A` a une valeur propre de partie réelle strictement positive, alors `x_eq` est instable
pour tout système d'équation d'état `ẋ = f(x)`. -/
theorem unstable_of_contDiffOn_ball_of_hasEigenvalueRePos {Y : Type*}
    {sys : ContinuousSystem ℝⁿ Unit Y} {f : ℝⁿ → ℝⁿ} (hF : ∀ t x, sys.F t x () = f x)
    {x_eq : ℝⁿ} (A : Matrix (Fin n) (Fin n) ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ContDiffOn ℝ 1 f (Metric.ball x_eq ρ)) (heq : f x_eq = 0)
    (hJac : fderiv ℝ f x_eq = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A)
    (hA : HasEigenvalueRePos A) : sys.Unstable x_eq := by
  -- fonction plateau : égale à `1` sur `B̄(x_eq, ρ/4)`, de support `B̄(x_eq, ρ/2)`
  let χ : ContDiffBump x_eq := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  have hsupp : tsupport χ ⊆ Metric.ball x_eq ρ := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by simp [χ]; linarith)
  let g : ℝⁿ → ℝⁿ := fun x => χ x • f x
  have hg : ContDiff ℝ 1 g :=
    contDiff_smul_of_contDiffOn_of_tsupport_subset Metric.isOpen_ball χ.contDiff hf hsupp
  have hgf : ∀ x, ‖x - x_eq‖ < ρ / 4 → g x = f x := by
    intro x hx
    have : χ x = 1 := χ.one_of_mem_closedBall
      (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hx.le)
    simp [g, this]
  have hgf_ev : g =ᶠ[𝓝 x_eq] f := by
    filter_upwards [Metric.ball_mem_nhds x_eq (by positivity : (0 : ℝ) < ρ / 4)] with x hx
    exact hgf x (by rwa [Metric.mem_ball, dist_eq_norm] at hx)
  have hgeq : g x_eq = 0 := by rw [hgf x_eq (by simp; positivity), heq]
  have hgJac : fderiv ℝ g x_eq = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A := by
    rw [hgf_ev.fderiv_eq, hJac]
  let sg : ContinuousSystem ℝⁿ Unit Unit := ContinuousSystem.autonomous (fun _ x => g x) fun _ _ => ()
  have hsg : sg.Unstable x_eq :=
    unstable_of_exists_complex_eigenvalue_re_pos (s := sg) (fun _ _ => rfl) A hg hgeq hgJac hA
  exact unstable_of_eq_on_ball (by positivity : (0 : ℝ) < ρ / 4)
    (fun t x hx => by simp [sg, hF, hgf x hx]) hsg

/-- La version de LeanForControl (`ContDiff ℝ 1 f` global) est un cas particulier. -/
example {Y : Type*} {sys : ContinuousSystem ℝⁿ Unit Y} {f : ℝⁿ → ℝⁿ}
    (hF : ∀ t x, sys.F t x () = f x) {x_eq : ℝⁿ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hf : ContDiff ℝ 1 f) (heq : f x_eq = 0)
    (hJac : fderiv ℝ f x_eq = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A)
    (hA : IsHurwitz A) : sys.LocallyExponentiallyStable x_eq :=
  locallyExponentiallyStable_of_hasFDerivAt_of_isHurwitz hF A
    (by simpa only [hJac] using (hf.differentiable (by norm_num) x_eq).hasFDerivAt) heq hA

end IWS
