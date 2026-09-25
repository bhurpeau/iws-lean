import IWS.Core.NonExplosion.JumpMechanics

set_option linter.style.header false

namespace IWS

open MeasureTheory Set Filter Topology
open scoped Matrix NNReal RealInnerProductSpace

variable {N d : ℕ}

/-! ## Continuation globale malgré les sauts — étape 0.a : pas minimal d'existence locale

Premier sous-morceau de la preuve de continuation `prop:A-non-explosion-flot` : une formule
EXPLICITE pour un quadruplet `(a,r,L,K)` valide dans `IsCaratheodoryPicardLindelof`
(`CaratheodoryPicardLindelof.lean`), donc pour la durée d'existence locale garantie par
`isCaratheodoryPicardLindelof_F_A_bundle` (`VectorFieldBundle.lean`), en fonction seulement d'un
majorant `R` sur la norme de l'état de départ. On fixe le rayon de boule à `a:=1` (n'importe
quelle constante strictement positive conviendrait) et la marge à `r:=1/2`, et on choisit `L`
comme la SOMME des quatre membres de droite de `hLH`,`hLV`,`hLtau`,`hLP` (`norm_F_A_bundle_le`)
évalués en `A:=R+1` : chaque terme étant positif, la somme majore individuellement chacun
d'eux, ce qui vérifie les quatre inégalités sans comparaison de maximum. Le pas d'existence
garanti est alors `stepSize R := 1/(2*boundL R)`, strictement positif dès que `R≥0`. -/

section ContinuationStepSize

/-- Un majorant explicite, fonction de `R:=‖x₀‖`, valide pour la constante `L` de
`IsCaratheodoryPicardLindelof` : la somme des quatre bornes requises par `norm_F_A_bundle_le`
(`hLH`,`hLV`,`hLtau`,`hLP`) évaluées en `A:=R+1`, le rayon de boule `a:=1` étant fixé une fois
pour toutes. -/
noncomputable def boundL (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    (R : ℝ) : ℝ :=
  (R + 1) + ((gamma0 + gamma1 * (R + 1)) * (R + 1) + (R + 1) + |zeta| * Real.sqrt d + umax)
    + (alpha * Real.sqrt d + beta * (R + 1))
    + (kappa1 * (R + 1) + kappa2 * (R + 1) + kappa3 * (R + 1))

theorem boundL_pos (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (humax : 0 ≤ umax) :
    0 < boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
  unfold boundL
  positivity

/-- Le pas de temps d'existence locale garanti à partir d'un état de norme au plus `R` : la moitié
de la marge `r:=1/2` divisée par le majorant `boundL R`, de sorte que `L*Δt ≤ a-r` (la condition
`mul_max_le` de `IsCaratheodoryPicardLindelof`) est satisfaite pour tout `Δt ≤ stepSize R`. -/
noncomputable def stepSize (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    (R : ℝ) : ℝ :=
  1 / (2 * boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R)

theorem stepSize_pos (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (humax : 0 ≤ umax) :
    0 < stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
  unfold stepSize
  have hL := boundL_pos gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R hR
    hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
  have h2L : 0 < 2 * boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
    linarith
  exact div_pos one_pos h2L

/-! ### Étape 0.b : uniformité du pas sur tout un segment

`boundL`/`stepSize` sont évalués en le majorant `R` de `‖x₀‖` À L'INSTANT DE DÉPART du pas de
Picard-Lindelöf local. Pour pouvoir répéter ce pas un nombre FIXE de fois sur tout un segment
`[t0,T]` (sous-étapes 0.d/0.e), il faut un pas UNIFORME sur tout le segment, obtenu ainsi : la
borne de Grönwall `gronwall_Y` (section `MaxOverNodes` ci-dessus) donne un majorant `R_T` de
`Y` valable en tout point de `[t0,T]` dès que l'existence y est acquise jusque-là — c'est le
« pire cas » (le plus grand majorant rencontré sur le segment). Comme `boundL` est croissante en
`R` (chaque terme de la somme l'est, tous les coefficients étant positifs), `stepSize` est
DÉCROISSANTE en `R` : le pas `stepSize R_T` calculé sur ce pire cas reste donc valide (plus
petit, mais toujours strictement positif) en tout point intermédiaire où le majorant réel est
plus petit que `R_T`. -/

theorem boundL_le_boundL (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    {R1 R2 : ℝ} (hR1 : 0 ≤ R1) (hR12 : R1 ≤ R2)
    (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) :
    boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R1
      ≤ boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R2 := by
  have hR2 : 0 ≤ R2 := le_trans hR1 hR12
  unfold boundL
  gcongr

theorem stepSize_le_stepSize (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ)
    (d : ℕ) {R1 R2 : ℝ} (hR1 : 0 ≤ R1) (hR12 : R1 ≤ R2)
    (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) (humax : 0 ≤ umax) :
    stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R2
      ≤ stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R1 := by
  unfold stepSize
  have hL1 := boundL_pos gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R1 hR1
    hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
  have hLle := boundL_le_boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d hR1 hR12
    hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
  have h2L1 : 0 < 2 * boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R1 := by
    linarith
  have h2Lle : 2 * boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R1
      ≤ 2 * boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R2 := by
    linarith
  exact one_div_le_one_div_of_le h2L1 h2Lle

/-! ### Étape 0.c (1/2) : bornes explicites pour la constante de Lipschitz `K`

Pour câbler `boundL`/`stepSize` avec `isCaratheodoryPicardLindelof_F_A_bundle`
(`VectorFieldBundle.lean`), il faut aussi une borne explicite pour la constante de Lipschitz `K`
(les hypothèses `hKH`,`hKV`,`hKtau`,`hKP` de `lipschitz_F_A_bundle_le`) — `boundK` joue pour `K`
le même rôle que `boundL` pour `L` : somme des quatre bornes requises, évaluées en `A:=R+1`. Les
quatre lemmes `boundL_ge_term*`/`boundK_ge_term*` isolent, pour chaque hypothèse `hLH`/`hLV`/…
et `hKH`/`hKV`/…, le fait que le terme correspondant est majoré par la somme complète (les trois
autres termes étant positifs) — c'est exactement ce qu'il faudra invoquer à l'étape suivante pour
vérifier ces huit hypothèses. -/

theorem L_M_nonneg {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ L_M lam := by
  unfold L_M
  positivity

theorem boundL_ge_termH (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (humax : 0 ≤ umax) :
    (R + 1) ≤ boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
  unfold boundL
  have h2 : 0 ≤ (gamma0 + gamma1 * (R + 1)) * (R + 1) + (R + 1) + |zeta| * Real.sqrt d + umax := by
    positivity
  have h3 : 0 ≤ alpha * Real.sqrt d + beta * (R + 1) := by positivity
  have h4 : 0 ≤ kappa1 * (R + 1) + kappa2 * (R + 1) + kappa3 * (R + 1) := by positivity
  linarith

theorem boundL_ge_termV (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (humax : 0 ≤ umax) :
    (gamma0 + gamma1 * (R + 1)) * (R + 1) + (R + 1) + |zeta| * Real.sqrt d + umax
      ≤ boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
  unfold boundL
  have h3 : 0 ≤ alpha * Real.sqrt d + beta * (R + 1) := by positivity
  have h4 : 0 ≤ kappa1 * (R + 1) + kappa2 * (R + 1) + kappa3 * (R + 1) := by positivity
  linarith

theorem boundL_ge_termTau (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (humax : 0 ≤ umax) :
    alpha * Real.sqrt d + beta * (R + 1)
      ≤ boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
  unfold boundL
  have h2 : 0 ≤ (gamma0 + gamma1 * (R + 1)) * (R + 1) + (R + 1) + |zeta| * Real.sqrt d + umax := by
    positivity
  have h4 : 0 ≤ kappa1 * (R + 1) + kappa2 * (R + 1) + kappa3 * (R + 1) := by positivity
  linarith

theorem boundL_ge_termP (gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha)
    (hbeta : 0 ≤ beta) (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (humax : 0 ≤ umax) :
    kappa1 * (R + 1) + kappa2 * (R + 1) + kappa3 * (R + 1)
      ≤ boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
  unfold boundL
  have h2 : 0 ≤ (gamma0 + gamma1 * (R + 1)) * (R + 1) + (R + 1) + |zeta| * Real.sqrt d + umax := by
    positivity
  have h3 : 0 ≤ alpha * Real.sqrt d + beta * (R + 1) := by positivity
  linarith

/-- Analogue de `boundL` pour la constante de Lipschitz `K` : somme des quatre bornes requises
par `lipschitz_F_A_bundle_le` (`hKH`,`hKV`,`hKtau`,`hKP`), évaluées en `A:=R+1`. -/
noncomputable def boundK (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ) (d : ℕ)
    (R : ℝ) : ℝ :=
  1 + (gamma0 + 2 * gamma1 * (R + 1) + 1 + L_M lam * (R + 1) + |zeta|)
    + (alpha + beta) + (kappa1 + kappa2 + kappa3)

theorem boundK_pos (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) :
    0 < boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R := by
  have hLM : 0 ≤ L_M lam := L_M_nonneg hlam
  unfold boundK
  positivity

theorem boundK_le_boundK (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ) (d : ℕ)
    {R1 R2 : ℝ} (hR1 : 0 ≤ R1) (hR12 : R1 ≤ R2) (hlam : 0 ≤ lam)
    (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) :
    boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R1
      ≤ boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R2 := by
  have hR2 : 0 ≤ R2 := le_trans hR1 hR12
  have hLM : 0 ≤ L_M lam := L_M_nonneg hlam
  unfold boundK
  gcongr

theorem boundK_ge_termH (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) :
    (1 : ℝ) ≤ boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R := by
  have hLM : 0 ≤ L_M lam := L_M_nonneg hlam
  unfold boundK
  have h2 : 0 ≤ gamma0 + 2 * gamma1 * (R + 1) + 1 + L_M lam * (R + 1) + |zeta| := by positivity
  have h3 : 0 ≤ alpha + beta := by linarith
  have h4 : 0 ≤ kappa1 + kappa2 + kappa3 := by linarith
  linarith

theorem boundK_ge_termV (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) :
    gamma0 + 2 * gamma1 * (R + 1) + 1 + L_M lam * (R + 1) + |zeta|
      ≤ boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R := by
  unfold boundK
  have h3 : 0 ≤ alpha + beta := by linarith
  have h4 : 0 ≤ kappa1 + kappa2 + kappa3 := by linarith
  linarith

theorem boundK_ge_termTau (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) :
    alpha + beta ≤ boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R := by
  have hLM : 0 ≤ L_M lam := L_M_nonneg hlam
  unfold boundK
  have h2 : 0 ≤ gamma0 + 2 * gamma1 * (R + 1) + 1 + L_M lam * (R + 1) + |zeta| := by positivity
  have h4 : 0 ≤ kappa1 + kappa2 + kappa3 := by linarith
  linarith

theorem boundK_ge_termP (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ) (d : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) :
    kappa1 + kappa2 + kappa3
      ≤ boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R := by
  have hLM : 0 ≤ L_M lam := L_M_nonneg hlam
  unfold boundK
  have h2 : 0 ≤ gamma0 + 2 * gamma1 * (R + 1) + 1 + L_M lam * (R + 1) + |zeta| := by positivity
  have h3 : 0 ≤ alpha + beta := by linarith
  linarith

/-! ### Étape 0.c (2/2) : existence locale effective pour `F_A_bundle`

Assemble `boundL`/`boundK`/`stepSize` (partie 1/2) avec `isCaratheodoryPicardLindelof_F_A_bundle`
(`VectorFieldBundle.lean`) et `exists_ae_hasDerivWithinAt` (`CaratheodoryPicardLindelof.lean`) :
à partir d'un état `x` de norme au plus `R`, sur `[t0,t0+Δt]` avec `Δt≤stepSize(R)`, il existe une
trajectoire de Carathéodory `γ` avec `γ(t0)=x` satisfaisant p.p. l'équation différentielle de
`F_A_bundle`. On centre la boule sur l'état de départ lui-même (`x₀:=x`), avec une marge `r:=1/2`
(ce qui rend `hx:x∈closedBall x₀ r` trivial via `mem_closedBall_self`) et un rayon `a:=1` (cohérent
avec le choix déjà fait pour `boundL`/`boundK`). -/

theorem exists_local_solution_F_A_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ)
    (u : ℝ → Fin N → InternalVec d) (hu : ∀ i, Measurable (fun t => u t i))
    (hu_umax : ∀ t i, ‖u t i‖ ≤ umax)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) (humax : 0 ≤ umax)
    (t0 : ℝ) (x : StateVec N d) (R : ℝ) (hR : 0 ≤ R) (hxR : ‖x‖ ≤ R)
    (Δt : ℝ) (hΔt0 : 0 ≤ Δt)
    (hΔt : Δt ≤ stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R) :
    ∃ γ : ℝ → StateVec N d, γ t0 = x ∧
      ∀ᵐ t ∂volume.restrict (Icc t0 (t0 + Δt)),
        HasDerivWithinAt γ
          (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ t))
          (Icc t0 (t0 + Δt)) t := by
  have hxnn : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
  have hLpos := boundL_pos gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R hR
    hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
  have hKpos := boundK_pos lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R hR hlam
    hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
  have hLxle := boundL_le_boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d hxnn
    hxR hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
  have hKxle := boundK_le_boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d hxnn hxR
    hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
  set L : ℝ≥0 :=
    Real.toNNReal (boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R)
    with hLdef
  set K : ℝ≥0 :=
    Real.toNNReal (boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R)
    with hKdef
  have hLcoe : (L : ℝ) = boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R := by
    rw [hLdef]; exact Real.coe_toNNReal _ hLpos.le
  have hKcoe : (K : ℝ) = boundK lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d R := by
    rw [hKdef]; exact Real.coe_toNNReal _ hKpos.le
  have ha1 : ((1 : ℝ≥0) : ℝ) = 1 := NNReal.coe_one
  have har : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  set t0sub : Set.Icc t0 (t0 + Δt) := ⟨t0, le_refl t0, by linarith⟩ with ht0subdef
  have ht0val : (t0sub : ℝ) = t0 := rfl
  have hcpl : IsCaratheodoryPicardLindelof
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u)
      t0sub x (1 : ℝ≥0) (1 / 2 : ℝ≥0) L K := by
    refine isCaratheodoryPicardLindelof_F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1
      kappa2 kappa3 u hu umax hu_umax t0sub x (1 : ℝ≥0) (1 / 2 : ℝ≥0) L K hlam hgamma0 hgamma1
      halpha hbeta hkappa1 hkappa2 hkappa3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [ha1, hLcoe]
      have h := boundL_ge_termH gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d ‖x‖
        hxnn hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
      linarith
    · rw [ha1, hLcoe]
      have h := boundL_ge_termV gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d ‖x‖
        hxnn hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
      linarith
    · rw [ha1, hLcoe]
      have h := boundL_ge_termTau gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d ‖x‖
        hxnn hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
      linarith
    · rw [ha1, hLcoe]
      have h := boundL_ge_termP gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d ‖x‖
        hxnn hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
      linarith
    · rw [hKcoe]
      have h := boundK_ge_termH lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d ‖x‖
        hxnn hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
      linarith
    · rw [ha1, hKcoe]
      have h := boundK_ge_termV lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d ‖x‖
        hxnn hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
      linarith
    · rw [hKcoe]
      have h := boundK_ge_termTau lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d ‖x‖
        hxnn hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
      linarith
    · rw [hKcoe]
      have h := boundK_ge_termP lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 d ‖x‖
        hxnn hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
      linarith
    · rw [ht0val, ha1, har]
      have hrw : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hrw, hLcoe]
      have hmax : max (t0 + Δt - t0) (t0 - t0) = Δt := by
        have h1 : t0 + Δt - t0 = Δt := by ring
        rw [h1, sub_self]
        exact max_eq_left hΔt0
      rw [hmax]
      have hval : boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R
          * stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R = 1 / 2 := by
        unfold stepSize
        have hne : boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R ≠ 0 :=
          ne_of_gt hLpos
        field_simp
      calc boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R * Δt
          ≤ boundL gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R
              * stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R :=
            mul_le_mul_of_nonneg_left hΔt hLpos.le
        _ = 1 / 2 := hval
  obtain ⟨γ, hγt0, hγderiv⟩ :=
    exists_ae_hasDerivWithinAt hcpl (Metric.mem_closedBall_self (NNReal.coe_nonneg _))
  refine ⟨γ, ?_, ?_⟩
  · rw [← ht0val]; exact hγt0
  · exact hγderiv

end ContinuationStepSize

/-! ## Recollement à travers un saut — étape 0.d (1/3) : conversion `ContinuousState → StateVec`

Premier morceau de 0.d : `stateVecToContinuousState` (`VectorFieldBundle.lean`) reconstruit un
`ContinuousState N d` à partir d'un `StateVec N d`, mais aucune conversion n'existe dans l'autre
sens — nécessaire pour repartir, après un saut (qui opère sur `ContinuousState`), vers le monde
`StateVec` où vit `F_A_bundle` et où s'applique `exists_local_solution_F_A_bundle` (étape 0.c).
`continuousStateToStateVec` est l'inverse exact, par construction (mêmes composantes, dans le même
ordre `(H,V,τ,P)`) : les deux lemmes d'aller-retour ci-dessous en sont la confirmation. -/

section HybridConcatenation

/-- Inverse exacte de `stateVecToContinuousState` : reconstitue le 4-uplet `(H,V,τ,P)` à partir
d'un `ContinuousState N d`. -/
noncomputable def continuousStateToStateVec (z : ContinuousState N d) : StateVec N d :=
  (z.H, z.V, z.tau, z.P)

theorem stateVecToContinuousState_continuousStateToStateVec (z : ContinuousState N d) :
    stateVecToContinuousState (continuousStateToStateVec z) = z := by
  unfold stateVecToContinuousState continuousStateToStateVec
  rfl

theorem continuousStateToStateVec_stateVecToContinuousState (w : StateVec N d) :
    continuousStateToStateVec (stateVecToContinuousState w) = w := by
  unfold stateVecToContinuousState continuousStateToStateVec
  rfl

/-! ### Étape 0.d (2/3) : opérateur de saut complet

`jumpStep` (met à jour `P`) et `jumpStepV` (met à jour `V`) redérivent chacun indépendamment le
nœud seuil `jumpNode z Θ h` à partir de l'état `z` *avant* saut — les composer directement
(`jumpStepV ∘ jumpStep` ou l'inverse) serait donc incorrect : après `jumpStep`, la pression du
nœud sauté vaut `r_PΘ≠Θ` (si `r_P<1`), donc `jumpStepV` appliqué au résultat ne retrouverait plus
le même nœud seuil (ou aucun). `fullJumpStep` applique les deux mises à jour SIMULTANÉMENT à
partir du même `z`, exactement comme le .tex (`H^+=H^-`, `V_{i^\ast}^+=r_VV_{i^\ast}^-`,
`P_{i^\ast}^+=r_P\Theta`). Les lemmes `fullJumpStep_H`/`_tau`/`_V_eq_jumpStepV_V`/
`_P_eq_jumpStep_P` relient l'opérateur combiné à `jumpStep`/`jumpStepV` déjà établis, ce qui
permet de réutiliser tels quels tous les lemmes déjà prouvés sur chacun (dont, plus bas,
`stateY_jumpStepV_le` pour la non-augmentation de `Y`). -/

/-- **Saut complet** : `H`,`τ` inchangés, `V` et `P` mis à jour simultanément au nœud seuil,
déterminé une seule fois à partir de l'état `z` avant saut. -/
noncomputable def fullJumpStep (z : ContinuousState N d) (Θ rP rV : ℝ) : ContinuousState N d :=
  if h : ∃ i, z.P i = Θ then
    { z with
      V := fun i => if i = jumpNode z Θ h then rV • z.V i else z.V i
      P := fun i => if i = jumpNode z Θ h then rP * Θ else z.P i }
  else z

theorem fullJumpStep_H (z : ContinuousState N d) (Θ rP rV : ℝ) :
    (fullJumpStep z Θ rP rV).H = z.H := by
  unfold fullJumpStep
  by_cases h : ∃ i, z.P i = Θ
  · rw [dif_pos h]
  · rw [dif_neg h]

theorem fullJumpStep_tau (z : ContinuousState N d) (Θ rP rV : ℝ) :
    (fullJumpStep z Θ rP rV).tau = z.tau := by
  unfold fullJumpStep
  by_cases h : ∃ i, z.P i = Θ
  · rw [dif_pos h]
  · rw [dif_neg h]

theorem fullJumpStep_V_eq_jumpStepV_V (z : ContinuousState N d) (Θ rP rV : ℝ) :
    (fullJumpStep z Θ rP rV).V = (jumpStepV z Θ rV).V := by
  unfold fullJumpStep jumpStepV
  by_cases h : ∃ i, z.P i = Θ
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h]

theorem fullJumpStep_P_eq_jumpStep_P (z : ContinuousState N d) (Θ rP rV : ℝ) :
    (fullJumpStep z Θ rP rV).P = (jumpStep z Θ rP).P := by
  unfold fullJumpStep jumpStep
  by_cases h : ∃ i, z.P i = Θ
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h]

/-- `H` de `jumpStepV` est inchangé, sans hypothèse (contrairement à `jumpStepV_H`, qui en exige
une pour un usage ponctuel ailleurs) : les deux branches du `dite` laissent `H` intact. -/
theorem jumpStepV_H' (z : ContinuousState N d) (Θ rV : ℝ) :
    (jumpStepV z Θ rV).H = z.H := by
  unfold jumpStepV
  by_cases h : ∃ i, z.P i = Θ
  · rw [dif_pos h]
  · rw [dif_neg h]

variable [NeZero N]

/-- `stateY` ne dépend que de `H` et `V`, identiques (à `jumpStepV` près) entre `fullJumpStep` et
`jumpStepV` : les deux opérateurs ont donc la même valeur de `Y`. -/
theorem stateY_fullJumpStep_eq_stateY_jumpStepV (z : ContinuousState N d) (Θ rP rV : ℝ) :
    stateY (fullJumpStep z Θ rP rV) = stateY (jumpStepV z Θ rV) := by
  unfold stateY
  rw [fullJumpStep_H, fullJumpStep_V_eq_jumpStepV_V, jumpStepV_H']

/-- **Le saut complet ne peut pas augmenter `Y`.** Traduction directe de `stateY_jumpStepV_le`
via `stateY_fullJumpStep_eq_stateY_jumpStepV` — aucune nouvelle estimation à refaire. -/
theorem stateY_fullJumpStep_le (z : ContinuousState N d) (Θ rP rV : ℝ) (h : ∃ i, z.P i = Θ)
    (hrV0 : 0 ≤ rV) (hrV1 : rV ≤ 1) :
    stateY (fullJumpStep z Θ rP rV) ≤ stateY z := by
  rw [stateY_fullJumpStep_eq_stateY_jumpStepV]
  exact stateY_jumpStepV_le z Θ rV h hrV0 hrV1

/-! ### Étape 0.d (3/3) : recollement à travers un saut

Dernier morceau de 0.d : après un saut (`fullJumpStep`, pièce 2/3) et le recâblage du graphe
(`rewiredGraph`, déjà établi), on peut réinvoquer l'existence locale effective
(`exists_local_solution_F_A_bundle`, étape 0.c) à partir du nouvel état et du nouveau graphe —
c'est tout le contenu de « recoller » : aucune nouvelle analyse, seulement le bon câblage
`ContinuousState`/`StateVec`/graphe. Le majorant `R'` de l'état après saut est pris en HYPOTHÈSE
(`hx1'`) plutôt que dérivé ici : le dériver (en combinant `Y`, et les bornes sur `τ`,`P`
mentionnées dans « Variation de la constante ») est une pièce séparée, plus proche de l'étape
0.e. -/

omit [NeZero N] in
/-- **Continuation après un saut.** À partir d'un état `x1` juste avant un saut au seuil `Θ`, si
l'état obtenu après le saut complet (`fullJumpStep`, ramené en `StateVec` via
`continuousStateToStateVec`) est de norme au plus `R'`, alors il existe une trajectoire de
Carathéodory sur `[t1,t1+Δt]` (avec `Δt≤stepSize(R')`) pour le graphe recâblé, partant de cet état
post-saut. Corollaire direct de `exists_local_solution_F_A_bundle`, appliqué au nouvel état et au
nouveau graphe. -/
theorem exists_post_jump_solution_F_A_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax : ℝ)
    (u : ℝ → Fin N → InternalVec d) (hu : ∀ i, Measurable (fun t => u t i))
    (hu_umax : ∀ t i, ‖u t i‖ ≤ umax)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3) (humax : 0 ≤ umax)
    (t1 : ℝ) (x1 : StateVec N d) (Θ rP rV : ℝ)
    (h : ∃ i, (stateVecToContinuousState x1).P i = Θ)
    (R' : ℝ) (hR' : 0 ≤ R')
    (hx1' : ‖continuousStateToStateVec
      (fullJumpStep (stateVecToContinuousState x1) Θ rP rV)‖ ≤ R')
    (Δt : ℝ) (hΔt0 : 0 ≤ Δt)
    (hΔt : Δt ≤ stepSize gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax d R') :
    ∃ γ : ℝ → StateVec N d,
      γ t1 = continuousStateToStateVec
        (fullJumpStep (stateVecToContinuousState x1) Θ rP rV) ∧
      ∀ᵐ t ∂volume.restrict (Icc t1 (t1 + Δt)),
        HasDerivWithinAt γ
          (F_A_bundle
            (rewiredGraph G (stateVecToContinuousState x1)
              (jumpNode (stateVecToContinuousState x1) Θ h))
            lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t (γ t))
          (Icc t1 (t1 + Δt)) t :=
  exists_local_solution_F_A_bundle
    (rewiredGraph G (stateVecToContinuousState x1)
      (jumpNode (stateVecToContinuousState x1) Θ h))
    lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 umax u hu hu_umax
    hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3 humax
    t1 (continuousStateToStateVec (fullJumpStep (stateVecToContinuousState x1) Θ rP rV))
    R' hR' hx1' Δt hΔt0 hΔt

end HybridConcatenation

/-! ## Exécution hybride : structure et prédicats de validité

Formalise `annexe-existence-hybride` (`IWS_ANNEXE_A.tex`) et le formalisme en temps hybride
`(t,j)` explicite de `IWS_PART_I.tex` (notation `Y(t,j)`, citant Goebel–Sanfelice–Teel,
`\cite{goebel2012hybrid}`). Même principe que `ContinuousState`/`ContinuousState.Admissible`
(`IWS/Core/State.lean`) : `HybridExecution` est une structure MINIMALE de pure comptabilité
(temps de segment, graphes, morceaux continus, équations de raccord aux points de base), séparée
des prédicats (`IsFlowSegment`, `IsEnabledJump`, `IsFinalFlow`, `IsMaximalExecution`,
`IsNonZeno`) qui énoncent ce qui fait d'un tel objet une exécution VALIDE de la sémantique IWS —
plutôt qu'un seul type géant portant toute la sémantique, difficile à manipuler ensuite.

`segStart : ℕ → ℝ` indexe les points hybrides `(segStart j, j)` : `j` compte les INDICES
hybrides, pas seulement les segments de flot à progression stricte — `segStart_mono` n'est donc
QUE `Monotone`, pas `StrictMono`, pour permettre à plusieurs indices consécutifs de partager le
même `segStart` lors d'une cascade de sauts simultanés au même temps physique
(`(t,j)→(t,j+1)→(t,j+2)`, cf. la borne `≤N` déjà établie,
`thresholdSet_cascadeState_eq_empty_of_le_N`). `IsInstantStep`/`IsGenuineFlowStep` nomment
explicitement cette distinction, pour ne pas s'appuyer silencieusement sur la vacuité de
`IsFlowSegment` sur un intervalle vide.

`IsMaximalExecution` ne dit RIEN sur l'absence de Zénon : `HasInfiniteJumps` autorise aussi bien
`segStart j → +∞` qu'une accumulation `segStart j ↑ T` bornée. `IsNonZeno` porte tout le contenu
mathématique de `prop:A-absence-zenon`, à établir séparément (via
`card_le_one_add_div_of_pairwise_sep` et `P_lt_Theta_on_delay_window` ci-dessus, sous les
hypothèses `r_P<1` et trajectoire bornée) plutôt que d'être imposé par construction — sans quoi
le futur théorème « pas de Zénon » deviendrait partiellement tautologique. -/

section HybridExecution

/-- **Exécution hybride** (comptabilité pure, sans contrainte de validité — cf. les prédicats
`IsFlowSegment`/`IsEnabledJump`/`IsFinalFlow`/`IsMaximalExecution`/`IsNonZeno` ci-dessous).
`segStart j` est le temps physique du `j`-ième point hybride `(segStart j, j)` ; `graph j` le
graphe en vigueur sur le segment `j` ; `state j` la trajectoire continue du segment `j` (définie
sur tout `ℝ` par commodité technique — seule sa restriction à `[segStart j, segStart (j+1)]` a un
sens ; compromis technique délibéré, cf. la discussion en tête de section — l'alternative
dépendante `∀ j, Icc (segStart j) (segStart (j+1)) → StateVec N d` serait conceptuellement plus
propre mais nettement plus pénible pour les dérivées et les intégrales). -/
structure HybridExecution (G0 : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (Theta rP rV : ℝ) (t0 : ℝ) (x0 : StateVec N d) where
  segStart : ℕ → ℝ
  segStart_zero : segStart 0 = t0
  segStart_mono : Monotone segStart
  graph : ℕ → Graph N
  graph_zero : graph 0 = G0
  state : ℕ → ℝ → StateVec N d
  state_zero_t0 : state 0 t0 = x0

/-- Le garde de saut est actif en un état : au moins un nœud est au seuil `Θ`. On passe par
`stateVecToContinuousState` plutôt que par un accès direct `w.2.2.2 i = Theta` — cohérent avec le
reste du fichier, qui manipule `ContinuousState` dès qu'il s'agit de sémantique, et `StateVec`
seulement pour porter les instances requises par Carathéodory. -/
def GuardActive (w : StateVec N d) (Theta : ℝ) : Prop :=
  ∃ i, (stateVecToContinuousState w).P i = Theta

variable {G0 : Graph N} {lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ}
  {u : ℝ → Fin N → InternalVec d} {Theta rP rV : ℝ} {t0 : ℝ} {x0 : StateVec N d}

/-- `j` est un maillon de cascade : le temps physique ne progresse pas entre `j` et `j+1` (saut
instantané, cf. la discussion sur `segStart_mono` en tête de section). -/
def IsInstantStep
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) (j : ℕ) : Prop :=
  e.segStart j = e.segStart (j + 1)

/-- `j` est un véritable segment de flot : le temps physique progresse strictement entre `j` et
`j+1`. -/
def IsGenuineFlowStep
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) (j : ℕ) : Prop :=
  e.segStart j < e.segStart (j + 1)

/-- **`j` est un segment de flot valide** : `state j` satisfait l'équation différentielle
`F_A_bundle` (relative au graphe `graph j`) presque partout sur `[segStart j, segStart (j+1)]`,
et le garde n'est actif nulle part sur l'INTÉRIEUR `[segStart j, segStart (j+1))` — ce qui force
`segStart (j+1)` à être le PREMIER instant de franchissement du seuil après `segStart j`, pas un
temps de saut arbitraire déclaré a posteriori. Sur un maillon de cascade (`IsInstantStep`), les
trois conjonctions sont vacuously true (intervalle vide/singleton de mesure nulle) : aucune
contrainte réelle n'y est donc imposée — c'est `IsEnabledJump` ci-dessous qui porte tout le
contenu d'un maillon de cascade.

Renforcé, au-delà de la seule dérivée p.p., par la continuité de `H_i`,`V_i`,`P_i` et l'équation
intégrale de Volterra pour `P_i` sur `[segStart j, segStart (j+1)]` — fidèle à ce que fournit
RÉELLEMENT une solution locale de Carathéodory : le point fixe construit par
`exists_eq_forall_mem_Icc_eq_caratheodoryPicard` (`CaratheodoryPicardLindelof.lean`) est
LIPSCHITZIEN (donc continu) et satisfait l'équation intégrale EN TOUT POINT, pas seulement p.p.
— la forme p.p. ci-dessus n'en est qu'une conséquence affaiblie, insuffisante pour
`P_lt_Theta_on_delay_window` (délai anti-Zénon), qui a besoin de la dérivée de `P_i` en tout
point du segment. Restreint à `H_i,V_i,P_i` (pas `tau_i`, absent de l'argument anti-Zénon). -/
def IsFlowSegment
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) (j : ℕ) : Prop :=
  (∀ᵐ t ∂volume.restrict (Icc (e.segStart j) (e.segStart (j + 1))),
    HasDerivWithinAt (e.state j)
      (F_A_bundle (e.graph j) lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t
        (e.state j t))
      (Icc (e.segStart j) (e.segStart (j + 1))) t)
  ∧ (∀ t ∈ Ico (e.segStart j) (e.segStart (j + 1)), ¬ GuardActive (e.state j t) Theta)
  ∧ ∀ i : Fin N,
      ContinuousOn (fun s => (stateVecToContinuousState (e.state j s)).H i)
        (Icc (e.segStart j) (e.segStart (j + 1)))
    ∧ ContinuousOn (fun s => (stateVecToContinuousState (e.state j s)).V i)
        (Icc (e.segStart j) (e.segStart (j + 1)))
    ∧ ContinuousOn (fun s => (stateVecToContinuousState (e.state j s)).P i)
        (Icc (e.segStart j) (e.segStart (j + 1)))
    ∧ ∀ t ∈ Icc (e.segStart j) (e.segStart (j + 1)),
        (stateVecToContinuousState (e.state j t)).P i
          = (stateVecToContinuousState (e.state j (e.segStart j))).P i
            + ∫ s in (e.segStart j)..t,
                F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState (e.state j s)) i

/-- **`j` déclenche un saut valide** : à `t = segStart (j+1)`, le garde est actif (`h`), et le
graphe/l'état du segment suivant sont exactement `rewiredGraph`/`fullJumpStep` appliqués à l'état
`state j` en cet instant — fidèle à `exists_post_jump_solution_F_A_bundle`
(`section HybridConcatenation` ci-dessus), qui fournit la continuation locale à partir de ces
mêmes deux quantités. -/
def IsEnabledJump
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) (j : ℕ) : Prop :=
  ∃ h : GuardActive (e.state j (e.segStart (j + 1))) Theta,
    e.graph (j + 1) = rewiredGraph (e.graph j)
      (stateVecToContinuousState (e.state j (e.segStart (j + 1))))
      (jumpNode (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta h)
    ∧ e.state (j + 1) (e.segStart (j + 1)) = continuousStateToStateVec
        (fullJumpStep (stateVecToContinuousState (e.state j (e.segStart (j + 1)))) Theta rP rV)

/-- **`j` est le dernier segment, un flot final non borné** : `state j` satisfait `F_A_bundle`
presque partout sur `[segStart j, +∞)`, et le garde n'est plus jamais actif au-delà de
`segStart j`. -/
def IsFinalFlow
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) (j : ℕ) : Prop :=
  (∀ᵐ t ∂volume.restrict (Ici (e.segStart j)),
    HasDerivWithinAt (e.state j)
      (F_A_bundle (e.graph j) lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t
        (e.state j t))
      (Ici (e.segStart j)) t)
  ∧ ∀ t ≥ e.segStart j, ¬ GuardActive (e.state j t) Theta

/-- Une infinité de segments : à chaque indice, un vrai segment de flot suivi d'un saut activé.
Ne dit RIEN sur l'accumulation ou non des temps de saut, cf. `IsNonZeno`. -/
def HasInfiniteJumps
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) : Prop :=
  ∀ j, IsFlowSegment e j ∧ IsEnabledJump e j

/-- Un nombre fini de segments : après un dernier indice `j0`, l'exécution se prolonge en un flot
final qui ne réactive jamais le garde. -/
def HasFiniteJumps
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) : Prop :=
  ∃ j0, (∀ j < j0, IsFlowSegment e j ∧ IsEnabledJump e j) ∧ IsFinalFlow e j0

/-- **Exécution maximale** : elle ne s'arrête pas artificiellement avant l'horizon de définition
— soit elle continue indéfiniment à alterner flot et saut, soit elle se termine par un flot final
non borné. Ne présuppose PAS l'absence de Zénon, cf. `IsNonZeno`. -/
def IsMaximalExecution
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) : Prop :=
  HasInfiniteJumps e ∨ HasFiniteJumps e

/-- **Absence de Zénon** : les temps de segment ne s'accumulent jamais — `segStart` n'est majorée
par aucun `T`, l'exécution couvre donc tout le temps futur. Contenu mathématique de
`prop:A-absence-zenon`, à établir séparément sous les hypothèses `r_P<1` et trajectoire bornée,
plutôt qu'imposé par construction dans `IsMaximalExecution` (cf. la discussion en tête de
section). -/
def IsNonZeno
    (e : HybridExecution G0 lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u Theta rP rV
      t0 x0) : Prop :=
  ∀ T : ℝ, ∃ j : ℕ, T < e.segStart j

end HybridExecution

end IWS
