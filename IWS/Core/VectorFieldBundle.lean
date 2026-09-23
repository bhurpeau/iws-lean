import IWS.Core.VectorField
import IWS.Vendor.Caratheodory
import IWS.Core.CaratheodoryPicardLindelof
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
set_option linter.style.header false

namespace IWS

open scoped Matrix NNReal

variable {N d : ℕ}

/-! ## État regroupé en type produit (Annexe A, §annexe-existence-locale)

Pour l'existence-unicité de la trajectoire COUPLÉE (la dynamique du nœud `i` dépend de TOUT
l'état `H` via `matMul (normalizedAdjacencyMatrix G) H`), `F_A` doit être vue comme UNE
fonction sur l'état complet — pas nœud par nœud comme pour la mesurabilité-en-`t`
(`IWS/Core/VectorField.lean`, §annexe-existence-mesurabilite). La théorie de Carathéodory
(`IWS/Vendor/Caratheodory.lean`) a donc besoin d'un espace `E` normé, complet et muni d'une
tribu borélienne pour porter `F_A : ℝ → E → E`.

`ContinuousState N d` n'a pas de telle instance (c'est une `structure`, pas un type produit) et
il n'est PAS nécessaire de lui en construire une : le type produit brut
`(Fin N → InternalVec d) × (Fin N → InternalVec d) × (Fin N → InternalVec d) × (Fin N → ℝ)`
(noté `StateVec N d`) hérite GRATUITEMENT de toutes les instances requises (norme, complétude,
tribu borélienne, dénombrabilité) via les instances `Pi`/`Prod` déjà présentes dans mathlib, dès
lors que chaque facteur (`InternalVec d`, `ℝ`) les a — ce qui est le cas.
`stateVecToContinuousState` fait le pont vers `ContinuousState N d` pour la lisibilité. -/

/-- Type produit portant les instances (norme, complétude, tribu borélienne) nécessaires à la
théorie de Carathéodory. Composantes dans l'ordre `(H, V, τ, P)`. -/
abbrev StateVec (N d : ℕ) :=
  (Fin N → InternalVec d) × (Fin N → InternalVec d) × (Fin N → InternalVec d) × (Fin N → ℝ)

/-- Reconstruction de l'état structuré `ContinuousState N d` à partir de `StateVec N d`. -/
noncomputable def stateVecToContinuousState (w : StateVec N d) : ContinuousState N d :=
  ⟨w.1, w.2.1, w.2.2.1, w.2.2.2⟩

/-- `F_A_H` regroupée sur `StateVec N d` : définie DIRECTEMENT en fonction de `F_A_H` (pas
retapée), donc fidèle par construction. -/
noncomputable def F_A_H_fn (w : StateVec N d) : Fin N → InternalVec d :=
  fun i => F_A_H (stateVecToContinuousState w) i

/-- `F_A_V` regroupée sur `StateVec N d`. -/
noncomputable def F_A_V_fn (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (w : StateVec N d) : Fin N → InternalVec d :=
  fun i => F_A_V G lam gamma0 gamma1 zeta u t (stateVecToContinuousState w) i

/-- `F_A_tau` regroupée sur `StateVec N d`. -/
noncomputable def F_A_tau_fn (G : Graph N) (alpha beta : ℝ) (w : StateVec N d) :
    Fin N → InternalVec d :=
  fun i => F_A_tau G alpha beta (stateVecToContinuousState w) i

/-- `F_A_P` regroupée sur `StateVec N d`. -/
noncomputable def F_A_P_fn (kappa1 kappa2 kappa3 : ℝ) (w : StateVec N d) : Fin N → ℝ :=
  fun i => F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState w) i

/-- `F_A` regroupée en une seule fonction `ℝ → StateVec N d → StateVec N d`, telle qu'exigée par
la théorie de Carathéodory (`IsCaratheodory`, `IWS/Vendor/Caratheodory.lean`). -/
noncomputable def F_A_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (w : StateVec N d) : StateVec N d :=
  (F_A_H_fn w, F_A_V_fn G lam gamma0 gamma1 zeta u t w, F_A_tau_fn G alpha beta w,
    F_A_P_fn kappa1 kappa2 kappa3 w)

/-! ### Mesurabilité en `t` (par report direct des lemmes de `VectorField.lean`) -/

theorem measurable_F_A_H_fn (w : StateVec N d) :
    Measurable (fun _t : ℝ => F_A_H_fn w) :=
  measurable_const

theorem measurable_F_A_V_fn (G : Graph N) (lam gamma0 gamma1 zeta : ℝ)
    (u : ℝ → Fin N → InternalVec d) (w : StateVec N d)
    (hu : ∀ i, Measurable (fun t => u t i)) :
    Measurable (fun t => F_A_V_fn G lam gamma0 gamma1 zeta u t w) := by
  change Measurable (fun t => fun i =>
    F_A_V G lam gamma0 gamma1 zeta u t (stateVecToContinuousState w) i)
  exact measurable_pi_lambda _ fun i =>
    measurable_F_A_V G lam gamma0 gamma1 zeta u (stateVecToContinuousState w) i (hu i)

theorem measurable_F_A_tau_fn (G : Graph N) (alpha beta : ℝ) (w : StateVec N d) :
    Measurable (fun _t : ℝ => F_A_tau_fn G alpha beta w) :=
  measurable_const

theorem measurable_F_A_P_fn (kappa1 kappa2 kappa3 : ℝ) (w : StateVec N d) :
    Measurable (fun _t : ℝ => F_A_P_fn kappa1 kappa2 kappa3 w) :=
  measurable_const

theorem measurable_F_A_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (w : StateVec N d) (hu : ∀ i, Measurable (fun t => u t i)) :
    Measurable
      (fun t => F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t w) := by
  change Measurable (fun t => (F_A_H_fn w, F_A_V_fn G lam gamma0 gamma1 zeta u t w,
    F_A_tau_fn G alpha beta w, F_A_P_fn kappa1 kappa2 kappa3 w))
  exact (measurable_F_A_H_fn w).prodMk
    ((measurable_F_A_V_fn G lam gamma0 gamma1 zeta u w hu).prodMk
      ((measurable_F_A_tau_fn G alpha beta w).prodMk (measurable_F_A_P_fn kappa1 kappa2 kappa3 w)))

/-! ### Continuité globale en `w` (à `t` fixé)

Contrairement aux bornes de type Lipschitz (locales, sur boule), cette continuité est GLOBALE :
c'est ce dont `IsCaratheodory.comp_continuous`/`IsCaratheodory.of_measurable`
(`IWS/Vendor/Caratheodory.lean`) ont besoin. -/

private theorem continuous_stateVec_proj1 : Continuous (fun w : StateVec N d => w.1) :=
  continuous_fst

private theorem continuous_stateVec_proj2 : Continuous (fun w : StateVec N d => w.2.1) :=
  continuous_fst.comp continuous_snd

private theorem continuous_stateVec_proj3 : Continuous (fun w : StateVec N d => w.2.2.1) :=
  continuous_fst.comp (continuous_snd.comp continuous_snd)

private theorem continuous_stateVec_proj4 : Continuous (fun w : StateVec N d => w.2.2.2) :=
  continuous_snd.comp (continuous_snd.comp continuous_snd)

/-! Les théorèmes de continuité ci-dessous étaient à l'origine des `have` locaux, empilés dans
le corps de `continuous_F_A_V_fn`/`continuous_F_A_tau_fn`/`continuous_F_A_P_fn`. Chaque `have`
force Lean à ré-élaborer et re-vérifier (`isDefEq`/`whnf`) un type ascrit dans un contexte qui
accumule les métavariables des `have`s précédents — coûteux ici car `StateVec N d` empile quatre
`Fin N → EuclideanSpace ℝ (Fin d)`/`Fin N → ℝ`, dont la réduction défEq (`PiLp`/`WithLp`) est
notoirement lourde. Les factoriser en lemmes `private` DE NIVEAU SUPÉRIEUR, chacun élaboré dans
un contexte minimal (juste ses propres paramètres), a réglé les timeouts `maxHeartbeats`
(`isDefEq` d'abord, puis `whnf` même à 400000) qu'empilait la version à `have`s. Ils sont
réutilisés tels quels par plusieurs théorèmes ci-après, ce qui élimine aussi la duplication. -/

private theorem continuous_stateVec_H_apply (i : Fin N) :
    Continuous (fun w : StateVec N d => w.1 i) :=
  (continuous_apply i).comp continuous_stateVec_proj1

private theorem continuous_stateVec_V_apply (i : Fin N) :
    Continuous (fun w : StateVec N d => w.2.1 i) :=
  (continuous_apply i).comp continuous_stateVec_proj2

private theorem continuous_stateVec_tau_apply (i : Fin N) :
    Continuous (fun w : StateVec N d => w.2.2.1 i) :=
  (continuous_apply i).comp continuous_stateVec_proj3

private theorem continuous_stateVec_P_apply (i : Fin N) :
    Continuous (fun w : StateVec N d => w.2.2.2 i) :=
  (continuous_apply i).comp continuous_stateVec_proj4

/-- Continuité de `matMul (normalizedAdjacencyMatrix G) w.1 i` en `w`. On utilise
`Continuous.const_smul` (constante EXPLICITE `normalizedAdjacencyMatrix G i j`) plutôt que
`continuous_const.smul`, qui laissait une métavariable non résolue et cassait l'unification. -/
private theorem continuous_matMul_apply (G : Graph N) (i : Fin N) :
    Continuous (fun w : StateVec N d => matMul (normalizedAdjacencyMatrix G) w.1 i) := by
  change Continuous (fun w : StateVec N d => ∑ j : Fin N, (normalizedAdjacencyMatrix G) i j • w.1 j)
  exact continuous_finsetSum Finset.univ fun j _ =>
    (continuous_stateVec_H_apply j).const_smul (normalizedAdjacencyMatrix G i j)

/-- Continuité de `Gamma gamma0 gamma1 (w.2.2.1 i)` en `w`. -/
private theorem continuous_stateVec_Gamma_apply (gamma0 gamma1 : ℝ) (i : Fin N) :
    Continuous (fun w : StateVec N d => Gamma gamma0 gamma1 (w.2.2.1 i)) :=
  (continuous_Gamma gamma0 gamma1).comp (continuous_stateVec_tau_apply i)

/-- Continuité de `Mmat_apply lam (w.2.2.1 i) (w.1 i)` en `w`. `maxHeartbeats 0` (illimité) sur
la version précédente (qui réutilisait `continuous_Mmat_apply` de `Preconditioner.lean` via
`.comp`/`.prodMk` sur `InternalVec d × InternalVec d`) n'a pas suffi : le build restait bloqué
plus de 10 minutes sans produire d'`.olean`. Root cause probable : construire un `Prod` explicite
PUIS le décomposer force une recherche d'instances `TopologicalSpace`/défEq sur le type produit,
en plus de celle déjà faite pour `InternalVec d` — un travail redondant et visiblement bien plus
cher que prévu. Corrigé en RE-DÉROULANT directement la preuve de `continuous_Mmat_apply`
(mêmes briques : `continuous_Mmat`, `PiLp.continuous_apply`, `Continuous.matrix_mulVec`,
`(EuclideanSpace.equiv _ _).symm.continuous`) appliquée à `w.2.2.1 i`/`w.1 i` SANS jamais former
de `Prod` intermédiaire — exactement la même forme que la preuve d'origine dans
`Preconditioner.lean`, qui compile là-bas à budget par défaut. -/
private theorem continuous_stateVec_Mmat_apply (lam : ℝ) (hlam : 0 ≤ lam) (i : Fin N) :
    Continuous (fun w : StateVec N d => Mmat_apply lam (w.2.2.1 i) (w.1 i)) := by
  have hA : Continuous (fun w : StateVec N d => Mmat lam (w.2.2.1 i)) :=
    (continuous_Mmat lam hlam).comp (continuous_stateVec_tau_apply i)
  have hB : Continuous (fun w : StateVec N d => (⇑(w.1 i) : Fin d → ℝ)) :=
    continuous_pi fun k =>
      (PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin d => ℝ) k).comp
        (continuous_stateVec_H_apply i)
  have hmulVec : Continuous
      (fun w : StateVec N d => Mmat lam (w.2.2.1 i) *ᵥ (⇑(w.1 i) : Fin d → ℝ)) :=
    Continuous.matrix_mulVec hA hB
  change Continuous (fun w : StateVec N d =>
    (EuclideanSpace.equiv (Fin d) ℝ).symm (Mmat lam (w.2.2.1 i) *ᵥ (⇑(w.1 i) : Fin d → ℝ)))
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hmulVec

theorem continuous_F_A_H_fn : Continuous (fun w : StateVec N d => F_A_H_fn w) := by
  change Continuous (fun w : StateVec N d => w.2.1)
  exact continuous_stateVec_proj2

theorem continuous_F_A_V_fn (G : Graph N) (lam gamma0 gamma1 zeta : ℝ) (hlam : 0 ≤ lam)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) :
    Continuous (fun w : StateVec N d => F_A_V_fn G lam gamma0 gamma1 zeta u t w) := by
  change Continuous (fun w : StateVec N d => fun i =>
    -(Gamma gamma0 gamma1 (w.2.2.1 i)) • w.2.1 i
      - Mmat_apply lam (w.2.2.1 i) (w.1 i)
      + zeta • blockTanh ((matMul (normalizedAdjacencyMatrix G) w.1) i)
      + u t i)
  refine continuous_pi fun i => ?_
  exact ((((continuous_stateVec_Gamma_apply gamma0 gamma1 i).neg.smul
          (continuous_stateVec_V_apply i)).sub
        (continuous_stateVec_Mmat_apply lam hlam i)).add
      ((continuous_blockTanh.comp (continuous_matMul_apply G i)).const_smul zeta)).add
    continuous_const

theorem continuous_F_A_tau_fn (G : Graph N) (alpha beta : ℝ) :
    Continuous (fun w : StateVec N d => F_A_tau_fn G alpha beta w) := by
  change Continuous (fun w : StateVec N d => fun i =>
    alpha • blockTanh ((matMul (normalizedAdjacencyMatrix G) w.1) i) - beta • w.2.2.1 i)
  refine continuous_pi fun i => ?_
  exact ((continuous_blockTanh.comp (continuous_matMul_apply G i)).const_smul alpha).sub
    ((continuous_stateVec_tau_apply i).const_smul beta)

theorem continuous_F_A_P_fn (kappa1 kappa2 kappa3 : ℝ) :
    Continuous (fun w : StateVec N d => F_A_P_fn kappa1 kappa2 kappa3 w) := by
  change Continuous (fun w : StateVec N d => fun i =>
    kappa1 * ‖w.1 i‖ + kappa2 * ‖w.2.1 i‖ - kappa3 * w.2.2.2 i)
  refine continuous_pi fun i => ?_
  exact ((continuous_const.mul (continuous_norm.comp (continuous_stateVec_H_apply i))).add
      (continuous_const.mul (continuous_norm.comp (continuous_stateVec_V_apply i)))).sub
    (continuous_const.mul (continuous_stateVec_P_apply i))

theorem continuous_F_A_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ) (hlam : 0 ≤ lam)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) :
    Continuous (fun w : StateVec N d =>
      F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t w) := by
  change Continuous (fun w : StateVec N d => (F_A_H_fn w, F_A_V_fn G lam gamma0 gamma1 zeta u t w,
    F_A_tau_fn G alpha beta w, F_A_P_fn kappa1 kappa2 kappa3 w))
  exact continuous_F_A_H_fn.prodMk
    ((continuous_F_A_V_fn G lam gamma0 gamma1 zeta hlam u t).prodMk
      ((continuous_F_A_tau_fn G alpha beta).prodMk (continuous_F_A_P_fn kappa1 kappa2 kappa3)))

/-! ### Bilan : `F_A_bundle` satisfait les hypothèses de Carathéodory

Combine la mesurabilité en `t` (report de `VectorField.lean`) et la continuité globale en `w`
ci-dessus pour obtenir `IsCaratheodory F_A_bundle` — le préalable à l'existence-unicité locale
(§annexe-existence-locale), via `IsCaratheodory.of_measurable` (`IWS/Vendor/Caratheodory.lean`). -/

theorem isCaratheodory_F_A_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ) (hlam : 0 ≤ lam)
    (u : ℝ → Fin N → InternalVec d) (hu : ∀ i, Measurable (fun t => u t i)) :
    IsCaratheodory (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) :=
  IsCaratheodory.of_measurable
    (Filter.Eventually.of_forall fun t =>
      continuous_F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 hlam u t)
    (fun w => measurable_F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u w hu)

/-! ### Troisième hypothèse de Carathéodory : borne sur les compacts
(§annexe-existence-majoration-compacte)

Le compact `K` de l'énoncé est représenté ici par la boule `‖w‖ ≤ a` pour la norme sup (structure
`Prod`/`Pi` brute de `StateVec N d`) ; `norm_stateVec_le` relie cette borne globale aux bornes par
composante (`H`, `V`, `τ`, `P`) requises par les lemmes `norm_F_A_*_le`/`abs_F_A_P_le` de
`VectorField.lean`. Suivant le texte, qui autorise `m_K(t)` constante, la borne `L` est laissée
libre : elle satisfait seulement les quatre inégalités suffisantes ci-dessous, plutôt qu'une
formule rigide (simplification sans perte : les quatre rayons `R_H,R_V,R_τ,R_P` du texte sont ici
pris égaux à `a := max(R_H,R_V,R_τ,R_P)`). -/

private theorem norm_stateVec_le (w : StateVec N d) (i : Fin N) :
    ‖w.1 i‖ ≤ ‖w‖ ∧ ‖w.2.1 i‖ ≤ ‖w‖ ∧ ‖w.2.2.1 i‖ ≤ ‖w‖ ∧ |w.2.2.2 i| ≤ ‖w‖ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (norm_le_pi_norm w.1 i).trans (norm_fst_le w)
  · exact (norm_le_pi_norm w.2.1 i).trans ((norm_fst_le w.2).trans (norm_snd_le w))
  · exact (norm_le_pi_norm w.2.2.1 i).trans
      ((norm_fst_le w.2.2).trans ((norm_snd_le w.2).trans (norm_snd_le w)))
  · rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm w.2.2.2 i).trans
      ((norm_snd_le w.2.2).trans ((norm_snd_le w.2).trans (norm_snd_le w)))

/-- Troisième hypothèse de Carathéodory pour `F_A_bundle` : borne uniforme sur la boule
`‖w‖ ≤ a` (le compact `K`), pour une entrée essentiellement bornée par `umax`
(§annexe-existence-majoration-compacte). `L` est libre, sujette aux quatre inégalités
suffisantes `hLH`/`hLV`/`hLtau`/`hLP`, conformément au texte qui autorise une borne constante. -/
theorem norm_F_A_bundle_le (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (w : StateVec N d) (a umax L : ℝ)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (hLH : a ≤ L)
    (hLV : (gamma0 + gamma1 * a) * a + a + |zeta| * Real.sqrt d + umax ≤ L)
    (hLtau : alpha * Real.sqrt d + beta * a ≤ L)
    (hLP : kappa1 * a + kappa2 * a + kappa3 * a ≤ L)
    (hw : ‖w‖ ≤ a) (hu : ∀ i, ‖u t i‖ ≤ umax) :
    ‖F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t w‖ ≤ L := by
  have hLnonneg : 0 ≤ L := (norm_nonneg w).trans (hw.trans hLH)
  have hH : ‖F_A_H_fn w‖ ≤ L := (pi_norm_le_iff_of_nonneg hLnonneg).2 fun i =>
    (norm_F_A_H_le (stateVecToContinuousState w) i a
      ((norm_stateVec_le w i).2.1.trans hw)).trans hLH
  have hV : ‖F_A_V_fn G lam gamma0 gamma1 zeta u t w‖ ≤ L :=
    (pi_norm_le_iff_of_nonneg hLnonneg).2 fun i =>
      (norm_F_A_V_le G lam gamma0 gamma1 zeta u t (stateVecToContinuousState w) i a a a umax
          hlam hgamma0 hgamma1 ((norm_stateVec_le w i).2.2.1.trans hw)
          ((norm_stateVec_le w i).2.1.trans hw) ((norm_stateVec_le w i).1.trans hw)
          (hu i)).trans hLV
  have htau : ‖F_A_tau_fn G alpha beta w‖ ≤ L :=
    (pi_norm_le_iff_of_nonneg hLnonneg).2 fun i =>
      (norm_F_A_tau_le G alpha beta (stateVecToContinuousState w) i a halpha hbeta
        ((norm_stateVec_le w i).2.2.1.trans hw)).trans hLtau
  have hP : ‖F_A_P_fn kappa1 kappa2 kappa3 w‖ ≤ L :=
    (pi_norm_le_iff_of_nonneg hLnonneg).2 fun i =>
      (abs_F_A_P_le kappa1 kappa2 kappa3 (stateVecToContinuousState w) i a a a
        hkappa1 hkappa2 hkappa3 ((norm_stateVec_le w i).1.trans hw)
        ((norm_stateVec_le w i).2.1.trans hw) ((norm_stateVec_le w i).2.2.2.trans hw)).trans hLP
  change ‖(F_A_H_fn w, F_A_V_fn G lam gamma0 gamma1 zeta u t w, F_A_tau_fn G alpha beta w,
      F_A_P_fn kappa1 kappa2 kappa3 w)‖ ≤ L
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
  exact max_le hH (max_le hV (max_le htau hP))

/-! ### Deuxième hypothèse de Carathéodory : caractère localement lipschitzien
(§annexe-existence-lipschitz)

Regroupe à l'échelle `StateVec N d` les cinq points du .tex : `V↦V` (trivial, direct), `H↦tanh(ÃH)`
et `(H,V,P)↦κ₁‖H_i‖+κ₂‖V_i‖-κ₃P_i` (globalement lipschitziens, via `norm_F_A_tau_sub_le` et
`abs_F_A_P_sub_le` de `VectorField.lean`), et `(τ,V)↦Γ(τ)V`/`(τ,H)↦M(τ)H` (seuls termes
véritablement LOCAUX, via `norm_F_A_V_sub_le`, qui a besoin d'une borne `a'` sur la boule
commune aux deux points `w1`,`w2`). Comme pour `norm_F_A_bundle_le`, la constante `K` est laissée
libre, sujette à quatre inégalités suffisantes. -/

private theorem norm_stateVec_sub_le (w1 w2 : StateVec N d) (i : Fin N) :
    ‖w1.1 i - w2.1 i‖ ≤ ‖w1 - w2‖ ∧ ‖w1.2.1 i - w2.2.1 i‖ ≤ ‖w1 - w2‖ ∧
      ‖w1.2.2.1 i - w2.2.2.1 i‖ ≤ ‖w1 - w2‖ ∧ |w1.2.2.2 i - w2.2.2.2 i| ≤ ‖w1 - w2‖ := by
  have h := norm_stateVec_le (w1 - w2) i
  simpa [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply] using h

private theorem norm_stateVec_H_sub_le (w1 w2 : StateVec N d) : ‖w1.1 - w2.1‖ ≤ ‖w1 - w2‖ := by
  rw [show w1.1 - w2.1 = (w1 - w2).1 from (Prod.fst_sub w1 w2).symm]
  exact norm_fst_le (w1 - w2)

/-- Deuxième hypothèse de Carathéodory pour `F_A_bundle` : lipschitzianité uniforme de constante
`K` sur la boule commune `‖w1‖,‖w2‖ ≤ a'` (le compact `K` de l'énoncé), pour une entrée quelconque
`u` (le terme d'entrée s'annule dans toute différence à `t` fixé, donc `u` ne joue aucun rôle
ici). `K` est libre, sujette aux quatre inégalités suffisantes `hKH`/`hKV`/`hKtau`/`hKP`. -/
theorem lipschitz_F_A_bundle_le (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (t : ℝ) (w1 w2 : StateVec N d) (a' K : ℝ)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (hKH : (1 : ℝ) ≤ K)
    (hKV : gamma0 + 2 * gamma1 * a' + 1 + L_M lam * a' + |zeta| ≤ K)
    (hKtau : alpha + beta ≤ K)
    (hKP : kappa1 + kappa2 + kappa3 ≤ K)
    (hw1 : ‖w1‖ ≤ a') (hw2 : ‖w2‖ ≤ a') :
    ‖F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t w1
      - F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t w2‖
      ≤ K * ‖w1 - w2‖ := by
  have hKnonneg : (0 : ℝ) ≤ K := le_trans zero_le_one hKH
  have ha'nonneg : (0 : ℝ) ≤ a' := (norm_nonneg w1).trans hw1
  have hLMnonneg : 0 ≤ L_M lam := by
    have h1' : 0 ≤ Real.sqrt (1 + lam) := Real.sqrt_nonneg _
    have h2' : 0 ≤ lam / Real.sqrt (1 + lam) := div_nonneg hlam h1'
    have h3' : (0 : ℝ) ≤ 1 + 3 * Real.sqrt 3 / 8 := by positivity
    show 0 ≤ (lam / Real.sqrt (1 + lam)) * (1 + 3 * Real.sqrt 3 / 8)
    exact mul_nonneg h2' h3'
  have hH : ‖F_A_H_fn w1 - F_A_H_fn w2‖ ≤ K * ‖w1 - w2‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hKnonneg (norm_nonneg _))).2 fun i => ?_
    show ‖w1.2.1 i - w2.2.1 i‖ ≤ K * ‖w1 - w2‖
    exact (norm_stateVec_sub_le w1 w2 i).2.1.trans (le_mul_of_one_le_left (norm_nonneg _) hKH)
  have hV : ‖F_A_V_fn G lam gamma0 gamma1 zeta u t w1 - F_A_V_fn G lam gamma0 gamma1 zeta u t w2‖
      ≤ K * ‖w1 - w2‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hKnonneg (norm_nonneg _))).2 fun i => ?_
    show ‖F_A_V G lam gamma0 gamma1 zeta u t (stateVecToContinuousState w1) i
        - F_A_V G lam gamma0 gamma1 zeta u t (stateVecToContinuousState w2) i‖ ≤ K * ‖w1 - w2‖
    have hb1 : ‖(stateVecToContinuousState w1).tau i‖ ≤ a' :=
      (norm_stateVec_le w1 i).2.2.1.trans hw1
    have hb2 : ‖(stateVecToContinuousState w2).tau i‖ ≤ a' :=
      (norm_stateVec_le w2 i).2.2.1.trans hw2
    have hb3 : ‖(stateVecToContinuousState w1).V i‖ ≤ a' := (norm_stateVec_le w1 i).2.1.trans hw1
    have hb4 : ‖(stateVecToContinuousState w2).H i‖ ≤ a' := (norm_stateVec_le w2 i).1.trans hw2
    have hraw := norm_F_A_V_sub_le G lam gamma0 gamma1 zeta u t (stateVecToContinuousState w1)
      (stateVecToContinuousState w2) i a' a' a' hlam hgamma0 hgamma1 hb1 hb2 hb3 hb4
    have hVi : ‖(stateVecToContinuousState w1).V i - (stateVecToContinuousState w2).V i‖
        ≤ ‖w1 - w2‖ := (norm_stateVec_sub_le w1 w2 i).2.1
    have hτi : ‖(stateVecToContinuousState w1).tau i - (stateVecToContinuousState w2).tau i‖
        ≤ ‖w1 - w2‖ := (norm_stateVec_sub_le w1 w2 i).2.2.1
    have hHi : ‖(stateVecToContinuousState w1).H i - (stateVecToContinuousState w2).H i‖
        ≤ ‖w1 - w2‖ := (norm_stateVec_sub_le w1 w2 i).1
    have hHfull : ‖(stateVecToContinuousState w1).H - (stateVecToContinuousState w2).H‖
        ≤ ‖w1 - w2‖ := norm_stateVec_H_sub_le w1 w2
    have hc1 : (0 : ℝ) ≤ gamma0 + gamma1 * a' := by positivity
    have hc2 : (0 : ℝ) ≤ gamma1 * a' := mul_nonneg hgamma1 ha'nonneg
    have hc4 : (0 : ℝ) ≤ L_M lam * a' := mul_nonneg hLMnonneg ha'nonneg
    have step1 : (gamma0 + gamma1 * a')
        * ‖(stateVecToContinuousState w1).V i - (stateVecToContinuousState w2).V i‖
        ≤ (gamma0 + gamma1 * a') * ‖w1 - w2‖ := mul_le_mul_of_nonneg_left hVi hc1
    have step2 : gamma1 * a'
        * ‖(stateVecToContinuousState w1).tau i - (stateVecToContinuousState w2).tau i‖
        ≤ gamma1 * a' * ‖w1 - w2‖ := mul_le_mul_of_nonneg_left hτi hc2
    have step4 : L_M lam * a'
        * ‖(stateVecToContinuousState w1).tau i - (stateVecToContinuousState w2).tau i‖
        ≤ L_M lam * a' * ‖w1 - w2‖ := mul_le_mul_of_nonneg_left hτi hc4
    have step5 : |zeta| * ‖(stateVecToContinuousState w1).H - (stateVecToContinuousState w2).H‖
        ≤ |zeta| * ‖w1 - w2‖ := mul_le_mul_of_nonneg_left hHfull (abs_nonneg _)
    have hfinal : (gamma0 + gamma1 * a')
          * ‖(stateVecToContinuousState w1).V i - (stateVecToContinuousState w2).V i‖
        + gamma1 * a'
          * ‖(stateVecToContinuousState w1).tau i - (stateVecToContinuousState w2).tau i‖
        + (‖(stateVecToContinuousState w1).H i - (stateVecToContinuousState w2).H i‖
          + L_M lam * a'
            * ‖(stateVecToContinuousState w1).tau i - (stateVecToContinuousState w2).tau i‖)
        + |zeta| * ‖(stateVecToContinuousState w1).H - (stateVecToContinuousState w2).H‖
        ≤ (gamma0 + gamma1 * a') * ‖w1 - w2‖ + gamma1 * a' * ‖w1 - w2‖
          + (‖w1 - w2‖ + L_M lam * a' * ‖w1 - w2‖) + |zeta| * ‖w1 - w2‖ :=
      add_le_add (add_le_add (add_le_add step1 step2) (add_le_add hHi step4)) step5
    have hexpand : (gamma0 + gamma1 * a') * ‖w1 - w2‖ + gamma1 * a' * ‖w1 - w2‖
        + (‖w1 - w2‖ + L_M lam * a' * ‖w1 - w2‖) + |zeta| * ‖w1 - w2‖
        = (gamma0 + 2 * gamma1 * a' + 1 + L_M lam * a' + |zeta|) * ‖w1 - w2‖ := by ring
    rw [hexpand] at hfinal
    exact (hraw.trans hfinal).trans (mul_le_mul_of_nonneg_right hKV (norm_nonneg _))
  have htau : ‖F_A_tau_fn G alpha beta w1 - F_A_tau_fn G alpha beta w2‖ ≤ K * ‖w1 - w2‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hKnonneg (norm_nonneg _))).2 fun i => ?_
    show ‖F_A_tau G alpha beta (stateVecToContinuousState w1) i
        - F_A_tau G alpha beta (stateVecToContinuousState w2) i‖ ≤ K * ‖w1 - w2‖
    have hraw := norm_F_A_tau_sub_le G alpha beta (stateVecToContinuousState w1)
      (stateVecToContinuousState w2) i halpha hbeta
    have hHfull : ‖(stateVecToContinuousState w1).H - (stateVecToContinuousState w2).H‖
        ≤ ‖w1 - w2‖ := norm_stateVec_H_sub_le w1 w2
    have hτi : ‖(stateVecToContinuousState w1).tau i - (stateVecToContinuousState w2).tau i‖
        ≤ ‖w1 - w2‖ := (norm_stateVec_sub_le w1 w2 i).2.2.1
    have step1 : alpha * ‖(stateVecToContinuousState w1).H - (stateVecToContinuousState w2).H‖
        ≤ alpha * ‖w1 - w2‖ := mul_le_mul_of_nonneg_left hHfull halpha
    have step2 : beta
        * ‖(stateVecToContinuousState w1).tau i - (stateVecToContinuousState w2).tau i‖
        ≤ beta * ‖w1 - w2‖ := mul_le_mul_of_nonneg_left hτi hbeta
    have hfinal : alpha * ‖(stateVecToContinuousState w1).H - (stateVecToContinuousState w2).H‖
        + beta * ‖(stateVecToContinuousState w1).tau i - (stateVecToContinuousState w2).tau i‖
        ≤ alpha * ‖w1 - w2‖ + beta * ‖w1 - w2‖ := add_le_add step1 step2
    have hexpand : alpha * ‖w1 - w2‖ + beta * ‖w1 - w2‖ = (alpha + beta) * ‖w1 - w2‖ := by ring
    rw [hexpand] at hfinal
    exact (hraw.trans hfinal).trans (mul_le_mul_of_nonneg_right hKtau (norm_nonneg _))
  have hP : ‖F_A_P_fn kappa1 kappa2 kappa3 w1 - F_A_P_fn kappa1 kappa2 kappa3 w2‖
      ≤ K * ‖w1 - w2‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hKnonneg (norm_nonneg _))).2 fun i => ?_
    show |F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState w1) i
        - F_A_P kappa1 kappa2 kappa3 (stateVecToContinuousState w2) i| ≤ K * ‖w1 - w2‖
    have hraw := abs_F_A_P_sub_le kappa1 kappa2 kappa3
      ((stateVecToContinuousState w1).H i) ((stateVecToContinuousState w2).H i)
      ((stateVecToContinuousState w1).V i) ((stateVecToContinuousState w2).V i)
      ((stateVecToContinuousState w1).P i) ((stateVecToContinuousState w2).P i)
      hkappa1 hkappa2 hkappa3
    have hHi : ‖(stateVecToContinuousState w1).H i - (stateVecToContinuousState w2).H i‖
        ≤ ‖w1 - w2‖ := (norm_stateVec_sub_le w1 w2 i).1
    have hVi : ‖(stateVecToContinuousState w1).V i - (stateVecToContinuousState w2).V i‖
        ≤ ‖w1 - w2‖ := (norm_stateVec_sub_le w1 w2 i).2.1
    have hPi : |(stateVecToContinuousState w1).P i - (stateVecToContinuousState w2).P i|
        ≤ ‖w1 - w2‖ := (norm_stateVec_sub_le w1 w2 i).2.2.2
    have step1 : kappa1 * ‖(stateVecToContinuousState w1).H i - (stateVecToContinuousState w2).H i‖
        ≤ kappa1 * ‖w1 - w2‖ := mul_le_mul_of_nonneg_left hHi hkappa1
    have step2 : kappa2 * ‖(stateVecToContinuousState w1).V i - (stateVecToContinuousState w2).V i‖
        ≤ kappa2 * ‖w1 - w2‖ := mul_le_mul_of_nonneg_left hVi hkappa2
    have step3 : kappa3 * |(stateVecToContinuousState w1).P i - (stateVecToContinuousState w2).P i|
        ≤ kappa3 * ‖w1 - w2‖ := mul_le_mul_of_nonneg_left hPi hkappa3
    have hfinal : kappa1 * ‖(stateVecToContinuousState w1).H i - (stateVecToContinuousState w2).H i‖
        + kappa2 * ‖(stateVecToContinuousState w1).V i - (stateVecToContinuousState w2).V i‖
        + kappa3 * |(stateVecToContinuousState w1).P i - (stateVecToContinuousState w2).P i|
        ≤ kappa1 * ‖w1 - w2‖ + kappa2 * ‖w1 - w2‖ + kappa3 * ‖w1 - w2‖ :=
      add_le_add (add_le_add step1 step2) step3
    have hexpand : kappa1 * ‖w1 - w2‖ + kappa2 * ‖w1 - w2‖ + kappa3 * ‖w1 - w2‖
        = (kappa1 + kappa2 + kappa3) * ‖w1 - w2‖ := by ring
    rw [hexpand] at hfinal
    exact (hraw.trans hfinal).trans (mul_le_mul_of_nonneg_right hKP (norm_nonneg _))
  change ‖(F_A_H_fn w1, F_A_V_fn G lam gamma0 gamma1 zeta u t w1, F_A_tau_fn G alpha beta w1,
      F_A_P_fn kappa1 kappa2 kappa3 w1)
    - (F_A_H_fn w2, F_A_V_fn G lam gamma0 gamma1 zeta u t w2, F_A_tau_fn G alpha beta w2,
      F_A_P_fn kappa1 kappa2 kappa3 w2)‖ ≤ K * ‖w1 - w2‖
  rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.norm_def, Prod.norm_def, Prod.norm_def]
  exact max_le hH (max_le hV (max_le htau hP))

/-! ### Assemblage final : instance de `IsCaratheodoryPicardLindelof` pour `F_A_bundle`
(§annexe-existence-locale)

Combine les trois hypothèses de Carathéodory établies ci-dessus (`isCaratheodory_F_A_bundle`,
`norm_F_A_bundle_le`, `lipschitz_F_A_bundle_le`) en une instance de la structure
`IsCaratheodoryPicardLindelof` (`IWS/Core/CaratheodoryPicardLindelof.lean`), pour un état initial
`x₀` et un rayon `a` donnés — c'est l'énoncé même de `prop:A-existence-unicite-locale` : « pour
tout graphe fixé, toute condition initiale continue `z(t₀)=z₀` et toute entrée mesurable
essentiellement bornée, il existe une solution locale absolument continue ». Le rayon `a'` de
`norm_F_A_bundle_le`/`lipschitz_F_A_bundle_le` (boule autour de l'ORIGINE) devient ici `‖x₀‖+a`
(boule `closedBall x₀ a`, via l'inégalité triangulaire `norm_le_of_mem_closedBall`). `mul_max_le`
(purement arithmétique sur l'intervalle de temps, indépendant de `F_A_bundle`) est repris tel
quel comme hypothèse. Simplification mineure par rapport au texte : `hu_umax` borne `u` pour TOUT
`t` (pas seulement presque partout) — suffisant puisque le texte autorise déjà une borne `m_K(t)`
constante, et cohérent avec `hu` (mesurabilité de `u`, déjà exigée pour tout `t` ailleurs dans ce
fichier). -/

theorem isCaratheodoryPicardLindelof_F_A_bundle (G : Graph N)
    (lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 : ℝ)
    (u : ℝ → Fin N → InternalVec d) (hu : ∀ i, Measurable (fun t => u t i))
    (umax : ℝ) (hu_umax : ∀ t i, ‖u t i‖ ≤ umax)
    {tmin tmax : ℝ} (t₀ : Set.Icc tmin tmax) (x₀ : StateVec N d) (a r L K : ℝ≥0)
    (hlam : 0 ≤ lam) (hgamma0 : 0 ≤ gamma0) (hgamma1 : 0 ≤ gamma1)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hkappa1 : 0 ≤ kappa1) (hkappa2 : 0 ≤ kappa2) (hkappa3 : 0 ≤ kappa3)
    (hLH : ‖x₀‖ + (a : ℝ) ≤ (L : ℝ))
    (hLV : (gamma0 + gamma1 * (‖x₀‖ + a)) * (‖x₀‖ + a) + (‖x₀‖ + a)
      + |zeta| * Real.sqrt d + umax ≤ (L : ℝ))
    (hLtau : alpha * Real.sqrt d + beta * (‖x₀‖ + a) ≤ (L : ℝ))
    (hLP : kappa1 * (‖x₀‖ + a) + kappa2 * (‖x₀‖ + a) + kappa3 * (‖x₀‖ + a) ≤ (L : ℝ))
    (hKH : (1 : ℝ) ≤ (K : ℝ))
    (hKV : gamma0 + 2 * gamma1 * (‖x₀‖ + a) + 1 + L_M lam * (‖x₀‖ + a) + |zeta| ≤ (K : ℝ))
    (hKtau : alpha + beta ≤ (K : ℝ))
    (hKP : kappa1 + kappa2 + kappa3 ≤ (K : ℝ))
    (hmul : (L : ℝ) * max (tmax - (t₀ : ℝ)) ((t₀ : ℝ) - tmin) ≤ (a : ℝ) - (r : ℝ)) :
    IsCaratheodoryPicardLindelof
      (F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u) t₀ x₀ a r L K where
  caratheodory :=
    isCaratheodory_F_A_bundle G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 hlam u hu
  lipschitzOnWith := Filter.Eventually.of_forall fun t =>
    LipschitzOnWith.of_dist_le_mul fun w1 hw1 w2 hw2 => by
      rw [dist_eq_norm, dist_eq_norm]
      exact lipschitz_F_A_bundle_le G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t
        w1 w2 (‖x₀‖ + (a : ℝ)) (K : ℝ) hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
        hKH hKV hKtau hKP (norm_le_of_mem_closedBall hw1) (norm_le_of_mem_closedBall hw2)
  norm_le := Filter.Eventually.of_forall fun t w hw =>
    norm_F_A_bundle_le G lam gamma0 gamma1 alpha beta zeta kappa1 kappa2 kappa3 u t w
      (‖x₀‖ + (a : ℝ)) umax (L : ℝ) hlam hgamma0 hgamma1 halpha hbeta hkappa1 hkappa2 hkappa3
      hLH hLV hLtau hLP (norm_le_of_mem_closedBall hw) (hu_umax t)
  mul_max_le := hmul

end IWS
