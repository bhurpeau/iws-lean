import IWS.Core.VectorField
import IWS.Vendor.Caratheodory
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
set_option linter.style.header false

namespace IWS

open scoped Matrix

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

end IWS
