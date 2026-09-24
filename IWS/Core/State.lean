-- ===== EuclideanSpace / PiLp (InternalVec d := EuclideanSpace ℝ (Fin d)) =====
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp

-- ===== SimpleGraph =====
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite

-- ===== Matrix =====
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

-- ===== Real hyperbolic trig (tanh / cosh / sinh) =====
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

-- ===== Real.exp / Real.sqrt =====
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt

-- ===== Calculus: HasDerivAt and its combinators =====
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

-- ===== MeanValue / Convex =====
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic

-- ===== IntervalIntegral =====
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

-- ===== Finset / BigOperators =====
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

-- ===== Norm inequalities =====
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real

-- ===== Filters (Filter.Eventually.of_forall) =====
import Mathlib.Order.Filter.Basic

-- ===== Tactiques =====
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option linter.style.header false
namespace IWS

variable {N d : ℕ}

abbrev InternalVec (d : ℕ) :=
  EuclideanSpace ℝ (Fin d)

structure ContinuousState (N d : ℕ) where
  H : Fin N → InternalVec d
  V : Fin N → InternalVec d
  tau : Fin N → InternalVec d
  P : Fin N → ℝ

variable (z : ContinuousState N d)
variable (i : Fin N)

def ContinuousState.Admissible (z : ContinuousState N d) : Prop :=
  ∀ i, 0 ≤ z.P i

abbrev Graph (N : ℕ) :=
  SimpleGraph (Fin N)

variable (G : Graph N)

example (G : Graph N) (i : Fin N) :
    ¬ G.Adj i i := by
  exact G.loopless.irrefl i

example (G : Graph N) (i j : Fin N)
    (h : G.Adj i j) :
    G.Adj j i := by
  exact G.symm.symm i j h

end IWS
