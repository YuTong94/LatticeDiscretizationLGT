import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-dimensional hypotheses for the inverse estimates
The real index contains the cell and the internal component. A pseudometric
allows different components at one site to have zero separation.
-/
noncomputable section
namespace KS.Decay
open Finset Real

variable {X : Type} [Fintype X]

def mass (v : X → ℝ) := ∑ i, (v i)^2

def quad (H : Matrix X X ℝ) (v : X → ℝ) :=
  ∑ i, ∑ j, v i * H i j * v j

def Gap (g : ℝ) (H : Matrix X X ℝ) : Prop :=
  ∀ v : X → ℝ, g * mass v ≤ quad H v

def shift [DecidableEq X] (H : Matrix X X ℝ) (u : ℝ) :=
  H + u • (1 : Matrix X X ℝ)

def Rows [PseudoMetricSpace X] (μ C : ℝ) (H : Matrix X X ℝ) : Prop :=
  ∀ i, ∑ j, exp (μ * dist i j) * |H i j| ≤ C

end KS.Decay
