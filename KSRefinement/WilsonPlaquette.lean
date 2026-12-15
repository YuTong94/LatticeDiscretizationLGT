import KSRefinement.WilsonMotion

/-!
# The exact two-dimensional plaquette equation

Two of the four differences multiply the plaquette on the left and
two on the right. No commutation of quaternion factors is used.
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set
variable {V : ℝ → Config N} {t r : ℝ} {s : Set ℝ} {x : Vertex N}
  {a b : ℝ → SU2} {v w : Quat}

variable (U : Config N)

def leftFlux (x : Vertex N) :=
  (bwd U x 1 (flux U) - flux U x) + (fwd U x 0 (flux U) - flux U x)

def rightFlux (x : Vertex N) :=
  (bwd U x 0 (flux U) - flux U x) + (fwd U x 1 (flux U) - flux U x)

def squareRate (x : Vertex N) :=
  leftFlux U x * square U x + square U x * rightFlux U x

omit [NeZero N] in
theorem Motion.lower (h : Motion V r s t) (x : Vertex N) :
    Moves (fun u => V u x 0 * V u (x+axis 0) 1) (leftFlux (V t) x) r s t := by
  have hd := (h.east x).mul (h.north (x+axis 0))
  rw [speedY,carry_sub,bwd,show x+axis 0-axis 0=x by abel,carry_cancel] at hd
  exact hd

omit [NeZero N] in
theorem Motion.upper (h : Motion V r s t) (x : Vertex N) :
    Moves (fun u => V u x 1 * V u (x+axis 1) 0) (-rightFlux (V t) x) r s t := by
  have hd := (h.north x).mul (h.east (x+axis 1))
  rw [speedX,carry_sub,bwd,show x+axis 1-axis 1=x by abel,carry_cancel] at hd
  rw [rightFlux,neg_add,neg_sub,neg_sub]
  exact hd

omit [NeZero N] in
theorem right_skew (x : Vertex N) : star (rightFlux U x) = -rightFlux U x := by
  simp only [rightFlux,bwd,fwd,star_add,star_sub,carry_star,flux,Quaternion.im_star,carry_neg]
  abel

omit [NeZero N] in
theorem Motion.square (h : Motion V r s t) (x : Vertex N) :
    HasDerivWithinAt (fun u => WilsonHeat.square (V u) x) (r • squareRate (V t) x) s t := by
  have hd := (h.lower x).close (h.upper x) (by rw [star_neg,right_skew])
  dsimp only at hd
  rw [mul_neg,sub_neg_eq_add] at hd
  exact hd

def realPart : Quat →L[ℝ] ℝ :=
  ⟨QuaternionAlgebra.reₗ (-1:ℝ) 0 (-1), Quaternion.continuous_re⟩

def loss (x : Vertex N) := 1 - (square U x).re

omit [NeZero N] in
theorem Motion.loss (h : Motion V r s t) (x : Vertex N) :
    HasDerivWithinAt (fun u => WilsonHeat.loss (V u) x) (-(r*(squareRate (V t) x).re)) s t := by
  have hd := realPart.hasFDerivAt.comp_hasDerivWithinAt t (h.square x)
  rw [map_smul,smul_eq_mul] at hd
  exact hd.const_sub 1

end KS.WilsonHeat
