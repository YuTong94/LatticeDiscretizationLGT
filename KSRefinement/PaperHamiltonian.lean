import KSRefinement.PaperPauli
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Electric and magnetic normalizations

Write the differential expression in the Pauli convention and in terms
of the unnormalized two-dimensional complex trace. The electric
identity is accompanied by existence of the requisite derivatives on
the domain used by the spectral construction.
-/

noncomputable section
namespace KS.Paper
open Wilson Hamiltonian Energy
variable {n : ℕ}

/-- Left translation of exactly one oriented bond. -/
def rotate (e : Link n) (j : Fin 3) (t : ℝ) (U : Config n) : Config n :=
  fun x i => if (x,i) = e then rotation j t * U x i else U x i

theorem rotate_matrix (e : Link n) (j : Fin 3) (t : ℝ) (U : Config n)
    (x : Vertex n) (i : Fin 2) :
    fundamental (rotate e j t U x i) =
      if (x,i) = e then NormedSpace.exp ℝ (t • T j) * fundamental (U x i)
      else fundamental (U x i) := by
  unfold rotate
  split
  · rw [fundamental_mul,rotation_matrix]
  · rfl

def pauliD (e : Link n) (j : Fin 3) (f : Wave n) : Wave n :=
  fun U => deriv (fun t => f (rotate e j t U)) 0

theorem pauliD_eq (e : Link n) (j : Fin 3) (f : Wave n) (U : Config n) :
    pauliD e j f U = -D e j.rev f U := by
  change deriv (fun t => f (turn e j.rev (-t) U)) 0 = _
  rw [deriv_comp_neg (fun t => f (turn e j.rev t U)),neg_zero]
  rfl

theorem second (e : Link n) (j : Fin 3) (f : Wave n) (U : Config n) :
    pauliD e j (pauliD e j f) U = D e j.rev (D e j.rev f) U := by
  rw [pauliD_eq]
  unfold D
  simp_rw [pauliD_eq]
  rw [deriv.neg,neg_neg]
  rfl

theorem derivatives {f : Wave n} (hf : Domain f) (e : Link n) (j : Fin 3) (U : Config n) :
    DifferentiableAt ℝ (fun t => f (rotate e j t U)) 0 ∧
    DifferentiableAt ℝ (fun t => pauliD e j f (rotate e j t U)) 0 := by
  obtain ⟨h,h'⟩ := hf e j.rev U
  change DifferentiableAt ℝ (fun t => f (turn e j.rev (-t) U)) 0 ∧
    DifferentiableAt ℝ (fun t => pauliD e j f (turn e j.rev (-t) U)) 0
  simp_rw [pauliD_eq]
  constructor
  · exact (differentiableAt_comp_neg (f := fun t => f (turn e j.rev t U)) (a := 0)).mpr
      (by simpa only [neg_zero] using h)
  · apply DifferentiableAt.neg
    exact (differentiableAt_comp_neg (f := fun t => D e j.rev f (turn e j.rev t U))
      (a := 0)).mpr (by simpa only [neg_zero] using h')

theorem electric (e : Link n) (f : Wave n) (U : Config n) :
    Hamiltonian.casimir e f U = -∑ j : Fin 3, pauliD e j (pauliD e j f) U := by
  simp only [Hamiltonian.casimir,second]
  exact congrArg Neg.neg (Equiv.sum_comp Fin.revPerm (fun j => D e j (D e j f) U)).symm

variable [NeZero n]

theorem magnetic (U : Config n) :
    ∑ x : Vertex n, (2 - (fundamental (holonomy U (rectangle x 1 1))).trace) =
      ((2 * Energy.energy U : ℝ) : ℂ) := by
  simp only [Energy.energy,Finset.mul_sum,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_ofNat,Complex.ofReal_one,fundamental_trace,
    mul_sub,mul_one]

theorem hamiltonian {a : ℝ} (ha : 0 < a) (G : ℝ) (f : Wave n) (U : Config n) :
    let g₂ := G * a
    H G a f U =
      ((g₂ / (2*a) : ℝ) : ℂ) * (∑ e : Link n, -∑ j : Fin 3, pauliD e j (pauliD e j f) U) +
      ((2 / (g₂*a) : ℝ) : ℂ) * (∑ x : Vertex n,
        (2 - (fundamental (holonomy U (rectangle x 1 1))).trace)) * f U := by
  rw [bare_coupling ha,magnetic]
  simp only [electric,Complex.real_smul,Complex.ofReal_mul]

end KS.Paper
