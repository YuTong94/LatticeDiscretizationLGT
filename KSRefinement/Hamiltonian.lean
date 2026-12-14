import KSRefinement.Energy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Kogut–Susskind differential expression on link wavefunctions

We use the three imaginary unit quaternions, with half angles for the
Casimir metric. Changing the order and signs of the Pauli basis leaves
the sum of squares unchanged. The operators below act on representatives.
The spectral application requires derivatives on those representatives.
-/

noncomputable section
namespace KS.Hamiltonian
open Wilson Energy Real

/-- Orthonormal imaginary axes in round coordinates. -/
def axisQ (j : Fin 3) : Quaternion ℝ :=
  ![⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩] j

private theorem one_components : (1 : Quaternion ℝ) = ⟨1,0,0,0⟩ := rfl

theorem axisQ_sq (j : Fin 3) : axisQ j * axisQ j = -1 := by
  fin_cases j <;> ext <;> norm_num [axisQ, one_components, Quaternion.mul_re, Quaternion.mul_imI,
    Quaternion.mul_imJ, Quaternion.mul_imK] <;> rfl

def circle (j : Fin 3) (t : ℝ) : Quaternion ℝ :=
  cos (t / 2) • (1 : Quaternion ℝ) + sin (t / 2) • axisQ j

theorem circle_unit (j : Fin 3) (t : ℝ) : circle j t ∈ unitary (Quaternion ℝ) := by
  have h : Quaternion.normSq (circle j t) = 1 := by
    rw [Quaternion.normSq_def']
    fin_cases j <;> simp [circle, axisQ, sq, one_components] <;>
      nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  simp [unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, h]

theorem circle_deriv (j : Fin 3) : HasDerivAt (circle j) ((1/2:ℝ) • axisQ j) 0 := by
  have ht := (hasDerivAt_id (0:ℝ)).div_const 2
  simpa [circle] using (ht.cos.smul_const (1 : Quaternion ℝ)).add
    (ht.sin.smul_const (axisQ j))

variable {n : ℕ}

/-- Left translation on exactly one link. -/
def turn (e : Link n) (j : Fin 3) (t : ℝ) (U : Config n) : Config n :=
  fun x i => if (x,i) = e then (⟨circle j t, circle_unit j t⟩ : SU2) * U x i else U x i

@[simp] theorem turn_zero (e : Link n) (j : Fin 3) (U : Config n) : turn e j 0 U = U := by
  have h : (⟨circle j 0, circle_unit j 0⟩ : SU2) = 1 := by
    apply Subtype.ext
    change circle j 0 = 1
    simp [circle]
  funext x i
  simp [turn, h]

abbrev Wave (n : ℕ) := Config n → ℂ

def D (e : Link n) (j : Fin 3) (f : Wave n) : Wave n :=
  fun U => deriv (fun t => f (turn e j t U)) 0

def casimir (e : Link n) (f : Wave n) : Wave n :=
  fun U => -∑ j : Fin 3, D e j (D e j f) U

/-- Derivatives used in the differential expression must exist at every link. -/
def Domain (f : Wave n) : Prop :=
  ∀ (e : Link n) j U, DifferentiableAt ℝ (fun t => f (turn e j t U)) 0 ∧
    DifferentiableAt ℝ (fun t => D e j f (turn e j t U)) 0

/-- The value of an arbitrary real-linear coordinate of one link. -/
def coeff (e : Link n) (L : Quaternion ℝ →L[ℝ] ℂ) : Wave n :=
  fun U => L (U e.1 e.2 : Quaternion ℝ)

private theorem coeff_deriv (e : Link n) (L : Quaternion ℝ →L[ℝ] ℂ) (j : Fin 3)
    (U : Config n) :
    HasDerivAt (fun t => coeff e L (turn e j t U))
      (L (((1/2:ℝ) • axisQ j) * (U e.1 e.2 : Quaternion ℝ))) 0 := by
  have h := L.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((circle_deriv j).mul_const (U e.1 e.2 : Quaternion ℝ))
  simpa only [coeff, turn, Prod.mk.eta, if_true, Function.comp_def] using h

/-- The spin-1/2 test gives the eigenvalue 3/4 for each fundamental coordinate. -/
theorem casimir_coeff (e : Link n) (L : Quaternion ℝ →L[ℝ] ℂ) (U : Config n) :
    casimir e (coeff e L) U = (3/4:ℂ) * coeff e L U := by
  have second (j : Fin 3) : D e j (D e j (coeff e L)) U = -(1/4:ℂ) * coeff e L U := by
    let q := (1/2:ℝ) • axisQ j
    let M := L.comp (ContinuousLinearMap.mul ℝ (Quaternion ℝ) q)
    have he : D e j (coeff e L) = coeff e M :=
      funext fun V => (coeff_deriv e L j V).deriv
    rw [he]
    change deriv _ _ = _
    rw [(coeff_deriv e M j U).deriv]
    change L (q * (q * (U e.1 e.2 : Quaternion ℝ))) = _ * L _
    rw [← mul_assoc]
    have hq : q * q = (-1/4:ℝ) • (1 : Quaternion ℝ) := by
      unfold q
      rw [smul_mul_assoc, mul_smul_comm, axisQ_sq, smul_smul, smul_neg, ← neg_smul]
      norm_num
    rw [hq, smul_mul_assoc, one_mul, map_smul, Complex.real_smul]
    norm_num
  simp only [casimir, second, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

variable [NeZero n]

/-- The magnetic multiplier uses the same plaquette energy as the Wilson flow. -/
def H (G a : ℝ) (f : Wave n) : Wave n := fun U =>
  (G / 2 : ℝ) • (∑ e : Link n, casimir e f U) + (4 / (G * a^2) * energy U : ℝ) • f U

theorem bare_coupling {G a : ℝ} (ha : 0 < a) (f : Wave n) (U : Config n) :
    let gSq := G * a
    H G a f U = (gSq / (2*a)) • (∑ e : Link n, casimir e f U) +
      (2 / (gSq*a) * (2 * energy U)) • f U := by
  dsimp only [H]
  rw [show G * a / (2 * a) = G / 2 by field_simp; ring,
    show 2 / (G * a * a) * (2 * energy U) = 4 / (G * a^2) * energy U by
      rw [mul_assoc G, ← sq]; ring]

end KS.Hamiltonian
