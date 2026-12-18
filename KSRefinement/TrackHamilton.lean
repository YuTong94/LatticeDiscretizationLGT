import KSRefinement.TrackBoundary

/-!
# Hamilton–Jacobi equation in the physical left generators
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

open Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {x : E}
  {A B C D : ℝ} {f g : E → Motion N} {a : E → ℝ}

variable {p : Data N} {v : ℝ → Motion N} {l : ℝ}

variable {W' : ℝ → Config N} {τ : ℝ → ℝ}

open Hamiltonian
variable {e : Link N} {j : Fin 3}

def basis (X : Frame N) (e : Link N) (j : Fin 3) : Frame N :=
  fun l => if l = e then Axial.gen j * X e else 0

theorem basis_le (h : ‖X‖ ≤ 1) (e : Link N) (j : Fin 3) : ‖basis X e j‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => ?_
  rw [basis]
  split
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Axial.gen_norm _)).trans ((norm_le_pi_norm X _).trans h)
  simp

omit [NeZero N] in
theorem turn_base (W : Config N) (e : Link N) (j : Fin 3) :
    HasDerivAt (fun t => base (turn e j t W)) (basis (base W) e j) 0 := by
  rw [hasDerivAt_pi]
  intro l
  by_cases hl : l = e
  · subst l
    simp only [base,basis,turn,ite_true,Submonoid.coe_mul]
    exact (circle_deriv j).mul_const _
  simp only [base,basis,turn,ite_eq_right hl]
  exact hasDerivAt_const _ _

theorem basis_read (X Y : Frame N) (e : Link N) (j : Fin 3) :
    innerSum Y (basis X e j) = ⟪Y e,Axial.gen j * X e⟫ := by
  rw [innerSum,sum_eq_single e]
  · simp [basis]
  · intro i _ hi; simp [basis,hi]
  simp

theorem left_coord (q v : Quat) (j : Fin 3) :
    4*⟪v,Axial.gen j * q⟫ = Axial.tangentCoord j (v * star q) := by
  rw [real_inner_comm (Axial.gen j*q),right_pair,real_inner_comm (Axial.gen j),
    Axial.gen,real_inner_smul_left,Axial.tangentCoord]
  ring

theorem square_coord (z : Quat) (hz : z.re = 0) :
    ∑ j, (Axial.tangentCoord j z)^2 = 4*‖z‖^2 := by
  rw [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
  simp [Fin.sum_univ_three,Axial.tangentCoord,axisQ,Quaternion.inner_def,hz]
  ring

theorem coordinate_norm (q v : Quat) (hq : ‖q‖ = 1) (ht : ⟪q,v⟫ = 0) :
    ∑ j, (Axial.tangentCoord j (v * star q))^2 = 4*‖v‖^2 := by
  rw [square_coord, norm_mul,norm_star,hq,mul_one]
  rw [← Quaternion.inner_def,real_inner_comm]
  exact ht

def drive (p : Data N) (i : Link N × Fin 3) :=
  Axial.tangentCoord i.2 (momentum p i.1 * star (p.2.1 i.1))

theorem Within.terminal_tangent (h : Within (inputs U W s)) (e : Link N) :
    ⟪base W e,momentum (inputs U W s) e⟫ = 0 := by
  have ht := h.critical.unit.tangent h.critical.position e 1
  have he : atTime 1 (move (inputs U W s)) = base W := (Window.solves h).ends
  rw [← at_time,he] at ht
  exact ht

theorem Within.drive_square (h : Within (inputs U W s)) :
    ∑ e : Link N, ∑ j, (drive (inputs U W s) (e,j))^2 = 4*kinetic (run (inputs U W s)) 1 := by
  rw [kinetic,pairing_at,innerSum,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [real_inner_self_eq_norm_sq]
  exact coordinate_norm (base W e) (momentum (inputs U W s) e)
    (Axial.unit_norm (W e.1 e.2)) (h.terminal_tangent e)

theorem Within.action_diff (h : Within (inputs U W s)) (e : Link N) (j : Fin 3) :
    HasDerivAt (fun t => action U s (turn e j t W))
      (drive (inputs U W s) (e,j) / s) 0 := by
  have hv := action_endpoint (W' := fun t => turn e j t W)
    (U := U) (s := s) (by simpa only [turn_zero] using h) (turn_base W e j)
  simp only [turn_zero,basis_read,left_coord] at hv
  exact hv

theorem Within.hamilton (h : Within (inputs U W s)) :
    partialTime U s W + Microscopic.pairing (action U s) (action U s) W / 2 = 4*energy W := by
  have he (e : Link N) (j : Fin 3) : diff e j (action U s) W =
      drive (inputs U W s) (e,j)/s := (h.action_diff e j).deriv
  simp only [Microscopic.pairing,he,← sq,div_pow,← sum_div]
  rw [h.drive_square,partialTime]
  ring

theorem Within.drive_bound (h : Within (inputs U W s)) (e : Link N) (j : Fin 3) :
    |drive (inputs U W s) (e,j)| ≤ 1 := by
  refine (Axial.tangent_le _ _).trans ?_
  change 2 * ‖momentum _ e * star (base W e)‖ ≤ 1
  rw [norm_mul,norm_star,show ‖base W e‖ = 1 from Axial.unit_norm _,mul_one]
  have hh : ‖momentum (inputs U W s) e‖ ≤ 1/32 := (norm_le_pi_norm _ _).trans
    ((at_le _ _).trans h.small.le)
  linarith only [hh]

end KS.Microscopic.Path
