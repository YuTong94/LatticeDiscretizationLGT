import KSRefinement.TrackEnergy

/-!
# Tangent variations of quaternion paths

A continuous derivative on the interval is determined by its
interior restriction. Orthogonality therefore holds at both endpoints.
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

def Moves (Q P : Motion N) := ∀ e, Slope (Q e) (P e)

def Tangent (Q H : Motion N) := ∀ e t, ⟪Q e t,H e t⟫ = 0

def Unit (Q : Motion N) := ∀ e t, ‖Q e t‖ = 1

theorem Slope.unique {f g h : Track E} (hg : Slope f g) (hh : Slope f h) : g = h := by
  have he : EqOn (extend g) (extend h) (Ioo (0:ℝ) 1) :=
    fun t ht => (hg t ht).unique (hh t ht)
  have hi := he.closure (continuous_extend g) (continuous_extend h)
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hi
  exact ContinuousMap.ext fun t => by simpa using hi t.property

theorem Slope.constant {f : Track E} (h : Slope f 0) [CompleteSpace E] : f = flat (f 1) := by
  have he (t : Time) : f t = f 0 := sub_eq_zero.mp (by rw [← h.integral,map_zero]; rfl)
  exact ContinuousMap.ext fun t => (he t).trans (he 1).symm

omit [NeZero N] in
theorem Unit.tangent (hq : Unit Q) (hv : Moves Q P) : Tangent Q P := by
  intro e t
  have hh := slope_defect (hv e)
  have hz : defect (Q e) = flat 0 := ContinuousMap.ext fun t => by
    rw [defect_at,hq,flat_at]; norm_num
  rw [hz] at hh
  have he : (2:ℝ) * ⟪P e t,Q e t⟫ = 0 := DFunLike.congr_fun (hh.unique (slope_flat _)) t
  rw [real_inner_comm]
  linarith only [he]

omit [NeZero N] in
theorem orthogonal_jet (hq : Unit Q) (ht : Tangent Q H) (P : Motion N)
    (s : ℝ) (e : Link N) (t : Time) :
    ⟪acceleration s Q P e t,H e t⟫ = -s^2 * ⟪staple Q e t,H e t⟫ := by
  rw [acceleration_at,accel,project,inner_sub_left,real_inner_smul_left,ht,
    real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,ht,hq]
  ring

theorem projected (hq : Unit Q) (ht : Tangent Q H) (P : Motion N) (s : ℝ) :
    pairing (acceleration s Q P) H = (-s^2:ℝ) • pairing (staple Q) H := by
  apply ContinuousMap.ext
  intro t
  simp only [pairing_at,ContinuousMap.smul_apply,innerSum,at_time,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun e _ => orthogonal_jet hq ht P s e t

theorem pairing_symm (P Q : Motion N) : pairing P Q = pairing Q P := by
  apply ContinuousMap.ext
  intro t
  rw [pairing_at,pairing_at]
  exact sum_congr rfl fun e _ => real_inner_comm _ _

theorem Moves.pair (h : Moves Q P) (k : Moves H R) :
    Slope (pairing Q H) (pairing P H + pairing Q R) := by
  intro t ht
  have he : ∀ (a b : Motion N), extend (pairing a b) = fun y => ∑ e,
      extend (dot (a e) (b e)) y := by
    intro a b
    funext y
    rw [extend,pairing,ContinuousMap.sum_apply]
    rfl
  change HasDerivAt _ (extend (pairing P H) t + extend (pairing Q R) t) t
  rw [he,he,he,← sum_add_distrib]
  exact HasDerivAt.sum fun e _ => ((h e).dot_rule (k e)) t ht

theorem Moves.square (h : Moves Q P) : Slope (kinetic Q) ((2:ℝ) • pairing Q P) := by
  rw [kinetic,two_smul,← pairing_symm P Q]
  have hi := h.pair h
  rwa [pairing_symm Q P] at hi

theorem Moves.magnetic (h : Moves Q P) : Slope (spatial Q) (-pairing (staple Q) P) := by
  intro t ht
  let F := fun y => atTime (projIcc 0 1 zero_le_one y) Q
  have he : extend (spatial Q) = fun y => Path.magnetic (F y) := funext fun y =>
    spatial_at Q _
  rw [he]
  have hh := magnetic_deriv (F := F) (Y := atTime (projIcc 0 1 zero_le_one t) P)
    (fun e => h e t ht)
  change HasDerivAt _ (-(pairing (staple Q) P (projIcc 0 1 zero_le_one t))) _
  rw [pairing_at]
  exact hh

end KS.Microscopic.Path
