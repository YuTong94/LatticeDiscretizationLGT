import KSRefinement.TrackForce

/-!
# The small quaternion velocity solving the endpoint problem

The estimates hold on an open neighborhood of the physical pairs.
They use only the supremum norm and fixed coefficients.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

open scoped NNReal

structure Window (X Y : Frame N) (s : ℝ) : Prop where
  base : ‖X‖ < 3/2
  endpt : ‖Y-X‖ < 1/128
  time : |s| < 1/128

structure Solves (X Y : Frame N) (s : ℝ) (P : Motion N) : Prop where
  small : ‖P‖ ≤ 1/32
  equation : step X Y s P = P

theorem Window.exists (h : Window X Y s) : ∃ P, Solves X Y s P := by
  let S := closedBall (0 : Motion N) (1/32)
  have h₀ : (0 : Motion N) ∈ S := mem_closedBall_self (by norm_num)
  have hm : MapsTo (step X Y s) S S := by
    intro v hv
    exact mem_closedBall_zero_iff.mpr ((step_le h.base.le h.endpt.le h.time.le
      (mem_closedBall_zero_iff.mp hv)).trans (by norm_num))
  have hc : ContractingWith (⟨1/2,by norm_num⟩ : ℝ≥0) (hm.restrict (step X Y s) S S) := by
    refine ⟨show (1:ℝ)/2 < 1 by norm_num,LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    change dist (step X Y s v.val) (step X Y s w.val) ≤ 1/2 * dist v.val w.val
    rw [dist_eq_norm,dist_eq_norm]
    exact step_sub h.base.le Y h.time.le (mem_closedBall_zero_iff.mp v.property)
      (mem_closedBall_zero_iff.mp w.property)
  obtain ⟨v,hv,he,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hm hc h₀ (edist_ne_top _ _)
  exact ⟨v,mem_closedBall_zero_iff.mp hv,he⟩

theorem Solves.unique (hp : Solves X Y s P) (hr : Solves X Y s R)
    (h : Window X Y s) : P = R := by
  have hi := step_sub h.base.le Y h.time.le hp.small hr.small
  rw [hp.equation,hr.equation] at hi
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (P-R)]))

def speed (X Y : Frame N) (s : ℝ) := if h : Window X Y s then h.exists.choose else 0

def path (X Y : Frame N) (s : ℝ) := position X (speed X Y s)

theorem Window.solves (h : Window X Y s) : Solves X Y s (speed X Y s) := by
  rw [speed,dite_eq_left h]
  exact h.exists.choose_spec

theorem Solves.bound (hp : Solves X Y s P) (h : Window X Y s) : ‖P‖ ≤ 5/256 := by
  exact hp.equation ▸ step_le h.base.le h.endpt.le h.time.le hp.small

theorem Solves.average_eq (h : Solves X Y s P) : average P = Y-X := by
  have he := congrArg average h.equation
  simpa only [step,map_add,average_fix,average_green,add_zero] using he.symm

theorem Solves.ends (h : Solves X Y s P) : atTime 1 (position X P) = Y := by
  rw [stop,h.average_eq,add_sub_cancel]

theorem Solves.slope (h : Solves X Y s P) (e : Link N) :
    Slope (P e) (rhs X s P e) := by
  have he : flat (Y e - X e) + pin (rhs X s P e) = P e := congrFun h.equation e
  simpa only [he,zero_add] using (slope_flat (Y e-X e)).add (slope_pin (rhs X s P e))

theorem Solves.iterate (h : Solves X Y s P) (hw : Window X Y s) (n : ℕ) :
    let v := (step X Y s)^[n] 0
    ‖v‖ ≤ 1/32 ∧ ‖v-P‖ ≤ (1/2:ℝ)^n * (1/32) := by
  induction n with
  | zero => simpa using And.intro (by norm_num : (0:ℝ) ≤ 1/32) h.small
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(step_le hw.base.le hw.endpt.le hw.time.le ih.1).trans (by norm_num),?_⟩
    have hi := step_sub hw.base.le Y hw.time.le ih.1 h.small
    rw [h.equation] at hi
    rw [pow_succ',mul_assoc]
    exact hi.trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))

theorem window {x : Angular N} (hs : |s| < 1/128) (V : Config N) (hx : ‖x‖ < 1/384) :
    Window (base V) (base (terminal V x)) s := by
  refine ⟨(base_le V).trans_lt (by norm_num),?_,hs⟩
  refine (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/128)).mpr fun e => ?_
  change ‖((Cube.rotate (colors x e) * V e.1 e.2 : SU2) : Quat) - (V e.1 e.2 : Quat)‖ < _
  rw [← Axial.gap_ratio,mul_inv_cancel_right]
  exact (rotate_gap _).trans_lt ((mul_lt_mul_of_pos_left
    ((colors_norm_lt (by norm_num : (0:ℝ) < 1/384)).mp hx e) (by norm_num : (0:ℝ) < 3)).trans_le
    (by norm_num))

end KS.Microscopic.Path
