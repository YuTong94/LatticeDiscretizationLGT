import KSRefinement.LinkJacobian
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Translation between overlapping SU(2) patches

We use a single radius for both directions of the coordinate change.
The derivative of any overlap preserves the local volume density.
-/
noncomputable section
namespace KS.Cube
open Wilson Axial MeasureTheory Set Metric Filter Topology
open scoped ENNReal

def patch (d : ℝ) := {g : SU2 | gap g < Chart.width/4 ∧ ‖angle g‖ < d}

theorem open_patch (d : ℝ) : IsOpen (patch d) :=
  (isOpen_lt continuous_gap continuous_const).inter
    (isOpen_lt continuous_angle.norm continuous_const)

structure LinkBox (d : ℝ) : Prop where
  pos : 0 < d
  inverse : ∀ x, ‖x‖ < d → angle (rotate x) = x
  small : 3*d < Chart.width/4
  lower : ∀ x, ‖x‖ < d → 1/2 < linkJac x
  upper : ∀ x, ‖x‖ < d → linkJac x < 2

theorem link_box : ∃ d, LinkBox d := by
  obtain ⟨r,hr,hi⟩ := angle_rotate
  have hc := (linkJac_smooth 0).continuous.continuousAt (x := 0)
  have hp : ∀ᶠ x : Color in 𝓝 0, 1/2 < linkJac x ∧ linkJac x < 2 :=
    (hc.eventually (lt_mem_nhds (by rw [linkJac_zero]; norm_num))).and
      (hc.eventually (gt_mem_nhds (by rw [linkJac_zero]; norm_num)))
  obtain ⟨u,hu,he⟩ := Metric.mem_nhds_iff.mp hp
  have hw := Chart.width_pos
  let d := min r (min u (Chart.width/24))
  have hd : 0 < d := by unfold d; positivity
  have hs : d ≤ Chart.width/24 := (min_le_right ..).trans (min_le_right ..)
  have h (x : Color) (hx : ‖x‖ < d) : 1/2 < linkJac x ∧ linkJac x < 2 :=
    he (show x ∈ ball 0 u from mem_ball_zero_iff.mpr
      (hx.trans_le ((min_le_right ..).trans (min_le_left ..))))
  exact ⟨d,⟨hd,fun x hx => hi _ (hx.trans_le (min_le_left ..)),
    by linarith only [hs,hw],fun x hx => (h x hx).1,fun x hx => (h x hx).2⟩⟩

def pullSet (d : ℝ) (A : Set SU2) := ball (0 : Color) d ∩ rotate ⁻¹' A

def overlap (d : ℝ) (A B : Set SU2) (g : SU2) :=
  pullSet d A ∩ (fun x => rotate x * g) ⁻¹' B

variable {d : ℝ} {A B : Set SU2} {x : Color}

theorem measurable_pullSet (d : ℝ) (ha : MeasurableSet A) : MeasurableSet (pullSet d A) :=
  measurableSet_ball.inter (continuous_rotate.measurable ha)

theorem measurable_overlap (d : ℝ) (ha : MeasurableSet A) (hb : MeasurableSet B) (g : SU2) :
    MeasurableSet (overlap d A B g) :=
  (measurable_pullSet d ha).inter ((continuous_rotate.mul continuous_const).measurable hb)

namespace LinkBox
variable (h : LinkBox d)
include h

theorem mem_patch (hx : ‖x‖ < d) : rotate x ∈ patch d :=
  ⟨(rotate_gap x).trans_lt ((mul_lt_mul_of_pos_left hx (by norm_num)).trans h.small),
    by rwa [h.inverse x hx]⟩

theorem patch_eq : patch d = rotate '' ball 0 d := by
  refine Subset.antisymm (fun g hg => ⟨angle g,mem_ball_zero_iff.mpr hg.2,rotate_angle hg.1⟩) ?_
  rintro _ ⟨x,hx,rfl⟩
  exact h.mem_patch (mem_ball_zero_iff.mp hx)

theorem one_mem : (1 : SU2) ∈ patch d :=
  ⟨by rw [gap_one]; exact div_pos Chart.width_pos (by norm_num),by simpa using h.pos⟩

theorem positive (hx : ‖x‖ < d) : 0 < linkJac x :=
  (by norm_num : (0:ℝ) < 1/2).trans (h.lower x hx)

theorem revert_move (g : SU2) (hx : ‖x‖ < d) (he : rotate x * g ∈ patch d) :
    move g⁻¹ (move g x) = x := by
  rw [move,move,rotate_angle he.1,mul_inv_cancel_right,h.inverse x hx]

omit h in
theorem translate (hb : B ⊆ patch d) (g : SU2) (hx : x ∈ overlap d A B g) :
    move g x ∈ overlap d B A g⁻¹ := by
  have hm : rotate x * g ∈ B := hx.2
  have he := hb hm
  have hu : rotate (move g x) = rotate x * g := rotate_angle he.1
  refine ⟨⟨mem_ball_zero_iff.mpr he.2,show rotate (move g x) ∈ B by rwa [hu]⟩,?_⟩
  change rotate (move g x) * g⁻¹ ∈ A
  rw [hu,mul_inv_cancel_right]
  exact hx.1.2

theorem change (ha : A ⊆ patch d) (hb : B ⊆ patch d) (g : SU2) :
    move g '' overlap d A B g = overlap d B A g⁻¹ := by
  refine Subset.antisymm (image_subset_iff.mpr (fun _ => translate hb g)) ?_
  intro y hy
  have hv := translate ha g⁻¹ hy
  have he := h.revert_move g⁻¹ (mem_ball_zero_iff.mp hy.1.1) (ha hy.2)
  rw [inv_inv] at hv he
  exact ⟨_,hv,he⟩

theorem invariant (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ha' : A ⊆ patch d) (hb' : B ⊆ patch d) (g : SU2) :
    (∫⁻ x in overlap d A B g, ENNReal.ofReal (linkJac x)) =
      ∫⁻ x in overlap d B A g⁻¹, ENNReal.ofReal (linkJac x) := by
  have hm := measurable_overlap d ha hb g
  have hl : LeftInvOn (move g⁻¹) (move g) (overlap d A B g) :=
    fun _ hx => h.revert_move g (mem_ball_zero_iff.mp hx.1.1) (hb' hx.2)
  have hi := hl.injOn
  rw [← h.change ha' hb' g,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul (f' := fun x => fderiv ℝ (move g) x)
      volume hm (fun x _ => (move_deriv g x).hasFDerivAt.hasFDerivWithinAt) hi]
  refine setLIntegral_congr_fun hm (Filter.Eventually.of_forall fun x hx => ?_)
  have hp := h.positive (mem_ball_zero_iff.mp hx.1.1)
  have he := hb' hx.2
  have hq := h.positive (x := move g x) he.2
  have hj := congrArg abs (linkJac_move g x he.1)
  rw [abs_mul,abs_of_pos hp,abs_of_pos hq] at hj
  rw [← ENNReal.ofReal_mul (abs_nonneg _),mul_comm,hj]

end LinkBox
end KS.Cube
