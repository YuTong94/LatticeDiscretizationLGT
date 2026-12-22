import KSRefinement.CollarProduct

/-!
# Choosing the collar inside a given exponential chart

All radii are independent of the size of the spatial torus.
The repaired link loses at least four units of the designated
action margin.
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}

variable {f g : Config N → ℝ} {e : Link N} {j : Fin 3}

namespace Collar
variable {b δ K : ℝ}

def single (p : SU2) := Shell.squares (angle p) / 2

theorem single_cont : Continuous single :=
  (continuous_finsetSum _ fun j _ => ((continuous_apply j).comp
    continuous_angle).pow 2).div_const _

@[simp] theorem single_one : single 1 = 0 := by simp [single,Shell.squares]

theorem of_small_cost {S : Set SU2} (h : S ∈ 𝓝 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ p : SU2, Axial.cost p ≤ 2*b → p ∈ S := by
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ε^2 / 8,by positivity,fun p hp => hh ?_⟩
  rw [mem_ball]
  change dist (p : Q) (1 : Q) < ε
  rw [dist_eq_norm]
  change Axial.gap p < ε
  nlinarith only [Axial.gap_sq p,hp,hε,Axial.gap_nonneg p]

theorem lower (p : SU2) (h : Axial.gap p < Axial.Chart.width/4) :
    Axial.cost p / 9 ≤ single p := by
  have h1 : ‖angle p‖ ≤ √(Shell.squares (angle p)) := by
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => (angle p i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
  have h2 := rotate_gap (angle p)
  rw [rotate_angle h] at h2
  have h3 := pow_le_pow_left₀ (Axial.gap_nonneg _) (h2.trans
    (mul_le_mul_of_nonneg_left h1 (by norm_num))) 2
  rw [Axial.gap_sq,mul_pow,sq_sqrt (Shell.squares_nn _)] at h3
  unfold single
  linarith

structure Width (d b r δ : ℝ) : Prop where
  pos : 0 < b
  radius : 0 < r
  loss : 0 < δ
  small : 4*r ≤ b
  patch : ∀ p : SU2, Axial.cost p ≤ 2*b → p ∈ Cube.patch d
  drop : ∀ p q : SU2, b ≤ Axial.cost p → Axial.cost p ≤ 2*b → Axial.cost q ≤ 4*r →
    4*δ ≤ single p - single q

theorem choose (hd : 0 < d) : ∃ b r δ, Width d b r δ := by
  obtain ⟨b,hb,h⟩ := of_small_cost ((open_patch d).mem_nhds (x := 1)
    ⟨by rw [Axial.gap_one]; exact div_pos Axial.Chart.width_pos (by norm_num),
      by rwa [angle_one,norm_zero]⟩)
  obtain ⟨u,hu,hu'⟩ := of_small_cost ((isOpen_lt single_cont
    (continuous_const (y := b/18))).mem_nhds (x := 1) (by
      change single 1 < b/18
      rw [single_one]
      positivity))
  let r := min (b/4) (u/2)
  have hr : 4*r ≤ b := by linarith [show r ≤ b/4 from min_le_left _ _]
  refine ⟨b,r,b/72,hb,by unfold r; positivity,by positivity,hr,h,fun p q hp hp' hq => ?_⟩
  have hq' : single q < b/18 := hu' q (by linarith [show r ≤ u/2 from min_le_right _ _])
  linarith [lower p (h p hp').1]

def Near (b : ℝ) (V W : Config N) := ∀ e, Axial.cost (relative V W e) ≤ 2*b

theorem near_of_ne (hb : 0 < b) {V W : Config N} (h : product b V W ≠ 0) : Near b V W := by
  intro e
  by_contra! ha
  exact h (by rw [factor b V W e,outer hb ha.le,mul_zero])

omit [NeZero N] in
theorem Width.mem (h : Width d b r δ) {V W : Config N} (hn : Near b V W) :
    W ∈ domain V d :=
  fun l _ => h.patch _ (hn l)

omit [NeZero N] in
theorem Width.repair (h : Width d b r δ) {V W Z : Config N} (hn : Near b V W)
    (hz : Axial.cost (relative V Z e) ≤ 4*r) : Near b V (Bond.take e W Z) := by
  intro l
  by_cases hl : l = e
  · subst l
    rw [show relative V (Bond.take e W Z) e = relative V Z e by simp [relative,Bond.take]]
    linarith [h.small,h.pos]
  rw [show relative V (Bond.take e W Z) l = relative V W l by
    simp only [relative,Bond.take,ite_eq_right hl]]
  exact hn l

theorem action (V W : Config N) : Shell.squares (velocity V W) / 2 =
    ∑ l : Link N, single (relative V W l) := by
  rw [Shell.squares,Fintype.sum_prod_type,sum_div]
  rfl

theorem change_action (V W Z : Config N) (e : Link N) :
    Shell.squares (velocity V W) / 2 - Shell.squares (velocity V (Bond.take e W Z)) / 2 =
      single (relative V W e) - single (relative V Z e) := by
  rw [action,action,← sum_sub_distrib,sum_eq_single e]
  · simp [relative,Bond.take]
  · intro l _ hl
    simp only [relative,Bond.take,ite_eq_right hl,sub_self]
  simp

end Collar
end KS.Microscopic
