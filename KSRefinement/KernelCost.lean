import KSRefinement.AtBound
import KSRefinement.JacobianDecay

/-!
# Exponential bounds for matrix-valued derivatives

The exponent and constant are chosen before the index sets. A volume
profile supplies a uniform exponential sum at every positive rate.
-/
noncomputable section
namespace KS.Decay
open Real Finset Smooth Filter Topology
open scoped Matrix Classical
set_option synthInstance.maxSize 1024

variable {I J K Z : Type} [PseudoMetricSpace Z] {p : I → Z} {q : J → Z} {r : K → Z}

structure VolumeProfile where
  cost : ℝ → ℝ
  nonneg : ∀ η, 0 ≤ cost η

def VolumeProfile.Controls (V : VolumeProfile) [Fintype I] (p : I → Z) : Prop :=
  ∀ η, 0 < η → GrowthAt p η (V.cost η)

theorem cell_profile (k : ℕ) : ∃ V : VolumeProfile, ∀ N T, ∀ [NeZero N] [NeZero T],
    V.Controls (Flat.finePos N T k) ∧ V.Controls (Flat.coarsePos N T) := by
  have h : ∀ η : ℝ, ∃ C : ℝ, 0 ≤ C ∧ (0 < η → ∀ N T, ∀ [NeZero N] [NeZero T],
      GrowthAt (Flat.finePos N T k) η C ∧ GrowthAt (Flat.coarsePos N T) η C) := by
    intro η
    by_cases he : 0 < η
    · obtain ⟨C,hc,hf⟩ := Flat.fine_growth k he
      obtain ⟨D,hd,hg⟩ := Flat.coarse_growth he
      refine ⟨max C D,by positivity,?_⟩
      intro _ N T _ _
      exact ⟨fun z => (hf N T z).trans (le_max_left ..),
        fun z => (hg N T z).trans (le_max_right ..)⟩
    exact ⟨0,le_rfl,fun h' => (he h').elim⟩
  choose C hc hh using h
  refine ⟨⟨C,hc⟩,?_⟩
  intro N T _ _
  exact ⟨fun η he => (hh η he N T).1,fun η he => (hh η he N T).2⟩

structure KernelCost where
  rate : ℝ
  size : ℝ
  pos : 0 < rate
  nonneg : 0 ≤ size

namespace KernelCost

def weight (a : KernelCost) (z w : Z) := a.size * exp (-a.rate * dist z w)

theorem weight_nonneg (a : KernelCost) (z w : Z) : 0 ≤ a.weight z w :=
  mul_nonneg a.nonneg (exp_pos _).le

theorem weight_le (a : KernelCost) (z w : Z) : a.weight z w ≤ a.size :=
  mul_le_of_le_one_right a.nonneg (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a.pos.le) dist_nonneg))

theorem weight_mono {a b : KernelCost} (hr : b.rate ≤ a.rate) (hs : a.size ≤ b.size)
    (z w : Z) : a.weight z w ≤ b.weight z w := by
  unfold weight
  exact mul_le_mul hs (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hr) dist_nonneg)) (exp_pos _).le b.nonneg

def add (a b : KernelCost) : KernelCost :=
  ⟨min a.rate b.rate,a.size+b.size,lt_min a.pos b.pos,add_nonneg a.nonneg b.nonneg⟩

theorem weight_add (a b : KernelCost) (z w : Z) :
    a.weight z w+b.weight z w ≤ (a.add b).weight z w := by
  simp only [weight,add,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) dist_nonneg)) a.nonneg)
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..)) dist_nonneg)) b.nonneg)

def scale (a : KernelCost) (c : ℝ) : KernelCost :=
  ⟨a.rate,|c| * a.size,a.pos,mul_nonneg (abs_nonneg _) a.nonneg⟩

def product (a b : KernelCost) (V : VolumeProfile) (n : ℕ) : KernelCost :=
  ⟨min a.rate b.rate/2,2^n * a.size * b.size * V.cost (min a.rate b.rate/2),
    half_pos (lt_min a.pos b.pos),
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) a.nonneg) b.nonneg) (V.nonneg _)⟩

theorem convolution [Fintype J] {V : VolumeProfile} (hq : V.Controls q)
    (a b : KernelCost) (n : ℕ) (z w : Z) :
    ∑ j, 2^n * a.weight z (q j) * b.weight (q j) w ≤ (a.product b V n).weight z w := by
  let θ := min a.rate b.rate/2
  have hθ : 0 < θ := half_pos (lt_min a.pos b.pos)
  have ha := a.nonneg
  have hb := b.nonneg
  change _ ≤ 2^n * a.size * b.size * V.cost θ * exp (-θ*dist z w)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hq _ hθ z) (by positivity)) (exp_pos _).le)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun j _ => ?_
  simp only [weight]
  rw [show ∀ A B C D E : ℝ, A*(B*C)*(D*E) = A*B*D*(C*E) from by intros; ring,
    mul_assoc (2^n * a.size * b.size),← exp_add,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  have haa : 2*θ ≤ a.rate := by unfold θ; linarith [min_le_left a.rate b.rate]
  have hbb : θ ≤ b.rate := by
    have h : 2*θ ≤ b.rate := by unfold θ; linarith [min_le_right a.rate b.rate]
    linarith
  linarith [mul_le_mul_of_nonneg_right haa (dist_nonneg (x := z) (y := q j)),
    mul_le_mul_of_nonneg_right hbb (dist_nonneg (x := q j) (y := w)),
    mul_le_mul_of_nonneg_left (dist_triangle z (q j) w) hθ.le]

def mass (a : KernelCost) (V : VolumeProfile) := a.size * V.cost a.rate

theorem mass_nonneg (a : KernelCost) (V : VolumeProfile) : 0 ≤ a.mass V :=
  mul_nonneg a.nonneg (V.nonneg _)

theorem mass_le [Fintype J] {V : VolumeProfile} (a : KernelCost) (hq : V.Controls q) (z : Z) :
    ∑ j, a.weight z (q j) ≤ a.mass V := by
  simp only [weight,← mul_sum]
  exact mul_le_mul_of_nonneg_left (hq _ a.pos z) a.nonneg

end KernelCost
end KS.Decay
