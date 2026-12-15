import KSRefinement.TrackSources

/-!
# Exact transport along the terminal vector field

These equations hold before restriction to the group. The endpoint
derivative is recovered from the continuous slope on the whole interval.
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

variable {e : Link N} {j : Fin 3}
variable {H K : Data N → ℝ}

def rayDerivative (H : Data N → ℝ) (p : Data N) := fderiv ℝ H p (raySpeed p 1)

theorem slope_end {v w y : Track ℝ} (h : Slope v w) (k : Slope v y) : w 1 = y 1 := by
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1) 1 (Set.right_mem_Icc.mpr zero_le_one)
  exact (h.terminal.derivWithin hu).symm.trans (k.terminal.derivWithin hu)

theorem weight_slope (n : ℕ) : Slope (weight (n+1)) ((n+1:ℝ) • weight n) := by
  intro t ht
  have hh : HasDerivAt (fun t : ℝ => t^(n+1)) (((n:ℝ)+1) * t^n) t := by
    simpa using hasDerivAt_pow (n+1) t
  have hv (i : ℕ) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : extend (weight i) r = r^i := by
    rw [extend,projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hr)]
    rfl
  change HasDerivAt _ (((n:ℝ)+1) * extend (weight n) t) t
  rw [hv _ _ ht]
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  exact hv _ _ hr

theorem Slope.product {v w y z : Track ℝ} (h : Slope v w) (k : Slope y z) :
    Slope (v*y) (w*y+v*z) :=
  fun t ht => (h t ht).mul (k t ht)

namespace Good

theorem rayDerivative_eq (h : Good H) (hp : Safe p) :
    rayDerivative H p = alongRate H p 1 := by rw [h.rate_at hp,hp.pull_one]; rfl

theorem path_pull (h : Good H) (hp : Safe p) (u : Time) :
    alongPath H (pull p u) = compress u (alongPath H p) := by
  ext t
  rw [h.path_at (hp.shorter u),hp.compose,compress_at,h.path_at hp]

theorem rate_pull (h : Good H) (hp : Safe p) (u : Time) :
    alongRate H (pull p u) = u.val • compress u (alongRate H p) := by
  ext t
  rw [h.rate_at (hp.shorter u),hp.compose,hp.change,map_smul,
    ContinuousMap.smul_apply,compress_at,h.rate_at hp]

theorem first_integral (h : Good H) (hp : Safe p) :
    alongPath (firstTerm H) p = J (averaging (alongRate H p)) := by
  ext t
  rw [h.first.path_at hp,firstTerm,h.rate_pull hp,map_smul,averaging_compress,map_smul,
    ← averaging_at,averaging_identity]

theorem next_integral (h : Good H) (hp : Safe p) (j : ℕ) :
    weight (j+1)*alongPath (nextTerm j H) p = J (weight j * alongPath H p) := by
  ext t
  rw [ContinuousMap.mul_apply,(h.next j).path_at hp,nextTerm,h.path_pull hp,
    weight_at,weighted_mean]

theorem first_zero (h : Good H) (hp : Safe p) : firstTerm H (diagonal p) = 0 := by
  rw [← pull_zero,← h.first.path_at hp,h.first_integral hp,J_zero]

theorem first_transport (h : Good H) (hp : Safe p) :
    rayDerivative (firstTerm H) p = H p - H (diagonal p) := by
  have hs := h.first.slope hp
  rw [h.first_integral hp] at hs
  have hv := (h.slope hp).integral 1
  rw [← averaging_identity,show (1:Time).val = 1 from rfl,one_smul,
    h.path_at hp,hp.pull_one,h.path_at hp,pull_zero] at hv
  rw [h.first.rayDerivative_eq hp,slope_end hs (slope_J _),hv]

theorem next_transport (h : Good H) (hp : Safe p) (j : ℕ) :
    ((j:ℝ)+1) * nextTerm j H p + rayDerivative (nextTerm j H) p = H p := by
  have hs := (weight_slope j).product ((h.next j).slope hp)
  rw [h.next_integral hp] at hs
  have hv := slope_end hs (slope_J _)
  rw [(h.next j).rayDerivative_eq hp]
  simpa only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
    weight_at,show (1:Time).val = 1 from rfl,one_pow,smul_eq_mul,mul_one,one_mul,
    (h.next j).path_at hp,h.path_at hp,hp.pull_one] using hv

end Good

end KS.Microscopic.Path
