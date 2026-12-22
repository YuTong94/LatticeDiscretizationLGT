import KSRefinement.TrackClip

/-!
# Global left and time regularity of restrictions of ambient functions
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
open Hamiltonian
variable {i : Link N × Fin 3}
variable {x₀ : Angular N} {δ : ℝ}

theorem base_cont (N : ℕ) : Continuous (base (N := N)) :=
  continuous_pi fun e => continuous_subtypeVal.comp
    ((continuous_apply e.2).comp (continuous_apply e.1))

variable {g₀ : Frame N → ℝ}

def frameD (e : Link N) (j : Fin 3) (g : Frame N → ℝ) (X : Frame N) :=
  fderiv ℝ g X (basis X e j)

theorem frameD_smooth (h : ∀ n : ℕ, ContDiff ℝ n g₀) (e : Link N) (j : Fin 3) (n : ℕ) :
    ContDiff ℝ n (frameD e j g₀) := by
  refine ((h (n+1)).fderiv_right (m := n) (by simp)).clm_apply ?_
  refine contDiff_pi.mpr fun l => ?_
  by_cases he : l = e
  · simp only [basis,ite_eq_left he]
    exact contDiff_const.mul (contDiff_apply ℝ (fun _ => Quat) _)
  simp only [basis,ite_eq_right he]
  exact contDiff_const

theorem frameD_deriv (h : ∀ n : ℕ, ContDiff ℝ n g₀) (e : Link N) (j : Fin 3) (W : Config N) :
    HasDerivAt (fun t => g₀ (base (turn e j t W))) (frameD e j g₀ (base W)) 0 := by
  have ht := ((h 1).differentiable (by norm_num) (base (turn e j 0 W))).hasFDerivAt
    |>.comp_hasDerivAt 0 (turn_base W e j)
  simpa only [turn_zero] using! ht

theorem frameD_eq (h : ∀ n : ℕ, ContDiff ℝ n g₀) (e : Link N) (j : Fin 3) :
    diff e j (fun W => g₀ (base W)) = fun W => frameD e j g₀ (base W) :=
  funext fun W => (frameD_deriv h e j W).deriv

theorem frame_regular (h : ∀ n : ℕ, ContDiff ℝ n g₀) :
    Regular (fun W => g₀ (base W)) := by
  refine ⟨(h 0).continuous.comp (base_cont N),fun e j => ?_,fun e j => ?_,
    fun e j W => (frameD_deriv h e j W).differentiableAt,fun e j W => ?_⟩
  · rw [frameD_eq h]
    exact (frameD_smooth h e j 0).continuous.comp (base_cont N)
  · rw [frameD_eq h,frameD_eq (frameD_smooth h e j)]
    exact (frameD_smooth (frameD_smooth h e j) e j 0).continuous.comp (base_cont N)
  rw [frameD_eq h]
  exact (frameD_deriv (frameD_smooth h e j) e j W).differentiableAt

def clockSlope (F : ℝ × Frame N → ℝ) (z : ℝ × Frame N) :=
  if 0 < z.1 then fderiv ℝ F z (1,0) else 0

structure TimeSmooth (F : ℝ × Frame N → ℝ) : Prop where
  space : ∀ s, ∀ n : ℕ, ContDiff ℝ n (fun X => F (s,X))
  joint : ∀ {z}, 0 < z.1 → ∀ n : ℕ, ContDiffAt ℝ n F z

namespace TimeSmooth

variable {F : ℝ × Frame N → ℝ} {z : ℝ × Frame N}

theorem slope (h : TimeSmooth F) (hz : 0 < z.1) : ContinuousAt (clockSlope F) z := by
  have hf := ((h.joint hz 1).fderiv_right (m := 0) (by norm_num))
  have hc : ContinuousAt (fun y => fderiv ℝ F y (1,0)) z := (hf.clm_apply contDiffAt_const).continuousAt
  refine hc.congr ?_
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hz)] with y hy
  exact (ite_eq_left hy).symm

theorem at_time (h : TimeSmooth F) (hs : 0 < s) (X : Frame N) :
    HasDerivAt (fun t => F (t,X)) (clockSlope F (s,X)) s := by
  rw [clockSlope,ite_eq_left hs]
  have hd := (h.joint (z := (s,X)) hs 1).differentiableAt (by norm_num)
  exact hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))

theorem restriction (h : TimeSmooth F) :
    LogTime (fun s W => F (s,base W)) (fun s W => clockSlope F (s,base W)) := by
  have hc : Continuous (fun t : ℝ × Config N => (t.1,base t.2)) :=
    continuous_fst.prodMk ((base_cont N).comp continuous_snd)
  refine ⟨fun s => frame_regular (h.space s),fun s => ?_,fun s hs W => ?_,
    fun _ hs W => h.at_time hs (base W)⟩
  · by_cases hs : 0 < s
    · exact continuous_iff_continuousAt.mpr fun W => (h.slope (z := (s,base W)) hs).comp
        (f := fun y => (s,base y)) (continuous_const.prodMk (base_cont N)).continuousAt
    simp only [clockSlope,ite_eq_right hs]
    exact continuous_const
  exact ⟨(h.joint (z := (s,base W)) hs 0).continuousAt.comp
    (f := fun t : ℝ × Config N => (t.1,base t.2)) hc.continuousAt,
    (h.slope (z := (s,base W)) hs).comp
      (f := fun t : ℝ × Config N => (t.1,base t.2)) hc.continuousAt⟩

end TimeSmooth
end KS.Microscopic.Path
