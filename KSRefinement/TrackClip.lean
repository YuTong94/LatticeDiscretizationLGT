import KSRefinement.TrackCorrection
import KSRefinement.CoordinateCut

/-!
# Smooth extension of the small angular and time parameters

The scalar cutoff is applied one component at a time. It does not
depend on the number of components.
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

def radius : ℝ := 1/16384

theorem radius_pos : 0 < radius := by norm_num [radius]

def trim := Flat.trim (1/8192)

theorem trim_smooth (n : ℕ) : ContDiff ℝ n trim := Flat.trim.smooth _ _

theorem trim_in (ht : |s| < radius) : trim s = s :=
  Flat.trim.inside (by norm_num) (ht.le.trans (by norm_num [radius]))

theorem trim_out (t : ℝ) : |trim t| < 1/4096 :=
  (Flat.trim.size (by norm_num : (0:ℝ) < 1/8192) t).trans_lt (by norm_num)

def angles (x : Angular N) := Flat.trimBox (1/8192) x

theorem angles_in (hx : ‖x₀‖ < radius) : angles x₀ = x₀ :=
  Flat.trimBox_inside (by norm_num) (hx.le.trans (by norm_num [radius]))

theorem angles_out (x : Angular N) : ‖angles x‖ < 1/4096 :=
  (Flat.trimBox_size (by norm_num : (0:ℝ) < 1/8192) x).trans_lt (by norm_num)

theorem safe_normal (U : Config N) (hx : ‖x₀‖ < 1/4096) (hs : |s| < 1/4096) :
    Safe (inputs U (terminal U x₀) s) := by
  refine safe_of_short ((base_le U).trans_lt (by norm_num)) ?_ (hs.trans (by norm_num))
  refine (pi_norm_lt_iff (by norm_num : (0:ℝ) < 1/1024)).mpr fun e => ?_
  change ‖((Cube.rotate (colors x₀ e) * U e.1 e.2 : SU2) : Quat) - (U e.1 e.2 : Quat)‖ < _
  rw [← Axial.gap_ratio,mul_inv_cancel_right]
  exact (rotate_gap _).trans_lt ((mul_lt_mul_of_pos_left
    ((colors_norm_lt (by norm_num : (0:ℝ) < 1/4096)).mp hx e) (by norm_num : (0:ℝ) < 3)).trans_le
    (by norm_num))

def clipped (U : Config N) (z : ℝ × Angular N) :=
  inputs U (terminal U (angles z.2)) (trim z.1)

theorem clipped_safe (U : Config N) (z : ℝ × Angular N) : Safe (clipped U z) :=
  safe_normal U (angles_out _) (trim_out _)

theorem clipped_in (U : Config N) (hx : ‖x₀‖ < radius) (hs : |s| < radius) :
    clipped U (s,x₀) = inputs U (terminal U x₀) s := by
  simp only [clipped,angles_in hx,trim_in hs]

theorem terminal_smooth (U : Config N) (n : ℕ) :
    ContDiff ℝ n (fun x => base (terminal U x)) := by
  apply contDiff_pi.mpr
  intro e
  have hc : ContDiff ℝ n (fun x : Angular N => colors x e) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ => ℝ) (e,i)
  have hr : ContDiff ℝ n (fun y => (Cube.rotate y : Quat)) :=
    contDiff_iff_contDiffAt.mpr (Flat.rotate_smooth n)
  exact (hr.comp hc).mul contDiff_const

theorem clipped_smooth (U : Config N) (n : ℕ) : ContDiff ℝ n (clipped U) := by
  have ht : ContDiff ℝ n (angles (N := N)) :=
    Flat.trimBox_smooth _ _
  exact contDiff_const.prodMk (((terminal_smooth U n).comp (ht.comp contDiff_snd)).prodMk
    ((trim_smooth n).comp contDiff_fst))

end KS.Microscopic.Path
