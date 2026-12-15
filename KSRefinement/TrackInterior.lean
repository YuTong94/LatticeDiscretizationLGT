import KSRefinement.TrackFields

/-!
# Agreement between the extended fields and the characteristic solution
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

structure Interior (U W : Config N) (s : ℝ) : Prop where
  near : W ∈ domain U radius
  time : |s| < radius

omit [NeZero N] in
theorem Interior.of_le (hd : d ≤ radius) (ht : c ≤ radius)
    (hw : W ∈ domain U d) (hs : s ∈ Ioo 0 c) : Interior U W s := by
  refine ⟨fun i hi => ?_,by rw [abs_of_pos hs.1]; exact hs.2.trans_le ht⟩
  have hm : (uncurry W i * (uncurry U i)⁻¹) ∈ Cube.patch d := hw i hi
  exact ⟨hm.1,hm.2.trans_le hd⟩

namespace Interior

theorem size (h : Interior U W s) : ‖velocity U W‖ < radius :=
  (colors_norm_lt radius_pos).mpr fun e =>
    (show uncurry W e * (uncurry U e)⁻¹ ∈ Cube.patch radius from h.near e (mem_univ _)).2

theorem local_space (h : Interior U W s) : ∀ᶠ Y in 𝓝 W, Interior U Y s := by
  have hu : Continuous (uncurry : Config N → Link N → SU2) :=
    continuous_pi fun b => (continuous_apply b.2).comp (continuous_apply b.1)
  have hh : IsOpen (domain U radius) := (arrayPatch_open _ _).preimage hu
  filter_upwards [hh.mem_nhds h.near] with Y hY
  exact ⟨hY,h.time⟩

omit [NeZero N] in
theorem local_time (h : Interior U W s) : ∀ᶠ t in 𝓝 s, Interior U W t := by
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h.time)] with t ht
  exact ⟨h.near,ht⟩

theorem safe (h : Interior U W s) : Safe (inputs U W s) := by
  have hv := clipped_safe U (s,velocity U W)
  rw [clipped_in U h.size h.time,terminal_velocity U W h.near] at hv
  exact hv

theorem correction_eq (h : Interior U W s) :
    (fields U).p s (velocity U W) = phaseCorrection (inputs U W s) := by
  change phaseCorrection (clipped U (s,velocity U W)) = _
  rw [clipped_in U h.size h.time,terminal_velocity U W h.near]

theorem action_eq (h : Interior U W s) :
    (fields U).action U s W = action U s W := by
  have ha := action_correction U (h.size.trans (by norm_num [radius]))
    (h.time.trans (by norm_num [radius]))
  rw [terminal_velocity U W h.near] at ha
  rw [WKB.Fields.action,h.correction_eq,ha]

theorem coeff_eq (h : Interior U W s) (k : ℕ) :
    (fields U).coeff U k s W = coeff U k s W := by
  change s^k * normalized k (clipped U (s,velocity U W)) = _
  rw [clipped_in U h.size h.time,terminal_velocity U W h.near]
  rfl

theorem phase_time (h : Interior U W s) (hs : 0 < s) :
    phaseSlope U s W = partialTime U s W :=
  ((admissible U 0).phase.derivative s hs W).unique
    ((action_time h.safe.domain hs.ne').congr_of_eventuallyEq
      (h.local_time.mono fun _ ht => ht.action_eq))

theorem coeff_time (h : Interior U W s) (hs : 0 < s) (k : ℕ) :
    coeffSlope U k s W = coeffTime U k s W :=
  (((admissible U k).coeff k le_rfl).derivative s hs W).unique
    ((h.safe.coeff_time k).congr_of_eventuallyEq
      (h.local_time.mono fun _ ht => ht.coeff_eq k))

theorem phase_germ (h : Interior U W s) :
    (fields U).action U s =ᶠ[𝓝 W] action U s := h.local_space.mono fun _ hv => hv.action_eq

theorem coeff_germ (h : Interior U W s) (k : ℕ) :
    (fields U).coeff U k s =ᶠ[𝓝 W] coeff U k s := h.local_space.mono fun _ hv => hv.coeff_eq k

end Interior

end KS.Microscopic.Path
