import KSRefinement.TrackStationary

/-!
# A kinetic bound for variations with one fixed endpoint

Test the variation against its value at a prescribed time. The resulting
pointwise estimate also detects equality of two continuous paths.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {s : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

theorem primitive_mono {f g : Track ℝ} (h : ∀ u, f u ≤ g u) (t : Time) : J f t ≤ J g t :=
  intervalIntegral.integral_mono_on t.property.1
    ((continuous_extend f).intervalIntegrable _ _) ((continuous_extend g).intervalIntegrable _ _)
    (fun _ _ => h _)

theorem mean_mono {f g : Track ℝ} (h : ∀ u, f u ≤ g u) : mean f ≤ mean g := primitive_mono h 1

theorem primitive_le_mean {f : Track ℝ} (h : ∀ u, 0 ≤ f u) (t : Time) : J f t ≤ mean f :=
  intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
    (ae_of_all _ (fun _ => h _)) ((continuous_extend f).intervalIntegrable _ _)

theorem kinetic_nonneg (P : Motion N) (t : Time) : 0 ≤ kinetic P t := by
  rw [kinetic_at]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem mean_kinetic_nonneg (P : Motion N) : 0 ≤ mean (kinetic P) := by
  simpa using mean_mono (f := flat 0) (g := kinetic P) (fun t => kinetic_nonneg P t)

theorem pairing_bound (Q P : Motion N) (t : Time) :
    2*pairing Q P t ≤ kinetic Q t + kinetic P t := by
  rw [kinetic_at,kinetic_at,pairing_at,innerSum,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro e _
  simp only [at_time]
  nlinarith only [real_inner_le_norm (Q e t) (P e t),sq_nonneg (‖Q e t‖-‖P e t‖)]

theorem Moves.by_kinetic (h : Moves H R) (h₀ : atTime 0 H = 0) (t : Time) :
    kinetic H t ≤ mean (kinetic R) := by
  let F := fix (atTime t H)
  have hf : Moves F 0 := fun _ => slope_flat _
  have hi := (hf.pair h).integral t
  have hz : pairing (0 : Motion N) H = 0 := by
    apply ContinuousMap.ext
    intro u
    rw [pairing_at,map_zero]
    simp [innerSum]
  rw [hz,zero_add,pairing_at,pairing_at,h₀] at hi
  have hu : pairing F H t = kinetic H t := by
    rw [pairing_at,kinetic,pairing_at]
    rfl
  have ha : J (pairing F R) t = kinetic H t := by
    rw [hi,← pairing_at,hu]
    simp [innerSum]
  have hb := primitive_mono (f := (2:ℝ) • pairing F R)
    (g := flat (kinetic H t) + kinetic R) (fun u => by
      rw [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.add_apply,flat_at]
      have he : kinetic F u = kinetic H t := by
        simp only [kinetic,pairing_at]
        unfold F
        rw [at_fix]
      exact (pairing_bound F R u).trans_eq (by rw [he])) t
  rw [map_smul,map_add,ContinuousMap.smul_apply,smul_eq_mul,ha,ContinuousMap.add_apply,J_flat,
    smul_eq_mul] at hb
  linarith only [hb,primitive_le_mean (kinetic_nonneg R) t,
    mul_le_of_le_one_left (kinetic_nonneg H t) t.property.2]

theorem Moves.kinetic_gap (h : Moves H R) (h₀ : atTime 0 H = 0) :
    mean (kinetic H) ≤ mean (kinetic R) := by
  simpa using mean_mono (g := flat (mean (kinetic R))) (h.by_kinetic h₀)

end KS.Microscopic.Path
