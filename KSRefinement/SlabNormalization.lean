import KSRefinement.PeriodicSlabLaw
import KSRefinement.SignalGauge

/-!
# The common microscopic normalization of the assigned actions

For a spacing ratio M, the factors in the cell average and in the
two derivatives leave a single inverse power of M. This identity
allows comparison of minima taken with different constraints.
-/
noncomputable section
namespace KS.SlabTime
open Cover (Site Field)
open Grid (Point project)
open Finset

variable {M N T : ℕ} {c : ℝ} {A B : Field}

def micro (N T : ℕ) [NeZero N] [NeZero T] (c : ℝ) (B : Field) :=
  total N T (fun x => power c (signal 1 c B x))

theorem kinetic_smul (r : ℝ) (f : Curve) : kinetic (r • f) = r^2 * kinetic f := by
  rw [kinetic,pairing_smul,pairing_comm,pairing_smul,kinetic,sq,mul_assoc]

theorem power_smul (r c : ℝ) (f : Modes) : power c (r • f) = r^2 * power c f := by
  simp only [power,Pi.smul_apply,kinetic_smul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem one_periodic (hc : Short c) (hb : Flat.Periodic N T B) :
    Recurrent N T (signal 1 c B) := by
  simpa only [mul_one] using signal_periodic hc (by decide : 0 < 1) hb

variable [NeZero N] [NeZero T]

theorem signal_rescale [NeZero M] (hc : Short c) (ha : Flat.Periodic N T A) :
    signal M c A = (M:ℝ) • signal 1 c (Slab.extend M c A) := by
  have hm := NeZero.pos M
  have hb := extend_periodic hm c ha
  refine SlabLaw.unique hc (signal_law hc hm ha.bounded) ((unit_law hc hb.bounded).scale M)
    (signal_periodic hc hm ha) ?_
  intro x y he
  simp only [Pi.smul_apply,one_periodic hc hb he]

theorem normalized [NeZero M] (hc : Short c) (ha : Flat.Periodic N T A) :
    Flat.power N T M c A = micro (N*M) (T*M) c (Slab.extend M c A) / M := by
  rw [total_signal hc ha,signal_rescale hc ha]
  simp only [micro,total,Pi.smul_apply,power_smul,← mul_sum]
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  field_simp
  ring

theorem pow_one (hc : Short c) (ha : Flat.Periodic N T A) :
    Flat.power N T 1 c A = micro N T c A := by
  simpa only [extend_one hc.1 ha.bounded,mul_one,Nat.cast_one,div_one] using
    normalized (M := 1) hc ha

theorem power_curl (hc : Short c) (hm : 0 < M) (ha : Flat.Periodic N T A)
    (hb : Flat.Periodic N T B) (he : Cover.curl A = Cover.curl B) :
    Flat.power N T M c A = Flat.power N T M c B := by
  unfold Flat.power
  apply sum_congr rfl
  intro z _
  rw [assigned_tree hc hm ha.bounded,assigned_tree hc hm hb.bounded,
    ← Flat.strips_curl,← Flat.strips_curl]
  have hh : Cover.curl (Flat.move (Grid.site z) A) = Cover.curl (Flat.move (Grid.site z) B) := by
    funext f
    rcases f with ⟨x,i,j⟩
    simpa only [Cover.curl,Flat.move_apply,Cover.shift_step] using
      congrFun he (Grid.site z+x,i,j)
  unfold Flat.move at hh
  rw [hh]

theorem power_scale (hc : Short c) (hm : 0 < M) (ha : Flat.Periodic N T A) (r : ℝ) :
    Flat.power N T M c (r • A) = r^2 * Flat.power N T M c A := by
  have hh : signal M c (r • A) = r • signal M c A := by
    funext x i
    rw [signal,Pi.smul_apply,Pi.smul_apply,signal,← (signal_sum hc hm ha.bounded x i).summable.tsum_const_smul]
    exact tsum_congr fun b => by rw [Pi.smul_apply,smul_eq_mul,mul_smul]
  unfold Flat.power assigned cube
  simp only [hh,Pi.smul_apply,power_smul,← mul_sum,mul_div_assoc]

end KS.SlabTime
