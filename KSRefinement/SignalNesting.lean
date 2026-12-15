import KSRefinement.GaussianProbe

/-!
# Exact nesting of the periodic Gaussian signal

The microscopic signal induced by an angular lift to an intermediate
grid is the same signal after conversion of units. This comparison is
pointwise at each microscopic site, before taking any energy averages.
-/
noncomputable section
namespace KS.SlabTime
open Cover (Site Field Child)
open Block (angular)
open Finset
variable {N T M s : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero s]
  {c : ℝ} {A : Field}

theorem signal_nested (hc : Short c) (ha : Flat.Periodic N T A) :
    signal (M*s) c A = (s:ℝ)^2 • signal M c (angular M s c A) := by
  have hm := NeZero.pos M
  have hs := NeZero.pos s
  have hp := Block.angular_periodic hc.1 hm hs ha.bounded ha
  have hh : signal M c ((s:ℝ) • angular M s c A) = (s:ℝ) • signal M c (angular M s c A) := by
    funext x i
    rw [signal,Pi.smul_apply,Pi.smul_apply,signal,
      ← (signal_sum hc hm hp.bounded x i).summable.tsum_const_smul]
    exact tsum_congr fun b => by rw [Pi.smul_apply,smul_eq_mul,mul_smul]
  rw [sq,← smul_smul,← hh,signal_rescale hc ha,signal_rescale hc (Modes.scale_periodic hp _),
    Modes.angular_units M hs,(Modes.expansion N T ha).nested hc.1 hm hs,
    smul_smul,Nat.cast_mul,mul_comm]


omit [NeZero M] [NeZero s] in
theorem nested_cube (M s : ℕ) (f : Site → ℝ) :
    cube (M*s) (fun u => f (site 0 u)) =
      cube s (fun a => cube M (fun u => f (site (Cover.anchor a) u))) := by
  rw [Nat.mul_comm M s,cube_split]
  simp only [site,smul_zero,zero_add,Block.anchor_join]

theorem assigned_nested (hc : Short c) (ha : Flat.Periodic N T A) :
    (s:ℝ) * ∑ a : Child s, assigned M c (Cover.anchor a) (angular M s c A) =
      assigned (M*s) c 0 A := by
  let f := fun z => power c (signal M c (angular M s c A) z)
  have he (z : Site) : power c (signal (M*s) c A z) = ((s:ℝ)^2)^2 * f z := by
    rw [signal_nested hc ha,Pi.smul_apply,power_smul]
  unfold assigned
  rw [nested_cube M s (fun z => power c (signal (M*s) c A z))]
  simp only [he,cube,← mul_sum,← sum_div]
  unfold f
  have hs : (0:ℝ) < s := by exact_mod_cast NeZero.pos s
  have hm : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  field_simp
  ring

end KS.SlabTime
