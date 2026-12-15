import KSRefinement.PhysicalProlongation
import KSRefinement.MeshProduct
import KSRefinement.CompleteAliases
import KSRefinement.ConstantMode

/-!
# Exact composition on periodic inputs

Both sides use one and the same microscopic slab extension. The
intermediate projection acts on it as the identity by the periodic
Fourier expansion. The harmonic mode supplies constant reproduction.
-/
noncomputable section
namespace KS.Block
open Cover (Edge Site Field cell size centered_mass volume)
open Real
open Slab (decayRate decayRate_pos boundedField)

variable {M s : ℕ} {c μ L : ℝ} {A : Field}
open Finset
variable {N T r : ℕ} {B : Field}

theorem prolong_period [NeZero N] [NeZero T] (hc : 0 < c) (hM : 0 < M) (hs : 0 < s)
    (hp : Flat.Periodic N T A) : Flat.Periodic (N*s) (T*s) (prolong M s c A) :=
  Modes.scale_periodic (angular_periodic hc hM hs hp.bounded hp) _

theorem prolong_one (hc : 0 < c) (hM : 0 < M) (ha : boundedField A) :
    prolong M 1 c A = A := by
  rw [prolong,Modes.angular_units M zero_lt_one,Nat.mul_one]
  exact block_extend hc hM ha

theorem prolong_comp [NeZero N] [NeZero T] (hc : 0 < c) (hM : 0 < M)
    (hs : 0 < s) (hr : 0 < r) (ha : Flat.Periodic N T A) :
    prolong M s c (prolong (M*s) r c A) = prolong M (s*r) c A := by
  rw [prolong,prolong,prolong,Modes.angular_units M hs,
    Modes.angular_units (M*s) hr,Modes.angular_units M (mul_pos hs hr),
    (Modes.expansion N T ha).nested hc (mul_pos hM hs) hr,Nat.mul_assoc]

theorem prolong_constant (hc : 0 < c) (hM : 0 < M) (hs : 0 < s) (v : Fin 3 → ℝ) :
    prolong M s c (fun e => v e.2) = (fun e => v e.2) := by
  have ht : Slab.extend (M*s) c (fun e => v e.2) = (fun e => v e.2) :=
    funext fun a => (Slab.reproduce hc (mul_pos hM hs) a v).tsum_eq
  rw [prolong,Modes.angular_units M hs,ht]
  funext a
  simp only [block,mean,sample,sum_const,card_univ,sample_card,nsmul_eq_mul,Nat.cast_pow]
  field_simp

theorem prolong_add (hc : 0 < c) (hM : 0 < M) (hs : 0 < s)
    (ha : boundedField A) (hb : boundedField B) :
    prolong M s c (A+B) = prolong M s c A + prolong M s c B := by
  have hab : boundedField (A+B) := by
    obtain ⟨C,hc',ha'⟩ := ha
    obtain ⟨D,hd',hb'⟩ := hb
    exact ⟨C+D,add_nonneg hc' hd',fun b => (abs_add_le _ _).trans
      (add_le_add (ha' b) (hb' b))⟩
  funext a
  apply (prolong_sum hc hM hs hab a).unique
  exact ((prolong_sum hc hM hs ha a).add (prolong_sum hc hM hs hb a)).congr_fun
    fun b => mul_add _ _ _

theorem prolong_scale (hc : 0 < c) (hM : 0 < M) (hs : 0 < s)
    (ha : boundedField A) (t : ℝ) :
    prolong M s c (t • A) = t • prolong M s c A := by
  have ht : boundedField (t • A) := by
    obtain ⟨C,hc',ha'⟩ := ha
    refine ⟨|t| * C,by positivity,fun b => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (ha' b) (abs_nonneg _)
  funext a
  apply (prolong_sum hc hM hs ht a).unique
  exact ((prolong_sum hc hM hs ha a).mul_left t).congr_fun fun b => mul_left_comm ..

end KS.Block
