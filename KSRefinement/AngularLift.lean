import KSRefinement.BlockConstraint
import KSRefinement.SlabHierarchy
import KSRefinement.BinaryAverage
import KSRefinement.ScalarConstraint

/-!
# Curvature of the Gaussian extension in angular units

First average from the microscopic mesh to the intermediate mesh and then
divide by the coarse ratio. The curvature bound uses a single application
of the closed row estimate. In particular its constant does not involve
the microscopic depth, the grouping length or the two periods.
-/

noncomputable section
namespace KS.Block
open Cover (Field Edge curl Face shift volume)
open Slab (boundedField decayRate decayRate_pos)

variable {M s : ℕ} {c K : ℝ} {A : Field}

def angular (M s : ℕ) (c : ℝ) (A : Field) : Field :=
  fun e => block M (Slab.extend (M*s) c A) e / s

theorem angular_sum (hc : 0 < c) (hM : 0 < M) (hs : 0 < s)
    (ha : boundedField A) (e : Edge) :
    HasSum (fun b => angles M s c e b * A b) (angular M s c A e) := by
  have h := block_hasSum M e (f := fun x b => Slab.physical (M*s) c x b * A b)
    (Slab.extend_sum hc (mul_pos hM hs) ha)
  simpa only [block_mul,angular,angles,induced,div_mul_eq_mul_div] using h.div_const (s:ℝ)

theorem angular_transport (hc : 0 < c) (hM : 0 < M) (hs : 0 < s)
    (ha : boundedField A) : angular M s c A = transport M s c A :=
  funext fun e => (angular_sum hc hM hs ha e).unique (transport_sum hc hM hs ha e)

theorem angular_constraint (hc : 0 < c) (hM : 0 < M) (hs : 0 < s)
    (ha : boundedField A) (e : Edge) :
    (s:ℝ) * block s (angular M s c A) e = A e := by
  unfold angular
  simp only [div_eq_mul_inv,block_mul,← Binary.nested]
  rw [Nat.mul_comm s M,block_extend hc (mul_pos hM hs) ha,
    mul_left_comm,mul_inv_cancel₀ (by positivity),mul_one]

def curlCost (c : ℝ) :=
  4 * (decayRate c / 2)⁻¹ * gradientCost c * volume (decayRate c - decayRate c / 2)

theorem curlCost_nonneg (hc : 0 < c) : 0 ≤ curlCost c :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (inv_nonneg.mpr (half_pos (decayRate_pos hc)).le)) (gradientCost_pos hc).le)
    (Cover.volume_nonneg _)

theorem angular_curl (hc : 0 < c) (hM : 0 < M) (hs : 0 < s)
    (ha : boundedField A) (hk : 0 ≤ K) (hb : ∀ f, |curl A f| ≤ K) (f : Face) :
    |curl (angular M s c A) f| ≤ curlCost c * (s:ℝ)^(-2:ℝ) * K := by
  rw [angular_transport hc hM hs ha]
  exact curvature hc hM hs (half_pos (decayRate_pos hc))
    (half_lt_self (decayRate_pos hc)) ha hk hb f

theorem angular_periodic {N T : ℕ} (hc : 0 < c) (hM : 0 < M) (hs : 0 < s)
    (ha : boundedField A) (hp : Flat.Periodic N T A) :
    Flat.Periodic (N*s) (T*s) (angular M s c A) := by
  apply Flat.of_anchor_move hs
  intro z hz
  funext e
  have h := (shift z).hasSum_iff.mpr (angular_sum hc hM hs ha (shift (s • z) e))
  apply HasSum.unique _ (angular_sum hc hM hs ha e)
  refine h.congr_fun fun b => ?_
  have hm : A (shift z b) = A b := congrFun (hp.move_eq hz) b
  simp only [Function.comp_apply,hm]
  rw [covariant hM hs c z e b]

end KS.Block
