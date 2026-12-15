import KSRefinement.AngularConstraint
import KSRefinement.TorusPower

/-!
# A feasible periodic Gaussian lift for the actual tree-fixed constraint

The bound on the input plaquettes makes no choice of bounded angular
representatives. The bound on the cochain itself, used for convergence
only, comes for free on each individual torus.
-/

noncomputable section
namespace KS.Flat
open Cover Torus Grid
open scoped Classical

variable {N T M k : ℕ} {c K : ℝ}

def gaussUp (M k : ℕ) (c : ℝ) (A : Bond N T → ℝ) : Fine N T k → ℝ :=
  readFree _ _ _ (restore k (liftGrid A) (Block.angular M (2^k) c (liftGrid A)))

variable [NeZero N] [NeZero T]

theorem extend_gaussUp (hc : 0 < c) (hM : 0 < M) (k : ℕ) (A : Bond N T → ℝ) :
    extend (gaussUp M k c A) =
      restore k (liftGrid A) (Block.angular M (2^k) c (liftGrid A)) := by
  have hs : 0 < (2:ℕ)^k := by positivity
  exact extend_read ((lift_periodic A).restore (Block.angular_periodic hc hM hs
    (lift_periodic A).bounded (lift_periodic A))) (fix_tree hs _)

theorem straight_angular (hc : 0 < c) (hM : 0 < M) (k : ℕ) (A : Bond N T → ℝ) :
    straight^[k] (Block.angular M (2^k) c (liftGrid A)) = liftGrid A := by
  funext e
  rw [straight_group]
  exact Block.angular_constraint hc hM (by positivity) (lift_periodic A).bounded e

theorem down_gaussUp (hc : 0 < c) (hM : 0 < M) (k : ℕ) (A : Bond N T → ℝ) :
    down N T k (gaussUp M k c A) = A := by
  rw [down,extend_gaussUp hc hM,raw_restore k (straight_angular hc hM k A),read_lift]

theorem curl_gaussUp (hc : 0 < c) (hM : 0 < M) (k : ℕ) (A : Bond N T → ℝ) :
    curl (extend (gaussUp M k c A)) = curl (Block.angular M (2^k) c (liftGrid A)) := by
  rw [extend_gaussUp hc hM,curl_restore k (straight_angular hc hM k A)]

def gridCurl (A : Bond N T → ℝ) : Plaquette N T → ℝ :=
  readGrid N T (curl (liftGrid A))

theorem lift_gridCurl (A : Bond N T → ℝ) : liftGrid (gridCurl A) = curl (liftGrid A) :=
  lift_read (lift_periodic A).curl

theorem gaussUp_curvature (hc : 0 < c) (hM : 0 < M) (k : ℕ) (A : Bond N T → ℝ)
    (hk : 0 ≤ K) (hb : ∀ f, |gridCurl A f| ≤ K) (f : Plaquette (N*2^k) (T*2^k)) :
    |faces N T k (gaussUp M k c A) f| ≤ Block.curlCost c * ((2:ℝ)^k)^(-2:ℝ) * K := by
  have h (g : Face) : |curl (liftGrid A) g| ≤ K := by
    rw [← lift_gridCurl]
    exact hb _
  rw [faces,curl_gaussUp hc hM,readGrid]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using Block.angular_curl hc hM
    (by positivity : 0 < (2:ℕ)^k) (lift_periodic A).bounded hk h (site f.1,f.2)

end KS.Flat
