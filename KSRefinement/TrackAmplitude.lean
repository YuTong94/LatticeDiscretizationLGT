import KSRefinement.TrackHierarchy

/-!
# Physical left derivatives of the action and amplitudes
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

def coeff (U : Config N) (n : ℕ) (s : ℝ) (W : Config N) :=
  s^n * normalized n (inputs U W s)

def coeffTime (U : Config N) (n : ℕ) (s : ℝ) (W : Config N) :=
  (n:ℝ) * s^(n-1) * normalized n (inputs U W s) + s^n * clockD (normalized n) (inputs U W s)

theorem coeff_origin (U : Config N) (n : ℕ) : coeff U n 0 U = 0 := by
  cases n with
  | zero => rw [coeff,normalized_origin,mul_zero]
  | succ n => rw [coeff,zero_pow (Nat.succ_ne_zero n),zero_mul]

theorem Safe.coeff_time (hp : Safe (inputs U W s)) (n : ℕ) :
    HasDerivAt (fun t => coeff U n t W) (coeffTime U n s W) s :=
  (hasDerivAt_pow n s).mul ((normalized_good n).clock_rate hp)

theorem Safe.action_second (hp : Safe (inputs U W s)) (e : Link N) (j : Fin 3) :
    diff e j (diff e j (action U s)) W =
      leftD (e,j) (component (e,j)) (inputs U W s) / s := by
  have hi : ContinuousAt (fun t => inputs U (turn e j t W) s) 0 :=
    continuousAt_const.prodMk_nhds ((turn_base W e j).continuousAt.prodMk_nhds continuousAt_const)
  apply HasDerivAt.deriv
  apply (((component_good (e,j)).turn_rate hp e j).div_const s).congr_of_eventuallyEq
  filter_upwards [hi.eventually (by simpa only [turn_zero] using hp.eventually :
    ∀ᶠ y in 𝓝 (inputs U (turn e j 0 W) s), Safe y)] with t ht
  exact (ht.domain.action_diff e j).deriv

theorem Safe.action_lap (hp : Safe (inputs U W s)) :
    lap (action U s) W = (∑ e : Link N, divergence e (inputs U W s))/s := by
  simp only [lap,hp.action_second,← sum_div,divergence]

omit [NeZero N] in
theorem diff_scale (e : Link N) (j : Fin 3) (f : Config N → ℝ) (c : ℝ) :
    diff e j (fun y => c * f y) = fun y => c * diff e j f y := by
  funext y
  exact deriv_const_mul_field _

theorem Safe.coeff_first (hp : Safe (inputs U W s)) (n : ℕ) (e : Link N) (j : Fin 3) :
    diff e j (coeff U n s) W = s^n * leftD (e,j) (normalized n) (inputs U W s) := by
  unfold coeff
  simp only [diff_scale,(normalized_good n).left_eq hp]

theorem Safe.coeff_second (hp : Safe (inputs U W s)) (n : ℕ) (e : Link N) (j : Fin 3) :
    diff e j (diff e j (coeff U n s)) W =
      s^n * leftD (e,j) (leftD (e,j) (normalized n)) (inputs U W s) := by
  unfold coeff
  simp only [diff_scale,(normalized_good n).twice_eq hp]

theorem Safe.coeff_lap (hp : Safe (inputs U W s)) (n : ℕ) :
    lap (coeff U n s) W = s^n * ∑ e, layerLap (normalized n) e (inputs U W s) := by
  simp only [lap,hp.coeff_second,layerLap,mul_sum]

theorem Safe.coeff_pair (hp : Safe (inputs U W s)) (n k : ℕ) :
    Microscopic.pairing (coeff U n s) (coeff U k s) W =
      s^(n+k) * ∑ e, layerPair (normalized n) (normalized k) e (inputs U W s) := by
  simp only [Microscopic.pairing,hp.coeff_first,layerPair,mul_sum,pow_add]
  refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
  exact mul_mul_mul_comm _ _ _ _

theorem cross (U W : Config N) (s : ℝ) (n : ℕ) :
    Microscopic.pairing (action U s) (coeff U n s) W =
      s^n * Microscopic.pairing (action U s) (fun y => normalized n (inputs U y s)) W := by
  unfold coeff
  simp only [Microscopic.pairing,diff_scale,mul_sum]
  exact sum_congr rfl fun e _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

end KS.Microscopic.Path
