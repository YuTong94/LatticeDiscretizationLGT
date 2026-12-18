import KSRefinement.TrackTransport

/-!
# Left generator calculus for ambient endpoint functions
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

def direction (i : Link N × Fin 3) (p : Data N) : Data N :=
  (0,basis p.2.1 i.1 i.2,0)

def leftD (i : Link N × Fin 3) (H : Data N → ℝ) (p : Data N) :=
  fderiv ℝ H p (direction i p)

def clockD (H : Data N → ℝ) (p : Data N) :=
  fderiv ℝ H p (0,0,1)

def component (i : Link N × Fin 3) (p : Data N) := drive p i

def directionCost (n : ℕ) := max 0 (max (2^n * 1 * (max 2 (1:ℝ))) 0)

def componentCost (n : ℕ) := 2 * (2^n * runCost n * max 2 1)

theorem Within.direction_jet (h : Within p) (i : Link N × Fin 3) (n : ℕ) :
    AtBound n (direction i) p (directionCost n) := by
  have hi := AtBound.identity h.bound n
  refine (AtBound.const (norm_zero (E := Frame N)).le).prod
    ((AtBound.pi (by positivity) ?_).prod (AtBound.const (norm_zero (E := ℝ)).le))
  intro l
  by_cases hl : l = i.1
  · simp only [basis,ite_eq_left hl]
    exact (AtBound.const (Axial.gen_norm _)).ringMul (hi.snd.fst.proj i.1)
  simp only [basis,ite_eq_right hl]
  exact AtBound.const (by rw [norm_zero]; positivity)

def starQ : Quat →L[ℝ] Quat :=
  LinearMap.mkContinuous ({
    toFun := star
    map_add' := star_add
    map_smul' := fun c v => Quaternion.star_smul c v } : Quat →ₗ[ℝ] Quat)
    1 fun v => by rw [one_mul]; exact (norm_star v).le

theorem Within.component_jet (h : Within p) (i : Link N × Fin 3) (n : ℕ) :
    AtBound n (component i) p (componentCost n) := by
  have hi := AtBound.identity h.bound n
  have hv := (hi.snd.fst.proj i.1).contraction starQ
    (fun v => (norm_star v).le)
  have hb : ‖Flat.componentL i.2‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v => Axial.tangent_le i.2 v
  exact (((h.velocity n 1).proj i.1).ringMul hv).linear _ hb

theorem component_good (i : Link N × Fin 3) : Good (component i) :=
  fun _ hp n => (hp.domain.component_jet i n).smooth

theorem leftD_bound (hp : Within p) (h : AtBound (n+1) H p C) (i : Link N × Fin 3) :
    AtBound n (leftD i H) p (2^n * C * directionCost n) :=
  h.derivative.clm_apply (hp.direction_jet i n)

namespace Good

theorem left (h : Good H) (i : Link N × Fin 3) : Good (leftD i H) :=
  fun _ hp n => (h.df hp n).clm_apply (hp.domain.direction_jet i n).smooth

theorem clock (h : Good H) : Good (clockD H) :=
  fun _ hp n => (h.df hp n).clm_apply contDiffAt_const

theorem add (h : Good H) (k : Good K) : Good (fun y => H y + K y) :=
  fun _ hp n => (h hp n).add (k hp n)

theorem mul (h : Good H) (k : Good K) : Good (fun y => H y * K y) :=
  fun _ hp n => (h hp n).mul (k hp n)

theorem scale (h : Good H) (c : ℝ) : Good (fun y => c * H y) :=
  fun _ hp n => contDiffAt_const.mul (h hp n)

theorem sum {I : Type} {S : Finset I} {H : I → Data N → ℝ}
    (h : ∀ i ∈ S, Good (H i)) : Good (fun y => ∑ i ∈ S, H i y) :=
  fun _ hp n => ContDiffAt.sum fun i hi => h i hi hp n

theorem turn_rate (h : Good H) (hp : Safe (inputs U W s)) (e : Link N) (j : Fin 3) :
    HasDerivAt (fun t => H (inputs U (turn e j t W) s)) (leftD (e,j) H (inputs U W s)) 0 := by
  have hi : HasDerivAt (fun t => inputs U (turn e j t W) s)
      (direction (e,j) (inputs U W s)) 0 :=
    (hasDerivAt_const 0 (base U)).prodMk ((turn_base W e j).prodMk (hasDerivAt_const _ _))
  have hc := (h.diff (p := inputs U (turn e j 0 W) s)
    (by rw [turn_zero]; exact hp)).hasFDerivAt.comp_hasDerivAt 0 hi
  simpa only [turn_zero] using! hc

theorem clock_rate (h : Good H) (hp : Safe (inputs U W s)) :
    HasDerivAt (fun t => H (inputs U W t)) (clockD H (inputs U W s)) s :=
  (h.diff hp).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s (base U)).prodMk
    ((hasDerivAt_const s (base W)).prodMk (hasDerivAt_id' s)))

theorem left_eq (h : Good H) (hp : Safe (inputs U W s)) (e : Link N) (j : Fin 3) :
    Microscopic.diff e j (fun y => H (inputs U y s)) W = leftD (e,j) H (inputs U W s) :=
  (h.turn_rate hp e j).deriv

theorem twice_eq (h : Good H) (hp : Safe (inputs U W s)) (e : Link N) (j : Fin 3) :
    Microscopic.diff e j (Microscopic.diff e j (fun y => H (inputs U y s))) W =
      leftD (e,j) (leftD (e,j) H) (inputs U W s) := by
  have hi : ContinuousAt (fun t => inputs U (turn e j t W) s) 0 :=
    continuousAt_const.prodMk_nhds ((turn_base W e j).continuousAt.prodMk_nhds continuousAt_const)
  apply HasDerivAt.deriv
  apply ((h.left (e,j)).turn_rate hp e j).congr_of_eventuallyEq
  filter_upwards [hi.eventually (by simpa only [turn_zero] using hp.eventually :
    ∀ᶠ y in 𝓝 (inputs U (turn e j 0 W) s), Safe y)] with t ht
  exact h.left_eq ht e j

end Good

end KS.Microscopic.Path
