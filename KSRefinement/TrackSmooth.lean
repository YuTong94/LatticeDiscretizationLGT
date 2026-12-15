import KSRefinement.TrackPolynomial

/-!
# Uniform joint derivatives of the selected boundary path

The input consists of the two ambient endpoints and the duration.
The bounds are uniform in the torus and in every path fraction.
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

abbrev Data (N : ℕ) := Frame N × Frame N × ℝ

def run (p : Data N) := speed p.1 p.2.1 p.2.2

def move (p : Data N) := position p.1 (run p)

def update (z : Data N × Motion N) := step z.1.1 z.1.2.1 z.1.2.2 z.2

def Within (p : Data N) := Window p.1 p.2.1 p.2.2

variable {p : Data N}

theorem Within.bound (h : Within p) : ‖p‖ ≤ 2 := by
  refine norm_prod_le_iff.mpr ⟨h.base.le.trans (by norm_num),norm_prod_le_iff.mpr ⟨?_,?_⟩⟩
  · linarith only [norm_sub_norm_le p.2.1 p.1,h.base,h.endpt]
  rw [Real.norm_eq_abs]
  exact h.time.le.trans (by norm_num)

theorem Within.eventually (h : Within p) : ∀ᶠ y in 𝓝 p, Within y := by
  have hc : Continuous (fun y : Data N => ‖y.2.1 - y.1‖) := by fun_prop
  have hs : Continuous (fun y : Data N => |y.2.2|) := by fun_prop
  have hx : Continuous (fun y : Data N => ‖y.1‖) := by fun_prop
  filter_upwards [hx.continuousAt.eventually (gt_mem_nhds h.base),
    hc.continuousAt.eventually (gt_mem_nhds h.endpt),
    hs.continuousAt.eventually (gt_mem_nhds h.time)] with y hy h1 h2
  exact ⟨hy,h1,h2⟩

theorem Within.small (h : Within p) : ‖run p‖ < 1/32 :=
  (Window.solves h).bound h |>.trans_lt (by norm_num)

def updateCost (n : ℕ) := (2+2:ℝ) + 2 * accelCost n (2+2) 2 2

theorem green_bound (N : ℕ) [NeZero N] : ‖(green (N := N))‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two ?_
  intro P
  exact green_le P

theorem green_jet (h : AtBound n f x A) : AtBound n (fun y => green (f y)) x (2*A) :=
  h.linear green (green_bound N)

theorem update_bound {z : Data N × Motion N} (hz : ‖z‖ ≤ 2) (n : ℕ) :
    AtBound n update z (updateCost n) := by
  have hi : AtBound n (fun q => q) z 2 :=
    (AtBound.identity hz n).mono (max_le le_rfl (by norm_num))
  unfold update step rhs position updateCost
  apply AtBound.add
  · exact (hi.fst.snd.fst.sub hi.fst.fst).contraction fix fix_le
  apply green_jet
  apply acceleration_jet _ hi.snd hi.fst.snd.snd
  exact (hi.fst.fst.contraction fix fix_le).add (hi.snd.contraction integral int_le)

theorem Within.update (h : Within p) (n : ℕ) :
    AtBound n update (p,run p) (updateCost n) := by
  have hpr : ‖(p,run p)‖ ≤ 2 :=
    norm_prod_le_iff.mpr ⟨h.bound,h.small.le.trans (by norm_num)⟩
  exact update_bound hpr n

def runCost (n : ℕ) := implicitCost (max 2 1 + updateCost (n+1)) 2 2 (n+1)

theorem Within.run_jet (h : Within p) (n : ℕ) : AtBound n run p (runCost n) := by
  have hs : ∀ᶠ v in 𝓝 (run p), ‖v‖ < 1/32 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds h.small)
  refine (contract_bound (h.update (n+1)) ?_ ?_ ?_ h.bound
    (h.small.le.trans (by norm_num))).lower (Nat.le_succ n)
  · filter_upwards [h.eventually] with y hy
    exact (Window.solves hy).equation
  · filter_upwards [(continuous_fst.tendsto (p,run p)).eventually h.eventually,
      (continuous_snd.tendsto (p,run p)).eventually hs] with z hz hv
    intro he
    exact (Window.solves hz).unique ⟨hv.le,he⟩ hz
  · filter_upwards [hs] with v hv
    exact step_sub h.base.le p.2.1 h.time.le hv.le h.small.le

def moveCost (n : ℕ) := max 2 1 + runCost n

theorem Within.move_jet (h : Within p) (n : ℕ) : AtBound n move p (moveCost n) :=
  ((AtBound.identity h.bound n).fst.contraction fix fix_le).add
    ((h.run_jet n).contraction integral int_le)

theorem Within.velocity (h : Within p) (n : ℕ) (t : Time) :
    AtBound n (fun y => atTime t (run y)) p (runCost n) :=
  (h.run_jet n).contraction (atTime t) fun v => at_le v t

theorem Within.location (h : Within p) (n : ℕ) (t : Time) :
    AtBound n (fun y => atTime t (move y)) p (moveCost n) :=
  (h.move_jet n).contraction (atTime t) fun v => at_le v t

end KS.Microscopic.Path
