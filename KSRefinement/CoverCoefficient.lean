import KSRefinement.TreeBox

/-!
# The infinite volume coefficient at one root

Take a limit over cubic tori and bound the difference on any other
torus by the same interior estimate. There is no relation between
the periods of successive terms in the defining sequence.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Grid Decay Filter Topology Trial Block Cube Box Real
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {N T M P k m l : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {U : SpaceTime N T} {V X : Angles} {z : Point N T} {y : Point M P}
  {R s δ : ℝ} {Q : ShellChart A k}

/-- The functions to be expanded, with the hypothesis needed for
their gauge invariance. A microscopic density can take this to be true. -/
structure Assignment (S : Schedule) where
  outputRoot : {N T : ℕ} → [NeZero N] → [NeZero T] → ℕ → SpaceTime N T → Point N T → ℕ → ℝ
  admissible : ℕ → Prop

/-- For a shell step the chosen sites must reproduce the exact sum on
a common neighborhood and allow every color-invariant input. -/
structure Balance (Q : ShellChart A k) (Y : Assignment S) where
  radius : ℝ
  pos : 0 < radius
  allowed : ∀ m, ColorInvariant S.μ (A.atRatio m) → Y.admissible m
  balance : ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
    Axial.Regular radius (lift U) → ∀ l,
      ∑ z, Q.outputRoot m U z l = ∑ z, Y.outputRoot m U z l

def direct (Q : ShellChart A k) : Assignment S where
  outputRoot := Q.outputRoot
  admissible m := ColorInvariant S.μ (A.atRatio m)

def direct_balance (Q : ShellChart A k) : Balance Q Q.direct where
  radius := 1
  pos := zero_lt_one
  allowed _ h := h
  balance := by intros; rfl

variable {Y : Assignment S}

structure CoverControl (Y : Assignment S) where
  radius : ℝ
  small : 0 < radius
  cost : KernelCost
  compare : ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m,
    ∀ (U : SpaceTime N T) (V : SpaceTime M P),
    Axial.Regular radius (lift U) → Axial.Regular radius (lift V) →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ), 0 ≤ R → Box.Fits N T R → Box.Fits M P R →
    Agrees z y R (lift U) (lift V) → ∀ l ∈ Finset.range 6,
    |Y.outputRoot m U z l - Y.outputRoot m V y l| ≤ cost.size * exp (-cost.rate*R)
  gauge : ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, Y.admissible m →
    ∀ U : SpaceTime N T, Axial.Regular radius (lift U) →
    ∀ W : SpaceTime N T, ∀ g : Frame, Period N T g → lift W = Axial.gauge g (lift U) →
    ∀ z d, Y.outputRoot m U z d = Y.outputRoot m W z d

theorem cover_control (Q : ShellChart A k) (hA : A.Regular) (ha : Q.R.Adequate) :
    Nonempty (CoverControl Q.direct) := by
  obtain ⟨s,hs,a,h⟩ := Q.output_locality hA ha
  obtain ⟨t,ht,H⟩ := Q.output_gauge hA ha
  refine ⟨⟨min s t,lt_min hs ht,a,?_,?_⟩⟩
  · intro N T M P _ _ _ _ m U W hu hw
    exact h N T M P m U W (hu.weaken (min_le_left ..)) (hw.weaken (min_le_left ..))
  intro N T _ _ m hc U hu
  exact H N T m hc U (hu.weaken (min_le_right ..))

def Assignment.periodicRoot (Y : Assignment S) (m l : ℕ) (V : Angles) (n : ℕ) :=
  let z : Point (n+1) (n+1) := 0
  Y.outputRoot m (Box.periodic z V) z l

def Assignment.coverRoot (Y : Assignment S) (m l : ℕ) (V : Angles) :=
  limUnder atTop (Y.periodicRoot m l V)

theorem fits_eventually (R : ℝ) : ∀ᶠ n : ℕ in atTop, Box.Fits (n+1) (n+1) R := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*R))] with n hn
  have he : 2*R < ((n+1:ℕ):ℝ) := by push_cast; linarith
  exact ⟨he,he⟩

namespace CoverControl
variable (H : CoverControl Y)

theorem decay : Tendsto (fun r => H.cost.size * exp (-H.cost.rate*r)) atTop (𝓝 0) := by
  simpa only [mul_zero] using! (tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr H.cost.pos))).const_mul H.cost.size

theorem limit (hv : Small (H.radius/12) V) (m : ℕ) (hl : l ∈ Finset.range 6) :
    Tendsto (Y.periodicRoot m l V) atTop (𝓝 (Y.coverRoot m l V)) := by
  apply CauchySeq.tendsto_limUnder
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨R,hr,h⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (H.decay.eventually (gt_mem_nhds hε))).exists
  obtain ⟨n,hn⟩ := eventually_atTop.mp (fits_eventually R)
  refine ⟨n,?_⟩
  intro i hi j hj
  rw [Real.dist_eq]
  exact (H.compare _ _ _ _ m _ _ (hv.regular 0) (hv.regular 0) 0 0 R hr
    (hn i hi) (hn j hj) (periodic_match (hn i hi) (hn j hj) 0 0 (fun _ _ => rfl)) l hl).trans_lt h

theorem compare_cover (hu : Axial.Regular H.radius (lift U)) (hv : Small (H.radius/12) V)
    (hr : 0 ≤ R) (hz : Box.Fits N T R)
    (he : ∀ e : Cover.Edge, (Cover.size e.1:ℝ) ≤ R →
      Binary.translate (site z) (lift U) e = rotate (V e))
    (m : ℕ) (hl : l ∈ Finset.range 6) :
    |Y.outputRoot m U z l - Y.coverRoot m l V| ≤ H.cost.size * exp (-H.cost.rate*R) := by
  apply le_of_tendsto (tendsto_const_nhds.sub (H.limit hv m hl)).abs
  filter_upwards [fits_eventually R] with n hn
  refine H.compare N T (n+1) (n+1) m U _ hu (hv.regular 0) z 0 R hr hz hn ?_ l hl
  intro e h
  rw [he e h,periodic_read hn 0 V e h]

theorem locality (hv : Small (H.radius/12) V) (hx : Small (H.radius/12) X)
    (hr : 0 ≤ R) (he : ∀ e : Cover.Edge, (Cover.size e.1:ℝ) ≤ R → V e = X e)
    (m : ℕ) (hl : l ∈ Finset.range 6) :
    |Y.coverRoot m l V - Y.coverRoot m l X| ≤ H.cost.size * exp (-H.cost.rate*R) := by
  apply le_of_tendsto ((H.limit hv m hl).sub (H.limit hx m hl)).abs
  filter_upwards [fits_eventually R] with n hn
  exact H.compare _ _ _ _ m _ _ (hv.regular 0) (hx.regular 0) 0 0 R hr hn hn
    (periodic_match hn hn 0 0 he) l hl

end CoverControl
end KS.Tile.ShellChart
