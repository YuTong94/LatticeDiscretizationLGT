import KSRefinement.SquareTransfer

/-!
# Comparison of the actual forward Morse coordinates

Choose one small-curvature threshold and one rate compatible with
the normal equations, the root inverse, and the interaction.
All estimates below also work at smaller positive rates.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Grid Axial Decay Real Trial Block Box Smooth
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T M P k m : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P] {U : SpaceTime N T} {W : SpaceTime M P}
  {z : Point N T} {y : Point M P} {R η L C D : ℝ}
  {v : Source N T k → ℝ} {w : Source M P k → ℝ} (Q : ShellChart A k)

structure ComparisonScale where
  hard : HardControl Q.R
  mixed : MixedControl k Q.d.η Q.d.root Q.d.inverse
  radius : ℝ
  rate : ℝ
  size : ℝ
  small : 0 < radius
  near : radius ≤ Q.P.σ/2
  pos : 0 < rate
  constraint : rate ≤ hard.rate
  interaction : rate ≤ S.μ/12
  inverse : rate ≤ Q.d.ρ
  root : rate ≤ Q.d.η
  pair : rate ≤ mixed.rate
  nonneg : 0 ≤ size
  center : Q.CenterComparison radius rate size

theorem comparison_scale (hA : A.Regular) (ha : Q.R.Adequate) :
    Nonempty Q.ComparisonScale := by
  obtain ⟨H⟩ := hard_control ha
  obtain ⟨G⟩ := mixed_control k (U := Q.d.root) Q.d.rate Q.d.inverse_pos
  obtain ⟨s,η,C,hs,hs',hη,ht,hμ,hr,hc,h⟩ := Q.center_transfer hA H
  let θ := min η (min Q.d.η G.rate)
  have hp : 0 < θ := lt_min hη (lt_min Q.d.rate G.pos)
  have hl : θ ≤ η := min_le_left ..
  refine ⟨⟨H,G,s,θ,C,hs,hs',hp,hl.trans ht,hl.trans hμ,hl.trans hr,
    (min_le_right ..).trans (min_le_left ..),(min_le_right ..).trans (min_le_right ..),hc,?_⟩⟩
  intro N T M P _ _ _ _ m U W hu hw z y R hz hy he
  exact (h N T M P m U W hu hw z y R hz hy he).weaken hp.le hl le_rfl le_rfl

theorem root_transfer (G : MixedControl k Q.d.η Q.d.root Q.d.inverse)
    (hη : 0 ≤ η) (ht : η ≤ G.rate) (hd : 0 ≤ D)
    (hu : Q.near U) (hw : Q.near W)
    {F : Matrix (Source N T k) (Source M P k) ℝ}
    (hv : ‖v‖ < Q.bufferRadius) (hw' : ‖w‖ < Q.bufferRadius)
    (h : Transfers (finePos N T k) (Flat.position z) R η D F F
      (morseMatrix (Q.energy m U) (Q.center m U) v)
      (morseMatrix (Q.energy m W) (Q.center m W) w)) :
    Transfers (finePos N T k) (Flat.position z) R η (G.cost*D) F F
      (Q.root m U v) (Q.root m W w) := by
  letI := fineMetric N T k
  letI := fineMetric M P k
  have ha := (Q.center_control hu m).2
  have hb := (Q.center_control hw m).2
  have h₁ := (hv.trans Q.buffer_lt).le.trans Q.P.top.inner_range
  have h₂ := (hw'.trans Q.buffer_lt).le.trans Q.P.top.inner_range
  rw [← ha.square _ h₁,← hb.square _ h₂] at h
  exact G.transfer N T M P (ha.roots v h₁) (hb.roots w h₂) hη ht hd h

def ForwardComparison (s η L D : ℝ) :=
  ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m : ℕ,
    ∀ (U : SpaceTime N T) (W : SpaceTime M P),
    Axial.Regular s (lift U) → Axial.Regular s (lift W) →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ) (hz : Box.Fits N T R) (hy : Box.Fits M P R),
    Agrees z y R (lift U) (lift W) →
    ∀ (v : Source N T k → ℝ) (w : Source M P k → ℝ),
    ‖v‖ < Q.bufferRadius → ‖w‖ < Q.bufferRadius →
    let F := fineMap k z y hz hy
    InteriorError (finePos N T k) (Flat.position z) R η L (v-F.mat *ᵥ w) →
    InteriorError (finePos N T k) (Flat.position z) R (η/2) D
      (Q.forward m U v - F.mat *ᵥ Q.forward m W w)

theorem forward_transfer (hA : A.Regular) (ha : Q.R.Adequate) (B : Q.ComparisonScale)
    (hη : 0 ≤ η) (ht : η ≤ B.rate) (hl : 0 ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ Q.ForwardComparison B.radius η L D := by
  obtain ⟨D,hd,h⟩ := Q.hessian_transfer hA ha B.hard hη (ht.trans B.constraint)
    (ht.trans B.interaction) (add_nonneg B.nonneg hl)
  have := B.mixed.nonneg
  have := Q.d.root_pos
  have := Q.d.radius
  refine ⟨Q.d.root*L + B.mixed.cost*(2*D)*Q.d.a,by positivity,?_⟩
  intro N T M P _ _ _ _ m U W hu hw z y R hz hy he v w hv hw' F hi
  letI := fineMetric N T k
  have hu' : Q.near U := hu.weaken B.near
  have hw₀ : Q.near W := hw.weaken B.near
  have hc := (B.center N T M P m U W hu hw z y R hz hy he).weaken hη ht le_rfl le_rfl
  have hm := Q.average_transfer hη hd h hu' hw₀ hz hy he hc hv hw' hi
  have hη' := (half_le_self hη).trans ht
  have hr := Q.root_transfer B.mixed (by positivity) (hη'.trans B.pair)
    (by positivity) hu' hw₀ hv hw' hm
  have hs : ExpRows (finePos N T k) (finePos N T k) Q.d.η Q.d.root (Q.root m U v) :=
    ((Q.center_control hu' m).2.roots v ((hv.trans Q.buffer_lt).le.trans Q.P.top.inner_range)).rows
  exact hr.apply (hi.weaken (by positivity) (half_le_self hη) le_rfl le_rfl)
    ((hw'.trans Q.buffer_lt).le.trans Q.P.top.inner_range) hs (by positivity)
    (hη'.trans B.root) hl

end KS.Tile.ShellChart
