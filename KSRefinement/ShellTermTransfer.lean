import KSRefinement.FreeSiteTransfer

/-!
# Comparing shell summands in a common box

Each summand has a bound with the same positive rate, including the
logarithmic terms at order zero. The ratio index and both periods are
quantified after the choice of constants.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Cover Grid Axial Decay Real Trial Block Box Cube Metric
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T M P k m : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P] {U : SpaceTime N T} {W : SpaceTime M P}
  {z : Point N T} {y : Point M P} {R η L C D : ℝ}
  {v : Source N T k → ℝ} {w : Source M P k → ℝ} (Q : ShellChart A k)

theorem axis_term (m j : ℕ) (U : SpaceTime N T) (i v) :
    Q.term m U j (.inl i) v = if j = 0 then
      morseLogEntry (Q.energy m U) (Q.center m U) (Q.shiftInput m U v) i +
        correctionEntry k (readB U) (Q.free m U v) i else 0 := by
  have he : Q.shiftInput m U v = Q.input m U v - Q.center m U := by
    rw [input_shift,add_sub_cancel_left]
  rw [he]
  rfl

theorem bond_term (m j : ℕ) (U : SpaceTime N T) (a v) :
    Q.term m U j (.inr (.inl a)) v = if j = 0 then
      logHaar Q.R.d (pickColor a (Q.free m U v)) else 0 := rfl

set_option maxHeartbeats 800000 in
theorem term_transfer (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ s η C : ℝ, 0 < s ∧ 0 < η ∧ 0 ≤ C ∧
    ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m,
    ∀ (U : SpaceTime N T) (W : SpaceTime M P),
    Axial.Regular s (lift U) → Axial.Regular s (lift W) →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ), Box.Fits N T R → Box.Fits M P R →
    Agrees z y R (lift U) (lift W) →
    ∀ (v : Source N T k → ℝ) (w : Source M P k → ℝ), Matches z y R v w →
    ∀ j i, dist (Flat.position z) (tiltPos N T k i) ≤ R →
    |Q.term m U j i v - Q.term m W j (copyRoot k z y i) w| ≤
      C * exp (-η*(R-dist (Flat.position z) (tiltPos N T k i))) := by
  obtain ⟨B⟩ := Q.comparison_scale hA ha
  obtain ⟨L,hl,h₀⟩ := Q.backward_transfer hA ha B
  have hp := B.pos
  have ht := half_le_self hp.le
  obtain ⟨H,hh,h₁⟩ := Q.morse_comparison hA ha B (half_pos hp).le ht hl
  let η := B.rate/2/2/2
  have he : 0 < η := by unfold η; positivity
  have hr : η ≤ B.rate/2 := by unfold η; linarith
  have ht' := (hr.trans ht).trans B.constraint
  have hb := add_nonneg B.nonneg hl
  have hd := Q.displacement_nonneg B.hard η hb
  let D := Q.displacementCost B.hard η (B.size+L)
  have hd' : 0 ≤ D := hd
  have hn := B.hard.normal_nonneg η hd'
  obtain ⟨F,hf,h₂⟩ := Q.haar_transfer
  obtain ⟨J,hj,hv⟩ := A.initial hA
  obtain ⟨P',hp',h₃⟩ := Q.planted_transfer B.hard he.le ht'
    (by linarith [S.positive,B.interaction]) hb hj.le
  let C := max (H + 2*B.hard.normalCost η D*2) (max (F*D) P')
  have hc : 0 ≤ C := hp'.trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨B.radius,η,C,B.small,he,hc,?_⟩
  intro N T M P _ _ _ _ m U W hu hw z y R hz hy h v w hm j i hi
  have hu' : Q.near U := hu.weaken B.near
  have hw' : Q.near W := hw.weaken B.near
  have hx := Q.input_inside hu' m v
  have hx' := Q.input_inside hw' m w
  have hi₀ := h₀ N T M P m U W hu hw z y R hz hy h v w hm
  have hi₁ := Q.input_transfer B he.le (hr.trans ht) hu hw h (hi₀.weaken he.le hr le_rfl le_rfl)
  have hi₂ := Q.displacement_transfer B.hard hu' hw' hx hx' hz hy h he.le ht' hb hi₁
  rcases i with i|i|i
  · change |_ - Q.term m W j (.inl (copyAxis k z y i)) w| ≤ _
    rw [axis_term,axis_term]
    split
    · have h₄ := h₁ N T M P m U W hu hw z y R hz hy h _ _
        (Q.shift_inside hu' m v) (Q.shift_inside hw' m w) hi₀ i hi
      have h₅ := Q.correction_transfer B.hard (v := v) (w := w) (m := m) hu' hw'
        he.le ht' hd' h hi₂ i hi
      rw [add_sub_add_comm]
      refine (abs_add_le _ _).trans ((add_le_add h₄ h₅).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left ..) (exp_pos _).le
    rw [sub_zero,abs_zero]
    positivity
  · change |_ - Q.term m W j (.inr (.inl (copyFree k z y i))) w| ≤ _
    rw [bond_term,bond_term]
    split
    · refine (h₂ N T M P m U W hu' hw' z y R hz hy v w η D hd' hi₂ i hi).trans ?_
      exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (exp_pos _).le
    rw [sub_zero,abs_zero]
    positivity
  refine (h₃ N T M P m U W hu' hw' z y R hz hy h _ _ hx hx' hi₁
    (loopJet (A.atRatio m) (j+1)) (fun d => (loopJet_bound _ _ d).trans (hv m d))
    (t := 1) (by norm_num) i hi).trans ?_
  exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (exp_pos _).le

end KS.Tile.ShellChart
