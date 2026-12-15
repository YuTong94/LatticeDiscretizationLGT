import KSRefinement.CenterTransfer

/-!
# The classical site contribution on different periods

All tensor values are evaluated at the actual planted minimizer.
Neither the stationary point nor the free coordinate of that point
is assumed to be local.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Cover Grid Axial Decay Real Trial Block Box
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T M P k m : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P] {U : SpaceTime N T} {W : SpaceTime M P}
  {z : Point N T} {y : Point M P} {R η L D : ℝ}
  {x : Source N T k → ℝ} (Q : ShellChart A k)

theorem planted_clipped (hu : Q.near U) (hx : Q.Inside m U x) :
    planted k (readB U) Q.d x = clipped N T k (lift U) (Q.solution U x) := by
  rw [clipped_inside _ (Q.solution_strict hu hx)]
  change background N T k (coarseField (readB U)) (Q.solution U x) = _
  rw [readB,coarseField,(Torus.chart _ _).pack_read]

theorem planted_transfer (H : HardControl Q.R)
    (hη : 0 ≤ η) (ht : η ≤ H.rate) (hμ : η ≤ S.μ/4) (hL : 0 ≤ L) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m,
      ∀ (U : SpaceTime N T) (W : SpaceTime M P), Q.near U → Q.near W →
      ∀ (z : Point N T) (y : Point M P) (R : ℝ) (hz : Box.Fits N T R) (hy : Box.Fits M P R),
      Agrees z y R (lift U) (lift W) →
      ∀ (x : Source N T k → ℝ) (w : Source M P k → ℝ), Q.Inside m U x → Q.Inside m W w →
      InteriorError (finePos N T k) (Flat.position z) R η L (x - (fineMap k z y hz hy).mat *ᵥ w) →
      ∀ (v : Jets), (∀ d, ‖v d‖ ≤ D) → ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ i, dist (Flat.position z) (rootPos N T k i) ≤ R →
        |scaledRoot S.μ t v (site i) (planted k (readB U) Q.d x) -
          scaledRoot S.μ t v (site (copyFine k z y i)) (planted k (readB W) Q.d w)| ≤
            C * exp (-η*(R-dist (Flat.position z) (rootPos N T k i))) := by
  obtain ⟨C,hc,h⟩ := rooted_transfer k S.positive hD
  have hd := Q.displacement_nonneg H η hL
  refine ⟨C*(Q.displacementCost H η L+1),by positivity,?_⟩
  intro N T M P _ _ _ _ m U W hu hw z y R hz hy he x w hx hw' hi v hv t ht' i hj
  rw [Q.planted_clipped hu hx,Q.planted_clipped hw hw']
  exact h N T M P _ _ (repeats _) (repeats _) z y R hz hy he v hv ht' _ _
    hη hμ hd (Q.displacement_transfer H hu hw hx hw' hz hy he hη ht hL hi) i hj

theorem classical_comparison (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ s η C : ℝ, 0 < s ∧ 0 < η ∧ 0 ≤ C ∧
    ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m,
      ∀ (U : SpaceTime N T) (W : SpaceTime M P),
      Axial.Regular s (lift U) → Axial.Regular s (lift W) →
      ∀ (z : Point N T) (y : Point M P) (R : ℝ), 0 ≤ R →
      Box.Fits N T R → Box.Fits M P R → Agrees z y R (lift U) (lift W) →
      ∀ i, tiltRoot N T k i = z →
        |Q.classicalTerm m U i - Q.classicalTerm m W (copyRoot k z y i)| ≤ C * exp (-η*R) := by
  obtain ⟨H⟩ := hard_control ha
  obtain ⟨D,hD,hv⟩ := A.initial hA
  obtain ⟨s,η,L,hs,hs',hη,ht,hμ,_,hL,h⟩ := Q.center_transfer hA H
  obtain ⟨C,hc,hp⟩ := Q.planted_transfer H hη.le ht (by linarith [S.positive]) hL hD.le
  refine ⟨s,η,C,hs,hη,hc,?_⟩
  intro N T M P _ _ _ _ m U W hu hw z y R hr hz hy he i hi
  rcases i with i|i|i
  · change |(0:ℝ)-0| ≤ _
    rw [sub_zero,abs_zero]
    positivity
  · change |(0:ℝ)-0| ≤ _
    rw [sub_zero,abs_zero]
    positivity
  have hpos : dist (Flat.position z) (rootPos N T k i) = 0 := by
    change coarseRoot N T k i = z at hi
    change dist _ (Flat.position (coarseRoot N T k i)) = _
    rw [hi,dist_self]
  have hm := hp N T M P m U W (hu.weaken hs') (hw.weaken hs') z y R hz hy he _ _
    (Q.center_inside m U) (Q.center_inside m W) (h N T M P m U W hu hw z y R hz hy he)
    _ (hv m) (t := 0) (by norm_num) i (hpos.trans_le hr)
  rw [hpos,sub_zero] at hm
  exact hm

theorem classical_output (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ s η C : ℝ, 0 < s ∧ 0 < η ∧ 0 ≤ C ∧
    ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m,
      ∀ (U : SpaceTime N T) (W : SpaceTime M P),
      Axial.Regular s (lift U) → Axial.Regular s (lift W) →
      ∀ (z : Point N T) (y : Point M P) (R : ℝ), 0 ≤ R →
      Box.Fits N T R → Box.Fits M P R → Agrees z y R (lift U) (lift W) →
      |Q.outputRoot m U z 0 - Q.outputRoot m W y 0| ≤ C * exp (-η*R) := by
  obtain ⟨s,η,C,hs,ht,hc,h⟩ := Q.classical_comparison hA ha
  obtain ⟨G,hg,hG⟩ := tilt_growth k zero_lt_one
  refine ⟨s,η,(2:ℝ)^k*(C*G),hs,ht,by positivity,?_⟩
  intro N T M P _ _ _ _ m U W hu hw z y R hr hz hy he
  have hz' := hz.lower (show 2*(R/2) ≤ R by linarith)
  have hy' := hy.lower (show 2*(R/2) ≤ R by linarith)
  have hf := alignment_centered k z y (div_nonneg hr zero_le_two) hz' hy'
  have hd := collect_compare _ hf (div_nonneg hr zero_le_two) (hG N T)
    (Q.classicalTerm m U) (Q.classicalTerm m W)
    (mul_nonneg hc (exp_pos (-η*R)).le) (fun i hi => h N T M P m U W hu hw z y R hr hz hy he _ hi)
  rw [outputRoot,outputRoot,Q.classical_eq,Q.classical_eq,← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^k),mul_assoc ((2:ℝ)^k),mul_right_comm C]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

end KS.Tile.ShellChart
