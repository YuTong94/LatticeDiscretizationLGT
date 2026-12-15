import KSRefinement.HaarLogBound

/-!
# The zeroth-order bound for all five extended coefficients

The constants are fixed before the incoming ratio, both periods, the
coarse field and the Gaussian coordinate. Each estimate is linear in
the number of free fine coordinates.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Block Grid Real
open scoped Classical
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {k : ℕ} (Q : ShellChart A k)

theorem uniform_values (hA : A.Regular) :
    ∃ s D : ℝ, 0 < s ∧ 0 ≤ D ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m : ℕ, ∀ U : SpaceTime N T,
      Axial.Regular s (lift U) → Q.values m U D := by
  obtain ⟨a,D₁,ha,h₁,hg⟩ := hard_weight_bound k Q.R.g
  obtain ⟨D₂,h₂,hj⟩ := Q.P.haar_bound
  obtain ⟨D₃,h₃,hi⟩ := inherited_bound A hA
  let s := min a Q.P.σ
  have hs : 0 < s := lt_min ha Q.P.small
  have hσ : s ≤ Q.P.σ := min_le_right ..
  have h := Q.P.bounds hs.le hσ Q.P.small le_rfl (mul_pos Q.P.factor Q.P.small) le_rfl
  let D := |Q.d.logCost| + D₁ + D₂ + ((2:ℝ)^k)^3 * D₃
  refine ⟨s,D,hs,by unfold D; positivity,?_⟩
  intro N T _ _ m U hu j _ w
  let B := readB U
  let x := Q.center m U
  let F := Q.energy m U
  let y := fromMorse Q.d F x (trimBox Q.P.u w)
  let z := hardSolve N T k (coarseField B) Q.d.r y
  let n := (Fintype.card (Source N T k) : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hb : Axial.Regular s (coarseField B) := by
    simpa only [B,readB,coarseField,(Torus.chart N T).pack_read] using hu
  have hf := Q.center_valid m hs.le h.tolerance hu
  have hy : ‖y-x‖ < 2*Q.d.inverse*Q.P.u := h.eval_size hf (trimBox_strict Q.P.cutoff w)
  have hz : ‖z‖ ≤ Q.P.cap := Q.P.limit hf hσ hy.le
  have hz' := hz.trans_lt Q.P.cap_inside
  have hh := Q.R.valid.chart N T B (hb.weaken h.regular)
  have hM : |log (morseDet F x (y-x))| ≤ n * |Q.d.logCost| :=
    (hf.log_total (hy.trans h.domain).le).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hn)
  have hG := hg N T _ (hb.weaken (min_le_left ..)) hh z
    ((hz'.le.trans (min_le_left ..)).trans Q.R.valid.size.outer)
  have hJ := hj N T z hz
  have hI : |inherited k B Q.d S.μ (A.atRatio m) j y| ≤ n * ((2:ℝ)^k)^3 * D₃ :=
    (hi N T k m (j+1) _ z (hz'.trans_le (min_le_right ..))).trans
      (mul_le_mul_of_nonneg_right hh.site_card h₃)
  have hc : |Q.R.jacobianCost B Q.d F x y| ≤ n*|Q.d.logCost| + n*D₁ + n*D₂ :=
    (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hM hG)) hJ)
  change |(if j = 0 then Q.R.jacobianCost B Q.d F x y else 0) +
    inherited k B Q.d S.μ (A.atRatio m) j y| ≤ n * D
  have ht : |if j = 0 then Q.R.jacobianCost B Q.d F x y else 0| ≤
      |Q.R.jacobianCost B Q.d F x y| := by split <;> simp
  exact (abs_add_le _ _).trans ((add_le_add (ht.trans hc) hI).trans_eq (by unfold D; ring))


theorem uniform_of_pairs (hA : A.Regular) {θ C : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C) :
    ∃ s M : ℝ, 0 < s ∧ 0 ≤ M ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m : ℕ, ∀ U : SpaceTime N T,
      Axial.Regular s (lift U) → Q.pairs m U θ C → Q.bounded m U M := by
  obtain ⟨a,D,ha,hD,hv⟩ := Q.uniform_values hA
  obtain ⟨M,hM,hm⟩ := Q.bounded_of_pairs hθ hC hD
  have hp := Q.P.small
  refine ⟨min a (Q.P.σ/2),M,lt_min ha (half_pos hp),hM,?_⟩
  intro N T _ _ m U hu ht
  have he : U ∈ support N T (Q.P.σ^2/2) := strict_of_regular
    (hu.weaken (min_le_right ..)) (by nlinarith [sq_pos_of_pos hp])
  exact hm N T m Q.P.top hp (by linarith) he (hv N T m U (hu.weaken (min_le_left ..))) ht

end KS.Tile.ShellChart
