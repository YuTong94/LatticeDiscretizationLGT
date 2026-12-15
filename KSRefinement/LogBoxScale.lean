import KSRefinement.CoverRay

/-!
# A logarithmic box at the physical coupling

The same cutoff fits all time periods after one threshold on the
spatial level. Its product with the physical chord width tends to
zero, with an explicit bound by the displacement used in (4).
-/
noncomputable section
namespace KS.Tile
open Real Filter Topology Trial
variable {N T i : ℕ} {t A c ρ μ : ℝ}

def logBox (A t : ℝ) := A*(1+|log t|)

theorem logBox_pos (ha : 0 < A) (t : ℝ) : 0 < logBox A t := by
  unfold logBox
  positivity

theorem logBox_lower (ha : 6 ≤ μ*A) (hm : 0 ≤ μ) (h : 0 ≤ A) (t : ℝ) :
    6*|log t| ≤ μ*logBox A t := by
  rw [logBox,← mul_assoc]
  exact mul_le_mul ha (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) (mul_nonneg hm h)

theorem logBox_prod (ha : 0 ≤ A) (ht : 0 < t) :
    logBox A t * t^(49/100:ℝ) ≤ A * displacement t := by
  have hh := abs_nonneg (log t)
  rw [logBox,mul_assoc,displacement]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by nlinarith only [hh,sq_nonneg |log t|]) (rpow_nonneg ht.le _)) ha

theorem coupling_zero (N : ℕ) (ρ : ℝ) :
    Tendsto (localCoupling N ρ) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_exp_atTop.comp (level_top N))

theorem displacement_zero (N : ℕ) (hr : 0 < ρ) :
    Tendsto (fun n => displacement (localCoupling N ρ n)) atTop (𝓝 0) := by
  have ht := coupling_zero N ρ
  have hu : Tendsto (fun n => 10000 * localCoupling N ρ n ^ (47/100:ℝ)) atTop (𝓝 0) := by
    simpa only [zero_rpow (by norm_num : (47/100:ℝ) ≠ 0),mul_zero] using
      (ht.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 47/100))).const_mul 10000
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun n => displacement_nonneg (localCoupling_pos hr N n)
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with n hn
  exact displacement_bound (localCoupling_pos hr N n) hn

theorem logBox_tends (N : ℕ) (hr : 0 < ρ) (ha : 0 < A) :
    Tendsto (fun n => logBox A (localCoupling N ρ n) * localCoupling N ρ n) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => A * displacement (localCoupling N ρ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (displacement_zero N hr).const_mul A
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · exact Eventually.of_forall fun n =>
      mul_nonneg (logBox_pos ha _).le (localCoupling_pos hr N n).le
  filter_upwards [(coupling_zero N ρ).eventually (ge_mem_nhds zero_lt_one)] with n hn
  have ht := localCoupling_pos hr N n
  refine le_trans ?_ (logBox_prod ha.le ht)
  apply mul_le_mul_of_nonneg_left _ (logBox_pos ha _).le
  exact (rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_ge ht hn (by norm_num))

theorem logBox_fits (N : ℕ) [NeZero N] (hr : 0 < ρ) (ha : 0 < A) :
    ∀ᶠ i : ℕ in atTop, ∀ T, ∀ [NeZero T],
      Box.Fits (N*2^i) (T*2^i) (logBox A (localCoupling N ρ i)+1) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have h₁ := ((logBox_tends N hr ha).add (coupling_zero N ρ)).const_mul 2
  rw [add_zero,mul_zero] at h₁
  filter_upwards [h₁.eventually (gt_mem_nhds (div_pos hr hn))] with i hi T inst
  let t := localCoupling N ρ i
  have ht : 0 < t := localCoupling_pos hr N i
  have he : ρ/N = (2:ℝ)^i * t := by
    unfold t
    rw [localCoupling,mesh]
    push_cast
    field_simp
    ring
  have hl : 2*(logBox A t+1) < (2:ℝ)^i := by
    apply lt_of_mul_lt_mul_right _ ht.le
    rw [mul_assoc,add_mul,one_mul,← he]
    exact hi
  have hh (M : ℕ) [NeZero M] : 2*(logBox A t+1) < ((M*2^i:ℕ):ℝ) := by
    push_cast
    exact hl.trans_le (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)))
  exact ⟨hh N,hh T⟩

theorem logBox_chord (N : ℕ) [NeZero N] (hr : 0 < ρ) (hc : 0 < c) (ha : 0 ≤ A) (i : ℕ) :
    let t := localCoupling N ρ i
    2 * logBox A t * chordScale N i c ≤ (2*A*shellScale ρ c) * displacement t := by
  dsimp only
  rw [chordScale_eq N i hr hc,Shell.radius]
  have h := logBox_prod ha (localCoupling_pos hr N i)
  exact (le_of_eq (by ring : _ = (2*shellScale ρ c) *
    (logBox A (localCoupling N ρ i) * (localCoupling N ρ i)^(49/100:ℝ)))).trans
      ((mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two (shellScale_pos hr hc).le)).trans_eq
        (by ring))

end KS.Tile
