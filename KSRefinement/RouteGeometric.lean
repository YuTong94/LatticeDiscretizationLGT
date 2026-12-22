import KSRefinement.RouteSplit

/-!
# Uniform geometric summation on any subset of a route

The constants below apply equally to a truncated final band, a
first group of reduced length, and the whole retained hierarchy.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}
open Spatial Finset
variable {d : Decay.KernelCost} {p q r : Fin R.J} {C D β : ℝ}
variable {h : Kernels hA k ρ} {E : Type} [Fintype E]
variable {a b α η U V H : ℝ} {u : R.Fields}

theorem separated_sum {ι : Type} {s : Finset ι} {f : ι → ℝ} {q : ℝ}
    (hq : 0 ≤ q) (hc : 0 ≤ C)
    (hf : ∀ i ∈ s, 0 ≤ f i) (ht : ∀ i ∈ s, f i ≤ C)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≤ q*f j ∨ f j ≤ q*f i) :
    (1-q) * ∑ i ∈ s, f i ≤ C := by
  induction s using Finset.strongInductionOn generalizing C
  rename_i s ih
  rcases s.eq_empty_or_nonempty with he|he
  · simpa only [he,sum_empty,mul_zero] using hc
  obtain ⟨i,hi,hh⟩ := exists_max_image s f he
  have hs : ∀ j ∈ s.erase i, f j ≤ q*f i := by
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    rcases hd j hj i hi hne with h|h
    · exact h
    exact (hh j hj).trans (h.trans (mul_le_mul_of_nonneg_left (hh j hj) hq))
  have hb := ih (s.erase i) (erase_ssubset hi) (mul_nonneg hq (hf i hi))
    (fun j hj => hf _ (mem_of_mem_erase hj)) hs
    (fun j hj k hk => hd _ (mem_of_mem_erase hj) _ (mem_of_mem_erase hk))
  rw [← sum_erase_add _ _ hi]
  linarith only [hb,ht i hi]

def series (α : ℝ) := (1- (2:ℝ)^(-α))⁻¹

theorem ratio_lt (ha : 0 < α) : (2:ℝ)^(-α) < 1 :=
  rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr ha)

theorem series_pos (ha : 0 < α) : 0 < series α := inv_pos.mpr (sub_pos.mpr (ratio_lt ha))

omit [NeZero T] in
theorem spacing_mono (hi : i ≤ j) (hj : j ≤ R.J) :
    R.spacing i ≤ R.spacing j :=
  (inv_le_inv₀ (R.side_pos i) (R.side_pos j)).mpr ((R.L j).side_mono (R.span hi hj).1)

omit [NeZero T] in
theorem spacing_double (hi : i < j) (hj : j ≤ R.J) :
    2 * R.spacing i ≤ R.spacing j :=
  (spacing_step (hi.trans_le hj)).trans (spacing_mono hi hj)

theorem ratio_power (ha : 0 < α) (hb : 0 < b) (h : 2*a ≤ b) (hp : 0 ≤ a) :
    a^α ≤ (2:ℝ)^(-α) * b^α := by
  rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2),← div_eq_inv_mul,← div_rpow hb.le (by norm_num)]
  exact rpow_le_rpow hp ((le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((mul_comm ..).trans_le h)) ha.le

omit [NeZero T] in
theorem geometric_positive {s : Finset (Fin R.J)} (ha : 0 < α) (hc : 0 ≤ C)
    (h : ∀ i ∈ s, R.spacing i ^ α ≤ C) :
    ∑ i ∈ s, R.spacing i ^ α ≤ series α * C := by
  rw [series,le_inv_mul_iff₀ (sub_pos.mpr (ratio_lt ha))]
  refine separated_sum (by positivity) hc
    (fun i _ => rpow_nonneg (R.spacing_pos _).le _) h ?_
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hj|hi
  · exact Or.inl (ratio_power ha (R.spacing_pos _) (spacing_double hj j.isLt.le)
      (R.spacing_pos _).le)
  exact Or.inr (ratio_power ha (R.spacing_pos _) (spacing_double hi i.isLt.le)
    (R.spacing_pos _).le)

omit [NeZero T] in
theorem band_power (ha : 0 < α) (hl : l ≤ R.J) (j : ℕ) :
    ∑ i ∈ R.band j l, R.spacing i ^ α ≤ series α * R.spacing l ^ α :=
  geometric_positive ha (rpow_nonneg (R.spacing_pos _).le _) fun _ hi =>
    rpow_le_rpow (R.spacing_pos _).le (spacing_mono (mem_band.mp hi).2.le hl) ha.le

end KS.Tile.Route
