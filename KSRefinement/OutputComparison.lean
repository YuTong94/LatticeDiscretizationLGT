import KSRefinement.CollectedRoots

/-!
# Exponential comparison at every order from scalar data on a box

Assume comparison of the classical density at the center, the Gram
diagonal there and scalar values of the three kinds of shell summands
nearby. The result bounds the full coefficient at the center with no
hypothesis on how the mixed derivatives on the two tori compare.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Trial Block Grid Decay Finset Real
open scoped Classical
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {k m N T M P : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {U : SpaceTime N T} {V : SpaceTime M P} (Q : ShellChart A k)
  {z : Point N T} {y : Point M P} {R C η G : ℝ}

structure MatchedData (m : ℕ) (U : SpaceTime N T) (V : SpaceTime M P)
    (b : Alignment k z y R) (η C : ℝ) : Prop where
  centers : b.centered
  classical : ∀ r, tiltRoot N T k r.val = z →
    |Q.classicalTerm m U r.val - Q.classicalTerm m V (b.roots r).val| ≤ C * exp (-η*R)
  gram : |gramRoot k U z - gramRoot k V y| ≤ C * exp (-η*R)
  terms : Q.MatchedTerms m U V b 5 η C

theorem base_compare (hu : Q.near U) (hv : Q.near V) (hr : 0 ≤ R) (hc : 0 ≤ C)
    (hg : GrowthAt (tiltPos N T k) 1 G)
    {b : Alignment k z y R} (hb : Q.MatchedData m U V b η C)
    {d : ℕ} (hd : d ≤ 4) {B : ℝ}
    (hp : |Q.pairSource m U d z - Q.pairSource m V d y| ≤ B) :
    |Q.outputRoot m U z (d+1) - Q.outputRoot m V y (d+1)| ≤
      (C*G+C) * exp (-η*R) + B := by
  have ht : |Q.atOrigin m U d z - Q.atOrigin m V d y| ≤ C * exp (-η*R) * G :=
    collect_compare b hb.centers hr hg _ _ (by positivity)
      (fun r _ => hb.terms d (by omega) r _ _ .zero)
  have hi : |(if d = 0 then gramRoot k U z else 0) -
      (if d = 0 then gramRoot k V y else 0)| ≤ C * exp (-η*R) := by
    split
    · exact hb.gram
    rw [sub_self,abs_zero]
    positivity
  rw [Q.output_succ hu,Q.output_succ hv,← mul_sub,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ ((2:ℝ)^k)⁻¹ ^ d)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))))).trans ?_
  rw [add_sub_add_comm,add_sub_add_comm (Q.atOrigin _ _ _ _)]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans ((add_le_add ht hi).trans_eq (by ring))) hp)

theorem output_comparison (hA : A.Regular) (hR : Q.R.Adequate) (hη : 0 < η) (hc : 0 ≤ C) :
    ∃ s : ℝ, 0 < s ∧ ∃ a : KernelCost,
    ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m,
    ∀ U : SpaceTime N T, ∀ V : SpaceTime M P,
      Axial.Regular s (lift U) → Axial.Regular s (lift V) →
    ∀ z : Point N T, ∀ y : Point M P, ∀ R ≥ 0, ∀ b : Alignment k z y R,
      Q.MatchedData m U V b η C → ∀ l ∈ range 6,
      |Q.outputRoot m U z l - Q.outputRoot m V y l| ≤ a.size * exp (-a.rate*R) := by
  obtain ⟨s,hs,a,h⟩ := Q.pair_comparison hA hR hη hc
  obtain ⟨G,hg,hg'⟩ := tilt_growth k zero_lt_one
  let D := (2:ℝ)^k * (C*G) + (C*G+C)
  have hd : 0 ≤ D := by unfold D; positivity
  have ha := a.nonneg
  refine ⟨min s (Q.P.σ/2),lt_min hs (half_pos Q.P.small),
    ⟨min η a.rate,D+a.size,lt_min hη a.pos,by positivity⟩,?_⟩
  intro N T M P _ _ _ _ m U V hU hV z y R hr b hb l hl
  have hu : Q.near U := hU.weaken (min_le_right ..)
  have hv : Q.near V := hV.weaken (min_le_right ..)
  have he : exp (-η*R) ≤ exp (-min η a.rate*R) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) hr)
  have he' : exp (-a.rate*R) ≤ exp (-min η a.rate*R) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..)) hr)
  change _ ≤ (D+a.size)*exp (-min η a.rate*R)
  rw [add_mul]
  cases l with
  | zero =>
    rw [outputRoot,outputRoot,Q.classical_eq,Q.classical_eq,← mul_sub,abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^k)]
    have hh := collect_compare b hb.centers hr (hg' N T) _ _ (by positivity) hb.classical
    refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^k)).trans ?_
    rw [mul_right_comm C,← mul_assoc]
    exact (mul_le_mul (show (2:ℝ)^k * (C*G) ≤ D from le_add_of_nonneg_right (by positivity)) he (exp_pos _).le hd).trans
      (le_add_of_nonneg_right (by positivity))
  | succ d =>
    have hd' : d ≤ 4 := by rw [mem_range] at hl; omega
    have hp := h N T M P m U V (hU.weaken (min_le_left ..)) (hV.weaken (min_le_left ..))
      z y R hr b d hd' (fun j hj => hb.terms j (by omega))
    refine (Q.base_compare hu hv hr hc (hg' N T) hb hd' hp).trans ?_
    exact add_le_add (mul_le_mul (show C*G+C ≤ D from le_add_of_nonneg_left
      (by positivity)) he (exp_pos _).le hd) (mul_le_mul_of_nonneg_left he' ha)

end KS.Tile.ShellChart
