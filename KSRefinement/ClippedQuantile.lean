import KSRefinement.ClippedOverlap

/-!
# Normal coupling at the local coordinate slope

Clip the argument coordinatewise, using an exact nonexpansive
projection. The quantile construction only uses ratios of weights,
so the cutoff does not have to be differentiable at the boundary.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory ProbabilityTheory Real Set Reconstruction
open scoped NNReal Classical
variable {X A J K : Type} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype J] [DecidableEq J] [Fintype K] {t : ℝ≥0} {c D d r R ε L H : ℝ}
    {V W : Row J → ℝ} {M : Measure X} {g : Row J → X}
    {s : Set (Row J)} {b : Set (Row K)}

open Quantile

def LocalSlope (V : Row J → ℝ) (r D : ℝ) :=
  ∀ x, ‖x‖ ≤ r → ∀ i, |fderiv ℝ V x (Pi.single i 1)| ≤ D

def clamp (r : ℝ) (x : Row J) : Row J := fun i => max (min (x i) r) (-r)

omit [DecidableEq J] in
theorem clamp_bound (hr : 0 ≤ r) (x : Row J) : ‖clamp r x‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨le_max_right ..,max_le (min_le_right ..) (neg_le_self hr)⟩

omit [DecidableEq J] [Fintype J] in
theorem clamp_box (V : Row J → ℝ) : EqOn V (V ∘ clamp r) (box J r) := by
  intro x hx
  have hh : clamp r x = x := by
    funext i
    obtain ⟨hl,hu⟩ := abs_lt.mp (mem_box.mp hx i)
    rw [clamp,min_eq_left hu.le,max_eq_left hl.le]
  rw [Function.comp_apply,hh]

omit [DecidableEq J] in
theorem clamp_distance (x y : Row J) (r : ℝ) :
    distance (clamp r x) (clamp r y) ≤ distance x y := by
  refine Finset.sum_le_sum fun i _ => ?_
  apply (abs_max_sub_max_le_abs (min (x i) r) (min (y i) r) (-r)).trans
  have h := abs_max_sub_max_le_abs (-x i) (-y i) (-r)
  have hn (a : ℝ) : max (-a) (-r) = -min a r := by
    rcases le_total a r with he|he
    · rw [min_eq_left he,max_eq_left (neg_le_neg he)]
    rw [min_eq_right he,max_eq_right (neg_le_neg he)]
  rwa [hn,hn,neg_sub_neg,neg_sub_neg,abs_sub_comm (min (y i) r),abs_sub_comm (y i)] at h

omit [DecidableEq J] [Fintype J] in
theorem bounded_clamp (hV : Bounded V) (r : ℝ) : Bounded (V ∘ clamp r) :=
  hV.comp (by unfold clamp; fun_prop)

theorem LocalSlope.bound (h : LocalSlope V r D) (hv : Differentiable ℝ V)
    {x y : Row J} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    |V x - V y| ≤ D * distance x y := by
  let L := fun a : ℝ => y + a • (x-y)
  have hd (a : ℝ) : HasDerivAt (V ∘ L) (fderiv ℝ V (L a) (x-y)) a := by
    apply (hv (L a)).hasFDerivAt.comp_hasDerivAt
    simpa [L] using ((hasDerivAt_id' a).smul_const (x-y)).const_add y
  have hb (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : ‖deriv (V ∘ L) a‖ ≤ D * distance x y := by
    have hh : ‖L a‖ ≤ r := by
      rw [show L a = (1-a) • y + a • x by unfold L; module]
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ha.2),Real.norm_of_nonneg ha.1]
      linarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ha.2),
        mul_le_mul_of_nonneg_left hx ha.1]
    rw [(hd a).deriv,Real.norm_eq_abs,basis_sum,distance,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul,mul_comm,Pi.sub_apply]
    exact mul_le_mul_of_nonneg_right (h _ hh i) (abs_nonneg _)
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun a _ => (hd a).differentiableAt) hb (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
  simpa [L,Real.norm_eq_abs] using he

theorem LocalSlope.ratio (h : LocalSlope V r D) (hv : Differentiable ℝ V)
    (hr : 0 ≤ r) (hd : 0 ≤ D) (x y : Row J) :
    weight (V ∘ clamp r) 1 x ≤ exp (D * distance x y) * weight (V ∘ clamp r) 1 y := by
  have he := (h.bound hv (clamp_bound hr x) (clamp_bound hr y)).trans
    (mul_le_mul_of_nonneg_left (clamp_distance x y r) hd)
  rw [weight,weight,← exp_add,exp_le_exp,Function.comp_apply,Function.comp_apply]
  linarith only [(abs_le.mp he).1]

theorem clipped_coupling (hm : Bounded V) (hv : Differentiable ℝ V) (hs : LocalSlope V r D)
    (hd : 0 ≤ D) (hr : 0 ≤ r) (ht : t ≠ 0) :
    ∃ F : Row J → Row J,
      MeasurePreserving F (normals J) (tilt (law J t) (V ∘ clamp r) 1) ∧
      ∀ z i, |F z i - √(t:ℝ) * z i| ≤ D*t := by
  let W : Unit → Row J → ℝ := fun _ => V ∘ clamp r
  have hb : Bounded (Function.uncurry W) := (bounded_clamp hm r).comp measurable_snd
  have hp : Positive (weight (Function.uncurry W) 1) := by
    obtain ⟨b,hb'⟩ := hb.weight_bdd 1
    exact ⟨⟨hb.weight_meas 1,b,fun x => by simpa using hb' x⟩,weight_pos _ _⟩
  obtain ⟨G,_,hG,hc⟩ := draw (p := fun a => weight (W a) 1) ht hd
    ⟨hp,fun _ => hs.ratio hv hr hd⟩
  exact ⟨_,(hG ()).comp (scale J t),fun z => hc () _⟩

end KS.Shell
