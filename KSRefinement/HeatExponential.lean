import KSRefinement.WalkEnvelope
import KSRefinement.SpatialKernel

/-!
# Exponentially weighted rows of the spatial heat matrices

At times smaller than one squared mesh, the raw difference of the
two rows gives the desired scaling. At later times we differentiate
one of the two opposite walks in the direction of that difference.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson Decay Real Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N] {x y a b : Vertex N} {u t r C : ℝ}

variable {f : Field N}

def weightRate (N : ℕ) (u : ℝ) := mesh N / (2 * length N u)

theorem heat_diffusive (N : ℕ) [NeZero N] (hu : 0 ≤ u) :
    Diffusive (u*N^2) (weightRate N u) := by
  have ht := mesh_pos N
  have hl := length_pos N hu
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have he : 2 * weightRate N u = mesh N / length N u := by
    unfold weightRate
    field_simp
    ring
  refine ⟨by positivity,by unfold weightRate; positivity,?_,?_⟩
  · rw [he]
    exact (div_le_one hl).mpr (mesh_le_length N hu)
  rw [he,div_pow,← mul_div_assoc,div_le_one (by positivity),length_sq N hu,
    mul_assoc,mesh,← mul_pow,mul_inv_cancel₀ hn,one_pow,mul_one]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem Envelope.heat (hf : Envelope f x C (weightRate N u)) (hu : 0 ≤ u) (hC : 0 ≤ C) :
    Envelope (SpatialHeat.heat N u f) x (C*walkCost^4) (weightRate N u) := by
  have hd := heat_diffusive N hu
  have h₁ := hf.line_bound hd (step_axis 1) hC
  have h₂ := h₁.line_bound hd (step_axis 0) (by positivity)
  rw [heat_factor (a := axis 0) (b := axis 1) rfl,ContinuousLinearMap.mul_apply,
    show C*walkCost^4 = C*walkCost^2*walkCost^2 by ring]
  exact h₂

theorem Envelope.heat_derivative (hf : Envelope f x C (weightRate N u)) (hu : 0 ≤ u)
    (hC : 0 ≤ C) (ha : step a) :
    weightRate N u * (u*N^2) * |(increment a * SpatialHeat.heat N u) f x| ≤ C*walkCost^4 := by
  obtain ⟨b,hb,he⟩ := ha.pair
  have hd := heat_diffusive N hu
  have h₁ := hf.line_bound hd hb hC
  have h₂ := h₁.line_gradient hd ha (by positivity)
  rw [heat_factor he,← mul_assoc (increment a),ContinuousLinearMap.mul_apply,
    show C*walkCost^4 = C*walkCost^2*walkCost^2 by ring]
  exact h₂

def weightedCost := 4 * (1+exp 1) * walkCost^4

theorem weightedCost_ge : walkCost^4 ≤ weightedCost := by
  unfold weightedCost
  exact le_mul_of_one_le_left (by positivity) (by linarith [exp_pos 1])

theorem weightedCost_pos : 0 < weightedCost :=
  (pow_pos walkCost_pos _).trans_le weightedCost_ge

theorem short_factor (hu : 0 ≤ u) (hs : u ≤ mesh N ^ 2) : length N u * N ≤ 2 := by
  have hl : length N u ≤ 2*mesh N := by
    apply (sq_le_sq₀ (length_pos N hu).le (by have := mesh_pos N; positivity)).mp
    rw [length_sq N hu]
    nlinarith
  exact (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg N)).trans_eq (by
    rw [mul_assoc,mesh,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)),mul_one])

theorem long_factor (hu : 0 ≤ u) (hs : mesh N ^ 2 ≤ u) :
    length N u * N ≤ 4 * (weightRate N u * (u*N^2)) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hl := length_pos N hu
  calc
    _ ≤ 2*u*N / length N u := by
      rw [le_div_iff₀ hl,mul_right_comm,← sq,length_sq N hu]
      exact mul_le_mul_of_nonneg_right (by linarith) hn.le
    _ = _ := by unfold weightRate mesh; field_simp; ring

theorem heat_diff_weighted (hf : Envelope f x 1 (weightRate N u)) (hu : 0 ≤ u) (ha : step a) :
    length N u * |(diff a * heat N u) f x| ≤ weightedCost := by
  have he : (diff a * heat N u) f x = N * (increment a * heat N u) f x := rfl
  rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),← mul_assoc]
  rcases le_total u (mesh N ^ 2) with hs|hs
  · have hb := hf.heat hu zero_le_one
    have hh := hb (x+a)
    have h₀ := hb x
    rw [one_mul,cells_self,mul_zero,exp_zero,mul_one] at h₀
    have hc : cells (x+a) x ≤ 1 := by
      rw [add_comm]
      simpa only [zero_add] using (cells_translate a 0 x).trans_le ha.cells_one
    have hd := heat_diffusive N hu
    have hle : weightRate N u * cells (x+a) x ≤ 1 :=
      (mul_le_of_le_one_right hd.pos.le hc).trans (by linarith [hd.small,hd.pos])
    rw [one_mul] at hh
    have hp := hh.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hle) (by positivity))
    have hg : |(increment a * heat N u) f x| ≤ walkCost^4 * exp 1 + walkCost^4 :=
      (abs_sub _ _).trans (add_le_add hp h₀)
    refine (mul_le_mul (short_factor hu hs) hg (abs_nonneg _) (by norm_num)).trans ?_
    unfold weightedCost
    nlinarith [show 0 ≤ (1+exp 1)*walkCost^4 by positivity]
  have hd := hf.heat_derivative hu zero_le_one ha
  rw [one_mul] at hd
  refine (mul_le_mul_of_nonneg_right (long_factor hu hs) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  unfold weightedCost
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
    (le_add_of_nonneg_right (exp_pos _).le)) (by positivity)

theorem word_weighted (hf : Envelope f x 1 (weightRate N u)) (hu : 0 ≤ u)
    {l : List (Vertex N)} (hl : Steps l) (hd : l.length ≤ 1) :
    |(word l * heat N u) f x| ≤ weightedCost / length N u ^ l.length := by
  cases l with
  | nil =>
    have h := hf.heat hu zero_le_one x
    simp only [one_mul,cells_self,mul_zero,exp_zero,mul_one] at h
    simpa only [word,one_mul,List.length_nil,pow_zero,div_one] using h.trans weightedCost_ge
  | cons a l =>
    have hn : l = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hd; omega)
    subst l
    have ha := hl a (by simp)
    simpa only [word,mul_one,List.length_cons,List.length_nil,Nat.zero_add,pow_one] using
      (le_div_iff₀' (length_pos N hu)).mpr (heat_diff_weighted hf hu ha)

open Finset

/-- Absolute exponential moment of a row, uniform in the torus size.
The weight uses physical distance divided by twice the smoothing length. -/
theorem exponential_row {l : List (Vertex N)} (hl : Steps l) (hd : l.length ≤ 1) (hu : 0 ≤ u)
    (x : Vertex N) :
    ∑ y, |matrix (word l * heat N u) x y| * exp (separation x y / (2*length N u)) ≤
      weightedCost / length N u ^ l.length := by
  let F := word l * heat N u
  let w := fun y => exp (separation x y / (2*length N u))
  let f := fun y => if 0 ≤ matrix F x y then w y else -w y
  have hf : Envelope f x 1 (weightRate N u) := by
    intro y
    rw [one_mul,cells_comm,weightRate,div_mul_eq_mul_div]
    change |f y| ≤ w y
    have hw : 0 < w y := exp_pos _
    unfold f
    split <;> simp [abs_of_pos hw]
  have he (y) : |matrix F x y| * w y = matrix F x y * f y := by
    unfold f
    split
    · rw [abs_of_nonneg (by assumption)]
    rw [abs_of_neg (by linarith),neg_mul,mul_neg]
  change ∑ y, |matrix F x y| * w y ≤ _
  simp_rw [he]
  rw [matrix_apply]
  exact (le_abs_self _).trans (word_weighted hf hu hl hd)

end KS.SpatialHeat
