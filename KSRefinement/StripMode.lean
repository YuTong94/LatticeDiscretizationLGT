import KSRefinement.StripInverse

/-!
# A uniform bound at each complex alias

The real elliptic estimate is propagated by Schwarz whenever the
scalar Laplacian is at least one. At lower frequencies the envelope
is bounded by an absolute constant, so the H² bound suffices.
-/

noncomputable section
namespace KS.Strip
open Fiber Finset Real Metric

variable {N : ℕ} {θ : Momentum} {z : Point} {c : ℝ}

def width (c : ℝ) := min (invertibleRadius c)
  (Disk.shrink (radius c) (modeCost c) (Slab.lower c / 8))

theorem width_pos (hc : 0 < c) : 0 < width c := lt_min (invertibleRadius_pos hc)
  (Disk.positive (radius_pos c) (modeCost_pos hc) (div_pos (Slab.lower_pos hc) (by norm_num)))

theorem widen (h : z ∈ ball (center θ) (width c)) : z ∈ ball (center θ) (invertibleRadius c) :=
  ball_subset_ball (min_le_left _ _) h

theorem unit_ball (h : z ∈ ball (center θ) (width c)) : z ∈ ball (center θ) 1 :=
  radius_one (bigger (widen h))

theorem mode_change (hc : 0 < c) (hN : 0 < N) (h : z ∈ ball (center θ) (width c))
    (x : Links N) (m : Alias N) :
    ‖mode m (elliptic N c z x) - mode m (elliptic N c (center θ) x)‖ ≤
      Slab.lower c / 8 * (bump θ m ^ 2 * ‖mode m x‖) :=
  Disk.difference (f := fun u => mode m (elliptic N c u x)) (x := center θ)
    (radius_pos c) (modeCost_pos hc) (div_pos (Slab.lower_pos hc) (by norm_num)) (by positivity)
    (fun u hu => (mode m).differentiableAt.comp u (elliptic_holo hN hu x))
    (fun u hu => elliptic_mode hc hN hu x m) (ball_subset_ball (min_le_right _ _) h)

theorem mode_lower (hc : 0 < c) (hN : 0 < N) (h : z ∈ ball (center θ) (width c))
    (x : Links N) {m : Alias N} (hm : 1 ≤ lambda θ m) :
    Slab.lower c / 8 * (bump θ m ^ 2 * ‖mode m x‖) ≤ ‖mode m (elliptic N c z x)‖ := by
  have ht := norm_sub_norm_le (mode m (elliptic N c (center θ) x)) (mode m (elliptic N c z x))
  rw [norm_sub_rev] at ht
  have he := ht.trans (mode_change hc hN h x m)
  rw [elliptic_real] at he
  have hb : bump θ m ^ 2 ≤ 4 * lambda θ m := by linarith only [bump_sq θ m,hm]
  have hw := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (norm_nonneg (mode m x)))
    (Slab.lower_pos hc).le
  linarith only [hw,he,(Slab.quadratic N hc θ).mode_bound (Slab.diagonal N c θ) m x]

theorem small_mode {m : Alias N} (hm : lambda θ m ≤ 1) :
    bump θ m ≤ 128 * decay θ m := by
  have hs := sqrt_le_one.mpr hm
  have hb (i : Dir) : 1 + ‖q θ m i‖ ≤ 2 := by linarith only [axis_le θ m i,hs]
  have he : envelope θ m ≤ 8 := by
    exact (prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hb i)).trans_eq (by norm_num [Dir])
  have hp := zero_lt_one.trans_le (envelope_one θ m)
  have hw : bump θ m ≤ 2 := by unfold bump; linarith only [hs]
  rw [decay,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact (mul_le_mul hw (pow_le_pow_left₀ hp.le he 2) (sq_nonneg _) zero_le_two).trans_eq
    (by norm_num)

def response (N : ℕ) (c : ℝ) (z : Point) (v : Vector) : Pair N := inverse N c z (0,v)
def lift (N : ℕ) (c : ℝ) (z : Point) (v : Vector) := (response N c z v).1

theorem response_real (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (v : Vector) :
    response N c (center θ) v = (Slab.lift hc hN hθ v, Slab.multiplier hc hN hθ v) := by
  apply (Slab.quadratic N hc θ).injective hN hθ
  have hh := solve hc hN hθ (mem_ball_self (invertibleRadius_pos hc)) (0,v)
  rw [system_real] at hh
  exact hh.trans ((Slab.quadratic N hc θ).solve hN hθ (0,v)).symm

theorem lift_real (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (v : Vector) :
    lift N c (center θ) v = Slab.lift hc hN hθ v := by
  rw [lift,response_real hc hN hθ]

theorem lift_holo (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (width c)) (v : Vector) :
    DifferentiableAt ℂ (fun u => lift N c u v) z :=
  ((inverse_holo hc hN hθ (widen h)).clm_apply (differentiableAt_const (0,v))).fst

theorem response_bound (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (width c)) (v : Vector) :
    size θ (response N c z v) ≤ 2 * realCost c * ‖v‖ := by
  have hh := inverse_bound_H2 hc hN hθ (widen h) (0,v)
  simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using! hh

theorem equation (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (width c)) (v : Vector) :
    elliptic N c z (lift N c z v) =
      column N z (row N z (lift N c z v)) - inject N z (response N c z v).2 := by
  have hh := congrArg Prod.fst (solve hc hN hθ (widen h) (0,v))
  rw [system_apply] at hh
  dsimp only at hh
  unfold lift response
  apply sub_eq_zero.mp
  convert hh using 1
  abel

end KS.Strip
