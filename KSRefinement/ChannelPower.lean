import KSRefinement.SlabPath

/-!
# Recovering all endpoint plaquettes from the slab energy

The magnetic channel controls a spatial plaquette in the time average.
The two electric channels pay for moving it to the initial endpoint.
-/

noncomputable section
namespace KS.SlabTime
open Finset
open Fiber (Dir)
open Cover (Site step)

abbrev Modes := Dir → Curve
abbrev Signals := Site → Modes

def power (c : ℝ) (u : Modes) := ∑ i, factor c i * kinetic (u i)

def price (c : ℝ) := 2/c + 2*c

def nearby (c : ℝ) (u : Signals) (x : Site) :=
  power c (u x) + power c (u (step x 1)) + power c (u (step x 2))

def evolves (u : Signals) (x : Site) (b : ℝ) :=
  u x 0 = constant b + J ((u (step x 1) 2 - u x 2) - (u (step x 2) 1 - u x 1))

variable {c b : ℝ} {u : Signals} {x : Site}

theorem power_nonneg (hc : 0 < c) (v : Modes) : 0 ≤ power c v :=
  sum_nonneg fun _ _ => mul_nonneg (factor_pos hc _).le (kinetic_nonneg _)

theorem price_pos (hc : 0 < c) : 0 < price c := by unfold price; positivity

theorem kinetic_price (hc : 0 < c) (v : Modes) (i : Dir) :
    kinetic (v i) ≤ price c * power c v := by
  have h : 1 ≤ price c * factor c i := by
    unfold price factor
    split
    · exact le_trans (show 1 ≤ 2/c*(c/2) by field_simp; exact le_rfl)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
    exact le_trans (show 1 ≤ 2*c*(1/(2*c)) by rw [mul_one_div,div_self (by positivity)])
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
  refine (le_mul_of_one_le_left (kinetic_nonneg _) h).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun j => factor c j * kinetic (v j))
      (fun j _ => mul_nonneg (factor_pos hc j).le (kinetic_nonneg _)) (mem_univ i))
    (price_pos hc).le

theorem kinetic_triangle (f g : Curve) : kinetic (f-g) ≤ 2 * (kinetic f + kinetic g) := by
  rw [kinetic_sub]
  have h := kinetic_nonneg (f+g)
  rw [kinetic_add] at h
  linarith only [h]

theorem temporal_price (hc : 0 < c) (u : Signals) (x : Site) (i : Dir) :
    mean (u x i)^2 ≤ 18 * price c * nearby c u x := by
  have h := (point_square (u x i) 1).trans (kinetic_price hc (u x) i)
  have hn (y : Site) := mul_nonneg (price_pos hc).le (power_nonneg hc (u y))
  unfold mean nearby
  linarith only [h,hn x,hn (step x 1),hn (step x 2)]

theorem spatial_price (hc : 0 < c) (he : evolves u x b) :
    b^2 ≤ 18 * price c * nearby c u x := by
  let f := u (step x 1) 2 - u x 2
  let g := u (step x 2) 1 - u x 1
  have hh := kinetic_triangle (u x 0) (J (f-g))
  have he' : u x 0 - J (f-g) = constant b := sub_eq_of_eq_add he
  rw [he',show kinetic (constant b) = b^2 by rw [kinetic,pairing_constant,mean_constant,sq]] at hh
  have hf : kinetic f ≤ 2 * (kinetic (u (step x 1) 2) + kinetic (u x 2)) :=
    kinetic_triangle _ _
  have hg : kinetic g ≤ 2 * (kinetic (u (step x 2) 1) + kinetic (u x 1)) :=
    kinetic_triangle _ _
  have hn (y : Site) := mul_nonneg (price_pos hc).le (power_nonneg hc (u y))
  unfold nearby
  linarith only [hh,kinetic_J (f-g),kinetic_triangle f g,hf,hg,kinetic_price hc (u x) 0,
    kinetic_price hc (u x) 1,kinetic_price hc (u x) 2,kinetic_price hc (u (step x 1)) 2,
    kinetic_price hc (u (step x 2)) 1,hn (step x 1),hn (step x 2)]

end KS.SlabTime
