import KSRefinement.SpatialDistance

/-!
# Area of an exponential profile on a spatial slice

Summing a decaying spatial profile costs two powers of its radius in
mesh units. No spacetime volume appears in the bound.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson Decay Real Finset
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N] {x y : Vertex N} {u t r p U a C H : ℝ}

def areaCost (r : ℝ) := (2+4/r)^2

def profile (r p : ℝ) (x y : Vertex N) := exp (-r * separation x y / p)

theorem areaCost_pos (hr : 0 < r) : 0 < areaCost r := by unfold areaCost; positivity

omit [NeZero N] in
theorem profile_comm (r p : ℝ) (x y : Vertex N) : profile r p x y = profile r p y x := by
  rw [profile,profile,separation_comm]

theorem profile_le_one (hr : 0 ≤ r) (hp : 0 < p) (x y : Vertex N) :
    profile r p x y ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (separation_nonneg x y)) hp.le)

private theorem geometric_cost (ht : 0 < t) : 2 / (1-exp (-t)) ≤ 2+2/t := by
  rw [exp_neg]
  have h : 1 < exp t := one_lt_exp_iff.mpr ht
  have hp : 0 < 1 - (exp t)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  apply (div_le_iff₀ hp).mpr
  have he := add_one_le_exp t
  have hh := exp_pos t
  field_simp
  rw [le_div_iff₀ (mul_pos ht hh)]
  linarith only [he]

theorem cyclic_area (hr : 0 < r) (ht : 0 < t) (hp : t ≤ p) (x : ZMod N) :
    ∑ y, exp (-(r*t/(2*p)) * cyclic x y) ≤ (2+4/r)*(p/t) := by
  have h := ht.trans_le hp
  have hc : 0 < r*t/(2*p) := by positivity
  refine ((cyclic_sum hc x).trans (geometric_cost hc)).trans ?_
  rw [add_mul,show 2 / (r*t/(2*p)) = 4/r*(p/t) by field_simp; ring]
  exact add_le_add (le_mul_of_one_le_right (by norm_num) ((one_le_div ht).mpr hp)) le_rfl

theorem profile_sum (hr : 0 < r) (hp : mesh N ≤ p) (x : Vertex N) :
    ∑ y, profile r p x y ≤ areaCost r * (p / mesh N)^2 := by
  have ht := mesh_pos N
  have h := ht.trans_le hp
  let d := r*mesh N/(2*p)
  have hd : 0 ≤ d := by unfold d; positivity
  have he (y : Vertex N) : profile r p x y ≤
      exp (-d * cyclic x.1 y.1) * exp (-d * cyclic x.2 y.2) := by
    rw [profile,← exp_add,separation]
    apply exp_le_exp.mpr
    rw [show -r * (mesh N * cells x y) / p = -(2*d) * cells x y by
      unfold d; field_simp; ring]
    have h₁ : cyclic x.1 y.1 ≤ cells x y := le_max_left ..
    have h₂ : cyclic x.2 y.2 ≤ cells x y := le_max_right ..
    linarith only [mul_le_mul_of_nonneg_left h₁ hd,mul_le_mul_of_nonneg_left h₂ hd]
  refine (sum_le_sum fun y _ => he y).trans ?_
  rw [Fintype.sum_prod_type,areaCost,← mul_pow, sq]
  simp only [← mul_sum,← sum_mul]
  exact mul_le_mul (cyclic_area hr ht hp x.1) (cyclic_area hr ht hp x.2)
    (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)

end KS.SpatialHeat
