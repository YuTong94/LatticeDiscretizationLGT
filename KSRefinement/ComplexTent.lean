import KSRefinement.ComplexWave

/-!
# Tent and longitudinal averages on the complex strip

Use finite exponential sums throughout. The geometric identity is
multiplied by the denominator before estimating, including at zero.
-/

noncomputable section
namespace KS.Strip
open Fiber Finset Metric Real
open scoped ComplexConjugate

variable {N : ℕ} {θ : Momentum} {z : Point}

def box (rev : Bool) (z : Point) (m : Alias N) (i : Dir) :=
  (∑ j ∈ range N, wave rev z m i ^ j) / (N:ℂ)

def vertex (z : Point) (m : Alias N) :=
  ∏ i, box false z m i * box true z m i

def link (rev : Bool) (z : Point) (m : Alias N) (i : Dir) :=
  vertex z m * box rev z m i

theorem box_holo (rev : Bool) (m : Alias N) (i : Dir) :
    Differentiable ℂ (fun z => box rev z m i) := by
  unfold box
  simp only [div_eq_mul_inv]
  apply Differentiable.mul_const
  exact Differentiable.fun_sum (fun j _ => (wave_holo rev m i).pow j)

theorem vertex_holo (m : Alias N) : Differentiable ℂ (fun z => vertex z m) := by
  unfold vertex
  simp only [Fin.prod_univ_three]
  exact ((box_holo false m 0).mul (box_holo true m 0) |>.mul
    ((box_holo false m 1).mul (box_holo true m 1))).mul
    ((box_holo false m 2).mul (box_holo true m 2))

theorem link_holo (rev : Bool) (m : Alias N) (i : Dir) :
    Differentiable ℂ (fun z => link rev z m i) :=
  (vertex_holo m).mul (box_holo rev m i)

@[simp] theorem box_real (θ : Momentum) (m : Alias N) (i : Dir) :
    box false (center θ) m i = Tent.box N (Tent.shifted θ m i) := by
  simp only [box,Tent.box,wave_real]

@[simp] theorem box_reverse (θ : Momentum) (m : Alias N) (i : Dir) :
    box true (center θ) m i = conj (Tent.box N (Tent.shifted θ m i)) := by
  simp only [box,Tent.box,reverse_real,map_div₀,map_sum,map_pow,map_natCast]

@[simp] theorem vertex_real (θ : Momentum) (m : Alias N) :
    vertex (center θ) m = (Tent.vertex N (Tent.shifted θ m):ℂ) := by
  simp only [vertex,Tent.vertex,Tent.tent,box_real,box_reverse,Complex.mul_conj',
    Complex.ofReal_prod,Complex.ofReal_pow]

@[simp] theorem link_real (θ : Momentum) (m : Alias N) (i : Dir) :
    link false (center θ) m i = Tent.link N (Tent.shifted θ m) i := by
  rw [link,vertex_real,box_real]; rfl

@[simp] theorem link_reverse (θ : Momentum) (m : Alias N) (i : Dir) :
    link true (center θ) m i = conj (Tent.link N (Tent.shifted θ m) i) := by
  simp only [link,Tent.link,vertex_real,box_reverse,map_mul,Complex.conj_ofReal]

theorem box_identity (hN : 0 < N) (rev : Bool) (z : Point) (m : Alias N) (i : Dir) :
    box rev z m i * diff rev z m i = wave rev z m i ^ N - 1 := by
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [box,diff,← mul_assoc,div_mul_cancel₀ _ hn,geom_sum_mul]

theorem box_bound (hN : 0 < N) (h : z ∈ ball (center θ) 1)
    (rev : Bool) (m : Alias N) (i : Dir) : ‖box rev z m i‖ ≤ 3 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [box,norm_div,Complex.norm_natCast,div_le_iff₀ hn]
  refine (norm_sum_le _ _).trans
    ((sum_le_sum fun j hj => wave_pow hN h rev m i (mem_range.mp hj).le).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

theorem box_weight (hN : 0 < N) (h : z ∈ ball (center θ) 1)
    (rev : Bool) (m : Alias N) (i : Dir) : ‖box rev z m i‖ * (1+‖q θ m i‖) ≤ 13 := by
  have h₁ := norm_sub_le (wave rev z m i ^ N) (1:ℂ)
  rw [← box_identity hN,norm_mul,norm_one] at h₁
  have h₂ := norm_sub_norm_le (diff rev (center θ) m i) (diff rev z m i)
  rw [norm_sub_rev,real_diff] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (h₂.trans (diff_change hN h rev m i))
    (norm_nonneg (box rev z m i))
  linarith only [h₃,h₁,wave_pow hN h rev m i le_rfl,box_bound hN h rev m i]

def tentCost : ℝ := (13*13)^3

theorem tentCost_pos : 0 < tentCost := by unfold tentCost; positivity

theorem vertex_bound (hN : 0 < N) (h : z ∈ ball (center θ) 1) (m : Alias N) :
    ‖vertex z m‖ ≤ tentCost * decay θ m := by
  have he := zero_lt_one.trans_le (envelope_one θ m)
  rw [decay,← div_eq_mul_inv,le_div_iff₀ (by positivity),vertex,norm_prod,envelope,
    ← prod_pow,← prod_mul_distrib]
  have hh (i : Dir) :
      ‖box false z m i * box true z m i‖ * (1+‖q θ m i‖)^2 ≤ 13 * 13 := by
    rw [norm_mul,sq,mul_mul_mul_comm]
    exact mul_le_mul (box_weight hN h _ _ _) (box_weight hN h _ _ _)
      (by positivity) (by norm_num)
  exact (prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hh i)).trans_eq
    (by rw [prod_const,card_univ,Fintype.card_fin]; rfl)

theorem link_bound (hN : 0 < N) (h : z ∈ ball (center θ) 1)
    (rev : Bool) (m : Alias N) (i : Dir) :
    ‖link rev z m i‖ ≤ (3*tentCost) * decay θ m := by
  rw [link,norm_mul,mul_comm,mul_assoc]
  exact mul_le_mul (box_bound hN h _ _ _) (vertex_bound hN h _) (norm_nonneg _) (by norm_num)

end KS.Strip
