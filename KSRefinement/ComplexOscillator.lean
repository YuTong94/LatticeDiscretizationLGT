import KSRefinement.ComplexWave
import KSRefinement.SlabHessian
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Continued oscillator factors

The absolute majorant is the same factorial series at a larger real
argument. One disk estimate then keeps the denominator separated from
zero for every mesh and alias.
-/

noncomputable section
namespace KS.Strip
open Fiber Real Finset Metric
open scoped ComplexConjugate

variable {N : ℕ} {θ : Momentum} {z : Point} {c : ℝ}

def coeff (n : ℕ) (w : ℂ) (j : ℕ) := w ^ j / (Nat.factorial (2*j+n):ℂ)
def series (n : ℕ) (w : ℂ) := ∑' j, coeff n w j

theorem abs_coeff (n : ℕ) (w : ℂ) {x : ℝ} (h : ‖w‖ ≤ x) (j : ℕ) :
    ‖coeff n w j‖ ≤ Slab.term n x j := by
  rw [coeff,Slab.term,norm_div,norm_pow,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h j) (by positivity)

theorem series_holo (n : ℕ) : Differentiable ℂ (series n) := by
  intro w
  let r := ‖w‖+1
  have hr : 0 < r := by unfold r; positivity
  have hw : w ∈ ball (0:ℂ) r := by simp [r]
  refine DifferentiableOn.differentiableAt (s := ball (0:ℂ) r) ?_ (isOpen_ball.mem_nhds hw)
  refine Complex.differentiableOn_tsum_of_summable_norm (Slab.summable_term hr.le n)
    ?_ isOpen_ball ?_
  · intro j
    unfold coeff
    fun_prop
  intro j v hv
  exact abs_coeff _ _ (by rw [mem_ball,dist_zero_right] at hv; exact hv.le) j

theorem series_real (n : ℕ) (r : ℝ) : series n r = (Slab.series n r:ℂ) := by
  simp [series,Slab.series,Complex.ofReal_tsum,coeff,Slab.term]

theorem series_norm (n : ℕ) (w : ℂ) {x : ℝ} (h : ‖w‖ ≤ x) :
    ‖series n w‖ ≤ Slab.series n x :=
by
  have hs := Slab.summable_term ((norm_nonneg _).trans h) n
  have hb := Summable.of_nonneg_of_le (fun i => norm_nonneg _) (abs_coeff n w h) hs
  exact (norm_tsum_le_tsum_norm hb).trans (hb.tsum_le_tsum (abs_coeff n w h) hs)

def spatial (z : Point) (m : Alias N) :=
  (wave false z m 1 - 1) * (wave true z m 1 - 1) +
  (wave false z m 2 - 1) * (wave true z m 2 - 1)

def temporal (z : Point) (m : Alias N) :=
  1 - (wave false z m 0 + wave true z m 0) * (2:ℂ)⁻¹

def oscill (c : ℝ) (n : ℕ) (z : Point) (m : Alias N) :=
  series n ((c:ℂ)^2 * spatial z m)

theorem spatial_holo (m : Alias N) : Differentiable ℂ (fun z => spatial z m) :=
  (((wave_holo false m 1).sub_const 1).mul ((wave_holo true m 1).sub_const 1)).add
    (((wave_holo false m 2).sub_const 1).mul ((wave_holo true m 2).sub_const 1))

theorem temporal_holo (m : Alias N) : Differentiable ℂ (fun z => temporal z m) :=
  (differentiable_const _).sub (((wave_holo false m 0).add (wave_holo true m 0)).mul_const _)

theorem oscill_holo (c : ℝ) (n : ℕ) (m : Alias N) :
    Differentiable ℂ (fun z => oscill c n z m) :=
  (series_holo n).comp ((differentiable_const _).mul (spatial_holo m))

@[simp] theorem spatial_real (θ : Momentum) (m : Alias N) :
    spatial (center θ) m = (Slab.spatial θ m:ℂ) := by
  have he (p : ℂ) : (p - 1)*(conj p - 1) = (‖p-1‖:ℂ)^2 := by
    simpa using Complex.mul_conj' (p-1)
  simp only [spatial,Slab.spatial,Slab.phaseAt,wave_real,reverse_real,he,
    Complex.ofReal_add,Complex.ofReal_pow]

@[simp] theorem temporal_real (θ : Momentum) (m : Alias N) :
    temporal (center θ) m = (Slab.temporal θ m:ℂ) := by
  simp only [temporal,Slab.temporal,Slab.phaseAt,Slab.timeFactor,wave_real,reverse_real,
    Complex.add_conj,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

@[simp] theorem oscill_real (c : ℝ) (n : ℕ) (θ : Momentum) (m : Alias N) :
    oscill c n (center θ) m = (Slab.series n (c^2 * Slab.spatial θ m):ℂ) := by
  rw [oscill,spatial_real,← Complex.ofReal_pow,← Complex.ofReal_mul,series_real]

theorem wave_bound (hN : 0 < N) (h : z ∈ ball (center θ) 1)
    (rev : Bool) (m : Alias N) (i : Dir) : ‖wave rev z m i‖ ≤ 3 := by
  simpa using wave_pow hN h rev m i (j := 1) hN

theorem spatial_bound (hN : 0 < N) (h : z ∈ ball (center θ) 1) (m : Alias N) :
    ‖spatial z m‖ ≤ 32 := by
  have hw (rev : Bool) (i : Dir) : ‖wave rev z m i - 1‖ ≤ 4 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [wave_bound hN h rev m i])
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul (hw false 1) (hw true 1) (norm_nonneg _) (by norm_num))
    (mul_le_mul (hw false 2) (hw true 2) (norm_nonneg _) (by norm_num))).trans_eq (by norm_num)

theorem temporal_bound (hN : 0 < N) (h : z ∈ ball (center θ) 1) (m : Alias N) :
    ‖temporal z m‖ ≤ 4 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,norm_mul,norm_inv,RCLike.norm_ofNat]
  have hh := (norm_add_le _ _).trans (add_le_add (wave_bound hN h false m 0) (wave_bound hN h true m 0))
  linarith only [hh]

def seriesCost (c : ℝ) := Slab.series 1 (c^2 * 32)
def seriesRadius (c : ℝ) := Disk.shrink 1 (seriesCost c) (1/2)

theorem seriesCost_pos (c : ℝ) : 0 < seriesCost c :=
  zero_lt_one.trans_le (Slab.series_one (by positivity))

theorem seriesRadius_pos (c : ℝ) : 0 < seriesRadius c :=
  Disk.positive zero_lt_one (seriesCost_pos c) (by norm_num)

theorem oscill_bound (hN : 0 < N) (h : z ∈ ball (center θ) 1) (c : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (m : Alias N) : ‖oscill c n z m‖ ≤ seriesCost c := by
  have hx : ‖(c:ℂ)^2 * spatial z m‖ ≤ c^2*32 := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_left (spatial_bound hN h _) (sq_nonneg _)
  exact (series_norm n _ hx).trans (Slab.series_decrease (by positivity) hn)

theorem denominator (hN : 0 < N) (h : z ∈ ball (center θ) (seriesRadius c)) (m : Alias N) :
    1/2 ≤ ‖oscill c 1 z m‖ := by
  refine Disk.away (f := fun u => oscill c 1 u m) (x := center θ) zero_lt_one (seriesCost_pos c) zero_lt_one
    (fun u _ => oscill_holo c 1 m u) (fun _ hu => oscill_bound hN hu c le_rfl m) ?_ h
  have hx := Slab.series_one (mul_nonneg (sq_nonneg c) (Slab.spatial_bounds θ m).1)
  dsimp only
  rw [oscill_real,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hx)]
  exact hx

end KS.Strip
