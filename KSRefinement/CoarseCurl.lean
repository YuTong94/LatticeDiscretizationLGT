import KSRefinement.FiberMinimum

/-!
# Comparing the induced Gaussian energy with the coarse curl

The longitudinal averages produce the two side factors of a face.
For the upper bound the same identity can be used backwards on the
principal alias, where all three averaging factors are bounded below.
-/

noncomputable section
namespace KS.Fiber
open Finset Real Tent
open scoped InnerProductSpace

abbrev CoarseFaces := EuclideanSpace ℂ (Dir × Dir)

def coarseCurl (θ : Momentum) (B : Vector) : CoarseFaces := eu fun e =>
  (Q θ e.1 * B e.2 - Q θ e.2 * B e.1) / (√2:ℝ)

variable {N : ℕ} (hN : 0 < N) {θ : Momentum} (hθ : ∀ i, |θ i| ≤ π)

def faceAverage (θ : Momentum) (m : Alias N) (i j : Dir) :=
  box N (shifted θ m i) * box N (shifted θ m j)

include hN

theorem faceAverage_le (θ : Momentum) (m : Alias N) (i j : Dir) :
    ‖faceAverage θ m i j‖ ≤ 1 := by
  rw [faceAverage,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (box_norm_le hN _)).trans (box_norm_le hN _)

theorem curl_average (θ : Momentum) (x : Links N) (i j : Dir) :
    coarseCurl θ (L N θ x) (i,j) = ∑ m : Alias N, (vertex N (shifted θ m):ℂ) *
      (faceAverage θ m i j * curl N θ x (m,i,j)) := by
  simp only [coarseCurl,eu_apply,L_apply,mul_sum,← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro m _
  have he (l : Dir) : Q θ l = box N (shifted θ m l) * q θ m l := by
    rw [q,box_difference hN,shifted,phase_add,phase_period,mul_one]
    rfl
  rw [he i,he j,curl_apply,faceAverage]
  unfold link
  ring

include hθ

theorem curl_contraction (x : Links N) : ‖coarseCurl θ (L N θ x)‖ ≤ ‖curl N θ x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq,norm_sq,Fintype.sum_prod_type (f := fun e : Alias N × Dir × Dir => ‖curl N θ x e‖^2),
    sum_comm (s := univ) (t := univ) (f := fun m ij => ‖curl N θ x (m,ij)‖^2)]
  apply sum_le_sum
  rintro ⟨i,j⟩ _
  rw [curl_average hN]
  refine (vertex_contraction hN hθ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (faceAverage_le hN _ _ _ _)) 2

theorem unaliased (i j : Dir) :
    (1/2:ℝ)^8 ≤ ‖(vertex N (shifted θ (origin hN)):ℂ) * faceAverage θ (origin hN) i j‖ := by
  rw [faceAverage,alias_origin,norm_mul,norm_mul,Complex.norm_of_nonneg (vertex_nonneg _ _)]
  have ha := (pow_le_pow_left₀ (by norm_num) half_chord 6).trans (vertex_lower hN hθ)
  have hb (l : Dir) := half_chord.trans (box_lower hN (hθ l))
  exact le_trans (le_of_eq (show (1/2:ℝ)^8 = (1/2:ℝ)^6 * ((1/2)*(1/2)) by norm_num))
    (mul_le_mul ha (mul_le_mul (hb i) (hb j) (by norm_num) (norm_nonneg _))
      (by norm_num) (vertex_nonneg _ _))

omit hθ in
theorem principal_zero (θ : Momentum) (B : Vector) {m : Alias N} (hm : m ≠ origin hN)
    (i j : Dir) : curl N θ (principal hN θ B) (m,i,j) = 0 := by
  simp [principal,hm]

theorem principal_entry (B : Vector) (i j : Dir) :
    ‖curl N θ (principal hN θ B) (origin hN,i,j)‖ ≤ 256 * ‖coarseCurl θ B (i,j)‖ := by
  have h := curl_average hN θ (principal hN θ B) i j
  rw [principal_right hN hθ,sum_eq_single (origin hN)] at h
  · rw [h,← mul_assoc,norm_mul,← mul_assoc]
    apply le_mul_of_one_le_left (norm_nonneg _)
    linarith only [unaliased hN hθ i j]
  · intro m _ hm
    rw [principal_zero hN _ _ hm,mul_zero,mul_zero]
  simp

theorem principal_curl (B : Vector) :
    ‖curl N θ (principal hN θ B)‖ ≤ 256 * ‖coarseCurl θ B‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sq,Fintype.sum_prod_type,sum_eq_single (origin hN)]
  · rw [mul_pow,norm_sq,mul_sum]
    apply sum_le_sum
    rintro ⟨i,j⟩ _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (principal_entry hN hθ _ i j) _
  · intro m _ hm
    apply sum_eq_zero
    rintro ⟨i,j⟩ _
    simp [principal_zero hN θ B hm i j]
  simp

theorem Quadratic.effective {a b : ℝ} {K : Links N →L[ℂ] Links N}
    (q : Quadratic θ a b K) (B : Vector) :
    a * ‖coarseCurl θ B‖^2 ≤ value K (q.lift hN hθ B) ∧
    value K (q.lift hN hθ B) ≤ (b * 256^2) * ‖coarseCurl θ B‖^2 := by
  constructor
  · have h := curl_contraction hN hθ (q.lift hN hθ B)
    rw [(q.constraints hN hθ B).2.1] at h
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
      q.positive.le).trans (q.lower _)
  refine ((q.minimal hN hθ (principal_right hN hθ B)).trans (q.upper _)).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (principal_curl hN hθ B) 2) (zero_le_one.trans q.large)

end KS.Fiber
