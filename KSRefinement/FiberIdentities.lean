import KSRefinement.FiberMaps

/-!
# Hodge identities, adjoints and commutation on every alias fiber
-/

noncomputable section
namespace KS.Fiber
open Finset Real Tent
open scoped ComplexConjugate InnerProductSpace

variable {N : ℕ} (hN : 0 < N) (θ : Momentum)

@[simp] theorem M_apply (v : Scalar N) :
    M N θ v = ∑ m, (vertex N (shifted θ m):ℂ) * v m := rfl

@[simp] theorem Mstar_apply (z : ℂ) (m : Alias N) :
    Mstar N θ z m = (vertex N (shifted θ m):ℂ) * z := rfl

@[simp] theorem L_apply (x : Links N) (i : Dir) :
    L N θ x i = ∑ m, link N (shifted θ m) i * x (m,i) := rfl

@[simp] theorem grad_apply (v : Scalar N) (m : Alias N) (i : Dir) :
    grad N θ v (m,i) = q θ m i * v m := rfl

@[simp] theorem coarse_apply (z : ℂ) (i : Dir) : coarse θ z i = Q θ i * z := rfl

@[simp] theorem divergence_apply (x : Links N) (m : Alias N) :
    divergence N θ x m = ∑ i, conj (q θ m i) * x (m,i) := rfl

@[simp] theorem curl_apply (x : Links N) (m : Alias N) (i j : Dir) :
    curl N θ x (m,i,j) = (q θ m i * x (m,j) - q θ m j * x (m,i)) / (√2:ℝ) := rfl

@[simp] theorem low_apply (x : Links N) (m : Alias N) (i : Dir) :
    low hN x (m,i) = if m = origin hN then x (m,i) else 0 := rfl

@[simp] theorem eval_apply (x : Scalar N) : eval hN x = x (origin hN) := rfl

@[simp] theorem J_apply (v : Scalar N) (m : Alias N) :
    J N θ v m = (ratio θ m:ℂ) * v m := rfl

theorem angular (v : Scalar N) (x : Links N) :
    ⟪grad N θ v,x⟫_ℂ = ⟪v,divergence N θ x⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro m _
  simp only [grad_apply,divergence_apply,RCLike.inner_apply',map_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem vertex_adjoint (v : Scalar N) (z : ℂ) : ⟪M N θ v,z⟫_ℂ = ⟪v,Mstar N θ z⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp only [M_apply,Mstar_apply,RCLike.inner_apply',map_sum,map_mul,Complex.conj_ofReal,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem lap_apply (v : Scalar N) (m : Alias N) :
    divergence N θ (grad N θ v) m = (lambda θ m:ℂ) * v m := by
  simp only [divergence_apply,grad_apply,← mul_assoc,Complex.conj_mul',← sum_mul]
  simp only [lambda,lap,q,Complex.ofReal_sum,Complex.ofReal_pow]

theorem exact (v : Scalar N) : curl N θ (grad N θ v) = 0 := by
  apply PiLp.ext
  rintro ⟨m,i,j⟩
  simp only [curl_apply,grad_apply,PiLp.zero_apply]
  ring

include hN in
theorem commute (v : Scalar N) : L N θ (grad N θ v) = coarse θ (M N θ v) := by
  apply PiLp.ext
  intro i
  simp only [L_apply,grad_apply,coarse_apply,M_apply,mul_sum]
  exact sum_congr rfl fun m _ => by rw [← mul_assoc,← mul_assoc, q,gradient_alias hN]; rfl

theorem energy_nonneg (x : Links N) : 0 ≤ energy θ x :=
  sum_nonneg fun _ _ => mul_nonneg (lap_nonneg _ _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem gradNorm_sq (x : Links N) : gradNorm θ x ^ 2 = energy θ x :=
  Real.sq_sqrt (energy_nonneg θ x)

theorem hodge (x : Links N) :
    gradNorm θ x ^ 2 = ‖curl N θ x‖^2 + ‖divergence N θ x‖^2 := by
  rw [gradNorm_sq,norm_sq,norm_sq,Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type]
  have he := Tent.hodge (q θ m) (fun i => x (m,i))
  change (∑ i, ‖q θ m i‖^2) * (∑ i, ‖x (m,i)‖^2) = _
  rw [he]
  simp only [curl_apply,divergence_apply,norm_div,Complex.norm_of_nonneg (sqrt_nonneg _),
    div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sum_div]

theorem freqSq_nonneg : 0 ≤ freqSq θ := sum_nonneg fun _ _ => sq_nonneg _

theorem frequency_sq : frequency θ ^ 2 = freqSq θ :=
  Real.sq_sqrt (freqSq_nonneg θ)

theorem frequency_zero (ht : frequency θ = 0) : θ = 0 := by
  have hh : freqSq θ = 0 := by rw [← frequency_sq,ht]; norm_num
  funext i
  have h := single_le_sum (s := univ) (f := fun j => (θ j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (h.trans hh.le) (sq_nonneg _))

include hN in
theorem zero_div (ht : frequency θ = 0) (x : Links N) :
    eval hN (divergence N θ x) = 0 := by
  rw [frequency_zero θ ht]
  simp [q,phase]

include hN in
theorem zero_star (ht : frequency θ = 0) (z : ℂ) : eval hN (Mstar N θ z) = z := by
  rw [frequency_zero θ ht]
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [vertex,tent,box,phase,hn]

end KS.Fiber
