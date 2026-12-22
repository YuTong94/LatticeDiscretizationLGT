import KSRefinement.SpectralSum

/-!
# Convergence of images of the spectral cutoffs

A linear map on the core whose norm grows polynomially on the filtration
has a well-defined value on each eigenfunction by summing its successive
increments. The energy dependence is explicit and uniform in the eigenstate.
-/

noncomputable section
namespace KS.Graded
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (H : Graded E)
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def trunc (n : ℕ) (u : E) : H.D := ⟨H.lo n u,H.mem (H.lo_mem n u)⟩

theorem trunc_mem (n : ℕ) (u : E) : (H.trunc n u).val ∈ H.F n := H.lo_mem _ _

theorem inc_mem (n : ℕ) (u : E) : (H.trunc (n+1) u - H.trunc n u).val ∈ H.F (n+1) :=
  (H.F _).sub_mem (H.lo_mem _ _) (H.mono (Nat.le_succ _) (H.lo_mem _ _))

theorem inc_le (n : ℕ) (u : E) :
    ‖H.trunc (n+1) u - H.trunc n u‖ ≤ ‖H.hi n u‖ := by
  have h := H.lo_le (n+1) (H.hi n u)
  rw [hi_eq,map_sub,H.lo_of_mem (H.mono (Nat.le_succ _) (H.lo_mem n u))] at h
  exact h

variable [CompleteSpace E] [CompleteSpace Y]

theorem extend_bound (k : ℕ) (L : H.D →ₗ[ℂ] Y)
    (hL : ∀ n (p : H.D), p.val ∈ H.F n → ‖L p‖ ≤ (1 + (n:ℝ))^k * ‖p‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ {e : ℝ} {u : E}, H.State e u →
      ∃ f : Y, Tendsto (fun n => L (H.trunc n u)) atTop (𝓝 f) ∧
        ‖f‖ ≤ C * (1 + e)^(k+2) := by
  obtain ⟨B,hB,hT⟩ := H.tails (k+2)
  let w := fun n : ℕ => 1 / (1 + (n:ℝ))^2
  have hw : Summable w := shifted_square
  have hw' : 0 ≤ ∑' n, w n := tsum_nonneg fun n => by unfold w; positivity
  refine ⟨1+2^k*B*(∑' n, w n),by positivity,fun {e u} hu => ?_⟩
  let f := fun n => L (H.trunc n u)
  let d := fun n => (2^k * B * (1+e)^(k+2)) * w n
  have hd : Summable d := hw.mul_left _
  have he := hu.nonneg
  have hi (n : ℕ) : dist (f n) (f (n+1)) ≤ d n := by
    rw [dist_comm,dist_eq_norm]
    unfold f d w
    rw [← map_sub]
    refine (hL _ _ (H.inc_mem n u)).trans ?_
    have h : 1 + ((n+1:ℕ):ℝ) ≤ 2 * (1+(n:ℝ)) := by push_cast; linarith
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h k) (H.inc_le n u)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_one_div,le_div_iff₀ (by positivity),mul_pow]
    exact (show _ = 2^k * ((1+(n:ℝ))^(k+2) * ‖H.hi n u‖) by rw [pow_add]; ring).le.trans
      ((mul_le_mul_of_nonneg_left (hT hu n) (by positivity : (0:ℝ) ≤ 2^k)).trans_eq
        (by ring))
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
    (f := f) (Summable.of_nonneg_of_le (fun _ => dist_nonneg) hi hd))
  refine ⟨y,hy,?_⟩
  have h₀ : ‖f 0‖ ≤ 1 := by
    refine (hL 0 _ (H.trunc_mem 0 u)).trans ?_
    simpa only [Nat.cast_zero,add_zero,one_pow,one_mul,hu.norm] using! H.lo_le 0 u
  have h₁ := dist_le_tsum_of_dist_le_of_tendsto d hi hd hy 0
  simp only [zero_add,d,tsum_mul_left] at h₁
  have hh : 1 ≤ (1+e)^(k+2) := one_le_pow₀ (by linarith)
  rw [← dist_zero_left]
  refine (dist_triangle 0 (f 0) y).trans ?_
  rw [dist_zero_left]
  exact (add_le_add (h₀.trans hh) h₁).trans_eq (by ring)

end KS.Graded
