import KSRefinement.RealTime.Translation

/-!
# Dyadic Euclidean time grids

The integer T counts initial time cells. The time horizon is independent of it.
A fixed, sufficiently short strip can be chosen with its endpoint on every
common time grid from some level onwards.
-/
noncomputable section
namespace KS.RealTime
open Real Filter Topology Wilson MeasureTheory

variable {N T : ℕ} [NeZero N] [NeZero T] (M : Model N)

def dt (M : Model N) (T n : ℕ) := M.β / (T * 2^n : ℕ)

theorem dt_pos (T n : ℕ) [NeZero T] : 0 < dt M T n :=
  div_pos M.beta_pos (Nat.cast_pos.mpr (NeZero.pos _))

theorem dt_factor (T : ℕ) [NeZero T] {n i : ℕ} (hi : i ≤ n) :
    dt M T i = (↑(2^(n-i):ℕ):ℝ)*dt M T n := by
  have ht : ((T*2^i:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hp : ((2^(n-i):ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  unfold dt
  rw [show T*2^n = T*2^i*2^(n-i) by rw [mul_assoc,← pow_add,Nat.add_sub_of_le hi],
    Nat.cast_mul (T*2^i)]
  field_simp

theorem log_dt (T n : ℕ) [NeZero T] :
    log (dt M T n) = log (M.β*N/T) - level N n := by
  have hb := M.beta_pos
  have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  unfold dt level
  push_cast
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  ring

theorem dt_zero (T : ℕ) [NeZero T] : Tendsto (dt M T) atTop (𝓝 0) := by
  have h : Tendsto (fun n => log (M.β*N/T) - level N n) atTop atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    filter_upwards [(level_top N).eventually (eventually_ge_atTop (log (M.β*N/T) - b))]
      with n hn
    linarith
  exact (tendsto_exp_atBot.comp h).congr fun n => by
    rw [Function.comp_apply,← log_dt,exp_log (dt_pos _ _ _)]

theorem grid_width (T m : ℕ) [NeZero T] :
    ∃ D : ℝ, 0 < D ∧ 2*(m*(2*D)) < M.β ∧
      ∀ᶠ x : ℝ in atTop, ∀ i, x/64 ≤ level N i →
        OnGrid (dt M T i) (2*D) ∧ dt M T i ≤ exp (-(1/128)*x) := by
  have h := ((dt_zero M T).const_mul (m:ℝ)).const_mul 2
  simp only [mul_zero] at h
  obtain ⟨k,hk⟩ := (h.eventually (gt_mem_nhds M.beta_pos)).exists
  refine ⟨dt M T k/2,half_pos (dt_pos _ _ _),by rw [mul_div_cancel₀ _ two_ne_zero]; exact hk,?_⟩
  filter_upwards [eventually_ge_atTop (128*log (M.β*N/T)),eventually_ge_atTop (64*level N k)]
    with x hx hk' i hi
  rw [mul_div_cancel₀ _ two_ne_zero]
  refine ⟨⟨_,dt_factor M T (level_reflect (by linarith : level N k ≤ level N i))⟩,?_⟩
  rw [← log_le_iff_le_exp (dt_pos _ _ _),log_dt]
  linarith

variable {α : Type} (γ : α → Rectangle)

theorem transfer_on_grid {i n m : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) {D : ℝ}
    (hs : 0 < D) (hd : 2*(m*(2*D)) < M.β) :
    Transfer (physical M γ n) (samples M γ n T (2^(n-i)))
      ((M.lattice T).laws n).μ m D (dt M T i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact transfer M γ (k+1) T (h := T*2^k) (by rw [pow_succ,← mul_assoc,mul_two])
    hs hd (dt_factor M T hi)

/-- Single-loop input (6), before passage to any common subgrid. -/
def TimeModulus (M : Model N) (γ : α → Rectangle) (T : ℕ) [NeZero T] (K d u₀ : ℝ) : Prop :=
  ∀ n j : ℕ, 0 < j*dt M T n → j*dt M T n ≤ u₀ → ∀ a,
    (∫ x, increment M (γ a) T n j x ∂((M.lattice T).laws n).μ) ≤
      K * modulus d (-log (j*dt M T n))

theorem TimeModulus.restrict {M : Model N} {γ : α → Rectangle} {K d u₀ : ℝ}
    (h : TimeModulus M γ T K d u₀) {n i : ℕ} (hi : i ≤ n) :
    Increments (samples M γ n T (2^(n-i))) ((M.lattice T).laws n).μ (dt M T i) K d u₀ := by
  intro j hj hu a t
  rw [increment_at]
  rw [dt_factor M T hi,← mul_assoc,← Nat.cast_mul] at hj hu ⊢
  exact h _ _ hj hu a

end KS.RealTime
