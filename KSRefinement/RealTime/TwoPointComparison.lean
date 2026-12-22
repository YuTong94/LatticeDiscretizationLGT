import KSRefinement.RealTime.TwoPointGrid
import KSRefinement.RealTime.CommonGrid
import KSRefinement.RealTime.Increment

/-!
# Direct two-point comparison

This proof of (9) uses the spectral displacement estimate, independently
of the induction on ordered products. The two arguments share the
rectangle estimate and a choice of a grid regulator.
-/
noncomputable section
namespace KS.RealTime
open Real Filter Set Wilson
variable {α : Type} {N T n n' i : ℕ} [NeZero N] [NeZero T] {p : PhysicalParameters N}
  (M : Model N) (γ : α → Rectangle) (a b : α)

theorem grid_steps {u : ℝ} (hi : i ≤ n) {j : ℕ} (he : u = j*dt M T i)
    (hu : u ≤ M.β) : u = (j*2^(n-i):ℕ)*dt M T n ∧ j*2^(n-i) ≤ T*2^n := by
  rw [dt_factor M T hi,← mul_assoc,← Nat.cast_mul] at he
  have h : (↑(T*2^n:ℕ):ℝ)*dt M T n = M.β :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne (T*2^n)))
  exact ⟨he,Nat.cast_le.mp (le_of_mul_le_mul_right (he.ge.trans (hu.trans h.ge))
    (dt_pos M T n))⟩

theorem twoPoint_common (hi : i ≤ n) {j : ℕ} (hj : j*dt M T i ≤ M.β) :
    (ensemble M γ n).twoPoint a b (j*dt M T i:ℝ) =
      (gridExpectation γ M T n i [] [(a,0),(b,j)] : ℂ) := by
  obtain ⟨he,h⟩ := grid_steps M hi rfl hj
  rw [he,twoPoint_grid M γ n a b h]
  simp [gridExpectation,Samples.expect,Samples.test,Samples.side,samples,readAt,loop]

theorem TimeModulus.deficit_le {M : Model N} {γ : α → Rectangle} {K d u₀ : ℝ}
    (h : TimeModulus M γ T K d u₀) (hi : i ≤ n) {j : ℕ}
    (hj : 0 < j*dt M T i) (hb : j*dt M T i ≤ M.β) (hs : j*dt M T i ≤ u₀) (a : α) :
    (ensemble M γ n).deficit a (j*dt M T i) ≤ K * modulus d (-log (j*dt M T i)) := by
  obtain ⟨he,hj'⟩ := grid_steps M hi rfl hb
  rw [he] at hj hs ⊢
  exact (deficit_grid M γ n a hj').2.trans (h n _ hj hs a)

private theorem twoPoint_regular (n n' : ℕ) :
    Regular (M.β/2) (fun z => (ensemble M γ n).twoPoint a b z -
      (ensemble M γ n').twoPoint a b z) := by
  have h (k : ℕ) {z : ℂ} (hz : z ∈ strip (M.β/2)) :
      z.re ∈ Ioo 0 (ensemble M γ k).β := by
    rw [strip,mul_div_cancel₀ _ two_ne_zero] at hz
    exact hz
  refine ⟨((ensemble M γ n).twoPoint_analytic a b |>.mono (fun _ => h n)).sub
    ((ensemble M γ n').twoPoint_analytic a b |>.mono (fun _ => h n')),?_⟩
  intro z hz
  exact (norm_sub_le _ _).trans ((add_le_add
    ((ensemble M γ n).twoPoint_unit a b (Ioo_subset_Icc_self (h n hz)))
    ((ensemble M γ n').twoPoint_unit a b (Ioo_subset_Icc_self (h n' hz)))).trans (by norm_num))

private theorem single_loss {D H u B δ : ℝ} (h : Window D H δ u B) :
    8*exp (-(gain D H*u*B)) ≤ loss D H u B := by
  have hp := h.large
  have hl := mul_le_of_le_one_left (show 0 ≤ gain D H*u*B/2 by linarith) h.gain_le
  unfold loss
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

theorem twoPoint_step {C d u₀ H x : ℝ} {k : ℕ} (hi : i ≤ n) (hi' : i ≤ n')
    (inc : TimeModulus M γ T 2 (2*d) u₀)
    (ch : Choice (M.β/2) H (dt M T i) C 1 d u₀ x k)
    (grid : ∀ l r : EndList α, l.length+r.length ≤ 2 →
      |gridExpectation γ M T n i l r - gridExpectation γ M T n' i l r| ≤ C * modulus 1 x)
    {t : ℝ} (ht : |t| ≤ H) :
    ‖(ensemble M γ n).twoPoint a b (imaginary t) - (ensemble M γ n').twoPoint a b (imaginary t)‖ ≤
      16 * modulus (shrink d) (log x) := by
  let u := k*dt M T i
  let ε := modulus (shrink d) (log x)
  have w := ch.window
  have hu : 0 < u := w.pos
  have hu' : u ≤ M.β/2 := w.small
  have hb : u ≤ M.β := by linarith
  have hε : 0 < ε := exp_pos _
  have move (r : ℕ) (hr : i ≤ r) :
      ‖(ensemble M γ r).twoPoint a b (u+imaginary t) -
        (ensemble M γ r).twoPoint a b (imaginary t)‖ ≤ 4*ε := by
    rw [add_comm]
    have hs : u ≤ u₀ := by exact le_trans (by linarith : u ≤ 2*u) ch.short
    refine ((ensemble M γ r).displacement a b ⟨hu.le,hu'⟩ (by
      rw [imaginary_re]; exact ⟨le_rfl,sub_nonneg.mpr hb⟩)).trans ?_
    have h := inc.deficit_le hr hu hb hs a
    have he : modulus (2*d) (-log u) = (modulus d (-log u))^2 := by
      unfold modulus
      rw [sq,← Real.exp_add]
      ring_nf
    rw [he] at h
    have h' := ch.boundary u hu (by change u ≤ 2*u; linarith)
    have hh : (ensemble M γ r).deficit a u ≤ (2*ε)^2 := by
      have hm := pow_le_pow_left₀ (show 0 ≤ modulus d (-log u) from (exp_pos _).le) h' 2
      change _ ≤ ε^2 at hm
      change _ ≤ 2*(modulus d (-log u))^2 at h
      nlinarith only [h,hm,sq_nonneg ε]
    have hroot := sqrt_le_sqrt hh
    rw [sqrt_sq (by positivity)] at hroot
    linarith
  have H₁ := (twoPoint_regular M γ a b n n').from_grid w.pos w.small w.horizon w.cost
    w.step w.fine (z := u+imaginary t) (fun y hy _ hy' => ?_) (by simp [u]) (by simpa)
  · have H₂ := H₁.trans ((single_loss w).trans ch.finish)
    let F := fun r => (ensemble M γ r).twoPoint a b
    rw [norm_sub_rev] at H₂
    rw [norm_sub_rev]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F n' (u+imaginary t)) _).trans ?_
    rw [norm_sub_rev _ (F n' _)]
    have he := norm_sub_le_norm_sub_add_norm_sub (F n' (u+imaginary t)) (F n (u+imaginary t))
      (F n (imaginary t))
    exact (add_le_add (move _ hi') (he.trans (add_le_add H₂ (move _ hi)))).trans
      (by unfold ε; linarith)
  obtain ⟨j,rfl⟩ := hy
  rw [mul_div_cancel₀ _ two_ne_zero] at hy'
  rw [twoPoint_common M γ a b hi hy'.le,twoPoint_common M γ a b hi' hy'.le,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (grid _ _ (by simp)).trans ch.start

/-- Equation (9). The proof uses the single-variable strip and (7)–(8).
One set of constants works for every ordered pair in the finite family. -/
theorem twoPoint_bound [Finite α] (p : PhysicalParameters N) (γ : α → Rectangle)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ n' ≥ n, ∀ a b : α,
      ∀ t : ℝ, |t| ≤ 2*H →
        ‖(ensemble p.model γ n).twoPoint a b (imaginary t) -
          (ensemble p.model γ n').twoPoint a b (imaginary t)‖ ≤
          C*exp (-c*(log (log (p.L/(p.a₀/2^n))))^(1/100000000000:ℝ)) := by
  obtain ⟨T,hT,ht⟩ := p.short_eventually.exists
  let : NeZero T := ⟨hT.ne'⟩
  obtain ⟨R,_⟩ := p.trajectory_exists ht 0
  obtain ⟨u₀,h₀,_,hu⟩ := time_modulus R γ
  obtain ⟨C,hC,hgrid⟩ := common_expectations R γ 2
  obtain ⟨_,_,_,hd⟩ := grid_width p.model T 2
  have hh := half_pos timeExponent_pos
  have hc := choose_regulator (half_pos p.model.beta_pos) (show 0 ≤ 2*H by positivity)
    h₀ hC zero_lt_one hh (show (0:ℝ) < 1/128 by norm_num)
  refine ⟨16,shrink (timeExponent/2),by norm_num,shrink_pos hh, eventually_atTop.mp ?_⟩
  filter_upwards [hgrid,(level_top N).eventually hd,(level_top N).eventually hc]
    with n hg hs hreg n' hn' a b t ht
  obtain ⟨i,hi,hl,_,h⟩ := hg
  obtain ⟨k,hk⟩ := hreg _ (dt_pos p.model T i) (hs i hl).2
  rw [← level_physical N n p.length_pos p.spacing_pos p.grid]
  exact twoPoint_step p.model γ a b hi (hi.trans hn')
    (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hu) hk (h n' hn') ht

end KS.RealTime
