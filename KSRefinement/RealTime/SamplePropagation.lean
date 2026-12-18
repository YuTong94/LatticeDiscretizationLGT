import KSRefinement.RealTime.Interior
import KSRefinement.RealTime.Annulus
import KSRefinement.RealTime.Diagonal

/-!
# Scalar control by finitely many Euclidean samples

First continue to a disk centered at 16r + it. Use an annulus about
that center with outer radius 16r - u/2 to reach u + it. The final
exponent is proportional to N u for either sign of the real time.
-/
noncomputable section
namespace KS.RealTime.Sampling
open Real Metric Set
variable {r δ M u T t : ℝ} {N : ℕ} {f : ℂ → ℂ}

def innerRate (r T : ℝ) := gain r (T+r)*r*log (8/7)
def rate (r T : ℝ) := innerRate r T / (2048*r)

theorem innerRate_pos (hr : 0 < r) (ht : 0 ≤ T) : 0 < innerRate r T :=
  mul_pos (mul_pos (gain_pos hr (by positivity)) hr) (log_pos (by norm_num))

theorem rate_pos (hr : 0 < r) (ht : 0 ≤ T) : 0 < rate r T :=
  div_pos (innerRate_pos hr ht) (by positivity)

theorem Nodes.vertical (X : Nodes r δ N) (hr : 0 < r) (hm : 0 ≤ M)
    (ha : DifferentiableOn ℂ f (strip (32*r))) (hb : ∀ z ∈ strip (32*r), ‖f z‖ ≤ M)
    (hf : ∀ i, ‖f (X.point i)‖ ≤ M*exp (-(38*N))) (ht : |t| ≤ T)
    (z : ℂ) (hz : z ∈ closedBall (↑(16*r:ℝ)+imaginary t) (r/2)) :
    ‖f z‖ ≤ (3*M)*exp (-(innerRate r T*N)) := by
  rw [mem_closedBall,dist_eq_norm_sub] at hz
  have hx := (Complex.abs_re_le_norm _).trans hz
  have hy := (Complex.abs_im_le_norm _).trans hz
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,imaginary_re,add_zero,abs_le] at hx
  simp only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,imaginary_im,zero_add,abs_le] at hy
  let shift := fun w : ℂ => (↑(z.re-r:ℝ):ℂ)+w
  have hshift : MapsTo shift (strip r) (strip (32*r)) := by
    intro w hw
    have he : (shift w).re = z.re-r+w.re := by simp [shift]
    exact ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have hsmall (x : ℝ) (hx' : x ∈ Icc (r/2) (r/2+r)) :
      ‖(f ∘ shift) x‖ ≤ (3*M)*exp (-(log (8/7)*N)) := by
    refine X.small_disk hr hm ha hb hf ?_
    rw [dist_eq_norm_sub,show shift x = (↑(z.re-r+x:ℝ):ℂ) by simp [shift],← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hx'.1,hx'.2]
  let v := z-(↑(z.re-r:ℝ):ℂ)
  have hv : v.re = r := by simp [v]
  have hv' : |v.im| ≤ T+r := by
    rw [show v.im = z.im by simp [v],abs_le]
    constructor <;> linarith [abs_le.mp ht]
  have h := rectangle hr le_rfl (by linarith [abs_nonneg t] : 0 ≤ T+r)
    (mul_nonneg (log_pos (by norm_num : (1:ℝ) < 8/7)).le (Nat.cast_nonneg N))
    (show 0 ≤ 3*M by positivity) (ha.comp (by unfold shift; fun_prop) hshift)
    (fun w hw => (hb _ (hshift hw)).trans (by linarith)) hsmall hv hv'
  rwa [Function.comp_apply,show shift v = z by unfold shift v; ring,
    ← mul_assoc _ (log (8/7))] at h

theorem Nodes.propagate (X : Nodes r δ N) (hr : 0 < r) (hm : 0 ≤ M)
    (ha : DifferentiableOn ℂ f (strip (32*r))) (hb : ∀ z ∈ strip (32*r), ‖f z‖ ≤ M)
    (hf : ∀ i, ‖f (X.point i)‖ ≤ M*exp (-(38*N))) (ht : |t| ≤ T)
    (hu : 0 < u) (hu' : u ≤ r) (hn : 64 ≤ innerRate r T*N) :
    ‖f (u+imaginary t)‖ ≤ (3*M)*exp (-(rate r T*N*u)) := by
  let c := (↑(16*r:ℝ):ℂ)+imaginary t
  let R := 16*r-u/2
  have hR : 0 < R := by unfold R; linarith
  have sub : closedBall c R ⊆ strip (32*r) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm_sub] at hz
    have he := (Complex.abs_re_le_norm _).trans hz
    simp only [c,Complex.sub_re,Complex.add_re,Complex.ofReal_re,imaginary_re,add_zero,
      R,abs_le] at he
    exact ⟨by linarith,by linarith⟩
  let B := innerRate r T*N
  let k := ⌊B/32⌋₊
  change 64 ≤ B at hn
  have hk : B/64 ≤ k := by linarith [show B/32 < (k:ℝ)+1 from Nat.lt_floor_add_one _]
  have hp : (R/(r/2))^k ≤ exp B := by
    have hb : R/(r/2) ≤ exp 32 := by
      rw [div_le_iff₀ (by positivity)]
      unfold R
      linarith [mul_le_mul_of_nonneg_right (add_one_le_exp 32) hr.le]
    refine (pow_le_pow_left₀ (by positivity) hb k).trans ?_
    rw [← exp_natCast_mul,exp_le_exp]
    linarith [show (k:ℝ) ≤ B/32 from Nat.floor_le (by linarith)]
  have hw : dist ((u:ℂ)+imaginary t) c = 16*r-u := by
    unfold c
    rw [dist_eq_norm_sub,add_sub_add_right_eq_sub,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    ring
  have he := annulus (half_pos hr) (by positivity : 0 ≤ 3*M) hp (ha.mono sub)
    (fun z hz => (hb z (sub hz)).trans (by linarith)) (X.vertical hr hm ha hb hf ht)
    (w := u+imaginary t) (by rw [hw]; unfold R; exact ⟨by linarith,by linarith⟩)
  rw [hw] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hl : (16*r-u)/R ≤ exp (-(u/(32*r))) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [div_le_iff₀ hR]
    unfold R
    field_simp
    nlinarith [sq_nonneg u]
  refine (pow_le_pow_left₀ (div_nonneg (by linarith) hR.le) hl k).trans ?_
  rw [← exp_natCast_mul,exp_le_exp,mul_neg,neg_le_neg_iff]
  exact le_trans (le_of_eq (show rate r T*N*u = B/64*(u/(32*r)) by unfold rate B; ring))
    (mul_le_mul_of_nonneg_right hk (by positivity))

end KS.RealTime.Sampling
