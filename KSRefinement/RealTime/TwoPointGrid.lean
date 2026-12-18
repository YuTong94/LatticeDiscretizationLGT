import KSRefinement.RealTime.TwoPointTrace
import KSRefinement.RealTime.Displacement
import KSRefinement.RealTime.FullTransfer

/-!
# Recovering the two-point function from the same spacetime law

The spectral series gives the ordered real-time trace at imaginary
arguments and the Euclidean product on the whole time grid. The deficit
at a grid point equals one half of the mean squared change.
-/
noncomputable section
namespace KS.RealTime
open Real MeasureTheory Set Wilson
variable {α : Type} {N T : ℕ} [NeZero N] [NeZero T]
  (M : Model N) (γ : α → Rectangle) (n : ℕ)

theorem twoPoint_thermal (a b : α) (t s : ℝ) (e d : Basis M n) :
    (ensemble M γ n).twoPoint a b (imaginary (t-s)) =
      thermal M γ n [(a,t),(b,s)] e d := by
  let : CompleteSpace (M.Space n) := (M.spectrum n).basis.repr.toIsometryEquiv.completeSpace
  rw [thermal_eq]
  exact (ensemble M γ n).twoPoint_real a b t s

theorem twoPoint_grid (a b : α) {j : ℕ} (hj : j ≤ T*2^n) :
    (ensemble M γ n).twoPoint a b (j*dt M T n:ℝ) =
      (↑(∫ x, M.insertion [γ a] n (x.1 0) * M.insertion [γ b] n (x.1 j)
        ∂((M.lattice T).laws n).μ) : ℂ) := by
  let P := ensemble M γ n
  let l := [(a,0),(b,j)]
  let u := j*dt M T n
  have ht := dt_pos M T n
  have hu : (u:ℂ).re ∈ Icc 0 P.β := by
    rw [Complex.ofReal_re]
    refine ⟨by unfold u; positivity,?_⟩
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) ht.le).trans_eq
      (mul_div_cancel₀ M.β (Nat.cast_ne_zero.mpr (NeZero.ne (T*2^n))))
  have h₀ : P.heat 0 = 1 := ContinuousLinearMap.ext P.heat_zero
  have hl : steps l = j := by simp [l,steps]
  have he : euclideanOperator M γ T n l = P.pairOperator a b u := by
    change P.heat (P.β-steps l*dt M T n) * P.chain (dt M T n) l = _
    rw [hl,Ensemble.pairOperator,← Complex.ofReal_sub,P.complexHeat_real,P.complexHeat_real]
    simp only [l,u,Ensemble.chain,Nat.cast_zero,zero_mul,h₀,one_mul,mul_one,mul_assoc]
  have H := euclidean_trace M γ T n l (hl.le.trans hj)
  rw [he] at H
  have hc := (P.twoPoint_trace a b hu P.H.b).unique (H P.H.b)
  rw [mul_comm _ (↑(ensemble M γ n).Z : ℂ)] at hc
  have h := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr P.Z_pos.ne') hc
  simpa only [P,u,l,Samples.expect,Samples.test,Samples.side,samples,readAt,loop,
    Nat.cast_zero,Nat.cast_one,mul_one,one_mul,zero_add,Int.cast_zero,Int.cast_natCast] using h

private theorem mean_change {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ x, |f x| ≤ 1) (hg' : ∀ x, |g x| ≤ 1)
    (he : (∫ x, g x * g x ∂μ) = ∫ x, f x * f x ∂μ) :
    (∫ x, f x * f x ∂μ) - (∫ x, f x * g x ∂μ) = (∫ x, |f x - g x|^2 ∂μ)/2 ∧
      (∫ x, f x * f x ∂μ) - (∫ x, f x * g x ∂μ) ≤ ∫ x, |f x - g x| ∂μ := by
  have product (a b : X → ℝ) (ha : Measurable a) (hb : Measurable b)
      (ha' : ∀ x, |a x| ≤ 1) (hb' : ∀ x, |b x| ≤ 1) :
      Integrable (fun x => a x*b x) μ := Comparison.integrable_unit μ (ha.mul hb)
    (fun x => by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (ha' x)).trans (hb' x))
  have h₁ := product f f hf hf hf' hf'
  have h₂ := product f g hf hg hf' hg'
  have h₃ := product g g hg hg hg' hg'
  constructor
  · have hsq : (fun x => |f x - g x|^2) =
        fun x => (f x*f x - f x*g x) + (g x*g x - f x*g x) := by
      funext x
      rw [sq_abs]
      ring
    rw [hsq,integral_add (h₁.sub' h₂) (h₃.sub' h₂),integral_sub h₁ h₂,integral_sub h₃ h₂,he]
    ring
  rw [← integral_sub h₁ h₂]
  refine integral_mono (h₁.sub h₂) (((Comparison.integrable_unit μ hf hf').sub
    (Comparison.integrable_unit μ hg hg')).abs) ?_
  intro x
  change f x*f x - f x*g x ≤ |f x-g x|
  rw [← mul_sub]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf' x))

theorem deficit_grid (a : α) {j : ℕ} (hj : j ≤ T*2^n) :
    let D := (ensemble M γ n).deficit a (j*dt M T n)
    let μ := ((M.lattice T).laws n).μ
    D = (∫ x, increment M (γ a) T n j x ^ 2 ∂μ)/2 ∧
    D ≤ ∫ x, increment M (γ a) T n j x ∂μ := by
  let d := (M.lattice T).laws n
  let := d.prob
  let f (k : ZMod (T*2^n)) (x : Trial.States N T n) := M.insertion [γ a] n (x.1 k)
  have hm (k) : Measurable (f k) :=
    (M.loop [γ a] n).measurable.comp ((measurable_pi_apply k).comp measurable_fst)
  have h (k) (x) : |f k x| ≤ 1 := (M.loop [γ a] n).unit _
  have he : (∫ x, f j x * f j x ∂d.μ) = ∫ x, f 0 x * f 0 x ∂d.μ := by
    simpa only [Pi.mul_apply,f,shift,add_zero] using shift_integral d j ((hm 0).mul (hm 0))
  have h₀ := twoPoint_grid M γ n a a (Nat.zero_le (T*2^n))
  simp only [Nat.cast_zero,zero_mul,Complex.ofReal_zero] at h₀
  dsimp only [Ensemble.deficit]
  rw [h₀,twoPoint_grid M γ n a a hj,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
  exact mean_change d.μ (hm 0) (hm j) (h 0) (h j) he

end KS.RealTime
