import KSRefinement.MaximalFubini

/-!
# Weighted powers along a differentiable path

For the squared length u + mesh², the logarithmic derivative of
length to power p is p divided by twice the squared length.
-/
noncomputable section
namespace KS.Maximal
open MeasureTheory Set Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I J : Type} {m k : ℕ} {a b c r : ℝ} {f g : Ω → ℝ}
open SpatialHeat Filter
variable {N : ℕ} [NeZero N] {p t u : ℝ}

omit [NeZero N] in
theorem length_continuous (N : ℕ) : Continuous (length N) :=
  (continuous_id.add continuous_const).sqrt

omit [NeZero N] in
theorem weight_continuous (N : ℕ) (hp : 0 ≤ p) :
    Continuous (fun u => length N u ^ p) :=
  (length_continuous N).rpow_const (fun _ => Or.inr hp)

theorem weight_deriv (N : ℕ) [NeZero N] (p : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (fun t => length N t ^ p)
      (p/2 * length N u^p / length N u^2) u := by
  have hm := mesh_pos N
  have h := ((hasDerivAt_id' u).add_const (mesh N ^ 2)).sqrt (by dsimp; positivity)
  have hl : HasDerivAt (length N) (1/(2*length N u)) u := h
  have hn := length_pos N hu
  convert hl.rpow_const (p := p) (.inl hn.ne') using 1
  rw [Real.rpow_sub_one hn.ne']
  field_simp
  left; ring

def growth (k : ℕ) (s w A D : ℝ) :=
  (k:ℝ) * (3 * (w*A)^k + (w*s*D)^k) / s

theorem growth_nn (k : ℕ) {s w A D : ℝ} (hs : 0 < s) (hw : 0 ≤ w)
    (hA : 0 ≤ A) (hD : 0 ≤ D) : 0 ≤ growth k s w A D := by
  unfold growth
  positivity

theorem power_slope (hk : 0 < k) {s w A D d : ℝ} (hs : 0 < s)
    (hw : 0 ≤ w) (hp : 0 ≤ p) (hp' : p ≤ 4) (ha : |a| ≤ A) (hd : |d| ≤ D) :
    (k:ℝ) * (w*a)^(k-1) * (p/2*w/s*a + w*d) ≤ growth k s w A D := by
  have hA := (abs_nonneg _).trans ha
  have hD := (abs_nonneg _).trans hd
  have he : |w*a| ≤ w*A := by rw [abs_mul,abs_of_nonneg hw]; gcongr
  have h₁ : |p/2*w/s*a + w*d| ≤ (2*(w*A) + w*s*D)/s := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ p/2*w/s by positivity),abs_of_nonneg hw]
    apply le_trans (b := 4/2*w/s*A + w*D)
    · gcongr
    apply le_of_eq
    field_simp
    ring
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) he _)
    (Nat.cast_nonneg _)) h₁ (abs_nonneg _) (by positivity)).trans ?_
  unfold growth
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hs.le
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hh := mixed_pow (a := w*A) (b := w*s*D) (by positivity) (by positivity) hk
  have hpow : (w*A)^(k-1)*(w*A) = (w*A)^k := by rw [← pow_succ,Nat.sub_add_cancel hk]
  linarith only [hh,hpow]

theorem weighted_power_deriv (N : ℕ) [NeZero N] (p : ℝ) (k : ℕ)
    {f : ℝ → ℝ} (hf : HasDerivAt f b u) (hu : 0 ≤ u) :
    HasDerivAt (fun t => (length N t ^ p * f t) ^ k)
      ((k:ℝ) * (length N u^p * f u)^(k-1) *
        (p/2 * length N u^p / length N u^2 * f u + length N u^p * b)) u :=
  ((weight_deriv N p hu).mul hf).pow k

end KS.Maximal
