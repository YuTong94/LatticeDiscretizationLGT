import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3. The Fourier-fiber coercivity argument for (G1)

One fiber contains all fine aliases of a single coarse momentum. Here `θ`
is the **length** of that momentum. Complex arrays may use their underlying
real normed spaces. The proof separates symbol estimates from the elimination
of the unobserved part of the divergence. It uses the normalized inverse
`J = θ² Δ⁻¹` and gradients `d = d_t / θ` and `D = d_1 / θ` for positive
frequencies. The zero frequency requires none of these operators.

The finite Fourier transform, the numerical estimates for the tent symbol
and identification of the projection are inputs. The argument does not
assume a uniform bound on the divergence or on the constrained inverse.
-/

noncomputable section

namespace KS.Gaussian

variable {ι : Type*} [Fintype ι]

/-- Keeping only the unaliased entry proves the lower bound for the
normalized scalar multiplier `M J M*`. Here `j` contains the eigenvalues of
the normalized inverse, `m` the real vertex averaging coefficients. -/
theorem scalar_gap {K : ℝ} (hK : 1 ≤ K) (m j : ι → ℝ) (o : ι)
    (hj : ∀ i, 0 ≤ j i) (hm : 1 ≤ K * m o) (hj₀ : 1 ≤ K * j o) :
    1 ≤ K ^ 3 * ∑ i, (m i) ^ 2 * j i := by
  have hn : 0 ≤ K := by linarith
  have hsum : (m o) ^ 2 * j o ≤ ∑ i, (m i) ^ 2 * j i :=
    Finset.single_le_sum (f := fun i => (m i) ^ 2 * j i)
      (fun i _ => mul_nonneg (sq_nonneg _) (hj i)) (Finset.mem_univ o)
  calc
    1 ≤ (K * m o) ^ 2 * (K * j o) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) hj₀
    _ = K ^ 3 * ((m o) ^ 2 * j o) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- The spaces are fine links `X`, fine scalar aliases `V`, coarse scalars
`W`, coarse links `Y`, and fine two-forms `Z`. The projection `low` retains
only the unaliased link, while `eval` extracts the unaliased scalar. -/
structure Symbols (ι X V W Y Z : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  curl : X →L[ℝ] Z
  div : X →L[ℝ] V
  gradNorm : X → ℝ
  low : X →L[ℝ] X
  eval : V →L[ℝ] W
  L : X →L[ℝ] Y
  M : V →L[ℝ] W
  Mstar : W →L[ℝ] V
  J : V →L[ℝ] V
  d : V →L[ℝ] X
  D : W →L[ℝ] Y
  m : ι → ℝ
  j : ι → ℝ
  origin : ι

variable {X V W Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Symbol identities and separate Fourier bounds, with a common constant
`K`. The estimate for high aliases uses the frequency gap away from zero.
The low estimate involves only the restriction of `L` to a single mode. -/
structure Estimates (S : Symbols ι X V W Y Z) (θ K : ℝ) : Prop where
  one_le : 1 ≤ K
  freq : 0 ≤ θ
  freq_le : θ ≤ K
  hodge : ∀ x, S.gradNorm x ^ 2 = ‖S.curl x‖ ^ 2 + ‖S.div x‖ ^ 2
  grad_nonneg : ∀ x, 0 ≤ S.gradNorm x
  high : ∀ x, ‖x - S.low x‖ ≤ K * S.gradNorm x
  low_bound : ∀ x, ‖S.low x‖ ≤ K * ‖S.L (S.low x)‖
  contractL : ∀ x, ‖S.L x‖ ≤ ‖x‖
  contractM : ∀ v, ‖S.M v‖ ≤ ‖v‖
  contractStar : ∀ f, ‖S.Mstar f‖ ≤ ‖f‖
  contractEval : ∀ v, ‖S.eval v‖ ≤ ‖v‖
  zero_div : θ = 0 → ∀ x, S.eval (S.div x) = 0
  zero_star : θ = 0 → ∀ f, S.eval (S.Mstar f) = f
  gap : 0 < θ → ∀ x, θ * ‖x‖ ≤ K * S.gradNorm x
  gap_coarse : 0 < θ → ∀ f, ‖f‖ ≤ K * ‖S.D f‖
  inverse_bound : 0 < θ → ∀ v, ‖S.J v‖ ≤ K * ‖v‖
  inverse_eq : 0 < θ → ∀ v, S.div (S.d (S.J v)) = θ • v
  exact_curl : 0 < θ → ∀ v, S.curl (S.d v) = 0
  commute : 0 < θ → ∀ v, S.L (S.d v) = S.D (S.M v)
  scalar_row : 0 < θ → ∀ f,
    S.M (S.J (S.Mstar f)) = (∑ i, (S.m i) ^ 2 * S.j i) • f
  positive : 0 < θ → ∀ i, 0 ≤ S.j i
  base_m : 0 < θ → 1 ≤ K * S.m S.origin
  base_j : 0 < θ → 1 ≤ K * S.j S.origin

variable {S : Symbols ι X V W Y Z} {θ K : ℝ}

/-- The normalized transverse field is `θ A_T` in the notation of §3. -/
def transverse (S : Symbols ι X V W Y Z) (θ : ℝ) (x : X) : X :=
  θ • x - S.d (S.J (S.div x))

theorem Estimates.transverse_le (h : Estimates S θ K) (hθ : 0 < θ) (x : X) :
    ‖transverse S θ x‖ ≤ K * ‖S.curl x‖ := by
  have hd : S.div (transverse S θ x) = 0 := by
    rw [transverse, map_sub, map_smul, h.inverse_eq hθ, sub_self]
  have hc : S.curl (transverse S θ x) = θ • S.curl x := by
    rw [transverse, map_sub, map_smul, h.exact_curl hθ, sub_zero]
  have hg : S.gradNorm (transverse S θ x) = θ * ‖S.curl x‖ := by
    apply (sq_eq_sq₀ (h.grad_nonneg _) (by positivity : 0 ≤ θ * ‖S.curl x‖)).mp
    rw [h.hodge, hd, hc, norm_smul, Real.norm_eq_abs, abs_of_pos hθ, norm_zero]
    ring
  apply le_of_mul_le_mul_left _ hθ
  rw [mul_left_comm θ K, ← hg]
  exact h.gap hθ _

/-- The coarse field controls the longitudinal divergence after vertex
averaging, up to the already controlled transverse term. -/
theorem Estimates.longitudinal_le (h : Estimates S θ K) (hθ : 0 < θ) (x : X) :
    ‖S.M (S.J (S.div x))‖ ≤ K ^ 2 * (‖S.L x‖ + ‖S.curl x‖) := by
  have hn : 0 ≤ K := zero_le_one.trans h.one_le
  have hid : S.D (S.M (S.J (S.div x))) = θ • S.L x - S.L (transverse S θ x) := by
    rw [transverse, map_sub, map_smul, h.commute hθ, sub_sub_cancel]
  apply (h.gap_coarse hθ _).trans
  rw [hid]
  have h₁ : ‖θ • S.L x‖ ≤ K * ‖S.L x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ]
    exact mul_le_mul_of_nonneg_right h.freq_le (norm_nonneg _)
  have h₂ := (h.contractL _).trans (h.transverse_le hθ x)
  exact (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) hn).trans_eq (by ring)

/-- The unaliased diagonal term in the Schur complement suffices to recover
the missing scalar multiplier. -/
theorem Estimates.recover_scalar (h : Estimates S θ K) (hθ : 0 < θ) (f : W) :
    ‖f‖ ≤ K ^ 3 * ‖S.M (S.J (S.Mstar f))‖ := by
  have hgap := scalar_gap h.one_le S.m S.j S.origin (h.positive hθ) (h.base_m hθ)
    (h.base_j hθ)
  have hn : 0 ≤ ∑ i, (S.m i) ^ 2 * S.j i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (h.positive hθ i)
  rw [h.scalar_row hθ, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn, ← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) hgap

/-- The value of `g` in the application is `P_t d_t^* x`. Only its defining
decomposition with the orthogonal complement is needed. This step treats
the harmonic fiber by extracting its unaliased scalar directly. -/
theorem Estimates.missing_divergence (h : Estimates S θ K)
    {x : X} {f : W} {g : V} (hsplit : S.div x = S.Mstar f + g) :
    ‖f‖ ≤ K ^ 5 * (‖S.L x‖ + ‖S.curl x‖ + ‖g‖) := by
  have hn : 0 ≤ K := zero_le_one.trans h.one_le
  rcases h.freq.eq_or_lt with hθ | hθ
  · have he := h.zero_div hθ.symm x
    rw [hsplit, map_add, h.zero_star hθ.symm] at he
    have hfg : ‖f‖ = ‖S.eval g‖ := by rw [eq_neg_of_add_eq_zero_left he, norm_neg]
    rw [hfg]
    apply (h.contractEval g).trans
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ ‖S.L x‖ + ‖S.curl x‖)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.one_le))
  · have hid : S.M (S.J (S.Mstar f)) = S.M (S.J (S.div x)) - S.M (S.J g) := by
      rw [hsplit, map_add, map_add, add_sub_cancel_right]
    have hg : ‖S.M (S.J g)‖ ≤ K ^ 2 * ‖g‖ := by
      apply ((h.contractM _).trans (h.inverse_bound hθ g)).trans
      exact mul_le_mul_of_nonneg_right (by nlinarith [h.one_le]) (norm_nonneg _)
    apply (h.recover_scalar hθ f).trans
    rw [hid]
    exact (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (h.longitudinal_le hθ x) hg))
      (by positivity : 0 ≤ K ^ 3)).trans_eq (by ring)


/-- The high modes cost one spatial derivative. To bound the remaining
mode, apply the unaliased row estimate to the difference between the full
average and the averaged high modes. -/
theorem Estimates.mass (h : Estimates S θ K) (x : X) :
    ‖x‖ ≤ K * ‖S.L x‖ + (K + 1) * K * S.gradNorm x := by
  have hn : 0 ≤ K := zero_le_one.trans h.one_le
  have hlow : ‖S.L (S.low x)‖ ≤ ‖S.L x‖ + ‖x - S.low x‖ := by
    calc
      _ = ‖S.L x - S.L (x - S.low x)‖ := by rw [map_sub, sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl (h.contractL _))
  have hh := h.high x
  have hl := (h.low_bound x).trans
    (mul_le_mul_of_nonneg_left (hlow.trans (add_le_add le_rfl hh)) hn)
  have hx : ‖x‖ ≤ ‖x - S.low x‖ + ‖S.low x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - S.low x) (S.low x)
  exact (hx.trans (add_le_add hh hl)).trans_eq (by ring)

/-- Combining the divergence decomposition with the fine Hodge identity
controls all first differences. -/
theorem Estimates.gradient (h : Estimates S θ K)
    {x : X} {f : W} {g : V} (hsplit : S.div x = S.Mstar f + g) :
    S.gradNorm x ≤ (K ^ 5 + 1) * (‖S.L x‖ + ‖S.curl x‖ + ‖g‖) := by
  have hd : ‖S.div x‖ ≤ ‖f‖ + ‖g‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (h.contractStar f) le_rfl)
  have hg : S.gradNorm x ≤ ‖S.curl x‖ + ‖S.div x‖ := by
    apply (sq_le_sq₀ (h.grad_nonneg x) (by positivity)).mp
    rw [h.hodge, add_sq]
    exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl
  rw [add_mul, one_mul]
  linarith only [hg, hd, h.missing_divergence hsplit, norm_nonneg (S.L x)]

/-- A uniform constant for the unsquared sum norm. -/
def coefficient (K : ℝ) : ℝ := K + ((K + 1) * K + 1) * (K ^ 5 + 1)

theorem Estimates.sum_bound (h : Estimates S θ K)
    {x : X} {f : W} {g : V} (hsplit : S.div x = S.Mstar f + g) :
    ‖x‖ + S.gradNorm x ≤ coefficient K * (‖S.L x‖ + ‖S.curl x‖ + ‖g‖) := by
  have hn : 0 ≤ K := zero_le_one.trans h.one_le
  have hL : ‖S.L x‖ ≤ ‖S.L x‖ + ‖S.curl x‖ + ‖g‖ :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  calc
    _ ≤ K * ‖S.L x‖ + ((K + 1) * K + 1) * S.gradNorm x := by
      linarith only [h.mass x]
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hL hn)
      (mul_le_mul_of_nonneg_left (h.gradient hsplit)
        (by positivity : 0 ≤ (K + 1) * K + 1))).trans_eq (by unfold coefficient; ring)

private theorem square_three (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

/-- The coercive estimate for a single fiber, including the harmonic one.
Its constant depends only on the bounds for the Fourier symbols. -/
theorem Estimates.G1_fiber (h : Estimates S θ K)
    {x : X} {f : W} {g : V} (hsplit : S.div x = S.Mstar f + g) :
    ‖x‖ ^ 2 + S.gradNorm x ^ 2 ≤
      3 * coefficient K ^ 2 * (‖S.curl x‖ ^ 2 + ‖g‖ ^ 2 + ‖S.L x‖ ^ 2) := by
  have hg := h.grad_nonneg x
  calc
    _ ≤ (‖x‖ + S.gradNorm x) ^ 2 := by
      rw [add_sq]
      exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) (h.sum_bound hsplit) 2).trans (by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left (square_three ‖S.L x‖ ‖S.curl x‖ ‖g‖)
        (sq_nonneg (coefficient K))).trans_eq (by ring))

/-- The fiber sum giving (G1) in Fourier coordinates. For a unitary Fourier
transform these norms are the corresponding lattice norms by Parseval. -/
theorem G1 {Ω : Type*} (modes : Finset Ω) (symbols : Ω → Symbols ι X V W Y Z)
    (freq : Ω → ℝ) (x : Ω → X) (f : Ω → W) (g : Ω → V)
    (he : ∀ i ∈ modes, Estimates (symbols i) (freq i) K)
    (hsplit : ∀ i ∈ modes, (symbols i).div (x i) = (symbols i).Mstar (f i) + g i) :
    (∑ i ∈ modes, (‖x i‖ ^ 2 + (symbols i).gradNorm (x i) ^ 2)) ≤
      3 * coefficient K ^ 2 * ∑ i ∈ modes,
        (‖(symbols i).curl (x i)‖ ^ 2 + ‖g i‖ ^ 2 + ‖(symbols i).L (x i)‖ ^ 2) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => (he i hi).G1_fiber (hsplit i hi)

end KS.Gaussian
