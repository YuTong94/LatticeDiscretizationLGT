import KSRefinement.HeatCoordinates
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Analytic continuation of a heat kernel entry

On each right half-plane bounded away from the imaginary axis the same
real-time summable majorant works. If the entry vanishes up to a positive
time t, the identity theorem in particular forces it to vanish at 2t.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Set Filter Topology

variable {N : ℕ} [NeZero N] {G a t : ℝ} {hG : 0 < G} (B : Family N hG a)

def complexEntry (U V : Config N) (z : ℂ) : ℂ :=
  ∑' i, Complex.exp (-z * (B.energy i : ℂ)) * B.term i (U,V)

theorem complexEntry_real (U V : Config N) (ht : 0 < t) :
    B.complexEntry U V (t:ℂ) = (B.k t U V : ℂ) := by
  rw [B.real_k ht]
  have h := (B.value ht U V).tsum_eq
  simpa only [complexEntry,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg] using h

theorem analytic (U V : Config N) (ht : 0 < t) :
    AnalyticOnNhd ℂ (B.complexEntry U V) {z : ℂ | t < z.re} := by
  have ho : IsOpen {z : ℂ | t < z.re} := isOpen_lt continuous_const Complex.continuous_re
  apply DifferentiableOn.analyticOnNhd _ ho
  refine Complex.differentiableOn_tsum_of_summable_norm (B.majorant ht) ?_ ho ?_
  · intro i
    exact ((differentiable_id.neg.mul_const (B.energy i : ℂ)).cexp.mul_const
      (B.term i (U,V))).differentiableOn
  intro i z hz
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    Complex.neg_re,mul_zero,sub_zero]
  apply mul_le_mul _ ((B.term i).norm_coe_le_norm _) (norm_nonneg _) (Real.exp_pos _).le
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (le_of_lt hz)) (B.nonneg i))

private theorem accumulation {F : ℂ → ℂ} (ht : 0 < t)
    (h : ∀ s : ℝ, 0 < s → s < t → F s = 0) :
    ∃ᶠ z in 𝓝[≠] (t:ℂ), F z = 0 := by
  change ∃ᶠ z in 𝓝[≠] (t:ℂ), z ∈ {z | F z = 0}
  apply mem_closure_ne_iff_frequently_within.mp
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let d := min ε t / 2
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : d < t := (half_lt_self (lt_min hε ht)).trans_le (min_le_right _ _)
  have hd₂ : d < ε := (half_lt_self (lt_min hε ht)).trans_le (min_le_left _ _)
  refine ⟨((t-d:ℝ) : ℂ),⟨h _ (sub_pos.mpr hd₁) (sub_lt_self _ hd),?_⟩,?_⟩
  · exact fun he => (sub_lt_self t hd).ne (Complex.ofReal_injective he)
  rw [dist_eq_norm,← Complex.ofReal_sub,sub_sub_cancel,Complex.norm_real,
    Real.norm_of_nonneg hd.le]
  exact hd₂

theorem zero_double (U V : Config N) (ht : 0 < t)
    (h : ∀ s, 0 < s → s < t → B.k s U V = 0) :
    B.k (t+t) U V = 0 := by
  have hz : ∃ᶠ z in 𝓝[≠] (t:ℂ), B.complexEntry U V z = 0 := by
    apply accumulation ht
    intro s hs hst
    rw [B.complexEntry_real U V hs,h s hs hst,Complex.ofReal_zero]
  have he := (B.analytic U V (half_pos ht)).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_re_gt _).isPreconnected
    (show (t:ℂ) ∈ {z : ℂ | t/2 < z.re} from half_lt_self ht) hz
  have h' : B.complexEntry U V ((t+t:ℝ) : ℂ) = 0 :=
    he (show ((t+t:ℝ):ℂ) ∈ {z : ℂ | t/2 < z.re} from
      (half_lt_self ht).trans (lt_add_of_pos_right _ ht))
  rwa [B.complexEntry_real U V (add_pos ht ht),Complex.ofReal_eq_zero] at h'

end KS.Hamiltonian.Poly.Family
