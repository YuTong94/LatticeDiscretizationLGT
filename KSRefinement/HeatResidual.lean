import KSRefinement.HeatInitial
import KSRefinement.ShiftTail
import KSRefinement.Microscopic

/-!
# A local sufficient condition for the microscopic comparison

The residual has one bulk bound and one collar term per link.
Each collar term is tested after replacement of its own link only.
This yields a volume-linear bound for the logarithm of the kernel.
-/
noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Real MeasureTheory Function Filter Topology Finset
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {G a t s r : ℝ} {hG : 0 < G}

open Set Bond

structure LocalError (U : Config N) (f g : Config N → ℝ) (r L C : ℝ) where
  B : Link N → Config N → ℝ
  cont : ∀ e, Continuous (B e)
  nonneg : ∀ e W, 0 ≤ B e W
  upper : ∀ W, |g W| ≤ (Micro.edges N:ℝ)*L*f W + ∑ e, B e W
  repair : ∀ e V W, Axial.cost ((U e.1 e.2)⁻¹ * W e.1 e.2) ≤ r →
    B e V ≤ C * f (take e V W)

namespace Family
variable (B : Family N hG a) {C L D : ℝ}

theorem integrated_error {U : Config N} {f g : Config N → ℝ} (ht : 0 < t)
    (hr : 2*(G*t) ≤ r) (hc : 0 ≤ C) (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ W, 0 ≤ f W) (h : LocalError U f g r L C) :
    |∫ W, B.k t U W * g W ∂spatialHaar N| ≤
      (Micro.edges N:ℝ) * (L + 2 * (exp (t*(16/(G*a^2))) * C)) *
        ∫ W, B.k t U W * f W ∂spatialHaar N := by
  let K := B.k t U
  have hk : Continuous K := (B.continuous_k t).comp (continuous_const.prodMk continuous_id)
  have hi {u : Config N → ℝ} (hu : Continuous u) :
      Integrable (fun W => K W * u W) (spatialHaar N) :=
    (hk.mul hu).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := fun e => hi (h.cont e)
  let A := (Micro.edges N:ℝ)*L
  refine (abs_integral_le_integral_abs).trans
    ((integral_mono (hi hg).abs (((hi hf).const_mul A).add (integrable_finset_sum univ fun i _ => he i))
      fun W => ?_).trans ?_)
  · have hn : 0 ≤ K W := B.nonnegative ht U W
    change |K W * g W| ≤ A * (K W * f W) + ∑ e, K W * h.B e W
    rw [abs_mul,abs_of_nonneg hn,← mul_sum,mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left (h.upper W) hn
  simp only [Pi.add_apply]
  rw [integral_add ((hi hf).const_mul A) (integrable_finset_sum univ fun i _ => he i),
    integral_const_mul,integral_finset_sum univ fun i _ => he i]
  exact (add_le_add le_rfl (sum_le_sum fun e _ => B.collar ht U e hr hf (h.cont e)
    hp (h.nonneg e) hc (h.repair e))).trans_eq (by
      rw [sum_const,card_univ,nsmul_eq_mul]
      unfold K A Micro.edges
      ring)

theorem compare_parametrix {F : ℝ → CF N} {U V : Config N} (ht : 0 < t)
    (h₀ : StartsAt F V) (hf : ContinuousOn F (Ioc 0 t))
    (hp : ∀ s ∈ Ioo 0 t, ∀ W, 0 ≤ (F s W).re)
    (hd : ∀ s ∈ Ioo 0 t, ∃ (d v : CF N) (L C r : ℝ),
      HasDerivAt F d s ∧ Graph G a (F s) v ∧ 0 ≤ C ∧ 2*(G*(t-s)) ≤ r ∧
      Nonempty (LocalError U (fun W => (F s W).re) (fun W => (d W).re + (v W).re) r L C) ∧
      L + 2 * (exp ((t-s)*(16/(G*a^2))) * C) ≤ D) :
    exp (-(t*((Micro.edges N:ℝ)*D))) * (F t U).re ≤ B.k t U V ∧
      B.k t U V ≤ exp (t*((Micro.edges N:ℝ)*D)) * (F t U).re := by
  refine B.kernel_sandwich ht hf (B.convolve_limit ht h₀ U) ?_
  intro s hs
  obtain ⟨d,v,L,C,r,hd,hv,hc,hr,⟨he⟩,hD⟩ := hd s hs
  have ht' := sub_pos.mpr hs.2
  have cont (u : CF N) : Continuous (fun W => (u W).re) := Complex.continuous_re.comp u.continuous
  exact ⟨d,v,hd,hv,(B.integrated_error ht' hr hc (cont _) ((cont _).add (cont _)) (hp s hs) he).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _))
      (integral_nonneg fun W => mul_nonneg (B.nonnegative ht' U W) (hp s hs W)))⟩

end Family
end KS.Hamiltonian.Poly
