import KSRefinement.PlaneGauge
import KSRefinement.CoarseCurl

/-!
# The constrained lift takes coarse gradients to fine gradients
-/

noncomputable section
namespace KS.Strip
open Fiber Real Finset
open Cover (Site Edge)

theorem real_box (θ : Momentum) :
    ∃ (η : Momentum) (k : Site), (∀ i, |η i| ≤ π) ∧ center θ = center η + period k := by
  choose k hk using fun i => (existsUnique_sub_zsmul_mem_Ico
    (by positivity : 0 < 2*π) (θ i) (-π)).exists
  refine ⟨fun i => θ i - k i • (2*π),k,?_,?_⟩
  · intro i; exact abs_le.mpr ⟨(hk i).1,(hk i).2.le.trans (by linarith)⟩
  funext i
  simp only [center,period,Pi.add_apply,zsmul_eq_mul,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_intCast,Complex.ofReal_ofNat]
  ring

theorem char_period (z : Point) (k x : Site) : character (z + period k) x = character z x :=
  (character_regular zero_lt_one x).periodic _ _

variable {N : ℕ} {θ : Momentum} {c : ℝ}

theorem flat (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    {v : Vector} (hf : coarseCurl θ v = 0) :
    curl N θ (lift N c (center θ) v) = 0 := by
  rw [lift_real hc hN hθ]
  apply (Slab.quadratic N hc θ).flat hN hθ (principal_right hN hθ v)
  apply norm_le_zero_iff.mp
  simpa [hf] using principal_curl hN hθ v

theorem slope_symm (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    {v : Vector} (hf : coarseCurl θ v = 0) (x : Site) (i j : Dir) :
    slope N c x i j v (center θ) = slope N c x j i v (center θ) := by
  rw [slope_sum,slope_sum]
  apply sum_congr rfl
  intro m _
  have hh := congrArg (fun F : Faces N => F (m,j,i)) (flat hc hN hθ hf)
  dsimp only [curl_apply,PiLp.zero_apply] at hh
  have he := sub_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right
    (Complex.ofReal_ne_zero.mpr (by positivity)))
  rw [diff_real,diff_real,mul_assoc,mul_assoc,he]

theorem circulation_zero (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    {v : Vector} (hf : coarseCurl θ v = 0) (x : Site) (i j : Dir) :
    reconstruct N c x i v (center θ) + reconstruct N c (Cover.step x i) j v (center θ) -
    reconstruct N c (Cover.step x j) i v (center θ) - reconstruct N c x j v (center θ) = 0 := by
  have he := mul_left_cancel₀ (Nat.cast_ne_zero (R := ℂ) |>.mpr hN.ne')
    (show (N:ℂ) * _ = (N:ℂ) * _ from slope_symm hc hN hθ hf x i j)
  linear_combination -he

end KS.Strip

namespace KS.Slab
open Fiber Strip Real
open Cover (Site Edge)

variable {N : ℕ} {c : ℝ}

theorem wave_gauge (hc : 0 < c) (hN : 0 < N) : Cover.WaveGauge (physical N c) := by
  intro θ
  obtain ⟨η,k,hη,hk⟩ := real_box θ
  have ht : Cover.testGrad θ = Cover.testGrad η := by
    funext b
    rw [Cover.testGrad_eq,Cover.testGrad_eq,hk,char_period,char_period]
  let v := coarse η 1
  have hv : coarseCurl η v = 0 := by
    apply PiLp.ext
    rintro ⟨i,j⟩
    simp [coarseCurl,v,mul_comm]
  refine ⟨fun e => reconstruct N c e.1 e.2 v (center η),?_,fun x i j =>
    circulation_zero hc hN hη hv x i j⟩
  intro a
  rw [ht]
  exact plane_action hc hN a η v

theorem gauge (hc : 0 < c) (hN : 0 < N) : Cover.GaugeRows (angles N c) := by
  intro x
  obtain ⟨g,hg⟩ := (wave_gauge hc hN).gauge (physical_row hc hN) x
  refine ⟨fun y => g y / N,fun e => ?_⟩
  simpa only [angles,Cover.grad,div_mul_eq_mul_div,← sub_div] using (hg e).div_const (N:ℝ)

end KS.Slab
