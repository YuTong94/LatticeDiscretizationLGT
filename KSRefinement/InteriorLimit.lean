import KSRefinement.InteriorSequence
import KSRefinement.LocalSeries

/-!
# Passing Fréchet derivatives through the limit over periods

An exponential comparison at order zero and a subexponential
majorant through order n+1 give convergence through order n on
any smaller open ball. The error itself has a common exponential
bound in all of these operator norms.
-/
noncomputable section
namespace KS.Smooth
open Filter Topology Decay Real Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {u : ℕ → ℝ} {R r : ℝ} {f : ℕ → E → ℝ} {g : E → ℝ}

theorem exponential_tail (a : KernelCost) :
    ∃ b : KernelCost, ∀ (f : ℕ → E → ℝ) (g : E → ℝ),
      (∀ i x, ‖x‖ < r → AtBound n (fun y => f (i+1) y - f i y) x (a.size*exp (-a.rate*i))) →
      (∀ x, ‖x‖ < r → Tendsto (fun i => f i x) atTop (𝓝 (g x))) →
      ∀ (j : ℕ) x, ‖x‖ < r → AtBound n (fun y => g y - f j y) x (b.size*exp (-b.rate*j)) := by
  let v := fun i : ℕ => a.size * exp (-a.rate*i)
  have hs : Summable v := (Subexponential.const a.nonneg).summable _ a.pos
  have hv : 0 ≤ ∑' i, v i := tsum_nonneg (fun _ => mul_nonneg a.nonneg (exp_pos _).le)
  refine ⟨⟨a.rate,_,a.pos,hv⟩,?_⟩
  intro f g hf hg j x hx
  let F := fun i : ℕ => f (i+j)
  have he (i : ℕ) (y : E) (hy : y ∈ ball (0:E) r) :
      AtBound n (fun z => F (i+1) z - F i z) y (v i * exp (-a.rate*j)) := by
    dsimp only [F,v]
    rw [mul_assoc,← exp_add,← mul_add,← Nat.cast_add,show i+1+j = i+j+1 by omega]
    exact hf (i+j) y (mem_ball_zero_iff.mp hy)
  have hh := AtBound.telescope isOpen_ball (convex_ball (0:E) r).isPreconnected
    (f := F) (g := g) (hs.mul_right _) he
    (fun y hy => (hg y (mem_ball_zero_iff.mp hy)).comp (tendsto_add_atTop_nat j))
    (mem_ball_zero_iff.mpr hx)
  rw [hs.tsum_mul_right] at hh
  simpa only [F,zero_add] using hh

theorem interior_limit (n : ℕ) (a : KernelCost) (hr : r < R)
    (hu : Subexponential u) :
    ∃ b : KernelCost, ∀ (f : ℕ → E → ℝ) (g : E → ℝ),
      (∀ i x, ‖x‖ < R → AtBound (n+1) (f i) x (u i)) →
      (∀ i x, ‖x‖ < R → ‖f (i+1) x - f i x‖ ≤ a.size*exp (-a.rate*i)) →
      (∀ x, ‖x‖ < R → Tendsto (fun i => f i x) atTop (𝓝 (g x))) →
      ∀ x, ‖x‖ < r → AtBound n g x (b.size + u 0) ∧
        ∀ j : ℕ, AtBound n (fun y => g y - f j y) x (b.size*exp (-b.rate*j)) := by
  obtain ⟨c,hc⟩ := incremental_bounds (E := E) n a hr hu
  obtain ⟨b,hb⟩ := exponential_tail (E := E) (n := n) (r := r) c
  refine ⟨b,?_⟩
  intro f g hf he hg x hx
  have hh := hb f g (hc f hf he) (fun y hy => hg y (hy.trans hr))
  refine ⟨?_,fun j => hh j x hx⟩
  simpa only [Nat.cast_zero,mul_zero,exp_zero,mul_one,sub_add_cancel] using
    (hh 0 x hx).add ((hf 0 x (hx.trans hr)).lower (Nat.le_succ n))

end KS.Smooth
