import KSRefinement.RayLeading

/-!
# Density coefficients at the constrained minimizer

Absolute coordinates describe the same fine field on a uniform
neighborhood of zero. Every incoming tensor therefore contributes
at its own degree by substitution of the Gaussian tangent, and at
each lower degree it contributes zero.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

open Cube Cover Asymptotics
variable {x : LogField} {ε δ : ℝ}

open Rooted

theorem minFree_eq (m i : ℕ) (x : LogField) :
    Q.minFree m (cubeInput i x) = Q.cubeSolve i (x,Q.cubeCenter m i x) := rfl

theorem fieldAtMin_eq (m : ℕ) (U : SpaceTime N T) :
    Q.fieldAtMin m U = background N T k (lift U) (Q.minFree m U) := by
  change background _ _ _ (coarseField (readB U)) (Q.minFree m U) = _
  rw [readB,coarseField,(Torus.chart _ _).pack_read]

theorem absolute_field_eq :
    ∃ s : ℝ, 0 < s ∧ ∀ m i x, ‖x‖ < s →
      Q.fieldAtMin m (cubeInput i x) = nonlinear (Q.cubeMinimum m i x) := by
  have hw := Chart.width_pos
  have hr : 0 < Chart.width/32 := by positivity
  obtain ⟨a,ha,h₁⟩ := Q.solve_small hr
  obtain ⟨b,hb,_,h₂⟩ := Q.small_center_graph ha
  refine ⟨_,lt_min hb hr,?_⟩
  intro m i x hx
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hx
  have hv : ‖Q.minFree m (cubeInput i x)‖ < Chart.width/32 := by
    rw [Q.minFree_eq]
    exact h₁ i _ (h₂ m i x h₃)
  have hp (e) : gap (lift (cubeInput i x) e) ≤ 3*(Chart.width/32) := cubeLinks_small i h₄.le e
  have hb' : 3*‖Q.minFree m (cubeInput i x)‖ + 3*(Chart.width/32) < Chart.width/4 := by
    linarith only [hw,hv]
  rw [Q.fieldAtMin_eq]
  exact (absolute_background (repeats _) hp hb').symm

theorem density_limit (hA : A.Regular) (m i : ℕ) (x : LogField)
    {μ : ℝ} (hμ : 0 < μ) (a : Coeff Component n) (z : Site) :
    Tendsto (fun t : ℝ => density μ a z (Q.fieldAtMin m (cubeInput i (t • x))) / t^n)
      (𝓝[≠] 0) (𝓝 (tangentDensity hμ a z (tangentMinimum S.c k m i x))) := by
  have h₀ : Q.cubeMinimum m i ((0:ℝ) • x) = 0 := by rw [zero_smul,Q.cubeMinimum_zero hA]
  have h := density_tangent h₀ (Q.minimum_derivative hA m i x) hμ a z
  obtain ⟨s,hs,he⟩ := Q.absolute_field_eq
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_smul] using ((show Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0)
      from nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := x)))
  refine h.congr' ?_
  filter_upwards [ht.norm.eventually (gt_mem_nhds (by simpa using hs))] with t htx
  rw [he m i (t • x) htx]

theorem higher_limit (hA : A.Regular) (m i : ℕ) (x : LogField)
    {μ : ℝ} (hμ : 0 < μ) (a : Coeff Component n) (z : Site) {r : ℕ} (hr : r < n) :
    Tendsto (fun t : ℝ => density μ a z (Q.fieldAtMin m (cubeInput i (t • x))) / t^r)
      (𝓝[≠] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := (Q.density_limit hA m i x hμ a z).mul (ht.pow (n-r))
  rw [zero_pow (Nat.sub_pos_of_lt hr).ne',mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hn : t ≠ 0 := ht'
  rw [pow_sub₀ _ hn hr.le]
  field_simp

end KS.Tile.ShellChart
