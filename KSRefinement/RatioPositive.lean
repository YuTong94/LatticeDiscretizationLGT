import KSRefinement.RatioPairs

/-!
# The ratio estimate for all normalized output coefficients

Choose intermediate exponents for the Jacobian, the tilt and the
passage from the value to the array. The available comparison exponent
may be decreased by an arbitrarily small positive amount.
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

open Decay

theorem tilt_at_zero (hA : A.Regular) (d : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i m x, ‖x‖ < s → ∀ e, AtBound d (Q.tilt m (cubeInput i x) e) 0 (u i) := by
  obtain ⟨a,ha,u,hu,h₁⟩ := Q.tilt_derivatives hA d
  have h₂ := Subexponential.const zero_le_one
  refine ⟨_,lt_min ha zero_lt_one,_,hu.compose (h₂.max h₂) d,?_⟩
  intro i m x hx e
  obtain ⟨hx',hx''⟩ := lt_min_iff.mp hx
  have hz : ‖(0:CubeSlice i k)‖ ≤ 1 := by simp
  exact AtBound.comp (f := fun y => (x,y)) (x := 0) (h₁ m e i x hx')
    ((AtBound.const hx''.le).prod (AtBound.unitBall hz d))

theorem pair_ratio_comparison (hA : A.Regular) (ha : Q.R.Adequate)
    (h : A.ComparedAt p) (hq : 0 < q) (hl : q < p) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n x, ‖x‖ < s → ∀ d z,
      ‖Q.pairSource (j+S.k*n) (cubeInput i x) d z -
        Q.pairSource (l+S.k*n) (cubeInput i x) d z‖ ≤ u i * ((S.s:ℝ)^(-q))^n := by
  obtain ⟨a,ha',u,hu,h₁⟩ := Q.tilt_comparison hA ha h hq hl 13
  obtain ⟨b,hb,v,hv,h₂⟩ := Q.tilt_at_zero hA 13
  refine ⟨_,lt_min ha' hb,_,Shell.source_cost (source_majorant k) (Shell.blend_cost hv hu) 1,?_⟩
  intro i j l n x hx d z
  obtain ⟨hx',hx''⟩ := lt_min_iff.mp hx
  have ht : 0 < ((S.s:ℝ)^(-q))^n := pow_pos (rpow_pos_of_pos (zero_lt_one.trans S.large) _) _
  have ht' : ((S.s:ℝ)^(-q))^n ≤ 1 := by
    rw [S.rate_eq,exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le)
      (mul_nonneg (log_pos S.large).le (Nat.cast_nonneg _))
  exact Shell.loop_change ht ht' (h₂ i (l+S.k*n) x hx'') (h₁ i j l n x hx')
    d (pairRoot (i+1) (i+1) k) z

theorem positive_rate (hA : A.Regular) (ha : Q.R.Adequate)
    (h : A.ComparedAt p) (hq : 0 < q) (hl : q < p) (d : ℕ) :
    Q.stationaryAssignment.ValueRate q (d+1) := by
  obtain ⟨a,ha',u,hu,h₁⟩ := Q.origin_comparison hA ha h hq hl
  obtain ⟨b,hb,v,hv,h₂⟩ := Q.pair_ratio_comparison hA ha h hq hl
  refine ⟨_,lt_min (lt_min ha' hb) Q.small_cube,_,hu.add hv,?_⟩
  intro j l n i x hx
  obtain ⟨hx',hz⟩ := lt_min_iff.mp hx
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hx'
  have hU := Q.cube_near i hz.le
  have ht : ‖((2:ℝ)^k)⁻¹ ^ d‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  change ‖Q.stationaryAssignment.outputRoot (j+S.k*n) (cubeInput i x) 0 (d+1) -
    Q.stationaryAssignment.outputRoot (l+S.k*n) (cubeInput i x) 0 (d+1)‖ ≤ _
  rw [stationaryAssignment,compensated_succ,compensated_succ,Q.output_succ hU,Q.output_succ hU,
    ← mul_sub,norm_mul,add_sub_add_comm,add_sub_add_right_eq_sub,add_mul (u i)]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans
    ((norm_add_le ..).trans (add_le_add (h₁ i j l n x h₃ d 0) (h₂ i j l n x h₄ d 0)))

theorem output_array_rate (hA : A.Regular) (ha : Q.R.Adequate)
    (h : A.ComparedAt p) (hp : S.Allows p)
    {a : KernelCost} (ht : Q.stationaryAssignment.TaylorDecay a)
    (d : Iteration.Degree 5) (hq : 0 < q) (hl : q < p) :
    ∃ η : ℝ, 0 < η ∧ ∀ μ : ℝ, ∀ hm : μ < a.rate, μ < η →
      MeshRate S q (fun m => ht.extract hm m d) := by
  cases hd : d.ell with
  | zero => exact Q.classical_array_rate hA ha h hp ht d hd hq hl
  | succ l =>
    obtain ⟨b,hb,hb'⟩ := exists_between hl
    exact Q.stationary_rate hA ha ht (d := d)
      (hd.symm ▸ Q.positive_rate hA ha h (hq.trans hb) hb' l) hq hb

end KS.Tile.ShellChart
