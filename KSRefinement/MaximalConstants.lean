import KSRefinement.MaximalEvolution

/-!
# Uniform constants after taking the moment root
-/
noncomputable section
namespace KS.Maximal
open MeasureTheory Set Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I J : Type} {m k : ℕ} {a b c r : ℝ} {f g : Ω → ℝ}
open SpatialHeat Wilson
variable {N : ℕ} [NeZero N]
variable {F : Ω → Field N} {l : List (Vertex N)} {u α p s : ℝ} {d : ℕ}

theorem timeCost_le (hk : 0 < k) : timeCost k ≤ 8^k := by
  have hn : 1+(k:ℝ) ≤ 2^k := by
    exact_mod_cast (by rw [add_comm]; exact Nat.lt_two_pow_self : 1+k ≤ 2^k)
  rw [timeCost,show (8:ℝ) = 4*2 by norm_num,mul_pow]
  have h₄ : (4:ℝ) ≤ 4^k := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) (show 1 ≤ k from hk)
  exact le_trans (by apply le_of_eq; ring)
    (mul_le_mul h₄ hn (by positivity) (by positivity))

theorem rowCost_le (hk : 0 < k) : rowCost k ≤ 8^k := by
  refine le_trans ?_ (timeCost_le hk)
  unfold rowCost timeCost
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem combined_cost (hk : 0 < k) (hb : 0 ≤ b) :
    timeCost k * spaceCost k b ≤ (4096*b)^k := by
  unfold spaceCost
  have hr := rowCost_pos k
  refine (mul_le_mul (timeCost_le hk) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hr.le (rowCost_le hk) 2) (by positivity)) (by positivity)
      (by positivity)).trans ?_
  apply le_of_eq
  rw [← pow_mul,mul_comm k 2,pow_mul,← mul_pow,← mul_pow]
  ring

omit [MeasurableSpace Ω] in
theorem heatMax_dominates (F : Ω → Field N) (l : List (Vertex N))
    (hp : 0 ≤ p) (hu : u ∈ Icc (0:ℝ) 1) (x : Ω) :
    length N u^p * ‖evolve l u (F x)‖ ≤ heatMax l p F x := by
  have hc := (weight_continuous N hp).mul
    ((evolve_cont l).clm_apply (continuous_const (y := F x))).norm
  exact (le_abs_self _).trans ((peak_attain hc).le ⟨u,hu⟩)

theorem HeatBounds.moment [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    [SecondCountableTopology Ω] [SFinite μ] (h : HeatBounds μ (2*m) F α b) (hm : 300 ≤ m)
    (hs : 1/100 ≤ s) (hs' : s ≤ 1) (hc : Continuous F) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hl : Steps l) (hd : l.length ≤ 1) :
    MeanBound μ (fun x => heatMax l (α+l.length+s) F x ^ (2*m)) ((4096*b)^(2*m)) :=
  (h.maximum hm hs hs' hc ha ha' hl hd).mono (combined_cost (by omega) h.cost)

end KS.Maximal
