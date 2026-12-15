import KSRefinement.DoubleSlack

/-!
# Pointwise assumptions for two-time heat products

The outer heat evolution will supply the spatial differences.
This permits arbitrary offsets on the two factors of the product.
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
variable {U V v w : ℝ} {i j : Bool}
variable {Y : Bool → ℝ → Ω → SpatialHeat.Field N}

def outer (N : ℕ) [NeZero N] (j : Bool) (v : ℝ) : Op N :=
  if j then rate [] v else heat N v

theorem outer_cont (N : ℕ) [NeZero N] (j : Bool) : Continuous (outer N j) := by
  cases j
  · exact continuous_iff_continuousAt.mpr fun v => (heat_deriv N v).continuousAt
  exact rate_cont []

theorem outer_deriv (v : ℝ) (f : SpatialHeat.Field N) :
    HasDerivAt (fun w => outer N false w f) (outer N true v f) v := by
  have hd := evolve_apply_deriv [] v f
  simp only [evolve_nil] at hd
  exact hd

def OuterBounds (μ : Measure Ω) (k : ℕ) (F : Ω → SpatialHeat.Field N) (b v : ℝ) :=
  ∀ d : List (Vertex N), Steps d → d.length ≤ 4 → ∀ z,
    Root μ k (fun x => evolve d v (F x) z) (b / length N v ^ d.length)

theorem OuterBounds.slice (h : OuterBounds μ k F b v) (hk : 0 < k) (hv : 0 ≤ v) (j : Bool) :
    Slice μ k (length N v) (fun x => outer N j v (F x)) (4*b/jump j (length N v)) := by
  have hp := length_pos N hv
  intro l hl hd z
  cases j with
  | false =>
    have hh := h _ hl (by omega) z
    have hb := (h [] Steps.nil (by simp) z).cost
    rw [List.length_nil,pow_zero,div_one] at hb
    refine hh.mono ?_
    rw [jump,if_neg Bool.false_ne_true,div_one]
    gcongr
    linarith
  | true =>
    have he (i : Fin 2) := h (second i l) (hl.second i) (by
      simp only [second,List.length_cons]
      omega) z
    have hh := ((he 0).add (he 1) hk).neg
    rw [show (second 0 l).length = l.length + 2 from rfl,pow_add,← div_div,
      ← mul_div_assoc,← mul_div_assoc,div_right_comm] at hh
    change Root μ k (fun x => (word l * rate (N := N) [] v : Op N) (F x) z) _
    rw [word_rate,List.append_nil,rate_eq]
    simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.add_apply,
      Pi.neg_apply,Pi.add_apply]
    exact hh

variable [TopologicalSpace Ω]

structure DoubleData (μ : Measure Ω) (k : ℕ) (Y : Bool → ℝ → Ω → SpatialHeat.Field N)
    (b : ℝ) : Prop where
  cost : 0 ≤ b
  cont : ∀ i, Continuous (fun z : ℝ × Ω => Y i z.1 z.2)
  deriv : ∀ u x, HasDerivAt (fun t => Y false t x) (Y true u x) u
  point : ∀ i, ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
    OuterBounds μ k (Y i u) (price b (length N u) (length N v) / jump i (length N u)) v

def height (Y : Bool → ℝ → Ω → SpatialHeat.Field N) (i j : Bool) (u v : ℝ) (x : Ω) :=
  ‖outer N j v (Y i u x)‖

theorem DoubleData.spatial [OpensMeasurableSpace Ω] (h : DoubleData μ k Y b)
    (hk : 600 ≤ k) (i j : Bool) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    MeanBound μ (fun x => (length N u^(83/50:ℝ) * jump i (length N u) *
      (length N v^(2/5:ℝ) * jump j (length N v)) * height Y i j u v x)^k)
      (spaceCost k b * length N v^2 * length N u^2) := by
  have hU := length_pos N hu.1
  have hV := length_pos N hv.1
  have hF : Continuous (Y i u) := (h.cont i).comp (continuous_const.prodMk continuous_id)
  have hG := (outer N j v).continuous.comp hF
  refine ((h.point i u hu v hv).slice (by omega) hv.1 j).weighted hV
    (length_le_two N hv.1 hv.2) (by omega) hG
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hU.le (83/50)) (jump_pos i hU).le)
      (mul_nonneg (Real.rpow_nonneg hV.le (2/5)) (jump_pos j hV).le)) |>.mono ?_
  exact double_adjust hk hU (length_le_two N hu.1 hu.2) hV h.cost i j

end KS.Maximal
