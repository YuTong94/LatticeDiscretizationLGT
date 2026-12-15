import KSRefinement.MaximalEvolve
import KSRefinement.MaximalSlack

/-!
# A maximal inequality for the periodic heat evolution

The result applies to arbitrary initial random fields with the
pointwise estimates through order five. It includes both endpoints.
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
variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

omit [TopologicalSpace Ω] [OpensMeasurableSpace Ω] in
theorem HeatBounds.cost (h : HeatBounds μ k F α b) : 0 ≤ b := by
  have he := (h 0 ⟨le_rfl,zero_le_one⟩ [] Steps.nil (by simp) 0).cost
  rw [List.length_nil,pow_zero,div_one] at he
  rwa [le_div_iff₀ (Real.rpow_pos_of_pos (length_pos N le_rfl) _),zero_mul] at he

def spaceCost (k : ℕ) (b : ℝ) := rowCost k ^ 2 * (8*b)^k

theorem HeatBounds.space (h : HeatBounds μ k F α b) (hk : 600 ≤ k)
    (hs : 1/100 ≤ s) (hs' : s ≤ 1) (hc : Continuous F)
    (hl : Steps l) (hd : l.length ≤ 1) (hu : u ∈ Icc (0:ℝ) 1) :
    MeanBound μ (fun x => (length N u^(α+l.length+s) * ‖evolve l u (F x)‖)^k)
      (spaceCost k b * length N u^2) := by
  have hp := length_pos N hu.1
  have ht := length_le_two N hu.1 hu.2
  have hw := (h.atTime hu hl hd).weighted hp ht (by omega) ((evolve l u).continuous.comp hc)
    (Real.rpow_nonneg hp.le (α+l.length+s))
  refine (hw.mono (absorb_space_time hk hp ht hs hs' h.cost _ _)).mono ?_
  have hb := h.cost
  unfold spaceCost
  gcongr
  norm_num

theorem HeatBounds.space_rate (h : HeatBounds μ k F α b) (hk : 600 ≤ k)
    (hs : 1/100 ≤ s) (hs' : s ≤ 1) (hc : Continuous F)
    (hl : Steps l) (hd : l.length ≤ 1) (hu : u ∈ Icc (0:ℝ) 1) :
    MeanBound μ (fun x => (length N u^(α+l.length+s) * length N u^2 * ‖SpatialHeat.rate l u (F x)‖)^k)
      (spaceCost k b * length N u^2) := by
  have hp := length_pos N hu.1
  have ht := length_le_two N hu.1 hu.2
  have hw := (h.atRate (by omega) hu hl hd).weighted hp ht (by omega)
    ((SpatialHeat.rate l u).continuous.comp hc) (mul_nonneg (Real.rpow_nonneg hp.le (α+l.length+s))
      (sq_nonneg (length N u)))
  apply hw.mono
  rw [mul_assoc (length N u^(α+l.length+s)),mul_div_cancel₀ _ (pow_pos hp 2).ne',
    ← mul_div_assoc 4,← mul_div_assoc 4,spaceCost]
  have hh := absorb_space_time hk hp ht hs hs' (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num)
    h.cost) l.length α
  rwa [← mul_assoc (2:ℝ) 4,show (2:ℝ)*4=8 by norm_num] at hh

def heatMax (l : List (Vertex N)) (p : ℝ) (F : Ω → Field N) :=
  maxTime N p (fun t x => ‖evolve l t (F x)‖)

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
theorem evolve_joint (l : List (Vertex N)) (hc : Continuous F) :
    Continuous (fun z : ℝ × Ω => evolve l z.1 (F z.2)) :=
  ((evolve_cont l).comp continuous_fst).clm_apply (hc.comp continuous_snd)

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
theorem heatMax_continuous (l : List (Vertex N)) (hp : 0 ≤ p) (hc : Continuous F) :
    Continuous (heatMax l p F) :=
  maxTime_continuous N hp (evolve_joint l hc).norm

variable [SecondCountableTopology Ω] [SFinite μ]

theorem HeatBounds.maximum (h : HeatBounds μ (2*m) F α b) (hm : 300 ≤ m)
    (hs : 1/100 ≤ s) (hs' : s ≤ 1) (hc : Continuous F) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hl : Steps l) (hd : l.length ≤ 1) :
    MeanBound μ (fun x => heatMax l (α+l.length+s) F x ^ (2*m))
      (timeCost (2*m) * spaceCost (2*m) b) := by
  have hn : (l.length:ℝ) ≤ 1 := by exact_mod_cast hd
  have hp : 0 ≤ α+l.length+s := by
    have : 0 < s := by linarith
    positivity
  have hq : α+l.length+s ≤ 4 := by linarith
  have hD : Continuous (fun z : ℝ × Ω => SpatialHeat.rate l z.1 (F z.2)) :=
    ((rate_cont l).comp continuous_fst).clm_apply (hc.comp continuous_snd)
  refine time_bound (F := fun t x => evolve l t (F x)) (G := fun t x => SpatialHeat.rate l t (F x))
    (A := fun t x => ‖evolve l t (F x)‖) (D := fun t x => ‖SpatialHeat.rate l t (F x)‖)
    (by omega) hp hq (evolve_joint l hc).norm hD.norm ?_ ?_ ?_ (fun _ _ _ => Attains.pi _)
    (fun _ _ _ => Attains.pi _) (fun _ hu => h.space (by omega) hs hs' hc hl hd hu)
    (fun _ hu => h.space_rate (by omega) hs hs' hc hl hd hu)
  · exact fun x i => (continuous_apply i).comp ((evolve_cont l).clm_apply continuous_const)
  · exact fun x i => (continuous_apply i).comp ((rate_cont l).clm_apply continuous_const)
  exact fun t _ x i => hasDerivAt_pi.mp (evolve_apply_deriv l t (F x)) i

end KS.Maximal
