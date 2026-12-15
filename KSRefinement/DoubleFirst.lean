import KSRefinement.DoubleData

/-!
# Taking the inner time maximum, including the outer time derivative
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

def firstMax (Y : Bool → ℝ → Ω → SpatialHeat.Field N) (j : Bool) (v : ℝ) :=
  maxTime N (83/50) (fun t => height Y false j t v)

variable [TopologicalSpace Ω]

theorem DoubleData.height_cont (h : DoubleData μ k Y b) (i j : Bool) (v : ℝ) :
    Continuous (fun z : ℝ × Ω => height Y i j z.1 v z.2) :=
  ((outer N j v).continuous.comp (h.cont i)).norm

theorem DoubleData.time_cont (h : DoubleData μ k Y b) (i : Bool) (x : Ω) :
    Continuous (fun u => Y i u x) := (h.cont i).comp (continuous_id.prodMk continuous_const)

theorem DoubleData.first_cont (h : DoubleData μ k Y b) (j : Bool) :
    Continuous (fun z : ℝ × Ω => firstMax Y j z.1 z.2) := by
  refine maxTime_continuous (A := fun u (z : ℝ × Ω) => height Y false j u z.1 z.2)
    N (by norm_num) ?_
  exact (((outer_cont N j).comp (continuous_fst.comp continuous_snd)).clm_apply
    ((h.cont false).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).norm

variable [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] [SFinite μ]

omit [SecondCountableTopology Ω] [SFinite μ] in
theorem DoubleData.inner (h : DoubleData μ (2*m) Y b) (hm : 300 ≤ m)
    (i j : Bool) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    MeanBound μ (fun x => (length N u^(83/50:ℝ) * jump i (length N u) *
      height Y i j u v x)^(2*m))
      (spaceCost (2*m) b * length N v^2 / (length N v^(2/5:ℝ) * jump j (length N v))^(2*m) *
        length N u^2) := by
  have hV := length_pos N hv.1
  have hj := jump_pos j hV
  have he := h.spatial (by omega) i j hu hv
  let c := length N v^(2/5:ℝ) * jump j (length N v)
  have hp : 0 < c := by unfold c; positivity
  have hh (x) : (length N u^(83/50:ℝ) * jump i (length N u) * c * height Y i j u v x)^(2*m) =
      c^(2*m) * (length N u^(83/50:ℝ) * jump i (length N u) * height Y i j u v x)^(2*m) := by
    rw [mul_comm _ c,mul_assoc c,mul_pow c]
  unfold c at hh
  simp only [hh] at he
  rw [div_mul_eq_mul_div]
  exact he.of_scale (pow_pos hp _)

theorem DoubleData.first (h : DoubleData μ (2*m) Y b) (hm : 300 ≤ m)
    (j : Bool) (hv : v ∈ Icc (0:ℝ) 1) :
    MeanBound μ (fun x => (length N v^(2/5:ℝ) * jump j (length N v) *
      firstMax Y j v x)^(2*m)) (timeCost (2*m) * spaceCost (2*m) b * length N v^2) := by
  let L := outer N j v
  have h₀ (u) (hu : u ∈ Icc (0:ℝ) 1) := h.inner hm false j hu hv
  have h₁ (u) (hu : u ∈ Icc (0:ℝ) 1) := h.inner hm true j hu hv
  simp only [jump,if_false,Bool.false_eq_true,if_true,mul_one] at h₀ h₁
  have ht (i : Bool) (x : Ω) (z : Vertex N) : Continuous (fun t => L (Y i t x) z) :=
    (continuous_apply _).comp (L.continuous.comp (h.time_cont i x))
  have hd (u : ℝ) (x : Ω) : HasDerivAt (fun t => L (Y false t x)) (L (Y true u x)) u := by
    simpa only [ContinuousLinearMap.zero_apply,zero_add] using
      (hasDerivAt_const u L).clm_apply (h.deriv u x)
  have hh := time_bound (F := fun t x => L (Y false t x)) (G := fun t x => L (Y true t x))
    (A := fun u => height Y false j u v) (D := fun u => height Y true j u v)
    (p := 83/50) (by omega) (by norm_num) (by norm_num)
    (h.height_cont false j v) (h.height_cont true j v) (ht false) (ht true)
    (fun u _ x => hasDerivAt_pi.mp (hd u x)) (fun _ _ _ => Attains.pi _)
    (fun _ _ _ => Attains.pi _) h₀ h₁
  let c := length N v^(2/5:ℝ) * jump j (length N v)
  have hp : 0 < c := mul_pos (Real.rpow_pos_of_pos (length_pos N hv.1) _)
    (jump_pos _ (length_pos N hv.1))
  refine (hh.scale_pow hp.le).mono ?_
  apply le_of_eq
  unfold c at hp ⊢
  simp only [jump] at hp ⊢
  rw [mul_left_comm, mul_div_cancel₀ _ (pow_pos hp _).ne',mul_assoc]

end KS.Maximal
