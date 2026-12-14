import KSRefinement.PhysicalReplay

/-!
# Observable comparison on the constructed backward trial law

The remaining successful-field estimates are separated from the
weights. A rare bad set under the replayed law is charged with a
multiplicative likelihood bound, without an additive shell error.
-/

noncomputable section
namespace KS
open Real MeasureTheory ProbabilityTheory Block Trial Tile Transport

theorem Good.enlarge {B C q r y z e : ℝ} (h : Good B q y z e) (hn : 0 ≤ e) (hb : B ≤ C) (hq : r ≤ q) :
    Good C r y z e := by
  obtain ⟨M,d,hl,hu,ht,h⟩ := h
  refine ⟨M,d,hl,hu.trans (mul_le_mul_of_nonneg_right hb (exp_pos _).le),ht,fun he hs => ?_⟩
  have hg := h he (hs.trans hq)
  have h₀ := nonneg_of_mul_nonneg_right (hn.trans hg) (exp_pos _)
  exact hg.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (by positivity))) h₀)

theorem rare_smaller {q r : ℝ} (hq : r ≤ q) (x : ℝ) : rare q x ≤ rare r x :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hq) (exp_pos _).le)

namespace Model
variable {N T n i j i₀ : ℕ} [NeZero N] [NeZero T] {M : Model N}
    {ρ c b A B C q r K D : ℝ} {S : Schedule} {F : Interaction S}
    {γ : List Wilson.Rectangle}

def value (M : Model N) (T : ℕ) [NeZero T] (γ : List Wilson.Rectangle) (n : ℕ) :
    States N T n → ℝ := ((M.lattice T).family γ).F n

def discrepancy (M : Model N) (T : ℕ) [NeZero T] (γ : List Wilson.Rectangle)
    (n i : ℕ) (U : States N T n) :=
  |M.value T γ n U - M.value T γ i (Binary.endpoint N T n i U)|

def Success (M : Model N) (T : ℕ) [NeZero T] (γ : List Wilson.Rectangle) (F : Interaction S)
    (ρ c b B q K D : ℝ) :=
  ∀ n i j (hi : i ≤ n) (hj : Grouped S.k i j) (hj' : 5 ≤ j),
    D ≤ level N j → K * level N j ≤ level N i →
    ∃ s : Set (States N T n), MeasurableSet s ∧
      (M.replay T F ρ c b (hj.le.trans hi) hj').real sᶜ ≤ B * rare q (level N j) ∧
      ∀ U ∈ s, Good B q (level N i) (level N j) (M.discrepancy T γ n i U)

theorem Success.enlarge (h : M.Success T γ F ρ c b B q K D) (hB : 0 ≤ B)
    (hb : B ≤ C) (hq : r ≤ q) : M.Success T γ F ρ c b C r K D := by
  intro n i j hi hj hj' hd hk
  obtain ⟨s,hs,ht,he⟩ := h n i j hi hj hj' hd hk
  exact ⟨s,hs,ht.trans (mul_le_mul hb (rare_smaller hq _) (exp_pos _).le (hB.trans hb)),
    fun U hu => (he U hu).enlarge (abs_nonneg _) hb hq⟩

theorem discrepancy_le (M : Model N) (T : ℕ) [NeZero T] (γ : List Wilson.Rectangle)
    (n i : ℕ) (U : States N T n) : M.discrepancy T γ n i U ≤ 2 := by
  let D := (M.lattice T).family γ
  exact (abs_sub _ _).trans ((add_le_add (D.unit n U) (D.unit i _)).trans (by norm_num))

theorem Success.observation (hw : M.Success T γ F ρ c b B q K D)
    (h : Rules M T S.k i₀ S.μ ρ F.atRatio c b A)
    (ha : 0 ≤ A) (hb : 2 ≤ B) (hq : 0 < q)
    (hi : i ≤ n) (hj : Grouped S.k i j) (hj' : 5 ≤ j) (h₀ : i₀ ≤ j)
    (hd : D ≤ level N j) (hk : K * level N j ≤ level N i) (hz : 1+A ≤ level N j)
    (ht : TimeWindow B q (level N i) (level N j) 1000000)
    (hf : ((M.lattice T).laws n).μ.real (kept N T (hj.le.trans hi) hj' S.steps c b)ᶜ ≤
      rare q (level N j)) :
    (∫ U, M.discrepancy T γ n i U ∂((M.lattice T).laws n).μ) ≤
      obsCost B (Stability.amplitude B) q (level N i) (level N j) := by
  let L := (M.lattice T).family γ
  letI := ((M.lattice T).laws n).prob
  have hE := kept_measurable N T (hj.le.trans hi) hj' S.steps c b
  have hp := mass_of_rare hq hE hf
  letI := cond_isProbabilityMeasure hp
  obtain ⟨s,hs,hs',hs''⟩ := hw n i j hi hj hj' hd hk
  have hB : 1 ≤ B := one_le_two.trans hb
  have hb' : 0 ≤ B := zero_le_one.trans hB
  have hcost : 0 ≤ (B+3) * growth (Stability.amplitude B) (level N i) (level N j) := by
    unfold growth
    positivity
  have hl := Comparison.observable_error_le hE (fun t _ => conditional_real hp hE t)
    (fun t _ => replay_event h ha hb _ _ h₀ hz hp t)
    (Comparison.integrable_unit ((M.lattice T).laws n).μ (L.measurable n) (L.unit n))
    (Comparison.integrable_unit _ ((L.measurable i).comp (Binary.measurable_endpoint N T n i))
      (fun U => L.unit i _)) (M.discrepancy_le T γ n i)
    hs hcost (fun U hu => (hs'' U hu).bound hB ht (Trial.nonneg _ _) (Trial.nonneg _ _))
  exact hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add hf (mul_le_mul_of_nonneg_left hs' hb')) zero_le_two))

end Model
end KS
