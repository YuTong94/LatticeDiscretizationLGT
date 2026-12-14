import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The time-zero marginal of a cyclic product

For a continuous real kernel on a compact group with normalized Haar measure,
integrate out one slice at a time. The remaining factors still refer to the
original cyclic indices. This avoids any change of dimension in the induction.
-/

noncomputable section
namespace KS.Kernel
open MeasureTheory Finset Function

variable {X : Type} [MeasurableSpace X] (μ : Measure X)

/-- Integral kernel composition, with the first kernel on the left. -/
def comp (K H : X → X → ℝ) (x z : X) : ℝ := ∫ y, K x y * H y z ∂μ

/-- Only positive powers are used. The zero value is a dummy kernel. -/
def power (K : X → X → ℝ) : ℕ → X → X → ℝ
  | 0 => 0
  | 1 => K
  | n + 2 => comp μ (power K (n+1)) K

variable {μ} {K H : X → X → ℝ}

theorem power_step {n : ℕ} (hn : 0 < n) :
    power μ K (n+1) = comp μ (power μ K n) K := by
  cases n with
  | zero => omega
  | succ n => rfl

section Compact
variable [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [BorelSpace X] [IsProbabilityMeasure μ]

theorem continuous_comp (hk : Continuous (uncurry K)) (hh : Continuous (uncurry H)) :
    Continuous (uncurry (comp μ K H)) := by
  let f := fun (p : X × X) (y : X) => K p.1 y * H y p.2
  have hf : Continuous (uncurry f) :=
    (hk.comp ((continuous_fst.fst).prodMk continuous_snd)).mul
      (hh.comp (continuous_snd.prodMk continuous_fst.snd))
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ) hf isCompact_univ

theorem continuous_power (hk : Continuous (uncurry K)) (n : ℕ) :
    Continuous (uncurry (power μ K n)) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    cases n with
    | zero => exact hk
    | succ n => exact continuous_comp ih hk

omit [T2Space X] in
theorem assoc {J : X → X → ℝ} (hk : Continuous (uncurry K))
    (hh : Continuous (uncurry H)) (hj : Continuous (uncurry J)) :
    comp μ (comp μ K H) J = comp μ K (comp μ H J) := by
  funext x z
  let f := fun v u => K x u * H u v * J v z
  have hf : Continuous (uncurry f) :=
    ((hk.comp (continuous_const.prodMk continuous_snd)).mul
      (hh.comp (continuous_snd.prodMk continuous_fst))).mul
        (hj.comp (continuous_fst.prodMk continuous_const))
  have hi : Integrable (uncurry f) (μ.prod μ) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := integral_integral_swap hi
  simp only [f, integral_mul_const] at he
  simpa only [mul_assoc, integral_const_mul, comp] using he

theorem power_add (hk : Continuous (uncurry K)) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    power μ K (m+n) = comp μ (power μ K m) (power μ K n) := by
  induction n, hn using Nat.le_induction with
  | base => exact power_step hm
  | succ n hn ih =>
    rw [← Nat.add_assoc, power_step (Nat.add_pos_left hm n), ih, power_step hn,
      assoc (continuous_power hk m) (continuous_power hk n) hk]

theorem symmetric_power (hk : Continuous (uncurry K)) (hs : ∀ x y, K x y = K y x)
    (n : ℕ) (x y : X) : power μ K n x y = power μ K n y x := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact hs x y
    have ha := power_add (μ := μ) hk (show 0 < 1 by decide) (Nat.pos_of_ne_zero hn)
    rw [Nat.add_comm 1] at ha
    conv_lhs => rw [power_step (Nat.pos_of_ne_zero hn)]
    conv_rhs => rw [ha]
    change (∫ u, power μ K n x u * K u y ∂μ) = ∫ u, K y u * power μ K n u x ∂μ
    exact integral_congr_ae (ae_of_all _ fun u => by dsimp only; rw [ih x u, hs u y, mul_comm])

end Compact

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Replacing a single slice by an independent Haar sample preserves the law. -/
theorem resample [Group X] [MeasurableMul₂ X] [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (i : ι)
    (F : (ι → X) → ℝ) (hf : Measurable F) (hb : ∃ C, ∀ x, ‖F x‖ ≤ C) :
    (∫ x, F x ∂Measure.pi fun _ : ι => μ) =
    ∫ x, (∫ y, F (update x i y) ∂μ) ∂Measure.pi fun _ : ι => μ := by
  let ν := Measure.pi fun _ : ι => μ
  let g := fun (x : ι → X) (y : X) => F (update x i (y * x i))
  have hg : Measurable (uncurry g) :=
    hf.comp (measurable_update'.comp (measurable_fst.prodMk
      (measurable_snd.mul ((measurable_pi_apply i).comp measurable_fst))))
  obtain ⟨C,hC⟩ := hb
  have hi : Integrable (uncurry g) (ν.prod μ) :=
    (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ fun _ => hC _)
  have e (y : X) : (∫ x, g x y ∂ν) = ∫ x, F x ∂ν := by
    rw [← integral_mul_left_eq_self (μ := ν) F (update 1 i y)]
    apply integral_congr_ae
    refine ae_of_all _ fun x => congrArg F ?_
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  have d (x : ι → X) : (∫ y, g x y ∂μ) = ∫ y, F (update x i y) ∂μ :=
    integral_mul_right_eq_self (fun y => F (update x i y)) (x i)
  simpa only [e, d, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using
    (integral_integral_swap hi).symm

variable {T : ℕ} [NeZero T]

private theorem cast_ne {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j ≤ T) :
    (j : ZMod T) ≠ (i : ZMod T) := by
  intro e
  have h := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt (hij.trans_le hj)] at h
  rcases hj.eq_or_lt with rfl | hlt
  · rw [ZMod.natCast_self, ZMod.val_zero] at h
    omega
  · rw [ZMod.val_natCast_of_lt hlt] at h
    omega

private theorem cyclic_prod (f : ZMod T → ℝ) :
    ∏ i, f i = ∏ i ∈ range T, f i := by
  symm
  refine prod_bij (fun i _ => (i : ZMod T)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb h
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha), ZMod.val_natCast_of_lt
      (mem_range.mp hb)] using congrArg ZMod.val h
  · exact fun j _ => ⟨j.val, mem_range.mpr j.val_lt, ZMod.natCast_zmod_val j⟩

variable [Group X] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [BorelSpace X] [MeasurableMul₂ X] [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {F : X → ℝ}

omit [T2Space X] in
private theorem refresh (hf : Measurable F) (hb : ∀ x, |F x| ≤ 1)
    (i : ZMod T) {B : (ZMod T → X) → ℝ} (hc : Continuous B) :
    (∫ x, F (x 0) * B x ∂Measure.pi fun _ : ZMod T => μ) =
    ∫ x, (∫ y, F (update x i y 0) * B (update x i y) ∂μ)
      ∂Measure.pi fun _ : ZMod T => μ := by
  apply resample i (fun x => F (x 0) * B x)
    ((hf.comp (measurable_pi_apply 0)).mul hc.measurable)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hb _)).trans
    (hC _ (Set.mem_univ _))

/-- After contraction of the first m edges, the remaining product starts at m. -/
private def partialWeight (μ : Measure X) (K : X → X → ℝ) (m : ℕ) (x : ZMod T → X) :=
  power μ K m (x 0) (x m) * ∏ j ∈ Ico m T, K (x j) (x (↑j + 1))

private theorem contract (hk : Continuous (uncurry K)) (hf : Measurable F)
    (hb : ∀ x, |F x| ≤ 1) {m : ℕ} (hm : 0 < m) (ht : m < T) :
    (∫ x, F (x 0) * partialWeight μ K m x ∂Measure.pi fun _ : ZMod T => μ) =
    ∫ x, F (x 0) * partialWeight μ K (m+1) x ∂Measure.pi fun _ : ZMod T => μ := by
  have heval (i j : ZMod T) : Continuous (fun x : ZMod T → X => (x i, x j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  have hc : Continuous (partialWeight (T := T) μ K m) :=
    ((continuous_power (μ := μ) hk m).comp (heval 0 m)).mul
      (continuous_finset_prod (f := fun (j : ℕ) (x : ZMod T → X) => K (x j) (x (↑j+1)))
        (Ico m T) fun j _ => hk.comp (heval (j : ZMod T) ((j : ZMod T)+1)))
  rw [refresh hf hb (m : ZMod T) hc]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have h0 : (0 : ZMod T) ≠ ↑m := by
    simpa only [ZMod.natCast_self] using cast_ne (T := T) hm ht le_rfl
  have h1 (j : ℕ) (hj : m ≤ j) (hjt : j < T) : (↑j + 1 : ZMod T) ≠ ↑m := by
    rw [← Nat.cast_add_one]
    exact cast_ne hm (by omega) hjt
  let R := ∏ j ∈ Ico (m+1) T, K (x j) (x (↑j+1))
  have hr (y : X) : (∏ j ∈ Ico (m+1) T, K (update x (↑m) y j)
      (update x (↑m) y (↑j+1))) = R := by
    apply prod_congr rfl
    intro j hj
    obtain ⟨ha,hb'⟩ := mem_Ico.mp hj
    rw [update_of_ne (cast_ne hm ha hb'.le), update_of_ne (h1 j (by omega) hb')]
  simp only [partialWeight, prod_eq_prod_Ico_succ_bot ht, hr, update_of_ne h0, update_self,
    update_of_ne (h1 m le_rfl ht), power_step hm, Nat.cast_add_one, comp, ← mul_assoc,
    integral_mul_const, integral_const_mul, R]
  simp only [mul_assoc, integral_const_mul]

/-- Collapse a periodic product without assuming a heat semigroup or a spectral expansion. -/
theorem cycle (T : ℕ) [NeZero T] (hk : Continuous (uncurry K)) (hf : Measurable F)
    (hb : ∀ x, |F x| ≤ 1) :
    (∫ x, F (x 0) * ∏ j : ZMod T, K (x j) (x (j+1)) ∂Measure.pi fun _ : ZMod T => μ) =
    ∫ u, F u * power μ K T u u ∂μ := by
  let ν := Measure.pi fun _ : ZMod T => μ
  let I := fun m => ∫ x, F (x 0) * partialWeight μ K m x ∂ν
  have hT : 0 < T := NeZero.pos T
  have hi (m : ℕ) (hm : 1 ≤ m) (ht : m ≤ T) : I 1 = I m := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (ih (by omega)).trans (contract hk hf hb hm ht)
  calc
    _ = I 1 := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      dsimp only
      rw [cyclic_prod, prod_range_eq_mul_Ico _ hT]
      simp only [partialWeight, power, Nat.cast_zero, zero_add, Nat.cast_one, mul_assoc]
    _ = I T := hi T hT le_rfl
    _ = ∫ x, F (x 0) * power μ K T (x 0) (x 0) ∂ν := by
      simp [I, partialWeight, ZMod.natCast_self]
    _ = _ := by
      have hc : Continuous (fun x : ZMod T → X => power μ K T (x 0) (x 0)) :=
        (continuous_power (μ := μ) hk T).comp
          (show Continuous (fun x : ZMod T → X => (x 0, x 0)) from
            (continuous_apply 0).prodMk (continuous_apply 0))
      simpa using refresh (μ := μ) hf hb 0 hc

end KS.Kernel
