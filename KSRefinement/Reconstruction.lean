import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian inputs for the reconstruction on a spatial slice

The number of real coordinates at one step controls the union bound in Section 8.
The color cancellation in (T3) takes place under the unrestricted Gaussian law.
We prove it using half-turns in the three real color coordinates. These rotations
preserve the product Gaussian exactly.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace KS.Reconstruction

/-! ## Size of a gauge-fixed step -/

/-- A tree on each of M nonempty cubes with s³ vertices removes s³−1 links.
Here N = M s³ is the total number of fine vertices. -/
theorem tree_count (M s : ℕ) : M * (s ^ 3 - 1) = M * s ^ 3 - M := by
  rw [Nat.mul_sub_left_distrib, mul_one]

/-- With N fine sites, M coarse sites and one color triple per link,
remove the tree links and the three coarse link constraints per coarse
site. The auxiliary Gaussian in (6) restores the constrained coordinates. -/
def coordinateCount (N M : ℕ) : ℕ :=
  3 * ((3 * N - (N - M) - 3 * M) + 3 * M)

theorem coordinate_count {N M : ℕ} (h : M ≤ N) :
    coordinateCount N M = 3 * (2 * N + M) ∧ coordinateCount N M ≤ 9 * N := by
  unfold coordinateCount
  omega

/-! ## One level of the maximum estimate -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

private theorem standardLaw (hX : μ.map X = gaussianReal 0 1) :
    HasLaw X (gaussianReal 0 1) μ := by
  refine ⟨?_, hX⟩
  by_contra h
  have hμ : μ ≠ 0 := by
    intro hz
    simp [hz] at hX
    exact (NeZero.ne (gaussianReal 0 1)) hX.symm
  have hd := (Measure.map_of_not_aemeasurable_of_ne_zero h hμ).symm.trans hX
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have he := congrArg (fun ν : Measure ℝ => ν {Classical.ofNonempty}) hd
  simp at he

private theorem integrable_exp_mul (hX : μ.map X = gaussianReal 0 1) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * X ω)) μ := by
  apply Integrable.of_integral_ne_zero
  change mgf X μ t ≠ 0
  rw [mgf_gaussianReal (standardLaw hX)]
  exact (Real.exp_pos _).ne'

/-- Two Chernoff bounds at parameters t and −t for a standard normal. -/
theorem gaussian_tail [IsFiniteMeasure μ] (hX : μ.map X = gaussianReal 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-(t ^ 2) / 2) := by
  have hu := measure_ge_le_exp_mul_mgf t ht (integrable_exp_mul hX t)
  have hl := measure_le_le_exp_mul_mgf (-t) (neg_nonpos.mpr ht) (integrable_exp_mul hX (-t))
  rw [mgf_gaussianReal (standardLaw hX), ← Real.exp_add] at hu hl
  have hset : {ω | t ≤ |X ω|} = {ω | t ≤ X ω} ∪ {ω | X ω ≤ -t} := by
    ext ω
    simp only [Set.mem_union, Set.mem_ofPred_eq, le_abs]
    exact or_congr_right ⟨fun h => by linarith, fun h => by linarith⟩
  rw [hset, two_mul]
  apply (measureReal_union_le _ _).trans
  apply add_le_add
  · refine hu.trans_eq ?_
    simp only [NNReal.coe_one]
    congr 1
    ring
  · refine hl.trans_eq ?_
    simp only [NNReal.coe_one]
    congr 1
    ring

/-- No independence is needed for the maximum bound. The threshold
r^(-1/200) gives the power r^(-1/100) in the exponential. -/
theorem level_failure_le [IsProbabilityMeasure μ] {N M : ℕ} (h : M ≤ N)
    {ι : Type*} [Fintype ι] (hcount : Fintype.card ι = coordinateCount N M)
    (ξ : ι → Ω → ℝ) (hξ : ∀ i, μ.map (ξ i) = gaussianReal 0 1)
    {r : ℝ} (hr : 0 < r) :
    μ.real {ω | ∃ i, r ^ (-1 / 200 : ℝ) ≤ |ξ i ω|} ≤
      18 * (N : ℝ) * Real.exp (-(r ^ (-1 / 100 : ℝ)) / 2) := by
  have hc : (Fintype.card ι : ℝ) ≤ 9 * (N : ℝ) := by
    exact_mod_cast hcount.le.trans (coordinate_count h).2
  let t := r ^ (-1 / 200 : ℝ)
  have ht := Real.rpow_nonneg hr.le (-1 / 200 : ℝ)
  have ht₂ : t ^ 2 = r ^ (-1 / 100 : ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast hr.le]
    norm_num
  rw [Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _i : ι, 2 * Real.exp (-(t ^ 2) / 2) :=
      Finset.sum_le_sum (fun i _ => gaussian_tail (hξ i) ht)
    _ = (Fintype.card ι : ℝ) * (2 * Real.exp (-(t ^ 2) / 2)) := by simp
    _ ≤ (9 * (N : ℝ)) * (2 * Real.exp (-(t ^ 2) / 2)) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    _ = _ := by rw [ht₂]; ring

/-! ## Color symmetry on the unrestricted normal inputs -/

/-- The product law of independent standard real normals. -/
def normals (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 1)

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (normals ι) := by
  unfold normals
  infer_instance

variable {ι : Type*} [Fintype ι]

theorem coordinate_law (i : ι) :
    (normals ι).map (fun x => x i) = gaussianReal 0 1 := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  change (normals ι) (Function.eval i ⁻¹' s) = _
  rw [← Set.univ_pi_update_univ, normals, Measure.pi_pi, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

/-- In the product law there are exactly (2N + M) color triples. -/
theorem product_level_failure_le {N M : ℕ} (h : M ≤ N) {r : ℝ} (hr : 0 < r) :
    (normals (Fin (2 * N + M) × Fin 3)).real
        {x | ∃ i, r ^ (-1 / 200 : ℝ) ≤ |x i|} ≤
      18 * (N : ℝ) * Real.exp (-(r ^ (-1 / 100 : ℝ)) / 2) := by
  refine level_failure_le (μ := normals (Fin (2 * N + M) × Fin 3))
    (ι := Fin (2 * N + M) × Fin 3) h ?_ (fun i x => x i) coordinate_law hr
  rw [(coordinate_count h).1, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Rotation by π around the a-th coordinate axis fixes that component
and reverses the other two. -/
def halfTurn (a j : Fin 3) (x : ℝ) : ℝ := if j = a then x else -x

def rotate (a : Fin 3) (x : ι × Fin 3 → ℝ) (i : ι × Fin 3) : ℝ :=
  halfTurn a i.2 (x i)

private theorem halfTurn_preserves (a j : Fin 3) :
    MeasurePreserving (halfTurn a j) (gaussianReal 0 1) (gaussianReal 0 1) := by
  by_cases h : j = a
  · have hfix : halfTurn a j = id := by
      funext x
      simp [halfTurn, h]
    rw [hfix]
    exact MeasurePreserving.id _
  · have hneg : halfTurn a j = fun x => (-1 : ℝ) * x := by
      funext x
      simp [halfTurn, h]
    rw [hneg]
    refine ⟨measurable_id'.const_mul _, ?_⟩
    rw [gaussianReal_map_const_mul]
    norm_num

theorem rotate_preserves (a : Fin 3) :
    MeasurePreserving (rotate (ι := ι) a) (normals (ι × Fin 3)) (normals (ι × Fin 3)) :=
  measurePreserving_pi (fun _ : ι × Fin 3 => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1) (f := fun i => halfTurn a i.2)
    (fun i => halfTurn_preserves a i.2)

/-- Color equivariance alone forces a zero mean under the full product law.
For each output, take a half-turn around a different axis. -/
theorem equivariant_centered (J : (ι × Fin 3 → ℝ) → Fin 3 → ℝ)
    (hint : ∀ j, Integrable (fun x => J x j) (normals (ι × Fin 3)))
    (heq : ∀ a x j, J (rotate a x) j = halfTurn a j (J x j))
    (j : Fin 3) : (∫ x, J x j ∂normals (ι × Fin 3)) = 0 := by
  obtain ⟨a, ha⟩ := exists_ne j
  have hr := rotate_preserves (ι := ι) a
  have hm : (normals (ι × Fin 3)).map (rotate a) = normals (ι × Fin 3) := hr.map_eq
  have h : (∫ x, J x j ∂normals (ι × Fin 3)) =
      ∫ x, J (rotate a x) j ∂normals (ι × Fin 3) := by
    have hmeas : AEStronglyMeasurable (fun x => J x j)
        ((normals (ι × Fin 3)).map (rotate a)) := by
      rw [hm]
      exact (hint j).aestronglyMeasurable
    have hi := integral_map hr.measurable.aemeasurable hmeas
    rw [hm] at hi
    exact hi
  simp only [heq, halfTurn, Ne.symm ha, ite_false, integral_neg] at h
  linarith

/-- Every homogeneous real quadratic polynomial in the unrestricted coordinates is integrable.
The argument uses second moments from the Gaussian exponential moments. -/
theorem integrable_quadratic (c : ι → ι → ℝ) :
    Integrable (fun x => ∑ i, ∑ j, c i j * (x i * x j)) (normals ι) := by
  have hi (i : ι) : Integrable (fun x => (x i) ^ 2) (normals ι) :=
    integrable_pow_of_integrable_exp_mul one_ne_zero
      (integrable_exp_mul (coordinate_law i) 1) (integrable_exp_mul (coordinate_law i) (-1)) 2
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  have hij : Integrable (fun x => x i * x j) (normals ι) := by
    apply ((hi i).add (hi j)).mono'
      ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs]
    change |x i * x j| ≤ x i ^ 2 + x j ^ 2
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x i + x j)],
      by nlinarith [sq_nonneg (x i - x j)]⟩
  exact hij.const_mul (c i j)

/-- A single shell pair in (T3) can be represented by a deterministic tensor C
supported on that pair. No zero-mean assumption on the quadratic output is needed. -/
def quadratic (C : Fin 3 → ι → ι → ℝ) (x : ι → ℝ) (j : Fin 3) : ℝ :=
  ∑ i, ∑ k, C j i k * (x i * x k)

theorem quadratic_centered (C : Fin 3 → (ι × Fin 3) → (ι × Fin 3) → ℝ)
    (heq : ∀ a x j, quadratic C (rotate a x) j = halfTurn a j (quadratic C x j))
    (j : Fin 3) : (∫ x, quadratic C x j ∂normals (ι × Fin 3)) = 0 :=
  equivariant_centered (quadratic C) (fun k => integrable_quadratic (C k)) heq j

/-! ## The spatial gain in (T4) -/

/-- The smaller of the two row estimates gains a full squared ratio
of length scales in the second moment. -/
private theorem row_gain (a b : ι → ℝ) {A B t p U : ℝ} (ht : 0 < t)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha₁ : ∑ i, a i ≤ A) (ha₂ : ∀ i, a i ≤ A * (t / U) ^ 2)
    (hb₁ : ∑ i, b i ≤ B * (p / t) ^ 2) (hb₂ : ∀ i, b i ≤ B) :
    ∑ i, a i * b i ≤ A * B * min 1 ((p / U) ^ 2) := by
  rw [mul_min_of_nonneg _ _ (mul_nonneg hA hB), mul_one]
  apply le_min
  · calc
      _ ≤ ∑ i, a i * B :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb₂ i) (ha i)
      _ ≤ A * B := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha₁ hB
  · calc
      _ ≤ ∑ i, (A * (t / U) ^ 2) * b i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha₂ i) (hb i)
      _ ≤ (A * (t / U) ^ 2) * (B * (p / t) ^ 2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hb₁ (mul_nonneg hA (sq_nonneg _))
      _ = A * B * ((p / t) * (t / U)) ^ 2 := by ring
      _ = _ := by rw [div_mul_div_cancel₀ ht.ne']

private theorem moment_of_sums (f g : ι → Ω → ℝ) (a b : ι → ℝ)
    (hfg : ∀ i j, Integrable (fun ω => f i ω * g j ω) μ) :
    (∫ ω, (∑ i, a i * f i ω) * (∑ j, b j * g j ω) ∂μ) =
      ∑ i, ∑ j, (a i * b j) * (∫ ω, f i ω * g j ω ∂μ) := by
  have haux (i j : ι) := (hfg i j).const_mul (a i * b j)
  calc
    _ = ∫ ω, ∑ i, ∑ j, (a i * b j) * (f i ω * g j ω) ∂μ := by
      congr 1
      funext ω
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => haux i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => haux i j)]
      simp_rw [integral_const_mul]

variable [PseudoMetricSpace ι]

/-- Polynomial distance weight for a heat kernel or a covariance. -/
def weight (N : ℕ) (R : ℝ) (x y : ι) := (1 + dist x y / R) ^ N

omit [Fintype ι] in
private theorem weight_nonneg (N : ℕ) {R : ℝ} (hR : 0 < R) (x y : ι) :
    0 ≤ weight N R x y :=
  pow_nonneg (add_nonneg zero_le_one (div_nonneg dist_nonneg hR.le)) _

omit [Fintype ι] in
private theorem transfer_weight (N : ℕ) {U p : ℝ} (hU : 0 < U) (hp : 0 < p)
    (x y i j : ι) :
    weight N (max U p) x y ≤ weight N U x i * weight N U y j * weight N p i j := by
  have hR : 0 < max U p := lt_of_lt_of_le hU (le_max_left _ _)
  have htri : dist x y ≤ dist x i + dist y j + dist i j := by
    linarith [dist_triangle x i y, dist_triangle i j y, dist_comm y j]
  have hsum : dist x y / max U p ≤ dist x i / U + dist y j / U + dist i j / p := by
    refine (div_le_div_of_nonneg_right htri hR.le).trans ?_
    rw [add_div, add_div]
    exact add_le_add (add_le_add
      (div_le_div_of_nonneg_left dist_nonneg hU (le_max_left _ _))
      (div_le_div_of_nonneg_left dist_nonneg hU (le_max_left _ _)))
      (div_le_div_of_nonneg_left dist_nonneg hp (le_max_right _ _))
  have h₁ : 0 ≤ dist x i / U := div_nonneg dist_nonneg hU.le
  have h₂ : 0 ≤ dist y j / U := div_nonneg dist_nonneg hU.le
  have h₃ : 0 ≤ dist i j / p := div_nonneg dist_nonneg hp.le
  unfold weight
  rw [← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg dist_nonneg hR.le))
  linarith [mul_nonneg h₁ h₂, mul_nonneg h₁ h₃, mul_nonneg h₂ h₃,
    mul_nonneg (mul_nonneg h₁ h₂) h₃]

/-- Weighted spatial smoothing on a finite slice. Here f and g are centered
input fields, a and b are the two heat rows, and D is a covariance envelope.
The conclusion bounds the mixed second moment for signed rows, so it also
applies to spatial derivatives. The factor (p/t)² counts a two-dimensional
correlation region, while the pointwise heat bound costs (t/U)². -/
theorem smoothed_second_moment (f g : ι → Ω → ℝ) (a b : ι → ℝ)
    (hfg : ∀ i j, Integrable (fun ω => f i ω * g j ω) μ)
    (N : ℕ) (x y : ι) {t p U A B D : ℝ} (ht : 0 < t) (hp : 0 < p) (hU : 0 < U)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : ∑ i, weight N U x i * |a i| ≤ A)
    (hb : ∑ j, weight N U y j * |b j| ≤ B)
    (hb' : ∀ j, weight N U y j * |b j| ≤ B * (t / U) ^ 2)
    (hc : ∀ i, ∑ j, weight N p i j * |∫ ω, f i ω * g j ω ∂μ| ≤ D * (p / t) ^ 2)
    (hc' : ∀ i j, weight N p i j * |∫ ω, f i ω * g j ω ∂μ| ≤ D) :
    weight N (max U p) x y *
      |∫ ω, (∑ i, a i * f i ω) * (∑ j, b j * g j ω) ∂μ| ≤
      A * (B * D * min 1 ((p / U) ^ 2)) := by
  let c := fun i j => ∫ ω, f i ω * g j ω ∂μ
  let W := weight N (max U p) x y
  have hW : 0 ≤ W := weight_nonneg _ (lt_of_lt_of_le hU (le_max_left _ _)) _ _
  have hrow (i : ι) :
      ∑ j, (weight N U y j * |b j|) * (weight N p i j * |c i j|) ≤
        B * D * min 1 ((p / U) ^ 2) :=
    row_gain _ _ ht hB hD
      (fun j => mul_nonneg (weight_nonneg _ hU _ _) (abs_nonneg _))
      (fun j => mul_nonneg (weight_nonneg _ hp _ _) (abs_nonneg _)) hb hb' (hc i) (hc' i)
  rw [moment_of_sums f g a b hfg]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hW).trans ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha
    (mul_nonneg (mul_nonneg hB hD) (le_min zero_le_one (sq_nonneg _))))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hW).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hrow i)
    (mul_nonneg (weight_nonneg _ hU _ _) (abs_nonneg _)))
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  refine (mul_le_mul_of_nonneg_right (transfer_weight N hU hp x y i j)
    (abs_nonneg _)).trans_eq ?_
  unfold c
  rw [abs_mul, abs_mul]
  ac_rfl

end KS.Reconstruction
