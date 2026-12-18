import KSRefinement.GroupedRemainder

/-!
# Exponential link rays in the actual unit quaternion group
-/
noncomputable section
namespace KS.Binary
open Wilson Cover Axial NormedSpace Filter Topology
open Block (Tangent)

local instance : NormedAlgebra ℚ Q := .restrictScalars ℚ ℝ _

def linkExp (t : ℝ) (a : Q) (ha : star a = -a) : SU2 :=
  ⟨exp (t • a),exp_mem_unitary_of_mem_skewAdjoint
    (skewAdjoint.mem_iff.mpr (by rw [Quaternion.star_smul,ha,smul_neg]))⟩

def ray (A : Variation) (hA : ∀ e, star (A e) = -A e) (t : ℝ) : Links :=
  fun e => linkExp t (A e) (hA e)

theorem linkExp_gap (t : ℝ) {a : Q} (ha : star a = -a) :
    gap (linkExp t a ha) ≤ |t| * ‖a‖ := by
  have hn (u : ℝ) : ‖exp (u • a) * a‖ ≤ ‖a‖ := by
    rw [norm_mul,show ‖exp (u • a)‖ = 1 from unit_norm (linkExp u a ha),one_mul]
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hasDerivAt_exp_smul_const a u).hasDerivWithinAt)
    (fun u _ => hn u) (Set.mem_univ 0) (Set.mem_univ t)
  rw [zero_smul,exp_zero,sub_zero,Real.norm_eq_abs,mul_comm] at h
  exact h

theorem ray_varies (A : Variation) (hA : ∀ e, star (A e) = -A e) : Varies (ray A hA) A := by
  intro e
  constructor
  · apply Subtype.ext
    change exp ((0:ℝ) • A e) = 1
    rw [zero_smul,exp_zero]
  have h := hasDerivAt_exp_smul_const (A e) (0:ℝ)
  rw [zero_smul,exp_zero,one_mul] at h
  exact h

theorem log_chart :
    ∃ r : ℝ, 0 < r ∧ ∀ (t : ℝ) (a : Q) (ha : star a = -a), |t| * ‖a‖ < r →
      logQ (linkExp t a ha) = t • a := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp logQ_exp
  exact ⟨r,hr,fun t a ha ht => h (y := t • a) (by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs]; exact ht)⟩

variable {U : ℝ → Links} {A : Variation}

theorem Varies.log_rate (h : Varies U A) (k : ℕ) (i : Fin 3) (e : Edge) :
    HasDerivAt (fun t => logs (Binary.centered^[k] (U t)) i e / (2:ℝ)^k)
      (Block.block (2^k) (fun d => tangentCoord i (A d)) e) 0 := by
  have hv (l : ℕ) : Varies (fun t => Binary.centered^[l] (U t)) (linear^[l] A) := by
    induction l with
    | zero => exact h
    | succ l ih =>
      simp only [Function.iterate_succ_apply']
      exact ih.centered
  have hd := hv k e
  have he : HasFDerivAt logQ (1 : Q →L[ℝ] Q) (Binary.centered^[k] (U 0) e) := by
    rw [show Binary.centered^[k] (U 0) e = 1 from hd.flat]
    exact logQ_deriv
  let p : Q →L[ℝ] ℝ := (2:ℝ) • innerSL ℝ (Hamiltonian.axisQ i)
  have hx := (p.hasFDerivAt.comp_hasDerivAt 0 (he.comp_hasDerivAt 0 hd.rate)).div_const
    ((2:ℝ)^k)
  change HasDerivAt _ (p.toLinearMap (linear^[k] A e) / (2:ℝ)^k) 0 at hx
  rw [linear_group,mul_div_cancel_left₀ _ (by positivity)] at hx
  exact hx

/-- Equation (B) in physical units. The bound needs a small logarithm
chart only for inputs in the dependency box of the selected link. -/
theorem physical :
    ∃ r : ℝ, 0 < r ∧ ∀ (k : ℕ) (s M : ℝ), 0 < s → 0 ≤ M → s*M < r →
      ∀ (A : Variation) (hA : ∀ e, star (A e) = -A e) (i : Fin 3) (e : Edge),
      (∀ a : Edge, size (a.1 - (2^k:ℕ) • e.1) ≤ 3*(2^k-1) → ‖A a‖ ≤ M) →
      |logs (centered^[k] (ray A hA s)) i e / ((2:ℝ)^k * s) -
        Block.block (2^k) (fun d => tangentCoord i (A d)) e| ≤
        (8 * Axial.logCost * (28:ℝ)^(2*k) / 2^k) * s * M^2 := by
  obtain ⟨r,hr,h⟩ := log_chart
  refine ⟨r,hr,fun k s M hs hm hsm A hA i e ha => ?_⟩
  have he (a : Edge) (he : size (a.1 - (2^k:ℕ) • e.1) ≤ 3*(2^k-1)) :
      |s| * ‖A a‖ ≤ s*M := by
    rw [abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (ha a he) hs.le
  have hg := grouped_local (U := ray A hA s) k i e (mul_nonneg hs.le hm)
    (fun a he' => (linkExp_gap s (hA a)).trans (he a he'))
  let f := fun d => tangentCoord i (A d)
  have hb : Block.block (2^k) (logs (ray A hA s) i) e = Block.block (2^k) f e * s := by
    rw [← Block.block_mul]
    refine congrArg (Block.mean (2^k)) (funext fun u => ?_)
    have hp := (he _ (sample_reach e u)).trans_lt hsm
    simp only [logs,component,ray,h _ _ _ hp,f,tangentCoord,real_inner_smul_right]
    ring
  rw [hb] at hg
  rw [div_sub' (by positivity : (2:ℝ)^k * s ≠ 0),abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^k * s),
    div_le_iff₀ (by positivity)]
  unfold f at hg
  convert hg using 1
  · congr 2
    ring
  · rw [mul_comm 2 k,pow_mul (28:ℝ)]
    field_simp

end KS.Binary
