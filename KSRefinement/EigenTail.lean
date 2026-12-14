import KSRefinement.Realization

/-!
# Spectral parameters and polynomial tails

The band width of the potential permits iterating the coercive estimate,
losing only a fixed number of degrees at each step. A fixed number of
iterations suffices for pointwise evaluation of any fixed derivative.
-/

noncomputable section
namespace KS.Graded
open Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] (H : Graded E)

structure State (e : ℝ) (u : E) : Prop where
  norm : ‖u‖ = 1
  nonneg : 0 ≤ e
  solve : H.R (((1 + e : ℝ) : ℂ) • u) = u

theorem state_of_eigen {u : E} (hn : ‖u‖ = 1) {r : ℝ} (hr : H.R u = (r : ℂ) • u) :
    H.State (r⁻¹ - 1) u := by
  have h0 : u ≠ 0 := by intro h; simp [h] at hn
  have hr0 : r ≠ 0 := by
    intro hz
    apply h0
    exact H.R_injective (by simp [hr,hz])
  have h := H.R_pos u
  rw [hr,norm_smul,Complex.norm_real,Real.norm_eq_abs,hn,mul_one,sq_abs,
    inner_smul_left, inner_self_eq_norm_sq_to_K, hn] at h
  norm_num at h
  have hrp : 0 < r := lt_of_le_of_ne ((sq_nonneg _).trans h) hr0.symm
  have hsmall : r ≤ 1 := by nlinarith
  refine ⟨hn,sub_nonneg.mpr ((one_le_inv₀ hrp).mpr hsmall),?_⟩
  rw [show 1 + (r⁻¹-1) = r⁻¹ by ring, map_smul, hr, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hr0, Complex.ofReal_one, one_smul]

/-- The same conclusion is available on a closed reducing subspace. -/
theorem sector_basis (P : Submodule ℂ E) [CompleteSpace P] [TopologicalSpace.SeparableSpace P]
    (hp : ¬FiniteDimensional ℂ P) (hi : ∀ x ∈ P, H.R x ∈ P) :
    ∃ (b : HilbertBasis ℕ ℂ P) (e : ℕ → ℝ), ∀ i, H.State (e i) (b i).val := by
  have hc : IsClosed (P : Set E) := (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed
  obtain ⟨b,r,hr⟩ := CompactSpectrum.basis (CompactSpectrum.compact_restrict H.R_compact hc hi)
    (H.R_symmetric.restrict_invariant hi) hp
  exact ⟨b, fun i => (r i)⁻¹-1, fun i =>
    H.state_of_eigen (b.orthonormal.norm_eq_one i) (congrArg Subtype.val (hr i))⟩

structure Basis where
  b : HilbertBasis ℕ ℂ E
  energy : ℕ → ℝ
  state : ∀ i, H.State (energy i) (b i)

theorem exists_basis [TopologicalSpace.SeparableSpace E] (he : ¬FiniteDimensional ℂ E) :
    Nonempty H.Basis := by
  obtain ⟨b,r,hr⟩ := CompactSpectrum.basis H.R_compact H.R_symmetric he
  exact ⟨⟨b,fun i => (r i)⁻¹ - 1,fun i =>
    H.state_of_eigen (b.orthonormal.norm_eq_one i) (hr i)⟩⟩

namespace State
variable {H} {e : ℝ} {u : E} (h : H.State e u)
include h

theorem graph : (u,(e : ℂ) • u) ∈ H.operator.graph := by
  rw [operator,Realization.graph]
  simpa [add_smul, add_comm] using h.solve

theorem weak (p : H.D) : ⟪p.val,u⟫_ℂ * (e : ℂ) = ⟪H.coreOp p,u⟫_ℂ := by
  have he := H.R_weak p (((1+e : ℝ) : ℂ) • u)
  rw [h.solve, inner_smul_right, Complex.ofReal_add, Complex.ofReal_one,
    show H.shift p = p.val + H.coreOp p by rw [shift_eq,coreOp_apply,add_assoc],
    inner_add_left] at he
  linear_combination -he

theorem tail (n : ℕ) : (1 + H.gap * (n + H.width : ℕ)) * ‖H.hi (n + H.width) u‖ ≤
    (1 + e + ‖H.V‖) * ‖H.hi n u‖ := by
  let m := n + H.width
  have hv : H.hi m (H.V u) = H.hi m (H.V (H.hi n u)) := by
    rw [H.hi_eq n, map_sub, map_sub, H.hi_of_mem (H.band n _ (H.lo_mem _ _)), sub_zero]
  have he := H.R_high m (((1+e : ℝ) : ℂ) • u)
  rw [h.solve, map_sub, map_smul, hv] at he
  refine he.trans ((norm_sub_le _ _).trans ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [h.nonneg] :
    0 < 1 + e), add_mul (1+e)]
  exact add_le_add (mul_le_mul_of_nonneg_left (H.hi_anti (Nat.le_add_right _ _) u)
    (by linarith [h.nonneg])) ((H.hi_le _ _).trans (H.V.le_opNorm _))

end State

omit [CompleteSpace E] in
private theorem scale (n : ℕ) :
    1 + (n : ℝ) ≤ (1 + H.gap⁻¹) * (1 + H.gap * n) := by
  have hg := H.gap_pos
  rw [add_mul, mul_add H.gap⁻¹, ← mul_assoc, inv_mul_cancel₀ hg.ne']
  nlinarith [inv_pos.mpr hg]

/-- For fixed k the constant is independent of the chosen normalized
eigenfunction and of n. Its dependence on the lattice is allowed. -/
theorem tails (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {e : ℝ} {u : E}, H.State e u → ∀ n : ℕ,
    (1 + (n:ℝ)) ^ k * ‖H.hi n u‖ ≤ C * (1 + e)^k := by
  induction k with
  | zero =>
    refine ⟨1,zero_lt_one,fun {e u} h n => ?_⟩
    simpa [h.norm] using H.hi_le n u
  | succ k ih =>
    obtain ⟨C,hC,hb⟩ := ih
    have hg := H.gap_pos
    let B := (1 + (H.width:ℝ))^k * (1 + H.gap⁻¹) * (1 + ‖H.V‖) * C
    let A := (1 + (H.width:ℝ))^(k+1)
    have hA : 0 < A := by unfold A; positivity
    have hB : 0 < B := by unfold B; positivity
    refine ⟨A+B,add_pos hA hB,fun {e u} h n => ?_⟩
    have he := h.nonneg
    by_cases hn : H.width ≤ n
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
      let t := m + H.width
      have ht : (1 + (t:ℝ))^k ≤ (1 + (H.width:ℝ))^k * (1 + (m:ℝ))^k := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        simp only [t,Nat.cast_add]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) H.width) (Nat.cast_nonneg (α := ℝ) m)]
      have hx : 1 + e + ‖H.V‖ ≤ (1 + ‖H.V‖) * (1 + e) := by
        nlinarith [mul_nonneg he (norm_nonneg H.V)]
      calc
        _ = (1 + (t:ℝ))^k * ((1 + (t:ℝ)) * ‖H.hi t u‖) := by rw [pow_succ,mul_assoc]
        _ ≤ ((1 + (H.width:ℝ))^k * (1 + (m:ℝ))^k) *
            ((1 + H.gap⁻¹) * ((1 + H.gap * t) * ‖H.hi t u‖)) := by
          rw [← mul_assoc (1 + H.gap⁻¹)]
          exact mul_le_mul ht (mul_le_mul_of_nonneg_right (H.scale t) (norm_nonneg _))
            (by positivity) (by positivity)
        _ ≤ ((1 + (H.width:ℝ))^k * (1 + (m:ℝ))^k) *
            ((1 + H.gap⁻¹) * (((1 + ‖H.V‖) * (1 + e)) * ‖H.hi m u‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((h.tail m).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) (by positivity))
            (by positivity)
        _ = (1 + (H.width:ℝ))^k * (1 + H.gap⁻¹) * (1 + ‖H.V‖) * (1 + e) *
            ((1 + (m:ℝ))^k * ‖H.hi m u‖) := by ring
        _ ≤ (1 + (H.width:ℝ))^k * (1 + H.gap⁻¹) * (1 + ‖H.V‖) * (1 + e) *
            (C * (1 + e)^k) := mul_le_mul_of_nonneg_left (hb h m) (by positivity)
        _ = B * (1 + e)^(k+1) := by unfold B; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (by positivity)
    · have hs : (n:ℝ) ≤ H.width := Nat.cast_le.mpr (le_of_not_ge hn)
      calc
        _ ≤ (1 + (n:ℝ))^(k+1) := mul_le_of_le_one_right (by positivity)
          ((H.hi_le n u).trans_eq h.norm)
        _ ≤ A := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := le_trans (le_add_of_nonneg_right hB.le)
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))

end KS.Graded
