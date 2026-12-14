import KSRefinement.RegularDensity
import KSRefinement.TrialTrace

/-!
# Microscopic comparison on each prescribed cutoff

The parametrix contributes the analytic slab error. Expanding its negative
log weight in the stored initial coefficients is a separate calculation.
The two constants add before any normalization.
-/

noncomputable section
namespace KS.Tile
open MeasureTheory Real Trial Transport Block Microscopic

variable {N T i : ℕ} [NeZero N] [NeZero T]
  {μ c C γ B a : ℝ} {v : ℕ → Jets}

theorem residual_add (N i : ℕ) (A B : ℝ) :
    residual N i (A+B) = residual N i A + residual N i B := by
  unfold residual
  ring

theorem residual_eq (N i : ℕ) (A : ℝ) :
    residual N i (2*A) = A / exp (level N i)^2 := by
  rw [residual,show -2*level N i = -(level N i + level N i) by ring,exp_neg,exp_add]
  ring

variable (p : PhysicalParameters N)

theorem spacing (i : ℕ) : ↑(N * 2^i : ℕ) * (p.a₀ / 2^i) = p.L := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← p.grid]
  have := p.spacing_pos
  field_simp

theorem duration (T : ℕ) [NeZero T] (i : ℕ) :
    ↑(T * 2^i : ℕ) * p.aspect T * (p.a₀ / 2^i) = p.β := by
  have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have := p.spacing_pos
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,PhysicalParameters.aspect]
  field_simp
  ring

def seedCost (T : ℕ) (C γ : ℝ) :=
  2 * (initialConstant p.L p.β p.G (p.aspect T) C γ * p.L^2)

theorem seedCost_nonneg (T : ℕ) [NeZero T] (hC : 0 ≤ C) (hγ : 0 < γ) :
    0 ≤ seedCost p T C γ :=
  mul_nonneg (by norm_num) (mul_nonneg (initialConstant_nonneg p.beta_pos.le
    p.coupling_pos.le (p.aspect_pos T) hC hγ) (sq_nonneg _))

theorem seedCost_eq (T i : ℕ) :
    residual N i (seedCost p T C γ) =
      initialConstant p.L p.β p.G (p.aspect T) C γ * (p.a₀ / 2^i)^2 := by
  have hs : p.a₀ / 2^i = p.L / exp (level N i) := by
    rw [eq_div_iff (exp_pos _).ne',mul_comm,mesh]
    exact spacing p i
  rw [seedCost,residual_eq,hs,div_pow,mul_div_assoc]

theorem initial_of_parametrix (hm : 0 < μ) (hC : 0 ≤ C) (hγ : 0 < γ)
    (P : SlabKernel (N*2^i))
    (hh : OnChart (support (N*2^i) (T*2^i) (width N i c))
      (p.a₀ / 2^i) p.G (p.aspect T) C γ ((p.model.lattice T).laws i).kernel P)
    (ha : ∀ x ∈ support (N*2^i) (T*2^i) (width N i c),
      |log (slabWeight P x) - logDensity μ (p.G*p.L) i x (v 0) - a| ≤ residual N i B) :
    initial p.model T i μ (p.G*p.L) v c (seedCost p T C γ + B) := by
  let W := (p.model.lattice T).laws i
  have hs := support_measurable (N*2^i) (T*2^i) (width N i c)
  unfold initial
  rw [residual_add, seedCost_eq, ← zero_add
    (initialConstant p.L p.β p.G (p.aspect T) C γ * (p.a₀ / 2^i)^2 + residual N i B)]
  apply (W.zero_cost.restrict _ hs).trans
  apply (W.raw.restrict hs).regular (raw_density N T hm (p.G*p.L) i _ _) (a := a)
  intro x hx
  have := p.spacing_pos
  obtain ⟨hp,_,he⟩ := hh.log_bound (spacing p i) (duration p T i)
    (by positivity) p.coupling_pos (p.aspect_pos T) hC hγ x hx
  refine ⟨hp, le_trans ?_ (add_le_add he (ha x hx))⟩
  rw [show log (slabWeight W.kernel x) - logDensity μ (p.G*p.L) i x (v 0) - a =
    (log (slabWeight W.kernel x) - log (slabWeight P x)) +
    (log (slabWeight P x) - logDensity μ (p.G*p.L) i x (v 0) - a) by ring]
  exact abs_add_le _ _

end KS.Tile
