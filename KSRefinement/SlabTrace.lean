import KSRefinement.PhysicalExistence
import KSRefinement.SlabSchedule

/-!
# Coupling the slab iteration to the Gibbs trace

There is no uniform bound on the preliminary arrays among the inputs of
this result. Their number is finite. The same interaction is used at all
ratios, including all grouped steps leading to the common grid.
-/

noncomputable section
namespace KS
open Filter Topology Real Wilson Block
open scoped InnerProductSpace

variable {N T : ℕ} [NeZero N] [NeZero T]

namespace PhysicalParameters
variable (p : PhysicalParameters N)

def aspect (T : ℕ) := p.β / (T * p.a₀)

theorem aspect_pos (T : ℕ) [NeZero T] : 0 < p.aspect T :=
  div_pos p.beta_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos _)) p.spacing_pos)

theorem width (T : ℕ) [NeZero T] (n : ℕ) :
    p.β / ((T * 2^n : ℕ) : ℝ) = p.aspect T * (p.a₀ / 2^n) := by
  have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have ha := p.spacing_pos
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,aspect]
  field_simp
  ring

theorem small_aspect {ρ : ℝ} (hr : 0 < ρ) :
    ∃ T : ℕ, 0 < T ∧ SlabTime.Short (p.aspect T) ∧ p.aspect T < ρ := by
  let r := min ρ (1/16)
  have h : 0 < r := lt_min hr (by norm_num)
  have h₀ := p.spacing_pos
  obtain ⟨T,hT⟩ := exists_nat_gt (p.β / (r*p.a₀))
  have ht := (div_pos p.beta_pos (mul_pos h h₀)).trans hT
  have hs : p.aspect T < r := by
    rw [aspect,div_lt_iff₀ (mul_pos ht h₀),mul_left_comm]
    exact (div_lt_iff₀ (mul_pos h h₀)).mp hT
  letI : NeZero T := ⟨(Nat.cast_pos.mp ht).ne'⟩
  exact ⟨T,Nat.cast_pos.mp ht,⟨p.aspect_pos T,hs.le.trans (min_le_right _ _)⟩,
    hs.trans_le (min_le_left _ _)⟩

def schedule (P : Parameters) (h : SlabTime.Short (p.aspect T)) (μ : ℝ)
    (hm : 0 < μ) (hg : μ < SlabTime.exponent (p.aspect T) / 2) : Schedule :=
  ⟨p.aspect T,P.k,μ,h,P.hk,hm,hg⟩

end PhysicalParameters

namespace Block.Interaction
variable {S : Schedule} (A : Interaction S) (h : A.Regular) {P : Parameters}

theorem scale_eq (hk : S.k = P.k) :
    (A.common.jets (A.common_bounds h)).s = (2:ℝ)^P.k := by
  change ((2^S.k : ℕ) : ℝ) = _
  rw [Nat.cast_pow,Nat.cast_ofNat,hk]

def coefficients (hk : S.k = P.k) : Coefficients P :=
  (A.common.pair (A.common_bounds h)).coefficients (A.scale_eq h hk)

end Block.Interaction

namespace PhysicalParameters
variable (p : PhysicalParameters N) (γ : List Rectangle)

/-- Local nonlinear input and the remaining positive-measure and
reconstruction requirements on the pair. -/
structure SlabComparison (T : ℕ) [NeZero T] where
  P : Parameters
  large : 2 ≤ P.A
  short : SlabTime.Short (p.aspect T)
  μ : ℝ
  positive : 0 < μ
  reserve : μ < SlabTime.exponent (p.aspect T) / 2
  A : Interaction (p.schedule P short μ positive reserve)
  local_bounds : A.Regular
  supply : ∀ᶠ n : ℕ in atTop, ∀ m ≥ n, ∀ i j,
    Grouped P.k n i → Grouped P.k i j →
    Scales (level N n) (level N i) (level N j) P.K P.T →
    Nonempty (CoupledPair (p.model.lattice T) γ (A.coefficients local_bounds (P := P) rfl)
      n m i j)

def assembled (D : p.SlabComparison γ T) : Construction (p.model.lattice T) γ where
  param := D.P
  large := D.large
  J := D.A.common.jets (D.A.common_bounds D.local_bounds)
  pair := D.A.common.pair (D.A.common_bounds D.local_bounds)
  ratio := D.A.scale_eq D.local_bounds rfl
  supply := D.supply

theorem slab_trace (D : p.SlabComparison γ T)
    (b : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (b n)).re) p.L p.a₀ :=
  p.trace_refinement T γ b (p.assembled γ D)

end PhysicalParameters
end KS
