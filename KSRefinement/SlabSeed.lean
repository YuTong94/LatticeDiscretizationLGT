import KSRefinement.SlabTestSeries

/-!
# The slab series in the sign convention of the rooted action

The normalization computed from Haar in the actual chart is discarded
once, after multiplying the cyclic sequence of kernels.
-/
noncomputable section
namespace KS.Microscopic.WKB
open Wilson Energy Real MeasureTheory Function Filter Topology Finset
open Tile Trial Block Hamiltonian.Poly Cube
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T : ℕ} [NeZero N] [NeZero T] {G a c t r D C b δ d H μ : ℝ}
  {p : PhysicalParameters N} {v : Jets}

namespace Fields

def energies (c : ℝ) (P : Config N → Fields N) : Coefficients N where
  E V W := (P V).action V c W
  u i V W := (P V).coeff V i c W

theorem log_series (P : Config N → Fields N) (hg : 0 < G) (ha : 0 < a) (d c : ℝ)
    (V W : Config N) :
    log (kernel d G a c P V W) =
      Collar.normLog N d (G*a) c - seriesValue (G*a) ((energies c P).energy V W) := by
  rw [kernel_log P ha,seriesValue_split (mul_pos hg ha)]
  simp only [value,series,terms,Coefficients.energy,energies,mul_neg,sum_neg_distrib]
  ring

theorem log_periodic (P : Config N → Fields N) (hg : 0 < G) (ha : 0 < a) (d c : ℝ)
    (U : SpaceTime N T) :
    log (slabWeight (kernel d G a c P) U) =
      T * Collar.normLog N d (G*a) c - seriesValue (G*a) ((energies c P).total U) := by
  have hpos (V W) : 0 < kernel d G a c P V W := exp_pos _
  rw [slabWeight,Real.log_prod _ _ (fun j _ => (hpos _ _).ne')]
  simp_rw [log_series P hg ha,seriesValue,Coefficients.total,mul_sum]
  rw [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_comm]

end Fields

def Mesh (N : ℕ) := ∀ i : ℕ, Config (N*2^i) → Fields (N*2^i)

def weights (p : PhysicalParameters N) (T : ℕ) (d : ℝ) (P : Mesh N) (i : ℕ) :=
  Fields.kernel d p.G (p.a₀/2^i) (p.aspect T) (P i)

def Identified (p : PhysicalParameters N) (T : ℕ) [NeZero T] (μ : ℝ) (v : Jets) (P : Mesh N) :=
  ∀ c : ℝ, 0 < c → ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in atTop,
    ∃ k : Grid.Point (N*2^i) (T*2^i) → ℕ → ℝ,
    ∀ U ∈ support (N*2^i) (T*2^i) (Tile.width N i c),
      Localized μ (p.G*p.L / exp (level N i)) D v U
        ((Fields.energies (p.aspect T) (P i)).total U) k

theorem Identified.log_error {P : Mesh N} (h : Identified p T μ v P) (hm : 0 < μ)
    (d : ℝ) (c : ℝ) (hc : 0 < c) : ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ i in atTop, ∃ b : ℝ,
    ∀ U ∈ support (N*2^i) (T*2^i) (Tile.width N i c),
      |log (slabWeight (weights p T d P i) U) - logDensity μ (p.G*p.L) i U v - b| ≤
        Tile.residual N i H := by
  obtain ⟨D,hd,he⟩ := h c hc
  obtain ⟨B,hb,hv⟩ := Trial.jet_bound v
  obtain ⟨m,hm'⟩ := small_coupling N (p.G*p.L) zero_lt_one
  have hr := mul_pos p.coupling_pos p.length_pos
  refine ⟨fee N T (p.G*p.L) (6*Segment.loopCost D B),fee_nonneg N T hr
    (mul_nonneg (by norm_num) (Segment.loopCost_nonneg hd hb)),?_⟩
  filter_upwards [he,eventually_ge_atTop m] with i hi hi'
  obtain ⟨k,hk⟩ := hi
  refine ⟨((T*2^i:ℕ):ℝ) * Collar.normLog (N*2^i) d (p.G*(p.a₀/2^i)) (p.aspect T) -
    ∑ z, seriesValue (p.G*p.L / exp (level N i)) (k z),fun U hu => ?_⟩
  have hh := (hk U hu).action_error hm (localCoupling_pos hr N i) (hm' i hi') hd hb hv
  rw [volume_fee] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [weights,Fields.log_periodic _ p.coupling_pos (div_pos p.spacing_pos (by positivity)),
    logDensity,← p.coupling_at,← abs_neg (seriesValue _ _ - _ - _)]
  congr 1
  ring

end KS.Microscopic.WKB
