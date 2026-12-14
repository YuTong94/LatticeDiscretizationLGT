import KSRefinement.SlabParametrix

/-!
# The microscopic test from transport and rooted Taylor coefficients

The output constants are independent of both the number of links and
the temporal subdivision at the current refinement depth.
-/
noncomputable section
namespace KS.Tile
open Real Trial Block Trial.Segment Microscopic

variable {N T i : ℕ} [NeZero N] [NeZero T] {p : PhysicalParameters N}
  {v : ℕ → Jets} {μ C γ D B c : ℝ}

/-- At a fixed spacing and cutoff the input data consist of the slab
coefficients, the profiles of the two survival losses, and rooted
segments identifying the Taylor coefficients of the energies. -/
structure SeedData (p : PhysicalParameters N) (T i : ℕ) [NeZero T]
    (μ : ℝ) (v : ℕ → Jets) (c C γ D : ℝ) where
  P : Microscopic.Coefficients (N*2^i)
  constant : Grid.Point (N*2^i) (T*2^i) → ℕ → ℝ
  profile : OnChart (support (N*2^i) (T*2^i) (width N i c))
    (p.a₀/2^i) p.G (p.aspect T) C γ ((p.model.lattice T).laws i).kernel
    (P.kernel (p.G*p.L / exp (level N i)) (p.aspect T))
  rooted : ∀ U ∈ support (N*2^i) (T*2^i) (width N i c),
    Localized μ (p.G*p.L / exp (level N i)) D (v 0) U (P.total U) constant

def startCost (p : PhysicalParameters N) (T : ℕ) (C γ D B : ℝ) :=
  seedCost p T C γ + fee N T (p.G*p.L) (6 * loopCost D B)

theorem startCost_nonneg (p : PhysicalParameters N) (T : ℕ) [NeZero T]
    (hc : 0 ≤ C) (hγ : 0 < γ) (hd : 0 ≤ D) (hb : 0 ≤ B) :
    0 ≤ startCost p T C γ D B :=
  add_nonneg (seedCost_nonneg p T hc hγ) (fee_nonneg N T
    (mul_pos p.coupling_pos p.length_pos) (mul_nonneg (by norm_num) (loopCost_nonneg hd hb)))

theorem SeedData.initial (h : SeedData p T i μ v c C γ D)
    (hm : 0 < μ) (hc : 0 ≤ C) (hγ : 0 < γ) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (hv : JetBound (v 0) B) (hu : p.G*p.L / exp (level N i) ≤ 1) :
    Tile.initial p.model T i μ (p.G*p.L) v c (startCost p T C γ D B) := by
  let t := p.G*p.L / exp (level N i)
  have ht : 0 < t := div_pos (mul_pos p.coupling_pos p.length_pos) (exp_pos _)
  let a := ((T*2^i:ℕ):ℝ) * log (prefactor (N*2^i) t (p.aspect T)) -
    ∑ z, seriesValue t (h.constant z)
  refine initial_of_parametrix p hm hc hγ _ h.profile (a := a) fun U hU => ?_
  have he := (h.rooted U hU).action_error hm ht hu hd hb hv
  rw [volume_fee] at he
  refine le_trans (le_of_eq ?_) he
  rw [h.P.log_total ht (p.aspect_pos T),logDensity]
  unfold a t
  rw [← abs_neg (seriesValue _ _ - _ - _)]
  congr 1
  ring

end KS.Tile
