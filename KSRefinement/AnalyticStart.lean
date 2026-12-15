import KSRefinement.OrbitStart
import KSRefinement.HeatProfile
import KSRefinement.Identification
import KSRefinement.SlabEnergy

/-!
# From a cutoff parametrix to the microscopic comparison

The analytic estimate concerns a single spatial slab. Only endpoint
pairs with all temporal plaquette costs small must be tested. The
additive constant in the log density is arbitrary on each grid.
-/
noncomputable section
namespace KS
open Wilson Energy Real MeasureTheory Function Filter Topology Finset
open Tile Trial Block Hamiltonian.Poly Microscopic
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T : ℕ} [NeZero N] [NeZero T] {G a c t r C A δ R H μ : ℝ}
  {p : PhysicalParameters N} {v : Jets}


namespace Microscopic

/-- A candidate at physical spacing a, with aspect u. -/
def SlabTest (G a u R C A δ r : ℝ) (P : SlabKernel N) : Prop :=
  ∀ U V : Config N, (∀ x i, Micro.localCost U V x i < R) →
    Nonempty (Approximation G a (a*u) V U (P U V) C A δ r)

theorem SlabTest.onChart {u d : ℝ} {P : SlabKernel N} (h : SlabTest G a u R C A δ r P)
    (K : Hamiltonian.Heat N G a)
    (hg : 0 < G) (ha : 0 < a) (hu : 0 < u) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hd : 0 < δ) (hw : 16*u^2 ≤ δ) (hτ : G*(a*u) ≤ 1) (hr : 2*(G*(a*u)) ≤ r)
    (hle : d ≤ R) :
    OnChart (support N T d) a G u (profileCost G C A δ) δ (K.kernel (a*u)) P := by
  let B := (family N hg a).some
  have ht := mul_pos ha hu
  rw [K.unique B.heat hg ht]
  intro U hU j
  let V := Wilson.gauge (U.2 j) (U.1 (j+1))
  have hq (x) (i) : Micro.localCost (U.1 j) V x i < R := by
    unfold V
    rw [← Micro.time_cost]
    exact lt_of_lt_of_le (hU _ _ _) hle
  obtain ⟨H⟩ := h _ _ hq
  change Profile _ _ _ _ _ (B.k (a*u) (U.1 j) V) _
  rw [B.symmetric ht]
  exact B.fifth_profile ha ht rfl hC hA hd hw hτ hr H

theorem physical_chart
    (P : ∀ i : ℕ, SlabKernel (N*2^i))
    (hR : 0 < R) (hC : 0 ≤ C) (hA : 0 ≤ A) (hd : 0 < δ) (hr : 0 < r)
    (hw : 16*(p.aspect T)^2 ≤ δ)
    (h : ∀ᶠ i in atTop, SlabTest p.G (p.a₀/2^i) (p.aspect T) R C A δ r (P i)) (c : ℝ) :
    ∀ᶠ i in atTop, OnChart (support (N*2^i) (T*2^i) (Tile.width N i c))
      (p.a₀/2^i) p.G (p.aspect T) (profileCost p.G C A δ) δ
      ((p.model.lattice T).laws i).kernel (P i) := by
  have hu := p.aspect_pos T
  obtain ⟨n,hn⟩ := small_coupling N (p.G*p.L) (show 0 < min 1 (r/2) / p.aspect T by positivity)
  filter_upwards [h,(width_zero N c).eventually (ge_mem_nhds hR),eventually_ge_atTop n]
    with i hi hi' hi''
  have ht := (le_div_iff₀ hu).mp (hn i hi'')
  rw [localCoupling,p.coupling_at,mul_assoc] at ht
  change OnChart _ _ _ _ _ _ ((p.model.heat i).kernel (p.β / ((T*2^i:ℕ):ℝ))) _
  rw [p.width,mul_comm (p.aspect T)]
  exact hi.onChart _ p.coupling_pos (div_pos p.spacing_pos (by positivity)) hu hC hA hd hw
    (le_min_iff.mp ht).1 (by linarith only [(le_min_iff.mp ht).2]) hi'

theorem Start.of_local (hm : 0 < μ) (P : ∀ i : ℕ, SlabKernel (N*2^i))
    (hR : 0 < R) (hC : 0 ≤ C) (hA : 0 ≤ A) (hd : 0 < δ) (hr : 0 < r)
    (hw : 16*(p.aspect T)^2 ≤ δ)
    (h : ∀ᶠ i in atTop, SlabTest p.G (p.a₀/2^i) (p.aspect T) R C A δ r (P i))
    (hjet : ∀ c : ℝ, 0 < c → ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ i in atTop, ∃ b : ℝ,
      ∀ U ∈ support (N*2^i) (T*2^i) (Tile.width N i c),
      |log (slabWeight (P i) U) - logDensity μ (p.G*p.L) i U v - b| ≤ Tile.residual N i H) :
    Start p T μ v := by
  intro c hc
  obtain ⟨H,hH,hj⟩ := hjet c hc
  have hP := profileCost_nonneg p.coupling_pos hC hA hd
  refine ⟨seedCost p T _ δ + H,add_nonneg (seedCost_nonneg p T hP hd) hH,?_⟩
  filter_upwards [physical_chart P hR hC hA hd hr hw h c,hj] with i hi hq
  obtain ⟨b,hb⟩ := hq
  exact initial_of_parametrix p hm hP hd (P i) hi hb

end Microscopic
end KS
