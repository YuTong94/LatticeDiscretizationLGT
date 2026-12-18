import KSRefinement.HeatComposition

/-!
# Spatial refinement of equal-time thermal Wilson loops

Entry point for §§1 and 10. A Model fixes the physical parameters, regular
energy eigenbasis and heat kernels at each spacing. The auxiliary integer T
is chosen only when forming the Euclidean laws. The spectral observable and
its limit do not use T. The multiscale comparison still requires Construction.
-/

noncomputable section
namespace KS
open Wilson MeasureTheory Real Filter Topology

/-- The period, inverse temperature and dimensionful coupling are fixed
before any lattice level or Euclidean subdivision is chosen. -/
structure Model (N : ℕ) [NeZero N] where
  L : ℝ
  a₀ : ℝ
  β : ℝ
  G : ℝ
  length_pos : 0 < L
  spacing_pos : 0 < a₀
  beta_pos : 0 < β
  coupling_pos : 0 < G
  grid : L / a₀ = (N : ℝ)
  spectrum : ∀ n : ℕ, Hamiltonian.Spectrum (N * 2^n) G (a₀ / 2^n)
  heat : ∀ n : ℕ, Hamiltonian.Heat (N * 2^n) G (a₀ / 2^n)

namespace Model
variable {N : ℕ} [NeZero N] (M : Model N)

/-- The solved Wilson equation fixes the observable independently of T. -/
def flow (n : ℕ) : Flow (N * 2^n) :=
  (Energy.exists_continuous_flow (N * 2^n)
    (show 0 < M.a₀ / 2^n from div_pos M.spacing_pos (by positivity))).choose

def insertion (γ : List Rectangle) (n : ℕ) :=
  observable (M.flow n) (γ.map (Rectangle.onMesh N n))

/-- The correlation is a normalized sum over the full physical energy basis. -/
def correlation (γ : List Rectangle) (n : ℕ) :=
  (M.spectrum n).data.gibbs M.β (M.insertion γ n)

def lattice (T : ℕ) [NeZero T] : Lattice N T :=
  Lattice.ofLaws M.spacing_pos (fun n => (M.heat n).law (T * 2^n) M.beta_pos)

theorem flow_eq (T : ℕ) [NeZero T] (n : ℕ) : (M.lattice T).flow n = M.flow n := rfl

theorem insertion_gauge (γ : List Rectangle) (n : ℕ) (g : Gauge (N * 2^n))
    (U : Config (N * 2^n)) :
    M.insertion γ n (gauge g U) = M.insertion γ n U :=
  (M.lattice 1).gauge_invariant γ n g U

variable (T : ℕ) [NeZero T]

theorem diagonal (n : ℕ) :
    (M.spectrum n).data.Diagonal M.β ((M.lattice T).laws n) :=
  ((M.heat n).factorization (M.spectrum n) (T * 2^n) M.beta_pos).heatDiagonal.diagonal

/-- The denominator converges to the strictly positive Euclidean partition function. -/
theorem partition (n : ℕ) :
    HasSum ((M.spectrum n).data.weight M.β)
      (slabPartition (T * 2^n) ((M.lattice T).laws n).kernel).toReal ∧
    0 < ∑' i, (M.spectrum n).data.weight M.β i :=
  ⟨(M.diagonal T n).partition, (M.diagonal T n).partition_pos⟩

/-- Exact Euclidean representation at every spacing and every positive time count. -/
theorem euclidean (γ : List Rectangle) (n : ℕ) :
    M.correlation γ n = ∫ u, M.insertion γ n (slice u) ∂((M.lattice T).laws n).μ :=
  (M.diagonal T n).gibbs_eq (measurable_observable _ ((M.lattice T).measurable n) _)
    (abs_observable_le_one _ _)

/-- Changing the number of Euclidean slices leaves the time-zero law unchanged. -/
theorem subdivision (T' : ℕ) [NeZero T'] (n : ℕ) :
    ((M.lattice T).laws n).μ.map slice = ((M.lattice T').laws n).μ.map slice := by
  have he (t : ℕ) [NeZero t] : ((M.lattice t).laws n).μ.map slice =
      (ENNReal.ofReal (∑' i, (M.spectrum n).data.weight M.β i))⁻¹ •
        Measure.sum ((M.spectrum n).data.component M.β) := by
    have h := M.diagonal t n
    rw [SlabLaw.normalize, Measure.map_smul, h.partition.tsum_eq, ENNReal.ofReal_toReal
      (slabPartition_lt_top _ _ ((M.lattice t).laws n).continuous).ne, h]
    exact (measurable_slice _ _).aemeasurable
  exact (he T).trans (he T').symm

/-- Equation (P), the bound relative to the limit, and summability, conditional
on the analytic construction for one aligned hierarchy of exact slabs. -/
theorem spatial_refinement (γ : List Rectangle) (W : Construction (M.lattice T) γ) :
    RefinementBound (M.correlation γ) M.L M.a₀ := by
  obtain ⟨_,h⟩ := thermal_convergence (M.lattice T) γ (fun n => (M.spectrum n).data)
    (M.diagonal T) W.estimates
  exact h.refinement M.length_pos M.spacing_pos M.grid

theorem connected_refinement (r s : Rectangle)
    (hr : Construction (M.lattice T) [r]) (hs : Construction (M.lattice T) [s])
    (hp : Construction (M.lattice T) [r,s]) :
    RefinementBound (fun n => M.correlation [r,s] n -
      M.correlation [r] n * M.correlation [s] n) M.L M.a₀ :=
  transfer_connected (D := M.lattice T) (S := fun n => (M.spectrum n).data)
    M.length_pos M.grid (fun n => (M.heat n).transfer _ M.beta_pos (M.spectrum n)) r s hr hs hp

end Model
end KS
