import KSRefinement.PhysicalCorrelations

/-!
# Connected correlations in §1.3

A pair of finite lists covers the two-loop example as well as
products of loops with possible repetitions or shared links.
-/
noncomputable section
namespace KS
open Wilson Filter Topology
open scoped Classical
variable {N : ℕ} [NeZero N]

namespace PhysicalParameters
variable (p : PhysicalParameters N)

/-- The covariance uses a single initial spatial configuration for
the joint observable, including when the flow times differ. -/
def covariance (γ η : List Rectangle) (n : ℕ) :=
  p.model.correlation (γ ++ η) n - p.model.correlation γ n * p.model.correlation η n

def covarianceLimit (γ η : List Rectangle) :=
  p.limitValue (γ ++ η) - p.limitValue γ * p.limitValue η

theorem covariance_refinement (γ η : List Rectangle) :
    RefinementBound (p.covariance γ η) p.L p.a₀ := by
  obtain ⟨_,_,hγ⟩ := p.correlation_estimate γ
  obtain ⟨_,_,hη⟩ := p.correlation_estimate η
  obtain ⟨_,_,h⟩ := p.correlation_estimate (γ ++ η)
  exact (connected (p.model.correlation_unit γ) (p.model.correlation_unit η)
    hγ hη h).refinement p.length_pos p.spacing_pos p.grid

theorem tendsto_covariance (γ η : List Rectangle) :
    Tendsto (p.covariance γ η) atTop (𝓝 (p.covarianceLimit γ η)) :=
  (p.tendsto_correlation (γ ++ η)).sub
    ((p.tendsto_correlation γ).mul (p.tendsto_correlation η))

theorem covariance_error (γ η : List Rectangle) (n : ℕ) :
    |p.covariance γ η n - p.covarianceLimit γ η| ≤
      |p.model.correlation (γ ++ η) n - p.limitValue (γ ++ η)| +
      |p.model.correlation γ n - p.limitValue γ| +
      |p.model.correlation η n - p.limitValue η| :=
  connected_gap _ _ _ _ _ _ (p.model.correlation_unit η n) (p.limit_unit γ)

theorem connected_refinement (r s : Rectangle) :
    RefinementBound (fun n => p.model.correlation [r,s] n -
      p.model.correlation [r] n * p.model.correlation [s] n) p.L p.a₀ :=
  p.covariance_refinement [r] [s]

end PhysicalParameters
end KS
