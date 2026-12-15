import KSRefinement.HessianJet
import KSRefinement.SolutionJet

/-!
# Uniform exponential jets of the constrained classical Hessian
-/
noncomputable section
namespace KS
open Smooth Flat Axial Grid Decay Filter Topology Block
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

namespace Tile.ShellChart
variable {S : Schedule} {A : Interaction S} {k N T m : ℕ} [NeZero N] [NeZero T]
  {U : SpaceTime N T} {y : Source N T k → ℝ} (Q : ShellChart A k)

def freeAction (_Q : ShellChart A k) (m : ℕ) (U : SpaceTime N T) : (Source N T k → ℝ) → ℝ :=
  freeEnergy A m 0 (coarseField (readB U))

theorem free_action_smooth (hA : A.Regular) (hu : Q.near U) (hy : Q.Inside m U y) (n : ℕ) :
    ContDiffAt ℝ n (Q.freeAction m U) (Q.solution U y) :=
  freeEnergy_smooth A hA m n (t := 0) (by norm_num) _ ((Q.solution_cap hu hy).trans_lt
    (Q.P.cap_inside.trans_le (min_le_right ..)))

theorem energy_hessian (hA : A.Regular) (hu : Q.near U) (hy : Q.Inside m U y) :
    hessian (Q.energy m U) =ᶠ[𝓝 y] fun z =>
      hessian (Q.freeAction m U ∘ Q.solution U) z +
        flatProjection (baseMatrix N T k (coarseField (readB U))) := by
  have hh := Q.R.valid.chart N T _ (Q.field_regular hu)
  filter_upwards [Q.inside_nhds hy] with z hz
  let L := baseMatrix N T k (coarseField (readB U))
  change hessian (fun v => (Q.freeAction m U ∘ Q.solution U) v + normalEnergy L v) z = _
  rw [hessian_add ((Q.free_action_smooth hA hu hz 2).comp _ (Q.solution_smooth hu hz 2))
    (normalEnergy_smooth _ 2).contDiffAt, normalEnergy_hessian,projection_symm,
    projection_square (L := L) hh.chart.right]

theorem energy_jet (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ y, Q.Inside m U y →
        MatrixJet n (finePos N T k) (finePos N T k) a (hessian (Q.energy m U)) y := by
  obtain ⟨V,hV⟩ := cell_profile k
  obtain ⟨D,_,hd⟩ := Q.solution_bound hR n
  obtain ⟨a,ha⟩ := Q.solution_jet hR (n+1)
  obtain ⟨b,hb⟩ := free_jet A hA k n
  let c := b.comp n D
  let d := ((a.product c V n).product a V n).add (a.contraction V n c.nonneg)
  refine ⟨d.add Q.R.sectionCost,?_⟩
  intro N T _ _ m U hu y hy
  have hg := hd N T m U hu y hy
  obtain ⟨hv,hH⟩ := hb N T (coarseField (readB U)) m (t := 0) (by norm_num) _
    ((Q.solution_cap hu hy).trans_lt (Q.P.cap_inside.trans_le (min_le_right ..)))
  have hp : MatrixJet n (finePos N T k) (finePos N T k) Q.R.sectionCost
      (fun _ => flatProjection (baseMatrix N T k (coarseField (readB U)))) y :=
    MatrixJet.const (Q.R.valid.chart N T _ (Q.field_regular hu)).bound.projection
  have h := hessian_pullback_jet (Q.free_action_smooth hA hu hy 2) (Q.solution_smooth hu hy 2)
    (ha N T m U hu y hy) (hH.comp hg) (hv.comp hg) (hV N T).1
  exact (h.add hp).congr (Q.energy_hessian hA hu hy)

end Tile.ShellChart
end KS
