import KSRefinement.HardJet

/-!
# Uniform derivatives of the constrained solution on the full cutoff chart
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Grid Block Decay Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {k N T m : ℕ} [NeZero N] [NeZero T]
  {U : SpaceTime N T} {y : Source N T k → ℝ} (Q : ShellChart A k)

def domainRadius := 2*Q.d.inverse*Q.P.u

theorem domainRadius_pos : 0 < Q.domainRadius :=
  mul_pos (mul_pos zero_lt_two Q.d.inverse_pos) Q.P.cutoff

def Inside (m : ℕ) (U : SpaceTime N T) (y : Source N T k → ℝ) :=
  ‖y-Q.center m U‖ < Q.domainRadius

def solution (U : SpaceTime N T) := hardSolve N T k (coarseField (readB U)) Q.d.r

theorem input_inside (h : Q.near U) (m : ℕ) (w : Source N T k → ℝ) :
    Q.Inside m U (Q.input m U w) :=
  Q.P.top.eval_size (Q.center_control h m) (trimBox_strict Q.P.cutoff w)

theorem inside_nhds (hy : Q.Inside m U y) : ∀ᶠ z in 𝓝 y, Q.Inside m U z :=
  (continuous_id.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds hy)

omit [NeZero N] [NeZero T] in
theorem field_regular (hu : Q.near U) : Axial.Regular Q.R.σ (coarseField (readB U)) := by
  rw [readB,coarseField,(Torus.chart N T).pack_read]
  exact (Q.regular hu).weaken Q.P.top.regular

theorem solution_cap (hu : Q.near U) (hy : Q.Inside m U y) :
    ‖Q.solution U y‖ ≤ Q.P.cap :=
  Q.P.limit (Q.center_control hu m) le_rfl (le_of_lt hy)

theorem solution_small (hu : Q.near U) (hy : Q.Inside m U y) :
    ‖Q.solution U y‖ ≤ Q.R.d :=
  (Q.solution_cap hu hy).trans (Q.P.cap_inside.le.trans (min_le_left ..))

theorem solution_smooth (hu : Q.near U) (hy : Q.Inside m U y) (n : ℕ) :
    ContDiffAt ℝ n (Q.solution U) y :=
  (Q.P.top.derivative (by linarith : 2*(Q.P.σ^2/2) ≤ Q.P.σ^2)
    (Q.retained hu) (Q.center_control hu m) hy).2 n

theorem solution_jacobian (hu : Q.near U) (hy : Q.Inside m U y) :
    jacobian (Q.solution U) =ᶠ[𝓝 y]
      Radii.tangentMap N T k (coarseField (readB U)) ∘ Q.solution U := by
  filter_upwards [Q.inside_nhds hy] with z hz
  exact jacobian_derivative (Q.P.top.derivative (by linarith : 2*(Q.P.σ^2/2) ≤ Q.P.σ^2)
    (Q.retained hu) (Q.center_control hu m) hz).1

theorem solution_bound (hR : Q.R.Adequate) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ y, Q.Inside m U y → AtBound n (Q.solution U) y C := by
  obtain ⟨V,hV⟩ := cell_profile k
  obtain ⟨a,ha⟩ := hR.tangent n
  refine ⟨a.implicitCost V Q.R.d n,a.implicit_nonneg _ _ Q.R.valid.size.box.pos.le,?_⟩
  intro N T _ _ m U hu y hy
  have hb := Q.field_regular hu
  have hz := Q.solution_small hu hy
  have hh := ha N T _ hb (Q.R.valid.chart N T _ hb) _ hz
  exact hh.implicit_bound (hV N T).1 (Q.solution_smooth hu hy n) hz
    (Q.solution_jacobian hu hy)

theorem solution_jet (hR : Q.R.Adequate) (n : ℕ) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ y, Q.Inside m U y →
        MatrixJet n (finePos N T k) (finePos N T k) a (jacobian (Q.solution U)) y := by
  obtain ⟨C,_,hc⟩ := Q.solution_bound hR n
  obtain ⟨a,ha⟩ := hR.tangent n
  refine ⟨a.comp n C,?_⟩
  intro N T _ _ m U hu y hy
  have hb := Q.field_regular hu
  have hh := ha N T _ hb (Q.R.valid.chart N T _ hb) _ (Q.solution_small hu hy)
  exact (hh.comp (hc N T m U hu y hy)).congr (Q.solution_jacobian hu hy)

theorem normal_jet (hR : Q.R.Adequate) (n : ℕ) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ y, Q.Inside m U y →
        MatrixJet n (finePos N T k) (finePos N T k) a
          (Radii.normalMap N T k (coarseField (readB U)) ∘ Q.solution U) y := by
  obtain ⟨C,_,hc⟩ := Q.solution_bound hR n
  obtain ⟨a,ha⟩ := hR.normal n
  refine ⟨a.comp n C,?_⟩
  intro N T _ _ m U hu y hy
  have hb := Q.field_regular hu
  have hh := ha N T _ hb (Q.R.valid.chart N T _ hb) _ (Q.solution_small hu hy)
  exact hh.comp (hc N T m U hu y hy)

end KS.Tile.ShellChart
