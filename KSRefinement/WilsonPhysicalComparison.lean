import KSRefinement.WilsonCutGap

/-!
# Comparison of physical Wilson trajectories on arbitrary aligned tori

The fine trajectory uses one fixed gauge for all observation times.
At each time the coarse path has a representative close to the
exact fine parallel transport along every coarse link.
-/
noncomputable section
namespace KS.SpatialFlow.Local
attribute [local irreducible] cutTime
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set Real
variable {K t u τ A : ℝ} {f g : Data N} {a : Vertex N}
variable {Y : ℝ → Data N} {M m : ℕ} [NeZero M] {z : Data M} {Z : ℝ → Data M}
variable {δ E : ℝ}
variable {b : ℝ} {V : ℝ → Config N} {W : ℝ → Config M}

def AlignedPaths (V : ℝ → Config N) (W : ℝ → Config M) (m : ℕ) (a b E : ℝ) : Prop :=
  ∃ (r : Wilson.Gauge N) (s : ℝ → Wilson.Gauge M), ∀ t ∈ Icc a b, ∀ x i,
    ‖(Wilson.gauge (s t) (W t) x i : Quat) -
        block M m (Wilson.gauge r (V t)) x i‖ ≤ mesh M * E

def amplified (K b δ : ℝ) := growth (late K) (cutTime K) b * startError K δ

omit [NeZero N] in
theorem successive_gauges (r s : Wilson.Gauge N) (U : Config N) :
    Wilson.gauge (s*r) U = Wilson.gauge s (Wilson.gauge r U) := by
  funext x i
  simp [Wilson.gauge,mul_assoc]

theorem compare_physical (h : PairData (stencil N) (stencil M) m f z A)
    (c : Controls K) (ha : A ≤ K) (hm : mesh M^(1/10:ℝ) * K^12001 ≤ 1)
    (ht : cutTime K < b) (hb : b ≤ K)
    (hv : Evolves V ((N:ℝ)^2) 0) (hf : V 0 = links f)
    (hw : Evolves W ((M:ℝ)^2) 0) (hz : W 0 = links z)
    (he : amplified K b (mesh M^(1/10:ℝ)) ≤ 1) :
    AlignedPaths V W m (cutTime K) b (late K * amplified K b (mesh M^(1/10:ℝ))) := by
  have k := c.scale
  obtain ⟨hm',hd⟩ := fine_enough k hm
  obtain ⟨Y,Z,hr,hg⟩ := compare_start h ha k c.comparison k.cut_short hd hv hf hw hz
  obtain ⟨⟨r,hy⟩,⟨s,hs⟩⟩ := hg _ (right_mem_Icc.mpr k.cut_pos.le)
  obtain ⟨r₀,hy₀⟩ := (hg _ ⟨(half_pos k.cut_pos).le,half_le_self k.cut_pos.le⟩).1
  have hc := hr.fine.cut_curvature c.geometry
  rw [hy₀,curv_norm_gauge] at hc
  have hw' := hr.cut_window c hm' hb (hv.fixed r) hy.symm
    (by rw [curv_norm_gauge]; exact hc) (hw.fixed s) hs.symm
  have hi := hr.cut_gap c hm'
  rw [hy,hs] at hi
  obtain ⟨g,hg'⟩ := hw'.stability ht hi hr.mesh_start he
  refine ⟨r,fun u => g u * s,fun t ht' x i => ?_⟩
  rw [successive_gauges]
  exact hg' _ ht' x i

end KS.SpatialFlow.Local
