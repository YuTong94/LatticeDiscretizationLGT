import KSRefinement.FiberExpansion
import KSRefinement.ChartTrace

/-!
# Physical trace criterion using the concrete trial integrals

The common cutoff condition for every group length follows from the
mesh limit. The exact pushforward identity follows from the block maps.
-/
noncomputable section
namespace KS
open Tile Trial Block Filter Topology
set_option synthInstance.maxSize 1024

namespace Tile

theorem width_zero (N : ℕ) [NeZero N] (b : ℝ) :
    Tendsto (fun i => width N i b) atTop (𝓝 0) := by
  have hu := (cutoff_small b).comp (Real.tendsto_exp_atTop.comp (level_top N))
  simpa only [Function.comp_def,mesh,width] using hu

theorem width_radius (N : ℕ) [NeZero N] (k : ℕ) (R : ∀ s, Flat.Radii s) (b : ℝ) :
    ∀ᶠ i in atTop, ∀ s ∈ Set.Iic k, 2*width N i b ≤ (R s).σ^2 := by
  rw [eventually_all_finite (Set.finite_Iic k)]
  intro s _
  have h : Tendsto (fun i => 2*width N i b) atTop (𝓝 0) := by
    simpa only [mul_zero] using (width_zero N b).const_mul (2 : ℝ)
  exact h.eventually (ge_mem_nhds (sq_pos_of_pos (R s).valid.size.curvature))

end Tile

namespace PhysicalParameters
variable {N T : ℕ} [NeZero N] [NeZero T] (p : PhysicalParameters N)
  {S : Schedule} {F : Interaction S} {c b B q K D : ℝ} {γ : List Wilson.Rectangle}

theorem fiber_trace {i₀ : ℕ} {C δ z A V H : ℝ}
    (R : ∀ s, Flat.Radii s) (hf : F.Regular)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hz : 0 < z) (hA : 0 ≤ A) (hV : 0 ≤ V) (hH : 0 ≤ H)
    (seed : ∀ n ≥ i₀, ∀ w, w = c ∨ w = b →
      Nonempty (SeedData p T n S.μ F.atRatio w C δ H))
    (first : ∀ i j, i₀ ≤ j → ∀ hij : j < i, i < j+S.k →
      Nonempty (FiberExpansion N T hij.le (R (i-j)) 0 S.μ (p.G*p.L) F.atRatio b c z A V H))
    (full : ∀ j ≥ i₀, ∀ m,
      Nonempty (FiberExpansion N T (Nat.le_add_right j S.k) (R (j+S.k-j))
        m S.μ (p.G*p.L) F.atRatio c c z A V H))
    (hw : p.model.Success T γ F (p.G*p.L) c b B q K D)
    (hc : 0 < c) (hb : c ≤ b) (hB : 0 ≤ B) (hq : 0 < q)
    (basis : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (basis n)).re) p.L p.a₀ := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((width_radius N S.k R b).and (width_radius N S.k R c))
  have hr := mul_pos p.coupling_pos p.length_pos
  refine p.chart_trace (F := F) (T := T)
    ⟨max i₀ n,C,δ,z,A,V,H,hC,hδ,hz,hA,hV,hH,?_,?_,?_⟩ hf hw hc hb hB hq basis
  · exact fun i hi => seed i ((le_max_left ..).trans hi)
  · intro i j hj hij hi
    obtain ⟨hj',hj''⟩ := max_le_iff.mp hj
    have hm : i-j ∈ Set.Iic S.k := show i-j ≤ S.k by omega
    exact ⟨(first i j hj' hij hi).some.step S.positive hr
      ((hn i (hj''.trans hij.le)).1 _ hm) ((hn j hj'').2 _ hm)⟩
  intro j hj m
  obtain ⟨hj',hj''⟩ := max_le_iff.mp hj
  have hm : j+S.k-j ∈ Set.Iic S.k := show j+S.k-j ≤ S.k by omega
  exact ⟨(full j hj' m).some.step S.positive hr
    ((hn _ (hj''.trans (Nat.le_add_right j S.k))).2 _ hm) ((hn j hj'').2 _ hm)⟩

end PhysicalParameters
end KS
