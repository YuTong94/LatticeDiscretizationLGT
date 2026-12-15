import KSRefinement.DirectionalReach

/-!
# Volume-independent bounds for each derivative slot of a rooted action

The exponent is independent of the derivative order. The prefactor
may depend on the order but is independent of grouping and periods.
-/
noncomputable section
namespace KS.Flat
open Smooth Axial Cover Block Finset Real Trial Grid Filter Topology
open scoped Classical

variable {N T k : ℕ} [NeZero N] [NeZero T] {n : ℕ} {μ : ℝ}

def clippedRoot (N T k : ℕ) [NeZero N] [NeZero T] (μ t : ℝ) (v : Jets) (B : Links)
    (z : Point (N*2^k) (T*2^k)) (x : Source N T k → ℝ) :=
  scaledRoot μ t v (site z) (clipped N T k B x)

theorem root_decay (hm : 0 < μ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T k, ∀ [NeZero N] [NeZero T], ∀ B : Links,
      ∀ {D : ℝ} {v : Jets}, (∀ d, ‖v d‖ ≤ D) → ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ z, ContDiff ℝ n (clippedRoot N T k μ t v B z) ∧
      ∀ x m, ∀ a : Fin n, ∀ i, m a = unit i →
        ‖iteratedFDeriv ℝ n (clippedRoot N T k μ t v B z) x m‖ ≤
          D*C*exp (-(μ/2) * dist (finePos N T k i) (rootPos N T k z)) *
            ∏ j, ‖m j‖ := by
  obtain ⟨A,ha,hu⟩ := controlled n
  obtain ⟨_,_,hf⟩ := root_derivatives hm n (zero_le_one.trans ha)
  obtain ⟨C,hc,hg⟩ := root_derivatives (half_pos hm) n (zero_le_one.trans ha)
  refine ⟨C * exp (μ/2),by positivity,?_⟩
  intro N T k _ _ B D v hv t ht z
  have hd := (hf (hu N T k B) hv ht (site z)).smooth
  refine ⟨hd,?_⟩
  intro x m a i hi
  let R := dist (finePos N T k i) (rootPos N T k z)
  obtain ⟨w,hw,he⟩ := root_tail hm R hv
  have hg' := hg (hu N T k B) hw ht (site z)
  have hh : ∀ y, clippedRoot N T k μ t v B z (eraseDir i y) -
      clippedRoot N T k (μ/2) t w B z (eraseDir i y) =
      clippedRoot N T k μ t v B z y - clippedRoot N T k (μ/2) t w B z y :=
    fun y => he t (site z) _ _ (erase_reach B i y z)
  rw [iterated_slot_eq (f := clippedRoot N T k μ t v B z)
    (g := clippedRoot N T k (μ/2) t w B z) hd hg'.smooth i hh x m a hi]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((hg'.estimate n le_rfl x).trans_eq ?_) (by positivity))
  dsimp only [R]
  ring

theorem root_growth (k : ℕ) (hm : 0 < μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N T : ℕ, ∀ [NeZero N] [NeZero T], GrowthAt (rootPos N T k) μ C := by
  have hs : 0 < (2:ℕ)^k := by positivity
  obtain ⟨C,hc,h⟩ := growth_of_tag (Residue (2^k)) hm
  refine ⟨C,hc,?_⟩
  intro N T _ _
  apply h N T _ _ (fun z => (as_residue hs (site z)).choose)
  intro i j he
  obtain ⟨ha,hb⟩ := mark_injective he
  have ho := congrArg toSite hb
  rw [(as_residue hs _).choose_spec,(as_residue hs _).choose_spec] at ho
  have hx (x : Site) : project (N*2^k) (T*2^k) x =
      project _ _ ((2^k:ℕ) • cell (2^k) x) + project _ _ (Cover.offset (2^k) x) := by
    rw [← project_add, ← Cube.origin, Cube.origin_add]
  rw [← project_site i,← project_site j,hx,hx (site j),ho,
    Grid.same_scale (position_injective ha) (2^k)]

end KS.Flat
