import KSRefinement.ShellReconstruction

/-!
# First derivative decay of inherited densities in Gaussian coordinates
-/
noncomputable section
namespace KS.Tile.ShellChart
open Axial Grid Trial Block Wilson Cube Flat Decay Real
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {k N T : ℕ} [NeZero N] [NeZero T]
  {U : SpaceTime N T} (Q : ShellChart A k)

theorem inherited_eq (h : Q.near U) (m j : ℕ) (a : Point (N*2^k) (T*2^k)) :
    Q.term m U j (.inr (.inr a)) =
      clippedRoot N T k S.μ 1 (loopJet (A.atRatio m) (j+1)) (coarseField (readB U)) a ∘
        Q.free m U := by
  funext w
  have hh := (Q.cap_bound h m w).trans_lt (Q.P.cap_inside.trans_le (min_le_right ..))
  rw [Function.comp_apply,clippedRoot,clipped_inside _ hh]
  rfl

theorem inherited_first (hA : A.Regular) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m j : ℕ, ∀ U : SpaceTime N T,
      Q.near U → ∀ a i w,
        |Shell.partialD i (Q.term m U j (.inr (.inr a))) w| ≤ C *
          exp (-(min Q.rate (S.μ/2))*dist (finePos N T k i) (rootPos N T k a)) := by
  obtain ⟨C,hc,h⟩ := clippedRoot_first S A hA
  obtain ⟨D,hd,hd'⟩ := Q.uniform_free
  refine ⟨C*D,mul_nonneg hc hd.le,?_⟩
  intro N T _ _ m j U hu a i w
  have ha := h N T k (coarseField (readB U)) m j a
  rw [Q.inherited_eq hu]
  exact first_chain (ha.1.differentiable (by simp) _)
    ((Q.free_smooth hu m 1).differentiable (by simp) w)
    (hd' N T m U hu w).2 hc Q.rate_pos.le (half_pos S.positive).le (fun b => ha.2 b _) i

end KS.Tile.ShellChart
