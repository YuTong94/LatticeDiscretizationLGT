import KSRefinement.DensityJet

/-!
# Reduction of the shell derivative bounds to the diagonal logarithms
-/
noncomputable section
namespace KS
open Smooth Flat Decay Grid Trial Block Real
open scoped Classical
set_option synthInstance.maxSize 1024

namespace Flat.RootControlAt
variable {I Z : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace Z]
  {p : I → Z} {z : Z} {f : (I → ℝ) → ℝ} {n : ℕ} {a b : KernelCost}

theorem of_bound (h : ∀ x, AtBound (n+1) f x a.size)
    (hd : ∀ i x, |Shell.partialD i f x| ≤ a.weight (p i) z) :
    RootControlAt p z a.rate a.size a.size n f := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => (h x).smooth,?_,hd⟩
  intro l hl w x
  rw [← Real.norm_eq_abs]
  exact (h x).apply hl fun i => (unit_norm (w i)).le

theorem enlarge (h : RootControlAt p z a.rate a.size a.size n f)
    (hr : b.rate ≤ a.rate) (hs : a.size ≤ b.size) :
    RootControlAt p z b.rate b.size b.size n f :=
  ⟨h.smooth,fun l hl w x => (h.bounded l hl w x).trans hs,
    fun i x => (h.first i x).trans (KernelCost.weight_mono hr hs _ _)⟩

end Flat.RootControlAt

namespace Decay.KernelCost
variable {I Z : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace Z]
  {p : I → Z} {z : Z} {f : (I → ℝ) → ℝ} {n : ℕ} {a b : KernelCost}

theorem left (h : RootControlAt p z a.rate a.size a.size n f) (b : KernelCost) :
    RootControlAt p z (a.add b).rate (a.add b).size (a.add b).size n f :=
  h.enlarge (min_le_left ..) (le_add_of_nonneg_right b.nonneg)

theorem right (a : KernelCost) (h : RootControlAt p z b.rate b.size b.size n f) :
    RootControlAt p z (a.add b).rate (a.add b).size (a.add b).size n f :=
  h.enlarge (min_le_right ..) (le_add_of_nonneg_left a.nonneg)

end Decay.KernelCost

namespace Tile.ShellChart
variable {S : Schedule} {A : Interaction S} {k : ℕ} (Q : ShellChart A k)

theorem inherited_control (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m j : ℕ, ∀ U : SpaceTime N T,
      Q.near U → ∀ r, RootControlAt (finePos N T k) (rootPos N T k r) a.rate a.size a.size n
        (Q.term m U j (.inr (.inr r))) := by
  obtain ⟨C,hc,h⟩ := Q.inherited_first hA
  obtain ⟨D,hd,he⟩ := Q.inherited_bound hA hR (n+1)
  let a : KernelCost := ⟨_,max C D,lt_min Q.rate_pos (half_pos S.positive),by positivity⟩
  refine ⟨a,?_⟩
  intro N T _ _ m j U hu r
  refine RootControlAt.of_bound (a := a) (fun w =>
    (he N T m j U hu r w).mono (le_max_right ..)) fun i w => ?_
  exact (h N T m j U hu r i w).trans (mul_le_mul_of_nonneg_right
    (le_max_left ..) (exp_pos _).le)

theorem haar_control (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m j : ℕ, ∀ U : SpaceTime N T,
      Q.near U → ∀ r, RootControlAt (finePos N T k) (finePos N T k (r,0)) a.rate a.size a.size n
        (Q.term m U j (.inr (.inl r))) := by
  obtain ⟨C,hc,h⟩ := Q.haar_first
  obtain ⟨D,hd,he⟩ := Q.haar_bound hA hR (n+1)
  let a : KernelCost := ⟨_,max C D,Q.rate_pos,by positivity⟩
  refine ⟨a,?_⟩
  intro N T _ _ m j U hu r
  refine RootControlAt.of_bound (a := a) (fun w =>
    (he N T m j U hu r w).mono (le_max_right ..)) fun i w => ?_
  exact (h N T m j U hu r i w).trans (mul_le_mul_of_nonneg_right
    (le_max_left ..) (exp_pos _).le)

theorem uniform_of_diagonal (hA : A.Regular) (hR : Q.R.Adequate) (a : KernelCost)
    (h : ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m j : ℕ, ∀ U : SpaceTime N T,
      Q.near U → ∀ r, RootControlAt (finePos N T k) (finePos N T k r) a.rate a.size a.size 10
        (Q.term m U j (.inl r))) :
    ∃ s M : ℝ, 0 < s ∧ 0 ≤ M ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Axial.Regular s (lift U) → Q.bounded m U M := by
  obtain ⟨b,hb⟩ := Q.haar_control hA hR 10
  obtain ⟨c,hc⟩ := Q.inherited_control hA hR 10
  let d := a.add (b.add c)
  obtain ⟨s,M,hs,hm,hh⟩ := Q.uniform_of_roots hA d.pos d.nonneg d.nonneg
  refine ⟨min s (Q.P.σ/2),M,lt_min hs (half_pos Q.P.small),hm,?_⟩
  intro N T _ _ m U hu
  have hu' : Q.near U := hu.weaken (min_le_right ..)
  refine hh N T m U (hu.weaken (min_le_left ..)) ?_
  intro j _ r
  rcases r with r|r|r
  · exact KernelCost.left (h N T m j U hu' r) _
  · exact KernelCost.right a (KernelCost.left (hb N T m j U hu' r) c)
  exact KernelCost.right a (KernelCost.right b (hc N T m j U hu' r))

end Tile.ShellChart
end KS
