import KSRefinement.GlobalJet
import KSRefinement.HaarSensitivity

/-!
# All finite derivative orders of the inherited and Haar summands
-/
noncomputable section
namespace KS
open Smooth Flat Cube Trial Block Finset Metric Grid
open scoped Classical
set_option synthInstance.maxSize 1024

theorem Smooth.AtBound.of_compact {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {K : Set E}
    (hK : IsCompact K) (n : ℕ) (hf : ∀ x ∈ K, ContDiffAt ℝ n f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, AtBound n f x C := by
  let g (x : E) := ∑ j ∈ range (n+1), ‖iteratedFDeriv ℝ j f x‖
  have hc : ContinuousOn g K := by
    refine continuousOn_finset_sum _ fun j hj x hx => ?_
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    exact (((hf x hx).iteratedFDeriv_right (m := 0) (i := j)
      (by rw [zero_add]; exact_mod_cast hj')).continuousAt.norm).continuousWithinAt
  obtain ⟨D,hd⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨|D|,abs_nonneg _,fun x hx => ⟨abs_nonneg _,hf x hx,fun j hj => ?_⟩⟩
  have he : ‖iteratedFDeriv ℝ j f x‖ ≤ g x :=
    single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j f x‖) (fun _ _ => norm_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le hj))
  exact he.trans ((le_abs_self _).trans ((hd x hx).trans (le_abs_self _)))

theorem Flat.clippedRoot_bound (S : Schedule) (A : Interaction S) (hA : A.Regular) (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N T k, ∀ [NeZero N] [NeZero T], ∀ B : Axial.Links, ∀ m j : ℕ,
      ∀ z : Point (N*2^k) (T*2^k), ∀ x,
        AtBound n (clippedRoot N T k S.μ 1 (loopJet (A.atRatio m) (j+1)) B z) x D := by
  obtain ⟨_,ha,hu⟩ := controlled n
  obtain ⟨C,hc,h⟩ := root_derivatives S.positive n (zero_le_one.trans ha)
  obtain ⟨M,hm,hv⟩ := A.initial hA
  refine ⟨M*C,mul_nonneg hm.le hc,?_⟩
  intro N T k _ _ B m j z x
  have hj (e) := (loopJet_bound (A.atRatio m) (j+1) e).trans (hv m e)
  have hh := h (hu N T k B) hj (t := 1) (by simp) (site z)
  refine ⟨hh.amplitude,hh.smooth.contDiffAt,fun l hl => ?_⟩
  simpa only [one_pow,mul_one] using hh.estimate l hl x

namespace Tile.ShellChart
variable {S : Schedule} {A : Interaction S} {k : ℕ} (Q : ShellChart A k)

theorem inherited_bound (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m j : ℕ, ∀ U : SpaceTime N T,
      Q.near U → ∀ a w, AtBound n (Q.term m U j (.inr (.inr a))) w C := by
  obtain ⟨C,hc,h⟩ := clippedRoot_bound S A hA n
  obtain ⟨D,_,hd⟩ := Q.free_bound hA hR n
  refine ⟨AtBound.compCost n C D,AtBound.compCost_nonneg n hc D,?_⟩
  intro N T _ _ m j U hu a w
  rw [Q.inherited_eq hu]
  exact (h N T k _ m j a _).comp (hd N T m U hu w)

theorem haar_bound (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m j : ℕ, ∀ U : SpaceTime N T,
      Q.near U → ∀ a w, AtBound n (Q.term m U j (.inr (.inl a))) w C := by
  have hs (x : Color) (hx : x ∈ closedBall 0 Q.P.cap) : ContDiffAt ℝ n (logHaar Q.R.d) x :=
    Q.R.valid.size.box.log_smooth ((mem_closedBall_zero_iff.mp hx).trans_lt
      (Q.P.cap_inside.trans_le (min_le_left ..))) n
  obtain ⟨C,hc,h⟩ := AtBound.of_compact (isCompact_closedBall _ _) n hs
  obtain ⟨D,hd,he⟩ := Q.free_bound hA hR n
  have h0 := AtBound.compCost_nonneg n hc D
  refine ⟨AtBound.compCost n C D,h0,?_⟩
  intro N T _ _ m j U hu a w
  by_cases hj : j = 0
  · subst j
    rw [Q.haar_eq]
    have hx := (pick_le a _).trans (Q.cap_bound hu m w)
    have hh : AtBound n (pickColor a ∘ Q.free m U) w D :=
      AtBound.pi hd fun l => (he N T m U hu w).proj (a,l)
    exact (h _ (mem_closedBall_zero_iff.mpr hx)).comp (f := pickColor a ∘ Q.free m U) hh
  rw [Q.haar_zero m a hj]
  exact AtBound.const (by rw [norm_zero]; exact h0)

end Tile.ShellChart
end KS
