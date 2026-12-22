import KSRefinement.RemainderJet

/-!
# The global shell perturbation from interaction regularity

The constants are fixed before either period, the incoming ratio, the
background, and the Gaussian coordinates. The cutoff is chosen once
for the grouping length. No lower bound on the period is required.
-/
noncomputable section
namespace KS.Tile
open Flat Axial Grid Block Trial Decay
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {k N T : ℕ} [NeZero N] [NeZero T]

namespace ShellChart
variable (Q : ShellChart A k)

theorem displacement_jacobian (m : ℕ) (U : SpaceTime N T) (w : Source N T k → ℝ) :
    jacobian (Q.displacement m U) w = jacobian (Q.input m U) w := by
  have he := funext (Q.displacement_eq m U)
  ext i j
  rw [he,jacobian,jacobian,fderiv_sub_const]

theorem global_morse_control (hA : A.Regular) (hR : Q.R.Adequate) {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ i w, PointControl n (finePos N T k) (finePos N T k i) a
        (fun y => morseLogEntry (Q.energy m U) (Q.center m U) (Q.displacement m U y) i) w := by
  obtain ⟨a,ha⟩ := Q.morse_control hA hR hn
  obtain ⟨C,hc,hJ⟩ := Q.uniform_input
  obtain ⟨D,_,h⟩ := Q.displacement_bound hA hR n
  let b : KernelCost := ⟨Q.rate,C,Q.rate_pos,hc.le⟩
  refine ⟨PointControl.chainCost a b n D,?_⟩
  intro N T _ _ m U hu i w
  have he := ha N T m U hu _ (Q.displacement_inner hu m w) i
  exact he.comp (b := b) (h N T m U hu w)
    (by rw [Q.displacement_jacobian]; exact (hJ N T m U hu w).2) hn

theorem diagonal_control (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m j : ℕ, ∀ U : SpaceTime N T,
      Q.near U → ∀ r, RootControlAt (finePos N T k) (finePos N T k r) a.rate a.size a.size n
        (Q.term m U j (.inl r)) := by
  have hn : 1 ≤ n+1 := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨a,ha⟩ := Q.global_morse_control hA hR hn
  obtain ⟨b,hb⟩ := Q.correction_control hA hR hn
  refine ⟨a.add b,?_⟩
  intro N T _ _ m j U hu i
  refine PointControl.global (a := a.add b) fun w => ?_
  by_cases hj : j = 0
  · subst j
    have he : Q.term m U 0 (.inl i) = fun y =>
        morseLogEntry (Q.energy m U) (Q.center m U) (Q.displacement m U y) i +
          correctionEntry k (readB U) (Q.free m U y) i := by
      funext y
      rw [Q.displacement_eq]
      rfl
    rw [he]
    exact (ha N T m U hu i w).add (hb N T m U hu i w) hn
  have he : Q.term m U j (.inl i) = fun _ => 0 := by
    funext y
    simp only [term,Radii.globalTerm,Function.comp_apply,Radii.localTerm,Sum.elim_inl,ite_eq_right hj]
  rw [he]
  exact PointControl.zero

theorem uniform_perturbation (hA : A.Regular) (hR : Q.R.Adequate) :
    ∃ s M : ℝ, 0 < s ∧ 0 ≤ M ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Axial.Regular s (lift U) → Q.bounded m U M := by
  obtain ⟨a,ha⟩ := Q.diagonal_control hA hR 10
  exact Q.uniform_of_diagonal hA hR a ha

end ShellChart

theorem uniform_shell (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ Q : ShellChart A k, ∃ s M : ℝ, Q.R.Adequate ∧ 0 < s ∧ 0 ≤ M ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
        Axial.Regular s (lift U) → Q.bounded m U M := by
  obtain ⟨Q,hQ⟩ := adequate_chart A hA k
  obtain ⟨s,M,hs,hm,h⟩ := Q.uniform_perturbation hA hQ
  exact ⟨Q,s,M,hQ,hs,hm,h⟩

end KS.Tile
