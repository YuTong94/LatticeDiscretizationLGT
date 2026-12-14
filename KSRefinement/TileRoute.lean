import KSRefinement.TileMoment

/-!
# Finite retained histories of periodic raw dyadic fields

The microscopic level can start in any residue class. All steps between
recorded levels have length between one and k dyadic halvings. The
failure event is exactly the union of earlier bad tile events.
-/

noncomputable section
namespace KS.Tile
open Grid Trial Binary Chessboard Real MeasureTheory Finset

structure Route (N T n k : ℕ) where
  J : ℕ
  L : ℕ → Layout N T
  start : (L 0).i = n
  stride : ∀ j, j+1 ≤ J → (L (j+1)).i < (L j).i ∧ (L j).i ≤ (L (j+1)).i + k

namespace Route
variable {N T n k : ℕ} (R : Route N T n k)

def m (j : ℕ) := (R.L j).m
def side (j : ℕ) := (R.L j).side

theorem span {i j : ℕ} (hi : i ≤ j) (hj : j ≤ R.J) :
    (R.L j).i ≤ (R.L i).i ∧ (R.L i).i ≤ (R.L j).i + k*(j-i) := by
  induction j,hi using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    obtain ⟨h₁,h₂⟩ := R.stride j hj
    obtain ⟨h₃,h₄⟩ := ih (by omega)
    rw [show j+1-i = j-i+1 by omega,Nat.mul_add,Nat.mul_one]
    omega

theorem upper {j : ℕ} (hj : j ≤ R.J) : (R.L j).i ≤ n :=
  (R.span (Nat.zero_le j) hj).1.trans_eq R.start

theorem lower {j : ℕ} (hj : j ≤ R.J) : R.side R.J ≤ R.side j :=
  (R.L R.J).side_mono (R.span hj le_rfl).1

theorem ratio (j : ℕ) (hj : j+1 ≤ R.J) : 2 * R.side (j+1) ≤ R.side j := by
  have h := (R.stride j hj).1
  rw [side,side,(R.L (j+1)).side_mul h.le]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega : (R.L j).i-(R.L (j+1)).i ≠ 0))
    (Nat.cast_nonneg _)

variable [NeZero N] [NeZero T]

theorem positive (j : ℕ) : 0 < R.m j := (R.L j).positive

omit [NeZero T] in
theorem side_pos (j : ℕ) : 0 < R.side j := (R.L j).side_pos

omit [NeZero T] in
theorem exponential (j : ℕ) : R.side j = exp (level N (R.L j).i) := (Trial.mesh _ _).symm

omit [NeZero N] [NeZero T] in
theorem counts_eq (j : ℕ) :
    (8:ℝ)^3 * ((8*R.m j:ℕ):ℝ) * N = (T:ℝ)*R.side j^3 := by
  unfold side m Layout.side
  have h := congrArg (Nat.cast (R := ℝ)) (R.L j).vertices
  push_cast at *
  rw [show (8:ℝ)^3 = 512 by norm_num,← h]
  ring

omit [NeZero T] in
theorem counts {A : ℝ} (h : (T:ℝ) ≤ A * 8^3 * N) (j : ℕ) :
    ((8*R.m j:ℕ):ℝ) ≤ A * R.side j^3 := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hs := R.side_pos j
  apply le_of_mul_le_mul_left _ (show 0 < (8:ℝ)^3*N by positivity)
  have hh := mul_le_mul_of_nonneg_right h (pow_nonneg hs.le 3)
  linarith only [hh,R.counts_eq j]

variable (d : ℕ → ℝ)

def tiles : Tiling (States N T n) R.m := fun i => (R.L i).event n (d i)

def passes (l : ℕ) : Set (States N T n) :=
  ⋂ j ∈ range l, (R.L j).regular n (d j)

def before (l : ℕ) : Set (States N T n) :=
  if l = 0 then Set.univ else R.passes d (l+1)

theorem passes_measurable (l : ℕ) : MeasurableSet (R.passes d l) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => Layout.regular_measurable _ _ _

theorem old_eq (hd : ∀ j, 0 < d j) (l : ℕ) : old (R.tiles d) l = (R.passes d l)ᶜ := by
  simp only [old,passes,Set.compl_iInter,Layout.failure _ _ (hd _),tiles]
  rfl

theorem old_measurable (l : ℕ) : MeasurableSet (old (R.tiles d) l) := by
  unfold old
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun t =>
      (R.L i).event_measurable n (d i) a t

theorem outside_old (hd : ∀ j, 0 < d j) (j : ℕ) :
    (old (R.tiles d) (j+1-200))ᶜ ⊆ R.before d (j-200) := by
  rw [R.old_eq d hd,compl_compl,before]
  split
  · exact Set.subset_univ _
  rw [show j+1-200 = (j-200)+1 by omega]

end Route
end KS.Tile
