import KSRefinement.SegmentAdvance
import KSRefinement.NormalHistories

/-!
# Exact Wilson readout on two levels of a controlled path

A grouped comparison level is visited by the canonical route,
including when the microscopic mesh begins with a short step.
Periodicity of each frame lets us use gauge invariance separately at
the two levels. No agreement of the two chosen frames is required.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
variable {C B K D s μ L : ℝ} {x : R.Inputs}

open ScalePair
variable {d : ℝ} {u : R.Fields}
variable {b : Budget hA k ρ L D}
open Box Transport
variable {E : Set R.Inputs} {V : States N T (R.L j).i} {U : States N T (R.L (j+1)).i}
  {w z : R.Axes j → ℝ}
variable {M : Model N} {γ : List Wilson.Rectangle} {q : ℝ}

omit [NeZero N] [NeZero T] in
theorem comparison_level (N T : ℕ) (hi : i ≤ n) (hj : Grouped k i j)
    (hj' : 5 ≤ j) (hk : 0 < k) :
    let P := canonical N T (hj.le.trans hi) hj' hk
    ∃ r ≤ P.J, (P.L r).i = i := by
  intro P
  have hji := hj.le
  obtain ⟨a,ha⟩ := hj
  by_cases he : i = n
  · exact ⟨0,Nat.zero_le _,P.start.trans he.symm⟩
  let m := depth n j hk
  have hm : a < m := by
    by_contra! ht
    have hl : k*m ≤ k*a := Nat.mul_le_mul_left k ht
    have hh : n-j ≤ k*m := enough n j hk
    omega
  refine ⟨m-a,Nat.sub_le ..,?_⟩
  change atStep n j hk (m-a) = i
  rw [atStep,ite_eq_right (by omega)]
  change j+k*(m-(m-a)) = i
  rw [Nat.sub_sub_self hm.le,← ha]

def sample (R : Route N T n k) (M : Model N) (γ : List Wilson.Rectangle)
    (l : ℕ) (u : R.Fields) :=
  M.value T γ (R.L l).i (fromAngles (R.spacing l • u l))

theorem sample_eq (M : Model N) (γ : List Wilson.Rectangle)
    (h : R.represents j V (u j)) :
    R.sample M γ j u = M.value T γ (R.L j).i V := by
  obtain ⟨⟨g,hg,he⟩,_⟩ := h
  let f := KS.Grid.restrict (N*2^(R.L j).i) (T*2^(R.L j).i) g
  have hf : fromAngles (R.spacing j • u j) = spacetimeGauge f V := by
    apply KS.Grid.lift_injective
    rw [he,lift_gauge,show KS.Grid.extend f = g from extend_restrict hg]
  rw [sample,hf]
  exact (M.lattice T).gauge_invariant γ _ (f 0) (slice V)

theorem RepresentsSegment.readout {V : States N T (R.L 0).i}
    (a : R.RepresentsSegment 0 V u) (M : Model N) (γ : List Wilson.Rectangle)
    (hl : l ≤ R.J) (hi : (R.L l).i = i) :
    R.sample M γ l u = M.value T γ i (Binary.endpoint N T n i (R.home V)) := by
  subst i
  rw [sample_eq M γ (a l (Nat.zero_le _) hl),home,
    Binary.endpoint_comp R.start.ge (R.upper hl)]

theorem RepresentsSegment.discrepancy {V : States N T (R.L 0).i}
    (a : R.RepresentsSegment 0 V u) (M : Model N) (γ : List Wilson.Rectangle)
    (hl : l ≤ R.J) (hi : (R.L l).i = i) :
    M.discrepancy T γ n i (R.home V) = |R.sample M γ 0 u - R.sample M γ l u| := by
  rw [Model.discrepancy,a.readout M γ (Nat.zero_le _) R.start,
    Binary.endpoint_refl,a.readout M γ hl hi]

end KS.Tile.Route
