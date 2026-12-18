import KSRefinement.TileHistory

/-!
# Canonical grouping from either microscopic mesh to the common grid

The number of recorded steps is the least J with n-i ≤ kJ.
If J is positive only the first group can be shorter than k, and
the rest are complete groups. The construction also handles n=i.
-/

noncomputable section
namespace KS.Tile
open Trial Chessboard MeasureTheory Real

namespace Route
variable {n k i : ℕ}

theorem reachable (n i : ℕ) (hk : 0 < k) : ∃ r, n-i ≤ k*r :=
  ⟨n-i,le_mul_of_one_le_left (Nat.zero_le _) hk⟩

def depth (n i : ℕ) (hk : 0 < k) := Nat.find (reachable n i hk)

def atStep (n i : ℕ) (hk : 0 < k) (j : ℕ) :=
  if j = 0 then n else i+k*(depth n i hk-j)

theorem enough (n i : ℕ) (hk : 0 < k) : n-i ≤ k*depth n i hk :=
  Nat.find_spec (reachable n i hk)

theorem earlier (n i : ℕ) (hk : 0 < k) {r : ℕ} (hr : r < depth n i hk) :
    i+k*r < n := by
  have hh := Nat.find_min (reachable n i hk) hr
  omega

theorem last_level (hi : i ≤ n) (hk : 0 < k) : atStep n i hk (depth n i hk) = i := by
  have hh := enough n i hk
  unfold atStep
  split
  · rename_i he
    rw [he,mul_zero] at hh
    omega
  simp

theorem step_levels (n i : ℕ) (hk : 0 < k) (j : ℕ) (hj : j+1 ≤ depth n i hk) :
    atStep n i hk (j+1) < atStep n i hk j ∧ atStep n i hk j ≤ atStep n i hk (j+1)+k := by
  have he : k*(depth n i hk-j) = k*(depth n i hk-(j+1))+k := by
    rw [show depth n i hk-j = depth n i hk-(j+1)+1 by omega,mul_add,mul_one]
  rw [atStep,ite_eq_right (by omega),atStep]
  split
  · subst j
    rw [Nat.sub_zero] at he
    exact ⟨earlier _ _ _ (by omega),by have := enough n i hk; omega⟩
  omega

def canonical (N T : ℕ) (hi : i ≤ n) (hi' : 5 ≤ i) (hk : 0 < k) : Route N T n k where
  J := depth n i hk
  L j := ⟨atStep n i hk j,by unfold atStep; split <;> omega⟩
  start := by simp [atStep]
  stride := step_levels n i hk

theorem terminal (N T : ℕ) (hi : i ≤ n) (hi' : 5 ≤ i) (hk : 0 < k) :
    (canonical N T hi hi' hk).final = level N i :=
  congrArg (level N) (last_level hi hk)

theorem rest_grouped (N T : ℕ) (hi : i ≤ n) (hi' : 5 ≤ i) (hk : 0 < k) {j : ℕ}
    (hj : 0 < j) : Grouped k (((canonical N T hi hi' hk).L j).i) i := by
  refine ⟨depth n i hk-j,?_⟩
  change atStep _ _ _ _ = _
  rw [atStep,ite_eq_right hj.ne']

theorem first_full (hk : 0 < k) (hg : Grouped k n i) :
    n = i + k*depth n i hk := by
  obtain ⟨j,hj⟩ := hg
  have hl : depth n i hk ≤ j := by
    by_contra! he
    have := earlier n i hk he
    omega
  have hm := Nat.mul_le_mul_left k hl
  have hh := enough n i hk
  omega

variable {N T : ℕ} [NeZero N] [NeZero T]
  {P : Parameters} {B : Budget} {μ : Measure (States N T n)} [IsProbabilityMeasure μ]
  {d : ℕ → ℝ}

theorem common_failure (hi : i ≤ n) (hi' : 5 ≤ i)
    (hm : (canonical N T hi hi' P.hk).Moments μ d B)
    (hr : (canonical N T hi hi' P.hk).Reflections μ d)
    (hc : (T:ℝ) ≤ P.A * 8^3 * N) (hq : P.c ≤ B.gain) (hs : Sufficient B P (level N i)) :
    μ.real ((canonical N T hi hi' P.hk).passes d (depth n i P.hk+1))ᶜ ≤ rare P.c (level N i) := by
  have hh := R4 hm hr hc hq (by rwa [terminal])
  rwa [terminal] at hh

end Route
end KS.Tile
