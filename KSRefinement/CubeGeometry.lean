import KSRefinement.ExponentialLinks
import KSRefinement.BinaryGauge

/-!
# Half-open cubes on the unwrapped lattice

Integer division fixes the convention on the negative side of
the origin. Every positive edge either stays in one cube or
crosses the corresponding coarse edge.
-/
noncomputable section
namespace KS.Cube
open Cover Axial

def origin (s : ℕ) (x : Site) := s • cell s x

def crosses (s : ℕ) (x : Site) (i : Fin 3) : Prop :=
  offset s x i + 1 = (s:ℤ)

variable {s : ℕ}

theorem origin_add (s : ℕ) (x : Site) : origin s x + offset s x = x :=
  (add_comm _ _).trans (decompose s x)

theorem residue (s : ℕ) (x : Site) : x - origin s x = offset s x := by
  rw [sub_eq_iff_eq_add]
  exact (decompose s x).symm

theorem radius (hs : 0 < s) (x : Site) : size (offset s x) ≤ s :=
  Finset.sup_le fun i _ => offset_bound hs x i

theorem anchor_cell (hs : 0 < s) (z : Site) : cell s (s • z) = z := by
  funext i
  simp only [cell,Pi.smul_apply,nsmul_eq_mul]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hs.ne')

theorem anchor_offset (s : ℕ) (z : Site) : offset s (s • z) = 0 := by
  funext i
  simp only [offset,Pi.smul_apply,nsmul_eq_mul,Int.mul_emod_right,Pi.zero_apply]

theorem across (hs : 0 < s) {x : Site} {i : Fin 3} (h : crosses s x i) :
    cell s (step x i) = step (cell s x) i := by
  have hp : 0 < (s:ℤ) := by exact_mod_cast hs
  funext j
  by_cases hj : j = i
  · subst j
    simp only [cell,step,Pi.add_apply,Pi.single_eq_same]
    have he : x i+1 = (s:ℤ)*(x i/s + 1) := by
      rw [mul_add,mul_one]
      unfold crosses offset at h
      linarith only [h,Int.ediv_add_emod (x i) s]
    rw [he,Int.mul_ediv_cancel_left _ hp.ne']
  simp [cell,step,Pi.single_apply,hj]

theorem inside (hs : 0 < s) {x : Site} {i : Fin 3} (h : ¬ crosses s x i) :
    cell s (step x i) = cell s x := by
  have hp : 0 < (s:ℤ) := by exact_mod_cast hs
  funext j
  by_cases hj : j = i
  · subst j
    simp only [cell,step,Pi.add_apply,Pi.single_eq_same]
    rw [Int.ediv_eq_iff_of_pos hp,mul_comm]
    unfold crosses offset at h
    have := Int.emod_lt_of_pos (x i) hp
    have := Int.emod_nonneg (x i) hp.ne'
    have := Int.ediv_add_emod (x i) s
    omega
  simp [cell,step,Pi.single_apply,hj]

theorem across_offset (hs : 0 < s) {x : Site} {i : Fin 3} (h : crosses s x i) :
    offset s (step x i) = step (offset s x) i - s • Pi.single i (1:ℤ) := by
  rw [← residue,← residue,origin,origin,across hs h,step,step,step,smul_add]
  abel

theorem inside_offset (hs : 0 < s) {x : Site} {i : Fin 3} (h : ¬ crosses s x i) :
    offset s (step x i) = step (offset s x) i := by
  rw [← residue,← residue,origin,origin,inside hs h,step,step]
  abel

theorem transverse (s : ℕ) (x : Site) {i j : Fin 3} (h : i ≠ j) :
    crosses s (step x j) i ↔ crosses s x i := by
  simp [crosses,offset,step,Pi.single_apply,h]

end KS.Cube
