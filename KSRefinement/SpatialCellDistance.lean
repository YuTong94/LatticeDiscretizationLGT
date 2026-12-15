import KSRefinement.SpatialParent
import KSRefinement.SpatialDistance
import KSRefinement.HeatRestriction

/-!
# Physical distances under the cell map

A fine displacement is bounded by the displacement of the parent cells
plus the offsets of the two points within their cells. The estimate
also holds across each seam of the periodic square.
-/
noncomputable section
namespace KS.Reconstruction.Spatial
open Wilson Decay Flat SpatialHeat
open scoped Classical
variable {N M T s : ℕ} [NeZero M] [NeZero N] [NeZero T]

theorem cyclic_base (hm : M = N*s) (hs : 0 < s) (x y : ZMod M) :
    cyclic x y ≤ s * (cyclic (base N s x) (base N s y) + 2) := by
  let d := (base N s x - base N s y).valMinAbs
  let q (z : ZMod M) : ℤ := (z.val / s : ℕ)
  let r (z : ZMod M) : ℤ := (z.val % s : ℕ)
  have hq : (d : ZMod N) = ((q x - q y : ℤ) : ZMod N) := by
    simp only [d,ZMod.coe_valMinAbs,base,q,Int.cast_sub,Int.cast_natCast]
  have hd : (((s:ℤ)*d:ℤ) : ZMod M) = (((s:ℤ)*(q x - q y):ℤ) : ZMod M) := by
    rw [← aligned_coord hm,← aligned_coord hm,hq]
  have he (z : ZMod M) : (r z + (s:ℤ)*q z : ℤ) = z.val := by
    unfold q r
    exact_mod_cast Nat.mod_add_div z.val s
  have hz : (((s:ℤ)*d + (r x - r y) : ℤ) : ZMod M) = x-y := by
    rw [Int.cast_add,hd,← Int.cast_add,
      show (s:ℤ)*(q x-q y)+(r x-r y) = (r x + s*q x)-(r y+s*q y) by ring,he,he]
    simp
  have h := cyclic_cast (n := M) ((s:ℤ)*d + (r x-r y)) 0
  rw [hz,Int.cast_zero,sub_zero,cyclic,sub_zero] at h
  have hh : (r x - r y).natAbs ≤ s+s := by
    refine (Int.natAbs_sub_le ..).trans ?_
    exact Nat.add_le_add (Nat.le_of_lt (Nat.mod_lt _ hs)) (Nat.le_of_lt (Nat.mod_lt _ hs))
  have h₁ : ((s:ℤ)*d + (r x-r y)).natAbs ≤ s*d.natAbs + (s+s) := by
    refine (Int.natAbs_add_le ..).trans (Nat.add_le_add ?_ hh)
    rw [Int.natAbs_mul,Int.natAbs_natCast]
  apply h.trans
  have h₂ : ((((s:ℤ)*d + (r x-r y)).natAbs):ℝ) ≤ s*d.natAbs + (s+s:ℝ) := by exact_mod_cast h₁
  exact h₂.trans_eq (by change _ = (s:ℝ) * ((d.natAbs:ℝ)+2); ring)

theorem cells_parent (hm : M = N*s) (hs : 0 < s) (x y : Vertex M) :
    cells x y ≤ s * (cells (parent N s x) (parent N s y) + 2) := by
  refine max_le ((cyclic_base hm hs x.1 y.1).trans ?_) ((cyclic_base hm hs x.2 y.2).trans ?_)
  · exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left ..) le_rfl) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (add_le_add (le_max_right ..) le_rfl) (Nat.cast_nonneg _)

theorem separation_parent (hm : M = N*s) (hs : 0 < s) (x y : Vertex M) :
    separation x y ≤ separation (parent N s x) (parent N s y) + 2*mesh N := by
  have h : mesh M * s = mesh N := by
    rw [mesh,mesh,hm,Nat.cast_mul,mul_inv, mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
  refine (mul_le_mul_of_nonneg_left (cells_parent hm hs x y) (mesh_pos M).le).trans_eq ?_
  rw [← mul_assoc,h,mul_add,mul_comm (mesh N) 2]
  rfl

omit [NeZero N] [NeZero T] in
theorem cells_foot (x y : Center N T) : cells (foot x) (foot y) ≤ dist x y :=
  le_max_right ..

end KS.Reconstruction.Spatial
