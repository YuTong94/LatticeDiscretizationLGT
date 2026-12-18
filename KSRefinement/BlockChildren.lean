import KSRefinement.PeriodicProbe

/-!
# Enumerating the actual children of the origin

The residue decomposition of a periodic cube is bijective, including
when the coarse period is one. The roots at its origin are precisely
the nonnegative representatives of the child offsets.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology Rooted Iteration Finset
open Cover (Edge Field Component Site Child)
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {c μ : ℝ} {k m i n : ℕ} {d : Degree 5}

variable {N T : ℕ} [NeZero N] [NeZero T]

theorem cell_child (u : Child (2^k)) : Cover.cell (2^k) (Cover.anchor u) = 0 := by
  funext j
  change ((u j).val : ℤ) / (↑((2:ℕ)^k) : ℤ) = 0
  exact Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast (u j).isLt)

theorem locate_root (a : Child (2^k)) (x : Point N T) :
    coarseRoot N T k (Flat.locate (a,x)) = x := by
  have h := (Box.place_split k x (Cover.anchor a)).1
  rw [cell_child,show project N T 0 = 0 by simp [project],add_zero] at h
  exact h

theorem locate_site (a : Child (2^k)) :
    site (Flat.locate (N := N) (T := T) (a,0)) = Cover.anchor a := by
  have hz : site (0 : Point N T) = 0 := by simp [site,Cover.point]
  change site (project (N*2^k) (T*2^k) ((2^k:ℕ) • site (0 : Point N T) + Cover.anchor a)) = _
  rw [hz,smul_zero,zero_add]
  have he (n : ℕ) [NeZero n] (j : Fin 3) :
      ((Cover.anchor a j : ℤ) : ZMod (n*2^k)).val = (a j).val := by
    rw [Cover.anchor,Int.cast_natCast,ZMod.val_natCast_of_lt]
    exact (a j).isLt.trans_le (Nat.le_mul_of_pos_left _ (NeZero.pos n))
  rw [site,project,he,he,he]
  exact Cover.point_eta (Cover.anchor a)

theorem collect_children (k : ℕ) (f : Site → ℝ) :
    collectAt (coarseRoot N T k) (fun z => f (site z)) 0 =
      ∑ u : Child (2^k), f (Cover.anchor u) := by
  rw [collectAt,← (Flat.locate_bijective (N := N) (T := T) (s := 2^k)).sum_comp,
    Fintype.sum_prod_type]
  simp only [locate_root,sum_ite_eq',mem_univ,ite_true,locate_site]

theorem tangent_children (c : ℝ) (k m i : ℕ) (hμ : 0 < μ) (d : Degree 5)
    (v : Space Component d) (x : LogField) :
    tangentBlock c k m i hμ d v x =
      ((2:ℝ)^k)^((1:ℝ)-d.ell) * ∑ u : Child (2^k),
        tangentDensity hμ v (Cover.anchor u) (tangentMinimum c k m i x) := by
  unfold tangentBlock
  rw [collect_children (N := i+1) (T := i+1) k
    (fun z => tangentDensity hμ v z (tangentMinimum c k m i x))]

end KS.Tile.ShellChart
