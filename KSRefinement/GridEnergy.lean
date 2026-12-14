import KSRefinement.BinaryGauge
import KSRefinement.BlockCurvature

/-!
# Full spacetime Wilson cost and local control after one step

At each vertex count the three unoriented plaquettes once. The
block bound uses a fixed finite sum over fine plaquettes indexed by
offsets in the covering lattice. It applies to arbitrary link data.
-/

noncomputable section
namespace KS.Grid
open Axial Cover Binary Finset

def siteCost (U : Links) (x : Site) :=
  cost (face U x 0 1) + cost (face U x 0 2) + cost (face U x 1 2)

theorem siteCost_nonneg (U : Links) (x : Site) : 0 ≤ siteCost U x :=
  add_nonneg (add_nonneg (cost_nonneg _) (cost_nonneg _)) (cost_nonneg _)

theorem cost_at (U : Links) (x : Site) (i j : Fin 3) : cost (face U x i j) ≤ siteCost U x := by
  have h₀ := cost_nonneg (face U x 0 1)
  have h₁ := cost_nonneg (face U x 0 2)
  have h₂ := cost_nonneg (face U x 1 2)
  unfold siteCost
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta,Fin.reduceFinMk,face_same,cost_one]
    <;> first | linarith | (rw [face_swap,cost_inv]; linarith)

theorem siteCost_gauge (g : Frame) (U : Links) (x : Site) :
    siteCost (Axial.gauge g U) x = siteCost U x := by
  simp only [siteCost,face_gauge,cost_conj]

theorem translate_face (v : Site) (U : Links) (x : Site) (i j : Fin 3) :
    face (translate v U) x i j = face U (v+x) i j := by
  simp only [face,translate,shift_apply,← shift_step]

theorem translate_cost (v : Site) (U : Links) (x : Site) :
    siteCost (translate v U) x = siteCost U (v+x) := by
  simp only [siteCost,translate_face]

variable {N T : ℕ}

theorem Repeats.cost {U : Links} (h : Repeats N T U) {x y : Site}
    (he : project N T x = project N T y) : siteCost U x = siteCost U y := by
  have hh := translate_cost (x-y) U y
  rw [h.translate (by rw [project_sub,he,sub_self]),sub_add_cancel] at hh
  exact hh.symm

def W (U : SpaceTime N T) [NeZero N] [NeZero T] :=
  ∑ z : Point N T, siteCost (lift U) (site z)

theorem W_nonneg [NeZero N] [NeZero T] (U : SpaceTime N T) : 0 ≤ W U :=
  sum_nonneg fun _ _ => siteCost_nonneg _ _

theorem W_gauge [NeZero N] [NeZero T] (g : Frames N T) (U : SpaceTime N T) :
    W (spacetimeGauge g U) = W U := by
  simp only [W,lift_gauge,siteCost_gauge]

abbrev Box (r : ℕ) := Fin 3 → Fin (2*r+1)

def displacement {r : ℕ} (u : Box r) : Site := fun i => ((u i).val:ℤ) - r

theorem displacement_le {r : ℕ} (u : Box r) : size (displacement u) ≤ r := by
  apply Finset.sup_le
  intro i _
  change (((u i).val:ℤ) - r).natAbs ≤ r
  have := (u i).isLt
  omega

theorem in_box {r : ℕ} {x : Site} (h : size x ≤ r) : ∃ u : Box r, displacement u = x := by
  have hx (i) := (coord_le x i).trans h
  refine ⟨fun i => ⟨(x i + r).toNat,by have := hx i; omega⟩,?_⟩
  funext i
  change (((x i + r).toNat:ℤ) - r) = x i
  have := hx i
  omega

def localCost (r : ℕ) (U : Links) (x : Site) :=
  ∑ u : Box r, siteCost U (x+displacement u)

theorem local_nonneg (r : ℕ) (U : Links) (x : Site) : 0 ≤ localCost r U x :=
  sum_nonneg fun _ _ => siteCost_nonneg _ _

theorem local_flat (r : ℕ) (U : Links) (x : Site) :
    FlatBox x r (Real.sqrt (2 * localCost r U x)) U := by
  intro y hy i j
  obtain ⟨u,rfl⟩ := in_box hy
  apply Real.le_sqrt_of_sq_le
  rw [gap_sq]
  exact mul_le_mul_of_nonneg_left ((cost_at _ _ _ _).trans
    (single_le_sum (f := fun b : Box r => siteCost U (x+displacement b))
      (fun _ _ => siteCost_nonneg _ _) (mem_univ u))) zero_le_two

theorem one_cost (U : Links) (x : Site) (i j : Fin 3) :
    cost (face (raw U) x i j) ≤ 640^2 * localCost 5 U (2 • x) := by
  have h := pow_le_pow_left₀ (gap_nonneg _) (raw_face_gap
    (local_flat 5 U (2 • x)) (Real.sqrt_nonneg _) i j) 2
  rw [gap_sq,mul_pow,Real.sq_sqrt (mul_nonneg zero_le_two (local_nonneg _ _ _))] at h
  linarith only [h]

theorem one_site (U : Links) (x : Site) :
    siteCost (raw U) x ≤ (3*640^2) * localCost 5 U (2 • x) := by
  unfold siteCost
  linarith only [one_cost U x 0 1,one_cost U x 0 2,one_cost U x 1 2]

end KS.Grid
