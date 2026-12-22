import KSRefinement.PlaneCharacter

/-!
# Reconstruction at arbitrary offsets in the fine lattice
-/

noncomputable section
namespace KS.Strip
open Fiber Real Finset Metric Cover
open scoped ComplexConjugate

variable {N : ℕ} {θ : Momentum} {z : Point} {c : ℝ}

def reconstruct (N : ℕ) (c : ℝ) (x : Site) (i : Dir) (v : Vector) (z : Point) :=
  ∑ m, plane z m x * lift N c z v (m,i)

def slope (N : ℕ) (c : ℝ) (x : Site) (i j : Dir) (v : Vector) (z : Point) :=
  (N:ℂ) * (reconstruct N c (step x j) i v z - reconstruct N c x i v z)

theorem slope_sum (N : ℕ) (c : ℝ) (x : Site) (i j : Dir) (v : Vector) (z : Point) :
    slope N c x i j v z = ∑ m, plane z m x * diff false z m j * lift N c z v (m,i) := by
  rw [slope,reconstruct,reconstruct,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun m _ => by rw [plane_step,diff]; ring

theorem translate (hN : 0 < N) (c : ℝ) (x y : Site) (i : Dir) (v : Vector) (z : Point) :
    reconstruct N c (x + N • y) i v z = character z y * reconstruct N c x i v z := by
  rw [reconstruct,reconstruct,mul_sum]
  exact sum_congr rfl fun m _ => by rw [plane_add,plane_coarse hN]; ring

theorem slope_translate (hN : 0 < N) (c : ℝ) (x y : Site) (i j : Dir) (v : Vector) (z : Point) :
    slope N c (x + N • y) i j v z = character z y * slope N c x i j v z := by
  rw [slope_sum,slope_sum,mul_sum]
  exact sum_congr rfl fun m _ => by rw [plane_add,plane_coarse hN]; ring

theorem reconstruct_holo (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (width c)) (x : Site) (i : Dir) (v : Vector) :
    DifferentiableAt ℂ (reconstruct N c x i v) z := by
  unfold reconstruct
  apply DifferentiableAt.fun_sum
  intro m _
  exact (plane_holo m x z).mul ((differentiableAt_piLp 2).mp (lift_holo hc hN hθ h v) (m,i))

theorem slope_holo (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (width c)) (x : Site) (i j : Dir) (v : Vector) :
    DifferentiableAt ℂ (slope N c x i j v) z :=
  (differentiableAt_const _).mul ((reconstruct_holo hc hN hθ h _ _ _).sub
    (reconstruct_holo hc hN hθ h _ _ _))

theorem reconstruct_symmetry {u : Point} (S : Relabel N u z)
    (c : ℝ) (x : Site) (i : Dir) (v : Vector) :
    reconstruct N c x i (S.vectors v) z = S.φ (reconstruct N c x i v u) := by
  rw [reconstruct,← Equiv.sum_comp S.σ]
  simp only [reconstruct,plane_relabel S,S.lift_eq,map_sum,map_mul]

theorem reconstruct_periodic (hN : 0 < N) (c : ℝ) (x : Site) (i : Dir) (v : Vector)
    (z : Point) (k : Site) : reconstruct N c x i v (z + period k) = reconstruct N c x i v z := by
  have he : (Relabel.translate hN z k).vectors v = v := by apply PiLp.ext; intros; rfl
  have hh := reconstruct_symmetry (Relabel.translate hN z k) c x i v
  rw [he] at hh
  exact hh

theorem slope_periodic (hN : 0 < N) (c : ℝ) (x : Site) (i j : Dir) (v : Vector)
    (z : Point) (k : Site) : slope N c x i j v (z + period k) = slope N c x i j v z := by
  simp only [slope,reconstruct_periodic hN]

def axis (j : Dir) : Vector := eu fun i => if i = j then 1 else 0

@[simp] theorem axis_norm (j : Dir) : ‖axis j‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq,sum_eq_single j]
  · simp [axis]
  · intro i _ h; simp [axis,h]
  simp

theorem reconstruct_reflect (hN : 0 < N) (c : ℝ) (x : Site) (i j : Dir) (θ : Momentum) :
    reconstruct N c x i (axis j) (center (-θ)) =
      conj (reconstruct N c x i (axis j) (center θ)) := by
  have he : (Relabel.reflect hN θ).vectors (axis j) = axis j := by
    apply PiLp.ext
    intro l
    rw [Relabel.vectors_apply]
    simp [axis,apply_ite]
  have hh := reconstruct_symmetry (Relabel.reflect hN θ) c x i (axis j)
  rw [he] at hh
  exact hh

end KS.Strip
