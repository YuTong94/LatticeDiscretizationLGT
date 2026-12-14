import KSRefinement.SlabKernel

/-!
# Point-source localization (G3) in physical and angular units

The input edge may be anywhere on the infinite cover. The Hölder
difference uses the cell of the first site and works for displacements
up to a full cell in each coordinate, even across its boundary.
-/

noncomputable section
namespace KS.Cover
open Finset

def cell (N : ℕ) (x : Site) : Site := fun i => x i / (N:ℤ)
def offset (N : ℕ) (x : Site) : Site := fun i => x i % (N:ℤ)

theorem decompose (N : ℕ) (x : Site) : offset N x + N • cell N x = x := by
  funext i
  change x i % (N:ℤ) + N • (x i / (N:ℤ)) = x i
  rw [nsmul_eq_mul,add_comm,Int.ediv_add_emod]

theorem offset_bound {N : ℕ} (hN : 0 < N) (x : Site) (i : Fin 3) : (offset N x i).natAbs ≤ N := by
  have hn : 0 < (N:ℤ) := by exact_mod_cast hN
  have h := Int.emod_nonneg (x i) hn.ne'
  have h' := Int.emod_lt_of_pos (x i) hn
  unfold offset
  omega

theorem size_neg (y : Site) : size (-y) = size y := by simp [size]

theorem size_move (x y : Site) : size (-y+x) = size (y-x) := by
  rw [show -y+x = -(y-x) by abel,size_neg]

end KS.Cover
namespace KS.Slab
open Fiber Strip Cover Real

variable {N : ℕ} {c α : ℝ} {x y : Site}

def decayRate (c : ℝ) := width c / 2
def kernelCost (c : ℝ) := 27 * momentCost c
def gradientCost (c : ℝ) := 54 * momentCost c
def holderCost (c : ℝ) := 2592 * momentCost c

theorem decayRate_pos (hc : 0 < c) : 0 < decayRate c := half_pos (width_pos hc)
theorem kernelCost_pos (hc : 0 < c) : 0 < kernelCost c := mul_pos (by norm_num) (momentCost_pos hc)
theorem gradientCost_pos (hc : 0 < c) : 0 < gradientCost c :=
  mul_pos (by norm_num) (momentCost_pos hc)
theorem holderCost_pos (hc : 0 < c) : 0 < holderCost c :=
  mul_pos (by norm_num) (momentCost_pos hc)

theorem kernel_bound (hc : 0 < c) (hN : 0 < N) (x : Site) (i : Dir) (b : Edge) :
    |physical N c (x,i) b| ≤ kernelCost c * exp (-decayRate c * Cover.size (b.1 - cell N x)) := by
  have hf := reconstruct_regular hc hN (offset N x) i (axis b.2)
  have hb : ∀ z, tube (width c) z → ‖reconstruct N c (offset N x) i (axis b.2) z‖ ≤ kernelCost c := by
    intro z hz
    apply hf.bound _ hz
    intro θ hθ u h
    simpa only [kernelCost,axis_norm,mul_one] using
      reconstruct_bound hc hN hθ h (offset_bound hN x) i (axis b.2)
  have hh := Brillouin.decay hf hb (decayRate_pos hc) (half_lt_self (width_pos hc)) (-b.1+cell N x)
  rwa [← physical_translate hN c _ _ _ b,decompose,size_move,Complex.norm_real,Real.norm_eq_abs] at hh

theorem gradient_bound (hc : 0 < c) (hN : 0 < N) (x : Site) (i j : Dir) (b : Edge) :
    |increment N c (x,i) j b| ≤ gradientCost c * exp (-decayRate c * Cover.size (b.1 - cell N x)) := by
  have hf := slope_regular hc hN (offset N x) i j (axis b.2)
  have hb : ∀ z, tube (width c) z → ‖Strip.slope N c (offset N x) i j (axis b.2) z‖ ≤ gradientCost c := by
    intro z hz
    apply hf.bound _ hz
    intro θ hθ u h
    simpa only [gradientCost,axis_norm,mul_one] using
      slope_bound hc hN hθ h (offset_bound hN x) i j (axis b.2)
  have hh := Brillouin.decay hf hb (decayRate_pos hc) (half_lt_self (width_pos hc)) (-b.1+cell N x)
  rwa [← increment_translate hc hN _ _ _ _ b,decompose,size_move,Complex.norm_real,
    Real.norm_eq_abs] at hh

theorem holder (hc : 0 < c) (hN : 0 < N) (x : Site) (hy : Cover.size y ≤ N)
    (i j : Dir) (b : Edge) :
    |increment N c (x+y,i) j b - increment N c (x,i) j b| ≤
      holderCost c * √(distance N y) * exp (-decayRate c * Cover.size (b.1 - cell N x)) := by
  let F := Strip.slope N c (offset N x + y) i j (axis b.2)
  let G := Strip.slope N c (offset N x) i j (axis b.2)
  have hf : Regular (width c) F := slope_regular hc hN _ _ _ _
  have hg : Regular (width c) G := slope_regular hc hN _ _ _ _
  have hb : ∀ z, tube (width c) z → ‖F z - G z‖ ≤ holderCost c * √(distance N y) := by
    intro z hz
    apply (hf.sub hg).bound _ hz
    intro θ hθ u h
    have hh := holder_bound hc hN hθ h (offset_bound hN x) hy i j (axis b.2)
    rw [axis_norm,mul_one,mul_right_comm] at hh
    exact hh
  have hh := Brillouin.decay (hf.sub hg) hb (decayRate_pos hc)
    (half_lt_self (width_pos hc)) (-b.1+cell N x)
  rw [Brillouin.coeff_sub hf hg] at hh
  unfold F G at hh
  rw [← increment_translate hc hN _ _ _ _ b,← increment_translate hc hN _ _ _ _ b,
    add_right_comm (offset N x) y,decompose,size_move,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh

theorem differences (hc : 0 < c) (hN : 0 < N) :
    Differences (decayRate c) (gradientCost c) N (angles N c) := by
  intro x i j b
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have he : angles N c (step x i,j) b - angles N c (x,j) b = increment N c (x,j) i b / N^2 := by
    simp only [angles,increment]
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (by positivity : (0:ℝ) < (N:ℝ)^2),Real.rpow_neg hn.le,
    Real.rpow_two,div_eq_mul_inv,mul_right_comm (gradientCost c)]
  exact mul_le_mul_of_nonneg_right (gradient_bound hc hN x j i b) (by positivity)

theorem bounded (hc : 0 < c) (hN : 0 < N) (b : Edge) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a, |angles N c a b| ≤ B := by
  refine ⟨kernelCost c / N,div_nonneg (kernelCost_pos hc).le (Nat.cast_nonneg _),?_⟩
  rintro ⟨x,i⟩
  rw [angles,abs_div,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (kernel_bound hc hN x i b).trans
  exact mul_le_of_le_one_right (kernelCost_pos hc).le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (decayRate_pos hc).le)
      (Nat.cast_nonneg _)))

end KS.Slab
