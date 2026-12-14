import KSRefinement.BlockLocation

/-!
# First differences of the induced interpolant

Telescoping contributes M terms. The factor 1/M turns them into one
further average of the microscopic physical derivatives.
-/

noncomputable section
namespace KS.Block
open Fiber Real Finset
open Cover (Site Edge cell size anchor step)

variable {M N : ℕ} {c : ℝ}

def pathMean (M : ℕ) (f : Sample M → Fin M → ℝ) :=
  mean M fun s => (∑ k, f s k) / M

def along (a : Edge) (j : Dir) (s : Sample M) (k : Fin M) : Edge :=
  (walk (sample a s).1 j k.val,a.2)

def derivative (M N : ℕ) (c : ℝ) (a : Edge) (j : Dir) (b : Edge) :=
  (N:ℝ) * (induced M N c (step a.1 j,a.2) b - induced M N c a b)

theorem pathMean_sub (f g : Sample M → Fin M → ℝ) :
    pathMean M f - pathMean M g = pathMean M (fun s k => f s k - g s k) := by
  simp only [pathMean,← mean_sub,sum_sub_distrib,sub_div]

theorem pathMean_bound (hM : 0 < M) {f : Sample M → Fin M → ℝ} {A : ℝ}
    (h : ∀ s k, |f s k| ≤ A) : |pathMean M f| ≤ A := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  rw [← Real.norm_eq_abs]
  apply mean_norm hM
  intro s
  rw [norm_div,Real.norm_of_nonneg hm.le,div_le_iff₀ hm]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => A) (fun k _ => ?_)).trans_eq ?_)
  · exact (h s k : ‖f s k‖ ≤ A)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem along_move (x y : Site) (i j : Dir) (s : Sample M) (k : Fin M) :
    along (x+y,i) j s k = ((along (x,i) j s k).1 + M • y,i) := by
  simp only [along,sample_move,walk,add_right_comm]

theorem derivative_eq (hM : 0 < M) (N : ℕ) (c : ℝ) (a : Edge) (j : Dir) (b : Edge) :
    derivative M N c a j b = pathMean M (fun s k =>
      Slab.increment (M*N) c (along a j s k) j b) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  let g := fun x : Site => Slab.physical (M*N) c (x,a.2) b
  have he (s : Sample M) :
      (∑ k : Fin M, Slab.increment (M*N) c (along a j s k) j b) / M =
        (Slab.physical (M*N) c (sample (step a.1 j,a.2) s) b -
          Slab.physical (M*N) c (sample a s) b) * N := by
    simp only [Slab.increment,along,← mul_sum,sample_shift]
    change ((M*N:ℕ):ℝ) * (∑ k : Fin M, (g (step (walk (sample a s).1 j k.val) j) -
      g (walk (sample a s).1 j k.val))) / M = (g (walk (sample a s).1 j M) - g (sample a s).1) * N
    rw [walk_sum,Nat.cast_mul]
    field_simp
    ring
  simp only [pathMean,he,mean_mul,mean_sub,derivative,induced,block]
  ring

theorem size_smul (M : ℕ) (y : Site) : size (M • y) ≤ M * size y := by
  apply Finset.sup_le_iff.mpr
  intro i _
  change (M • (y i)).natAbs ≤ _
  rw [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (Cover.coord_le _ _)

theorem distance_smul (hM : 0 < M) (N : ℕ) (y : Site) :
    Strip.distance (M*N) (M • y) ≤ Strip.distance N y := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  unfold Strip.distance
  rw [Nat.cast_mul]
  refine (div_le_div_of_nonneg_right (by exact_mod_cast size_smul M y :
    (size (M • y):ℝ) ≤ (M:ℝ) * size y) (by positivity)).trans_eq ?_
  rw [mul_div_mul_left _ _ hm.ne']

end KS.Block
