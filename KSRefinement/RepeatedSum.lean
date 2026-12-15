import KSRefinement.FrameRotation

/-!
# Multiplicity of sums on a larger period cell

A translation average computes the multiplicity without choosing a
factorization of the cyclic groups or a fundamental box in the cover.
-/
noncomputable section
namespace KS.Grid
open Cover Axial Finset
open scoped Classical

variable {N T N' T' L : ℕ}

theorem project_down (hn : N ∣ N') (ht : T ∣ T') {x y : Site}
    (h : project N' T' x = project N' T' y) : project N T x = project N T y := by
  have he {n m : ℕ} (hd : n ∣ m) {i j : ℤ} (h : (i : ZMod m) = j) :
      (i : ZMod n) = j := by
    rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
    exact dvd_trans (Int.natCast_dvd_natCast.mpr hd) h
  exact Prod.ext (he ht (congrArg Prod.fst h))
    (Prod.ext (he hn (congrArg (fun p => p.2.1) h)) (he hn (congrArg (fun p => p.2.2) h)))

theorem Repeats.enlarge {U : Links} (h : Repeats N T U) (hn : N ∣ N') (ht : T ∣ T') :
    Repeats N' T' U := fun _ _ he => h _ _ (project_down hn ht he)

variable [NeZero N] [NeZero T] [NeZero N'] [NeZero T']

theorem cell_shift (f : Site → ℝ) (h : ∀ x y, project N T x = project N T y → f x = f y)
    (u : Site) :
    ∑ z : Point N T, f (site z+u) = ∑ z : Point N T, f (site z) := by
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (project N T u)) (fun z => f (site z)))
  refine sum_congr rfl fun z _ => h _ _ ?_
  rw [project_add,project_site,project_site]
  rfl

theorem cell_ratio (f : Site → ℝ) (h : ∀ x y, project N T x = project N T y → f x = f y)
    (h' : ∀ x y, project N' T' x = project N' T' y → f x = f y) :
    (Fintype.card (Point N T) : ℝ) * ∑ z : Point N' T', f (site z) =
    (Fintype.card (Point N' T') : ℝ) * ∑ z : Point N T, f (site z) := by
  calc
    _ = ∑ a : Point N T, ∑ z : Point N' T', f (site z+site a) := by
      simp only [cell_shift f h',sum_const,card_univ,nsmul_eq_mul]
    _ = ∑ z : Point N' T', ∑ a : Point N T, f (site a+site z) := by
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun a _ => congrArg f (add_comm _ _)
    _ = _ := by simp only [cell_shift f h,sum_const,card_univ,nsmul_eq_mul]

theorem cell_multiple (hn : N' = N*L) (ht : T' = T*L) (f : Site → ℝ)
    (h : ∀ x y, project N T x = project N T y → f x = f y) :
    ∑ z : Point N' T', f (site z) = (L:ℝ)^3 * ∑ z : Point N T, f (site z) := by
  have hn' : N ∣ N' := hn.symm ▸ dvd_mul_right N L
  have ht' : T ∣ T' := ht.symm ▸ dvd_mul_right T L
  have hc : (Fintype.card (Point N' T') : ℝ) = Fintype.card (Point N T) * (L:ℝ)^3 := by
    simp only [Point,Wilson.Vertex,Fintype.card_prod,ZMod.card,hn,ht,Nat.cast_mul]
    ring
  apply mul_left_cancel₀ (by positivity : (Fintype.card (Point N T) : ℝ) ≠ 0)
  rw [cell_ratio f h (fun x y he => h x y (project_down hn' ht' he)),hc,mul_assoc]

end KS.Grid
