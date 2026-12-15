import KSRefinement.HardLipschitz

/-!
# Comparing the derivatives of parallel slices of a smooth function
-/
noncomputable section
namespace KS.Smooth
open Finset

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {A : ℝ} {f : E × ℝ → F}

theorem slice_derivative (hf : ContDiff ℝ n f) (s : ℝ) (m : Fin n → E) :
    iteratedFDeriv ℝ n (fun x : E => f (x,s)) 0 m =
      iteratedFDeriv ℝ n f (0,s) (fun i => (m i,0)) := by
  let L := ContinuousLinearMap.inl ℝ E ℝ
  have he : (fun x : E => f (x,s)) = (fun z => f ((0,s) + z)) ∘ L := by
    funext x
    simp [L]
  have hg : ContDiff ℝ n (fun z => f ((0,s)+z)) := hf.comp (contDiff_const.add contDiff_id)
  rw [he,L.iteratedFDeriv_comp_right hg _ (i := n) le_rfl,map_zero,iteratedFDeriv_comp_add_left,add_zero]
  rfl

theorem Bound.slice_change (hf : Bound (n+1) f A 1) (s : ℝ) (m : Fin n → E) :
    ‖iteratedFDeriv ℝ n (fun x : E => f (x,s)) 0 m -
      iteratedFDeriv ℝ n (fun x : E => f (x,0)) 0 m‖ ≤ A * |s| * ∏ i, ‖m i‖ := by
  have hs : ContDiff ℝ n f := hf.smooth.of_le (by exact_mod_cast Nat.le_succ n)
  rw [slice_derivative hs,slice_derivative hs,← ContinuousMultilinearMap.sub_apply]
  have hd := Flat.iterated_change (f := f) (n := n) (C := A) (convex_univ : Convex ℝ (Set.univ : Set (E × ℝ)))
    (fun v _ => ⟨hf.smooth.contDiffAt,by simpa using hf.estimate (n+1) le_rfl v⟩)
    (Set.mem_univ (0,0)) (Set.mem_univ (0,s))
  simp only [Prod.mk_sub_mk,sub_zero,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),
    Real.norm_eq_abs,max_eq_right (abs_nonneg s)] at hd
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq (by
      simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]))

end KS.Smooth
