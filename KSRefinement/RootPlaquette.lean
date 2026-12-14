import KSRefinement.TransitionEnergy

/-!
# The plaquette at the tree root

For each positive coordinate square exactly three of its four letters
are on the tree. The fourth letter bears the entire curvature.
-/

noncomputable section
namespace KS.Axial
open Cover Finset
open SlabTime (first second)

variable {δ : ℝ} {U : Links}

theorem fixed_origin (U : Links) (x : Site) (i : Fin 3) : fixed x U (x,i) = 1 := by
  have ht : onTree (0,i) := by
    fin_cases i
    · exact Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    exact Or.inl rfl
  have h := (tree_gauge x U (0,i)).trans (tree_identity ht x U)
  simpa only [shift_apply,add_zero] using h

theorem fixed_corner (U : Links) (x : Site) (i : Fin 3) :
    fixed x U (step x (first i),second i) = 1 := by
  have ht : onTree (step 0 (first i),second i) := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl,by simp [step,first,Pi.single_apply]⟩)
    exact Or.inl rfl
  have h := (tree_gauge x U _).trans (tree_identity ht x U)
  simpa only [shift_apply,shift_step,add_zero] using h

theorem root_gap (U : Links) (x : Site) (i : Fin 3) :
    gap (face U x (first i) (second i)) = gap (fixed x U (step x (second i),first i)) := by
  have h : gap (face (fixed x U) x (first i) (second i)) =
      gap (face U x (first i) (second i)) := by rw [fixed,face_gauge,gap_conj]
  rw [← h,face,fixed_origin,fixed_corner,fixed_origin,one_mul,one_mul,inv_one,mul_one,gap_inv]

theorem root_curl (U : Links) (x : Site) (i j : Fin 3) :
    curl (logs (fixed x U) j) (x,first i,second i) =
      -component j (fixed x U (step x (second i),first i)) := by
  simp only [curl,logs,fixed_origin,fixed_corner,show ((1:Wilson.SU2):Q) = 1 from rfl,
    component_one,zero_add,zero_sub,sub_zero]

theorem root_plaquette (h : Regular δ U) (hd : logCost * δ ≤ 1/2) (x : Site) (i : Fin 3) :
    2 * cost (face U x (first i) (second i)) ≤
      ∑ j, curl (logs (fixed x U) j) (x,first i,second i)^2 := by
  rw [← gap_sq,root_gap]
  simp only [root_curl,neg_sq,component_sq]
  have hl := h x (first i) (second i)
  rw [root_gap] at hl
  have he := gap_log _ ((mul_le_mul_of_nonneg_left hl logCost_pos.le).trans hd)
  exact (pow_le_pow_left₀ (gap_nonneg _) he 2).trans_eq (by ring)

theorem site_cost_eq (U : Links) (x : Site) :
    Grid.siteCost U x = ∑ i, cost (face U x (first i) (second i)) := by
  rw [Grid.siteCost,Fin.sum_univ_three]
  simp [first,second]
  ring

end KS.Axial
