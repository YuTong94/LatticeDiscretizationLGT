import KSRefinement.PlaquetteCost

/-!
# Tree gauge from plaquette bounds in a finite box

Only plaquettes based inside the stated radius are used. The resulting
estimate can therefore be summed with bounded overlap, even for a
periodic lift whose curvature is concentrated in a single region.
-/

noncomputable section
namespace KS.Axial
open Cover

def FlatBox (z : Site) (r : ℕ) (δ : ℝ) (U : Links) :=
  ∀ x, size x ≤ r → ∀ i j, gap (face U (z+x) i j) ≤ δ

variable {z : Site} {r : ℕ} {δ : ℝ} {U : Links}

theorem FlatBox.change (h : FlatBox z r δ U) (x : Site) (i j : Fin 3)
    (hr : size x ≤ r) (hx : onTree (x,j)) (hy : onTree (step x i,j)) :
    |gap (loop z U (step x j,i)) - gap (loop z U (x,i))| ≤ δ := by
  have hh : gap (face (loop z U) x i j) ≤ δ := by
    rw [loop_face,face_gauge,gap_conj]
    exact h x hr i j
  rw [face,tree_identity hx,tree_identity hy,inv_one,mul_one,mul_one] at hh
  rw [abs_sub_comm]
  exact (gap_diff _ _).trans hh

theorem strip_inside {f : ℤ → ℝ} (a : ℤ)
    (h : ∀ i ∈ Cover.segment a, |f (i+1)-f i| ≤ δ) : f a ≤ f 0 + a.natAbs * δ := by
  have hh := (abs_line a (fun i => f (i+1)-f i)).trans (Finset.sum_le_sum h)
  rw [line_diff,Finset.sum_const,card_segment,nsmul_eq_mul] at hh
  linarith only [(abs_le.mp hh).2]

theorem FlatBox.tree (h : FlatBox z r δ U) (hn : 0 ≤ δ) {x : Site} (hx : size x ≤ r)
    (i : Fin 3) : gap (loop z U (x,i)) ≤ 2 * (r:ℝ) * δ := by
  have hr (j : Fin 3) := (coord_le x j).trans hx
  have h₀ : gap (loop z U (point (x 0) (x 1) 0,0)) ≤ (x 1).natAbs * δ := by
    have hb := strip_inside (δ := δ) (f := fun t => gap (loop z U (point (x 0) t 0,0))) (x 1)
      (by
        intro t ht
        simpa only [step1] using h.change (point (x 0) t 0) 0 1
          (point_le (hr 0) ((segment_abs ht).trans (hr 1)) (Nat.zero_le _))
          (Or.inr (Or.inl ⟨rfl,rfl⟩)) (by rw [step0]; exact Or.inr (Or.inl ⟨rfl,rfl⟩)))
    have ht : onTree (point (x 0) 0 0,0) := Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
    simpa only [tree_identity ht,gap_one,zero_add] using hb
  have hv := strip_inside (δ := δ) (f := fun t => gap (loop z U (point (x 0) (x 1) t,i))) (x 2)
    (by
      intro t ht
      simpa only [step2] using h.change (point (x 0) (x 1) t) i 2
        (point_le (hr 0) (hr 1) ((segment_abs ht).trans (hr 2))) (Or.inl rfl) (Or.inl rfl))
  simp only [point_eta] at hv
  have hl (j : Fin 3) := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (hr j)) hn
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · linarith only [hv,h₀,hl 1,hl 2]
  · have ht : onTree (point (x 0) (x 1) 0,1) := Or.inr (Or.inl ⟨rfl,rfl⟩)
    rw [tree_identity ht,gap_one,zero_add] at hv
    linarith only [hv,hl 2,mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hn]
  rw [tree_identity (show onTree (x,2) from Or.inl rfl),gap_one]
  positivity

theorem FlatBox.gauged (h : FlatBox z r δ U) (hn : 0 ≤ δ) (e : Edge)
    (he : size (e.1-z) ≤ r) :
    gap (gauge (treeFrame z U) U e) ≤ 2 * (r:ℝ) * δ := by
  have hh := h.tree hn he e.2
  rwa [← tree_gauge,shift_apply,add_sub_cancel,Prod.mk.eta] at hh

end KS.Axial
