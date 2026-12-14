import KSRefinement.CubeGeometry

/-!
# Tree fixing inside each half-open cube

The vertex changes are identity at the anchors, so the raw grouped
map is unchanged. Coarse gauge changes act on the reference links
and on the fixed field through the same lifted frame.
-/
noncomputable section
namespace KS.Cube
open Cover Axial
open scoped Classical

def frame (s : ℕ) (U : Links) : Frame := fun x => path (origin s x) U (offset s x)

def fixed (s : ℕ) (U : Links) := Axial.gauge (frame s U) U

def reference (s : ℕ) (B : Links) : Links := by
  classical
  exact fun e => if crosses s e.1 e.2 then B (cell s e.1,e.2) else 1

variable {s : ℕ} {x : Site} {i : Fin 3}

theorem frame_anchor (s : ℕ) (U : Links) (z : Site) : frame s U (s • z) = 1 := by
  rw [frame,anchor_offset,path_zero]

theorem frame_gauge (s : ℕ) (U : Links) (g : Frame) (x : Site) :
    frame s (Axial.gauge g U) x = g (origin s x) * frame s U x * (g x)⁻¹ := by
  rw [frame,path_gauge,origin_add]
  rfl

theorem fixed_gauge (s : ℕ) (U : Links) (g : Frame) :
    fixed s (Axial.gauge g U) = Axial.gauge (g ∘ origin s) (fixed s U) := by
  funext e
  simp only [fixed,Axial.gauge,frame_gauge,Function.comp_apply]
  group

theorem fixed_raw (k : ℕ) (U : Links) :
    Binary.raw^[k] (fixed (2^k) U) = Binary.raw^[k] U := by
  funext e
  simp only [fixed,Binary.raw_iterate,Axial.gauge,Binary.pull_apply,frame_anchor,inv_one,one_mul,mul_one]

theorem fixed_internal (hs : 0 < s) (U : Links) (hi : ¬ crosses s x i) :
    fixed s U (x,i) = loop (origin s x) U (offset s x,i) := by
  have he : origin s (step x i) = origin s x := by rw [origin,origin,inside hs hi]
  simp only [fixed,Axial.gauge,frame,he,inside_offset hs hi,loop,shift_apply,origin_add]

theorem fixed_tree (hs : 0 < s) (U : Links) (hi : ¬ crosses s x i)
    (ht : onTree (offset s x,i)) : fixed s U (x,i) = 1 :=
  (fixed_internal hs U hi).trans (tree_identity ht _ _)

theorem ref_edge (s : ℕ) (B : Links) (h : crosses s x i) :
    reference s B (x,i) = B (cell s x,i) := by simp [reference,h]

theorem ref_inside (s : ℕ) (B : Links) (h : ¬ crosses s x i) :
    reference s B (x,i) = 1 := by simp [reference,h]

theorem ref_gauge (hs : 0 < s) (B : Links) (g : Frame) :
    reference s (Axial.gauge g B) = Axial.gauge (g ∘ cell s) (reference s B) := by
  funext ⟨x,i⟩
  by_cases h : crosses s x i
  · simp only [ref_edge _ _ h,Axial.gauge,Function.comp_apply,across hs h]
  simp [ref_inside _ _ h,Axial.gauge,inside hs h]

theorem ref_face (hs : 0 < s) (B : Links) (x : Site) (i j : Fin 3) :
    face (reference s B) x i j =
      if crosses s x i ∧ crosses s x j
        then face B (cell s x) i j else 1 := by
  by_cases hij : i = j
  · subst j
    simp
  have hi := transverse s x hij
  have hj := transverse s x (Ne.symm hij)
  by_cases h : crosses s x i <;> by_cases k : crosses s x j
  · simp [face,ref_edge _ _ h,ref_edge _ _ k,ref_edge _ _ (hi.mpr h),
      ref_edge _ _ (hj.mpr k),across hs h,across hs k,h,k]
  · simp [face,ref_edge _ _ h,ref_inside _ _ k,ref_edge _ _ (hi.mpr h),
      ref_inside _ _ (mt hj.mp k),inside hs k,h,k]
  · simp [face,ref_inside _ _ h,ref_edge _ _ k,ref_inside _ _ (mt hi.mp h),
      ref_edge _ _ (hj.mpr k),inside hs h,h]
  simp [face,ref_inside _ _ h,ref_inside _ _ k,ref_inside _ _ (mt hi.mp h),
    ref_inside _ _ (mt hj.mp k),h]

theorem ref_regular {δ : ℝ} {B : Links} (hs : 0 < s) (hb : Axial.Regular δ B) (hδ : 0 ≤ δ) :
    Axial.Regular δ (reference s B) := by
  intro x i j
  rw [ref_face hs]
  split
  · exact hb _ _ _
  rwa [gap_one]

end KS.Cube
