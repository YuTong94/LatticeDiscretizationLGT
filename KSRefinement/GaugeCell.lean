import KSRefinement.GaugeRoutes

/-!
# A gauge on one closed cell

Apply the boundary extension in the axial frame from the lower corner.
The choice of extension uses only the translated data, so it can be
used consistently on all periodic copies of the cell.
-/
noncomputable section
namespace KS.Gauge
open Wilson Cover Axial
open scoped Classical NNReal
variable {m K : ℕ} {a b x y z w : Site} {s A B δ : ℝ}

variable {g T : Frame} {P : Set Site} {U : Links}

def Small (g : Frame) (U : Links) (P : Set Site) (r : ℝ) : Prop :=
  ∀ x ∈ P, ∀ i, step x i ∈ P → gap (Axial.gauge g U (x,i)) ≤ r

theorem Shape.bound (hb : Shape s b) (hs : 0 < s) (hx : x ∈ Set.Icc 0 b) :
    (size x:ℝ) ≤ 2*s := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
    (fun i => (x i).natAbs)
  have hl : 0 ≤ x i := hx.1 i
  rw [size,hi,← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,abs_of_nonneg hl]
  apply (Int.cast_le (R := ℝ) |>.mpr (hx.2 i)).trans
  rcases hb i with he|he
  · rw [he,Int.cast_zero]; positivity
  exact he.2

theorem axial_cell (hu : Regular δ U) (hd : 0 ≤ δ) (hs : 0 < s) (hd' : s^2*δ ≤ 1)
    (hb : Shape s b) : Small (treeFrame 0 U) U (Set.Icc 0 b) (4/s) := by
  intro x hx i _
  have h := hu.tree hd 0 (x,i)
  rw [← tree_gauge,shift_apply,zero_add] at h
  apply h.trans
  change 2*(size x:ℝ)*δ ≤ _
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb.bound hs hx)
    (by norm_num : (0:ℝ) ≤ 2)) hd).trans
  rw [le_div_iff₀ hs]
  linarith

theorem link_error (g T : Frame) (U : Links) (x : Site) (i : Fin 3) :
    |gap (Axial.gauge g U (x,i)) - dist (relative g T x) (relative g T (step x i))| ≤
      gap (Axial.gauge T U (x,i)) := by
  have h := frame_error invariant g T (fun y _ => U (y,i)) x (step x i)
  rw [dist_gap _ 1,dist_gap _ 1,inv_one,mul_one,mul_one] at h
  exact h

theorem Small.relative_bound (hg : Small g U P A) (ht : Small T U P B) :
    EdgeBound (relative g T) P (A+B) := by
  intro x hx i hy
  linarith only [(abs_le.mp (link_error g T U x i)).1,ht x hx i hy,hg x hx i hy]

theorem restore_frame (ht : Small T U P A) (hg : EdgeBound g P B) :
    Small (fun x => g x * T x) U P (B+A) := by
  intro x hx i hy
  have h := (abs_le.mp (link_error (fun x => g x*T x) T U x i)).2
  simp only [relative,mul_inv_cancel_right] at h
  linarith only [h,hg x hx i hy,ht x hx i hy]

abbrev Fill := Site → Links → Frame → Frame

theorem fill_cell (ha : 0 ≤ A) :
    ∃ B : ℝ, A ≤ B ∧ ∀ s : ℝ, 0 < s → ∀ δ : ℝ, 0 ≤ δ → s^2*δ ≤ 1 → ∃ F : Fill,
      ∀ b U g, Shape s b → Regular δ U → Small g U (rim b) (A/s) →
        Set.EqOn g (F b U g) (rim b) ∧ Small (F b U g) U (Set.Icc 0 b) (B/s) := by
  obtain ⟨C,hc,he⟩ := extend_edges (show 0 ≤ A+4 by positivity)
  let B := max A (C+4)
  refine ⟨B,le_max_left ..,fun s hs δ hd hδ => ?_⟩
  have hh (b : Site) (U : Links) (g : Frame) :
      ∃ f, Shape s b → Regular δ U → Small g U (rim b) (A/s) →
        Set.EqOn g f (rim b) ∧ Small f U (Set.Icc 0 b) (B/s) := by
    by_cases h : Shape s b ∧ Regular δ U ∧ Small g U (rim b) (A/s)
    · obtain ⟨hb,hu,hg⟩ := h
      have ht := axial_cell hu hd hs hδ hb
      have hr : Small (treeFrame 0 U) U (rim b) (4/s) :=
        fun x hx i hy => ht x hx.1 i hy.1
      have hrel := hg.relative_bound hr
      rw [← add_div] at hrel
      obtain ⟨f,hf,hf'⟩ := he s hs b hb _ hrel
      refine ⟨fun x => f x * treeFrame 0 U x,fun _ _ _ => ⟨fun x hx => ?_,?_⟩⟩
      · dsimp only
        rw [← hf hx,relative,inv_mul_cancel_right]
      intro x hx i hy
      apply (restore_frame ht hf' x hx i hy).trans
      rw [← add_div]
      exact div_le_div_of_nonneg_right (le_max_right ..) hs.le
    exact ⟨g,fun hb hu hg => (h ⟨hb,hu,hg⟩).elim⟩
  choose F hF using hh
  exact ⟨F,hF⟩

end KS.Gauge
