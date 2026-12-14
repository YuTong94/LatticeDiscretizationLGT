import KSRefinement.FlatRule

/-!
# The derivative of the ordered connector in any real component
-/
noncomputable section
namespace KS.Binary
open Cover Axial Wilson
open Block (Tangent)

variable {U : ℝ → Links} {A : Variation}

theorem Varies.line_rate (h : Varies U A) (p : Q →ₗ[ℝ] ℝ) (f : ℤ → Edge) (n : ℤ) :
    ∃ b, Tangent (fun t => walk n (fun i => U t (f i))) b ∧
      p b = line n (fun i => p (A (f i))) := by
  refine Int.inductionOn' n 0 ?_ ?_ ?_
  · exact ⟨0,Tangent.one,by rw [map_zero,line_zero]⟩
  · rintro i _ ⟨b,hb,he⟩
    simp only [walk_succ,line_succ]
    exact ⟨_,hb.mul (h (f i)),by rw [map_add,he]⟩
  rintro i _ ⟨b,hb,he⟩
  simp only [walk_pred]
  refine ⟨_,hb.mul (h (f (i-1))).inv,?_⟩
  have hx := line_succ (i-1) (fun j => p (A (f j)))
  rw [sub_add_cancel] at hx
  rw [map_add,map_neg,he,hx]
  abel

theorem Varies.path_rate (h : Varies U A) (p : Q →ₗ[ℝ] ℝ) (z x : Site) :
    ∃ b, Tangent (fun t => Axial.path z (U t) x) b ∧
      p b = Flat.transport (p ∘ A) z x := by
  obtain ⟨a,ha,ha'⟩ := h.line_rate p (fun i => (z + point i 0 0,0)) (x 0)
  obtain ⟨b,hb,hb'⟩ := h.line_rate p (fun i => (z + point (x 0) i 0,1)) (x 1)
  obtain ⟨c,hc,hc'⟩ := h.line_rate p (fun i => (z + point (x 0) (x 1) i,2)) (x 2)
  refine ⟨_,(ha.mul hb).mul hc,?_⟩
  rw [map_add,map_add,ha',hb',hc']
  rfl

theorem Varies.frame_rate (h : Varies U A) (p : Q →ₗ[ℝ] ℝ)
    (z : Site) {b : Q} (hb : Tangent (fun t => frame (U t) z) b) :
    p b = Flat.mean (p ∘ A) z := by
  choose f hf he using fun j => h.path_rate p (2 • z) (offset j)
  have ht := Block.raw_tangent (v := fun t => connector (U t) z) hf
  rw [hb.rate.unique ht.rate]
  simp only [Block.average,map_sum,map_smul,he,smul_eq_mul,Flat.mean]

theorem Varies.raw_rate (h : Varies U A) (p : Q →ₗ[ℝ] ℝ) :
    ∃ B, Varies (fun t => raw (U t)) B ∧ p ∘ B = Flat.raw (p ∘ A) := by
  obtain ⟨W,hW,hr⟩ := h.raw_frame
  refine ⟨_,hr,?_⟩
  funext e
  rcases e with ⟨z,i⟩
  rw [Function.comp_apply,Flat.raw_apply]
  simp only [map_sub,map_add,h.frame_rate p _ (hW _),linear,Block.average,
    map_sum,map_smul,smul_eq_mul,Flat.straight,Function.comp_apply]

theorem Varies.group_rate (h : Varies U A) (p : Q →ₗ[ℝ] ℝ) (k : ℕ) :
    ∃ B, Varies (fun t => raw^[k] (U t)) B ∧ p ∘ B = Flat.raw^[k] (p ∘ A) := by
  induction k with
  | zero => exact ⟨A,h,rfl⟩
  | succ k ih =>
    obtain ⟨B,hb,he⟩ := ih
    simp only [Function.iterate_succ_apply',← he]
    exact hb.raw_rate p

end KS.Binary
