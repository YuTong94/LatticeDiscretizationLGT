import KSRefinement.TrackBounds
import KSRefinement.TorusGrowth

/-!
# Spatial neighborhoods compared on different tori

Offsets are integer pairs. A period bound is needed only to
compare distinct single-link insertions, not to compare the
undifferentiated finite-step iterations.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Filter Topology Set Real Finset Metric Function Decay Smooth
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N M : ℕ} [NeZero N] [NeZero M] {x z : Vertex N} {y w : Vertex M}
  {p : Data N} {q : Data M} {R r s t A B C D η θ β : ℝ} {n k : ℕ}
  {e l : Link N} {i : Fin 2} {j : Fin 3}

abbrev Plane := ℤ × ℤ

def advance (x : Vertex N) (a : Plane) : Vertex N := x + ((a.1:ZMod N),(a.2:ZMod N))
def displacement (x z : Vertex N) : Plane :=
  ((z.1-x.1).valMinAbs,(z.2-x.2).valMinAbs)
def span (x z : Vertex N) := ‖displacement x z‖
def along (i : Fin 2) : Plane := if i = 0 then (1,0) else (0,1)

variable {a b : Plane}

section
omit [NeZero N] [NeZero M]

@[simp] theorem advance_zero (x : Vertex N) : advance x 0 = x := by simp [advance]

theorem advance_add (x : Vertex N) (a b : Plane) :
    advance x (a+b) = advance (advance x a) b := by
  ext <;> simp [advance,add_assoc]

theorem along_norm (i : Fin 2) : ‖along i‖ = 1 := by
  unfold along; split <;> simp [Prod.norm_def]

theorem advance_along (x : Vertex N) (i : Fin 2) : advance x (along i) = x + axis i := by
  unfold along axis advance; split <;> simp

theorem advance_back (x : Vertex N) (i : Fin 2) : advance x (-along i) = x - axis i := by
  unfold along axis advance
  split <;> ext <;> simp [sub_eq_add_neg]

@[simp] theorem recover (x z : Vertex N) : advance x (displacement x z) = z := by
  ext <;> simp [advance,displacement,ZMod.coe_valMinAbs]

theorem norm_offset (a : ℤ) : ‖a‖ = (a.natAbs : ℝ) := by
  rw [Int.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem span_eq (x z : Vertex N) :
    span x z = max (cyclic z.1 x.1) (cyclic z.2 x.2) := by
  simp only [span,displacement,Prod.norm_def,norm_offset,cyclic]

theorem span_nonneg (x z : Vertex N) : 0 ≤ span x z := norm_nonneg _

theorem span_comm (x z : Vertex N) : span x z = span z x := by
  simp only [span_eq,cyclic_comm]

theorem span_self (x : Vertex N) : span x x = 0 := by
  simp [span_eq,cyclic_self]

end

theorem small_rep {v : ℤ} (h : 2*‖v‖ < (N:ℝ)) :
    (v : ZMod N).valMinAbs = v := by
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,?_⟩
  rw [Int.norm_eq_abs] at h
  have hh : (-(N:ℝ)) < (v:ℝ)*2 ∧ (v:ℝ)*2 ≤ N :=
    ⟨by linarith only [h,neg_le_abs (v:ℝ)],by linarith only [h,le_abs_self (v:ℝ)]⟩
  exact_mod_cast hh

theorem norm_rep (v : ℤ) : ‖(v : ZMod N).valMinAbs‖ ≤ ‖v‖ := by
  by_cases hv : 2*‖v‖ < (N:ℝ)
  · rw [small_rep hv]
  rw [norm_offset,norm_offset]
  rw [norm_offset] at hv
  have hh : N ≤ 2*v.natAbs := by exact_mod_cast le_of_not_gt hv
  have ht := ZMod.natAbs_valMinAbs_le (v:ZMod N)
  exact_mod_cast (show (v:ZMod N).valMinAbs.natAbs ≤ v.natAbs by omega)

omit [NeZero N] in
theorem displacement_at (x : Vertex N) (a : Plane) :
    displacement x (advance x a) = ((a.1:ZMod N).valMinAbs,(a.2:ZMod N).valMinAbs) := by
  simp only [displacement,advance,Prod.fst_add,Prod.snd_add,add_sub_cancel_left]

theorem span_advance (x : Vertex N) (a : Plane) : span x (advance x a) ≤ ‖a‖ := by
  rw [span,displacement_at]
  exact norm_prod_le_iff.mpr ⟨(norm_rep _).trans (norm_fst_le _),(norm_rep _).trans (norm_snd_le _)⟩

theorem displacement_small (x : Vertex N) (ha : ‖a‖ ≤ R) (hn : 2*R < N) :
    displacement x (advance x a) = a := by
  rw [displacement_at,small_rep ((mul_le_mul_of_nonneg_left
    ((norm_fst_le a).trans ha) zero_le_two).trans_lt hn),small_rep ((mul_le_mul_of_nonneg_left
    ((norm_snd_le a).trans ha) zero_le_two).trans_lt hn)]

def Fits (N M : ℕ) (R : ℝ) := N = M ∨ 2*R < N ∧ 2*R < M

omit [NeZero N] [NeZero M] in
theorem Fits.symm (h : Fits N M R) : Fits M N R :=
  h.imp Eq.symm And.symm

omit [NeZero N] [NeZero M] in
theorem Fits.shrink (h : Fits N M R) (hr : r ≤ R) : Fits N M r :=
  h.imp id fun h => ⟨lt_of_le_of_lt (by linarith) h.1,lt_of_le_of_lt (by linarith) h.2⟩

theorem Fits.reps (h : Fits N M R) (x : Vertex N) (y : Vertex M) (ha : ‖a‖ ≤ R) :
    displacement x (advance x a) = displacement y (advance y a) := by
  rcases h with h|⟨hn,hm⟩
  · subst M
    rw [displacement_at,displacement_at]
  rw [displacement_small _ ha hn,displacement_small _ ha hm]

theorem Fits.equal (h : Fits N M R) (x : Vertex N) (y : Vertex M)
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    advance x a = advance x b ↔ advance y a = advance y b := by
  have he (x : Vertex N) (a b : Plane) : advance x a = advance x b ↔
      displacement x (advance x a) = displacement x (advance x b) :=
    ⟨congrArg _,fun hv => by simpa only [recover] using congrArg (advance x) hv⟩
  rw [he,h.reps x y ha,h.reps x y hb]
  exact ⟨fun hv => by simpa only [recover] using congrArg (advance y) hv,congrArg _⟩

end KS.Microscopic.Path
