import KSRefinement.CurlEstimate
import KSRefinement.ChildPaths

/-!
# Translating a full lift to any fine child

The columns are relative to the coarse root. The rows are relative to
the particular fine descendant. Exact composition uses a single change
of the intermediate origin.
-/

noncomputable section
namespace KS.Cover

variable {s d n : ℕ} {P Q R : Edge → Edge → ℝ} {α A : ℝ}

theorem shift_apply (z x : Site) (i : Fin 3) : shift z (x,i) = (z+x,i) := rfl

theorem shift_step (z x : Site) (i : Fin 3) : z + step x i = step (z+x) i :=
  (add_assoc z x _).symm

def move (u : Child n) (P : Edge → Edge → ℝ) (i : Edge) := P (shift (anchor u) i)

theorem GaugeRows.move (h : GaugeRows P) (u : Child n) : GaugeRows (Cover.move u P) := by
  intro x
  obtain ⟨g,hg⟩ := h x
  refine ⟨fun y => g (anchor u + y),?_⟩
  rintro ⟨y,i⟩
  simpa only [Cover.move,shift_apply,grad,shift_step] using hg (shift (anchor u) (y,i))

def Differences (α A : ℝ) (n : ℕ) (P : Edge → Edge → ℝ) : Prop :=
  ∀ (x : Site) (i j : Fin 3) (e : Edge),
    |P (step x i,j) e - P (x,j) e| ≤ A * (n:ℝ)^(-2:ℝ) *
      Real.exp (-α * size (e.1 - fun k => x k / (n:ℤ)))

theorem Differences.move (h : Differences α A n P) (u : Child n) :
    GradientBound α A u (Cover.move u P) := by
  intro x i j e
  have he : ancestor u x = (fun k => (anchor u + x) k / (n:ℤ)) := by
    funext k
    simp only [ancestor,Pi.add_apply,add_comm]
  simpa only [Cover.move,shift_apply,shift_step,he] using h (anchor u + x) i j e

def Covariant (n : ℕ) (P : Edge → Edge → ℝ) : Prop :=
  ∀ z i j, P (shift (n • z) i) (shift z j) = P i j

theorem offset_cons (w : Fin d → Child s) (c : Child s) :
    anchor (box (d+1) (Fin.cons c w)) = s^d • anchor c + anchor (box d w) := by
  funext i
  simp only [anchor,box_cons,Nat.cast_add,Nat.cast_mul,Pi.add_apply,Pi.smul_apply,
    nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,add_comm]

theorem offset_single (c : Child s) : anchor (box 1 (fun _ => c)) = anchor c := by
  funext i
  have he : (fun _ : Fin 1 => c) = Fin.cons c (fun _ : Fin 0 => c) := by
    funext j
    fin_cases j
    rfl
  rw [he,offset_cons]
  simp [anchor,box]

theorem move_compose (h : Covariant (s^d) P)
    (he : ∀ i j, HasSum (fun e => P i e * Q e j) (R i j))
    (w : Fin d → Child s) (c : Child s) (i j : Edge) :
    HasSum (fun e => move (box d w) P i e * move (box 1 (fun _ => c)) Q e j)
      (move (box (d+1) (Fin.cons c w)) R i j) := by
  refine ((shift (anchor c)).hasSum_iff.mpr
    (he (shift (anchor (box (d+1) (Fin.cons c w))) i) j)).congr_fun ?_
  intro e
  have hh : shift (anchor (box (d+1) (Fin.cons c w))) i =
      shift (s^d • anchor c) (shift (anchor (box d w)) i) := by
    rcases i with ⟨x,k⟩
    simp only [offset_cons,shift_apply,add_assoc]
  simp only [Function.comp_def,move,offset_single,hh,h _ _ _]

end KS.Cover
