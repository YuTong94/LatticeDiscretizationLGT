import KSRefinement.HardJacobian
import KSRefinement.TorusGrowth

/-!
# Common cell distance on coarse and free fine coordinates

A fine bond is assigned to the coarse cell of its tail. Multiplicities
are bounded by recording the residue, direction and color.
-/
noncomputable section
namespace KS.Flat
open Cover Cube Grid Decay Finset Real
open scoped Classical

abbrev Center (N T : ℕ) := TorusIndex T N N Unit

variable {N T k : ℕ} {L : Type}

def position (x : Point N T) : Center N T := ⟨x.1,x.2.1,x.2.2,()⟩
def mark (x : Center N T) (a : L) : TorusIndex T N N L :=
  ⟨x.first,x.second,x.third,a⟩

def coarsePos (N T : ℕ) (i : Target N T) : Center N T := position i.1.1
def finePos (N T k : ℕ) (i : Source N T k) : Center N T :=
  position (project N T (cell (2^k) (site i.1.val.1)))

theorem position_injective : Function.Injective (position (N := N) (T := T)) := by
  rintro ⟨x,a,b⟩ ⟨y,c,d⟩ h
  simpa only [position,TorusIndex.mk.injEq,Prod.mk.injEq,and_true] using h

theorem mark_injective {x y : Center N T} {a b : L} (h : mark x a = mark y b) :
    x = y ∧ a = b := by
  cases x
  cases y
  simp only [mark,TorusIndex.mk.injEq] at h ⊢
  exact ⟨⟨h.1,h.2.1,h.2.2.1,trivial⟩,h.2.2.2⟩

theorem cyclic_cast {n : ℕ} [NeZero n] (u v : ℤ) :
    cyclic (u : ZMod n) (v : ZMod n) ≤ ((u-v).natAbs : ℝ) := by
  have hn (m : ℕ) : (m : ZMod n).valMinAbs.natAbs ≤ m := by
    rw [ZMod.valMinAbs_natAbs_eq_min,ZMod.val_natCast]
    exact (min_le_left _ _).trans (Nat.mod_le _ _)
  rw [cyclic,← Int.cast_sub,Nat.cast_le]
  rcases (u-v).natAbs_eq with he|he
  · conv_lhs => rw [he,Int.cast_natCast]
    exact hn _
  conv_lhs => rw [he,Int.cast_neg,Int.cast_natCast,ZMod.natAbs_valMinAbs_neg]
  exact hn _

variable [NeZero N] [NeZero T]

theorem dist_project (N T : ℕ) [NeZero N] [NeZero T] (x y : Site) :
    dist (position (project N T x)) (position (project N T y)) ≤ (size (x-y) : ℝ) := by
  have h (n : ℕ) [NeZero n] (i : Fin 3) :
      cyclic (x i : ZMod n) (y i : ZMod n) ≤ (size (x-y):ℝ) :=
    (cyclic_cast _ _).trans (Nat.cast_le.mpr (coord_le (x-y) i))
  exact max_le (h T 0) (max_le (h N 1) (h N 2))

theorem fine_center {i : Source N T k} {x : Site} (h : project (N*2^k) (T*2^k) x = i.1.val.1) :
    finePos N T k i = position (project N T (cell (2^k) x)) :=
  congrArg position (Cube.split (by positivity : 0 < (2:ℕ)^k) ((project_site _).trans h.symm)).1

abbrev Label := Fin 3 × Fin 3

def coarseTag (i : Target N T) : Label := (i.1.2,i.2)

def fineTag (i : Source N T k) : Residue (2^k) × Label :=
  ⟨(as_residue (by positivity : 0 < (2:ℕ)^k) (site i.1.val.1)).choose, i.1.val.2,i.2⟩

omit [NeZero N] [NeZero T] in
theorem coarse_injective (N T : ℕ) :
    Function.Injective (fun i : Target N T => mark (coarsePos N T i) (coarseTag i)) := by
  intro i j h
  obtain ⟨he,hb⟩ := mark_injective h
  have hf := congrArg Prod.fst hb
  have hg := congrArg Prod.snd hb
  exact Prod.ext (Prod.ext (position_injective he) hf) hg

theorem fine_injective (N T k : ℕ) [NeZero N] [NeZero T] :
    Function.Injective (fun i : Source N T k => mark (finePos N T k i) (fineTag i)) := by
  intro i j h
  obtain ⟨he,hb⟩ := mark_injective h
  have he' := position_injective he
  have hs : 0 < (2:ℕ)^k := by positivity
  have hr (a : Source N T k) : toSite (fineTag a).1 = offset (2^k) (site a.1.val.1) :=
    (as_residue hs _).choose_spec
  have ho := congrArg (fun p => toSite p.1) hb
  dsimp only at ho
  rw [hr,hr] at ho
  have hc (x : Site) : project (N*2^k) (T*2^k) x =
      project _ _ ((2^k:ℕ) • cell (2^k) x) + project _ _ (offset (2^k) x) := by
    rw [← project_add, ← origin, origin_add]
  have hx : i.1.val.1 = j.1.val.1 := by
    rw [← project_site i.1.val.1, ← project_site j.1.val.1, hc, hc (site j.1.val.1),
      ho,same_scale he' (2^k)]
  have hf := congrArg (fun p => p.2.1) hb
  have hg := congrArg (fun p => p.2.2) hb
  exact Prod.ext (Subtype.ext (Prod.ext hx hf)) hg

end KS.Flat
