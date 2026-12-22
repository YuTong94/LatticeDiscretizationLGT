import KSRefinement.TreeCoordinates

/-!
# Size and location of the tree filling

Each edge and face is indexed by its base vertex. The radius is the
maximum absolute coordinate relative to the root. Half-open child boxes
are placed at offsets in [0,n) in each direction. The comparison of
centers loses at most one coarse lattice unit.
-/

noncomputable section
namespace KS.Cover
open Finset Rooted

def size (x : Site) : ℕ := univ.sup fun i => (x i).natAbs

def edgeRadius (e : Edge) : ℕ := size e.1

theorem coord_le (x : Site) (i : Fin 3) : (x i).natAbs ≤ size x :=
  le_sup (f := fun i => (x i).natAbs) (mem_univ i)

theorem point_le {a b c : ℤ} {D : ℕ} (ha : a.natAbs ≤ D)
    (hb : b.natAbs ≤ D) (hc : c.natAbs ≤ D) : size (point a b c) ≤ D := by
  apply Finset.sup_le_iff.mpr
  intro i _
  fin_cases i
  · exact ha
  · exact hb
  exact hc

theorem size_add (x y : Site) : size (x+y) ≤ size x + size y := by
  apply Finset.sup_le_iff.mpr
  intro i _
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (coord_le x i) (coord_le y i))

/-- A finite plaquette list with multiplicities and a signed Stokes bound. -/
structure Patch (e : Edge) where
  s : Finset (ℤ ⊕ ℤ)
  face : ℤ ⊕ ℤ → Face
  count : s.card ≤ 2 * edgeRadius e
  inside : ∀ j ∈ s, size (face j).1 ≤ edgeRadius e
  stokes : ∀ A : Field, |tree A e| ≤ ∑ j ∈ s, |curl A (face j)|

def patch0 (a b c : ℤ) : Patch (point a b c,0) where
  s := (segment b).disjSum (segment c)
  face := Sum.elim (fun i => (point a i 0,0,1)) (fun i => (point a b i,0,2))
  count := by
    rw [card_disjSum,card_segment,card_segment,two_mul]
    exact Nat.add_le_add (coord_le (point a b c) 1) (coord_le (point a b c) 2)
  inside := by
    rintro (i|i) hi
    · exact point_le (coord_le (point a b c) 0)
        ((segment_abs (inl_mem_disjSum.mp hi)).trans (coord_le (point a b c) 1)) (Nat.zero_le _)
    exact point_le (coord_le (point a b c) 0) (coord_le (point a b c) 1)
      ((segment_abs (inr_mem_disjSum.mp hi)).trans (coord_le (point a b c) 2))
  stokes := by
    intro A
    rw [tree0,sum_disjSum]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (abs_line _ _) (abs_line _ _)

def patch1 (a b c : ℤ) : Patch (point a b c,1) where
  s := (∅ : Finset ℤ).disjSum (segment c)
  face := Sum.elim (fun _ => (0,0,1)) (fun i => (point a b i,1,2))
  count := by
    rw [card_disjSum,card_empty,zero_add,card_segment,two_mul]
    exact (coord_le (point a b c) 2).trans (Nat.le_add_right _ _)
  inside := by
    rintro (i|i) hi
    · simp at hi
    exact point_le (coord_le (point a b c) 0) (coord_le (point a b c) 1)
      ((segment_abs (inr_mem_disjSum.mp hi)).trans (coord_le (point a b c) 2))
  stokes := by
    intro A
    rw [tree1,abs_neg,sum_disjSum,sum_empty,zero_add]
    exact abs_line _ _

def patch2 (a b c : ℤ) : Patch (point a b c,2) where
  s := ∅
  face := fun _ => (0,0,1)
  count := by simp
  inside := by simp
  stokes := by simp [tree2]

def patch (e : Edge) : Patch e := by
  rcases e with ⟨x,i⟩
  rw [← point_eta x]
  refine Fin.cases (motive := fun i => Patch (point (x 0) (x 1) (x 2),i))
    (patch0 _ _ _) ?_ i
  intro j
  refine Fin.cases (motive := fun j : Fin 2 => Patch (point (x 0) (x 1) (x 2),j.succ))
    (patch1 _ _ _) ?_ j
  intro l
  rw [show l = 0 from Fin.ext (by omega)]
  exact patch2 _ _ _

/-- A child displacement as seen from its ancestor cell. -/
abbrev Child (n : ℕ) := Fin 3 → Fin n

def anchor {n : ℕ} (u : Child n) : Site := fun i => ((u i).val : ℤ)

def ancestor {n : ℕ} (u : Child n) (x : Site) : Site :=
  fun i => (x i + anchor u i) / (n : ℤ)

private theorem div_bound {n : ℕ} (hn : 0 < n) (u : Fin n) (x : ℤ) :
    ((x + (u.val : ℤ)) / (n:ℤ)).natAbs * n ≤ x.natAbs + n := by
  let a := x + (u.val:ℤ)
  have hp : (0:ℤ) < n := by exact_mod_cast hn
  have h := Int.mul_ediv_add_emod a n
  have hm := Int.emod_nonneg a hp.ne'
  have ht := Int.emod_lt_of_pos a hp
  have h₁ : (n:ℤ) * (a / n) = a - a % n := by omega
  have hh : ((n:ℤ) * (a / n)).natAbs ≤ x.natAbs + n := by
    rw [h₁]
    have ht' : (u.val:ℤ) < n := by exact_mod_cast u.isLt
    rw [show a - a % n = x + ((u.val:ℤ)-a%n) by unfold a; ring]
    apply (Int.natAbs_add_le _ _).trans
    apply Nat.add_le_add_left
    omega
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_comm] at hh
  exact hh

theorem ancestor_bound {n : ℕ} (hn : 0 < n) (u : Child n) (x : Site) :
    (size (ancestor u x):ℝ) ≤ (size x:ℝ)/n + 1 := by
  obtain ⟨i,_,he⟩ := univ.exists_mem_eq_sup univ_nonempty (fun i => (ancestor u x i).natAbs)
  have h : size (ancestor u x) * n ≤ size x + n := by
    unfold size
    rw [he]
    exact (div_bound hn (u i) (x i)).trans (Nat.add_le_add_right (coord_le _ _) _)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← div_self hp.ne',← add_div,le_div_iff₀ hp]
  exact_mod_cast h

def distTo {n : ℕ} (u : Child n) (f : Face) (e : Edge) : ℕ :=
  size (e.1 - ancestor u f.1)

theorem center_bound {n : ℕ} (hn : 0 < n) (u : Child n) (f : Face) (e : Edge)
    {D : ℕ} (hd : size f.1 ≤ D) :
    (edgeRadius e:ℝ) ≤ distTo u f e + (D:ℝ)/n + 1 := by
  have h := size_add (e.1 - ancestor u f.1) (ancestor u f.1)
  rw [sub_add_cancel] at h
  rw [add_assoc]
  refine le_trans (by exact_mod_cast h :
    (edgeRadius e:ℝ) ≤ distTo u f e + (size (ancestor u f.1) : ℝ)) ?_
  exact add_le_add_right ((ancestor_bound hn u f.1).trans (add_le_add_left
    (div_le_div_of_nonneg_right (by exact_mod_cast hd) (by positivity)) _)) _

end KS.Cover
