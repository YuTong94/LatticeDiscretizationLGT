import KSRefinement.HalfLaw

/-!
# Scaling a cut of the tile lattice to the original fine lattice

The closed support cube of every tile in the positive half belongs
to the appropriate closed half of the fine torus. Wrapping of the
cube is accounted for by the quotient in integer division.
-/

noncomputable section
namespace KS
open Grid Cover Binary

namespace Plane
variable (P : Plane)

def placed (v : Site) (s : ℕ) : Plane := ⟨P.dir,v P.dir + (s:ℤ)*P.atCoord⟩

theorem placed_box (v x : Site) (s : ℕ) :
    (P.placed v s).box s (v+s • x) = v+s • P.box 1 x := by
  funext i
  simp only [box_apply,placed,Pi.add_apply,Pi.smul_apply]
  simp only [nsmul_eq_mul]
  split
  · subst i
    ring
  rfl

theorem scale_placed (v : Site) (s k : ℕ) :
    (P.placed v s).scale k = P.placed (k • v) (s*k) := by
  simp only [placed,scale,Pi.smul_apply]
  rw [nsmul_eq_mul,Nat.cast_mul]
  congr 1
  ring

theorem placed_add (v w : Site) (s t : ℕ) :
    (P.placed v s).placed w t = P.placed (w + t • v) (s*t) := by
  simp only [placed,Pi.add_apply,Pi.smul_apply]
  rw [nsmul_eq_mul,Nat.cast_mul]
  congr 1
  ring

end Plane
namespace Torus

theorem between {x c p s : ℤ} (hp : 0 < p) (hs : 0 ≤ s)
    (h : EvenCut.half p (x-c) = true) :
    ∃ q : ℤ, 0 ≤ s*(x-c)-2*p*s*q ∧ s*(x-c+1)-2*p*s*q ≤ p*s := by
  have hl := Int.emod_nonneg (x-c) (by omega : 2*p ≠ 0)
  have hh : (x-c)%(2*p) < p := of_decide_eq_true h
  let q := (x-c)/(2*p)
  refine ⟨q,?_⟩
  have he : (x-c)%(2*p) = x-c-2*p*q := by
    unfold q
    have := Int.emod_add_mul_ediv (x-c) (2*p)
    omega
  have hu : (x-c)%(2*p)+1 ≤ p := by omega
  rw [he] at hl hu
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl hs,mul_le_mul_of_nonneg_left hu hs]

variable {N T M L s : ℕ} [NeZero M] [NeZero L]

theorem into_zone (h : EvenSizes M L) (hn : N = M*s) (ht : T = L*s)
    (v : Site) (P : Plane) {j : Point M L} (hj : side P j = true) :
    Tile.cube (v+s • site j) 0 s ⊆ (P.placed v s).zone N T := by
  intro x hx
  obtain ⟨q,hq,hr⟩ := between (h.positive P.dir) (Int.natCast_nonneg s)
    (x := site j P.dir) (c := P.atCoord) hj
  refine ⟨q,?_⟩
  have hh := hx P.dir
  simp only [Pi.add_apply,Pi.smul_apply] at hh
  rw [nsmul_eq_mul] at hh
  simp only [Plane.placed,hn,ht,Grid.length_mul,Nat.cast_mul,← h.twice]
  constructor <;> linarith only [hq,hr,hh.1,hh.2]

end Torus
end KS
