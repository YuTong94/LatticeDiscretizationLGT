import KSRefinement.NormalCell

/-!
# Placing the exceptional tile in one larger supercell

The origin shift is chosen separately in each coordinate. The
supercell indexed by zero then contains the whole earlier closed tile.
The same physical supercell is represented in both lattice units.
-/

noncomputable section
namespace KS.Tile
open Grid Cover Torus

theorem place {r : ℕ} (hr : 0 < r) (a : Phase) (w : Site) :
    ∃ u : Site, Fits (16*r) (r • origin a u) w := by
  let u : Site := fun i => (w i - (r:ℤ)*(4*(a i).val))/(8*r)
  refine ⟨u,?_⟩
  intro i
  let p := w i - (r:ℤ)*(4*(a i).val)
  have hp : (0:ℤ) < 8*r := by positivity
  have hh : p % (8*r) + 8*r*u i = p := Int.emod_add_mul_ediv _ _
  have hl := Int.emod_nonneg p hp.ne'
  have hu := Int.emod_lt_of_pos p hp
  simp only [Pi.smul_apply,origin_apply]
  rw [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hr' : (1:ℤ) ≤ r := by omega
  unfold p at hh hl hu
  constructor <;> linarith only [hh,hl,hu,hr']

namespace Layout
variable {N T n : ℕ} (A B : Layout N T)

theorem factor_pos (n : ℕ) : 0 < A.factor n := pow_pos (by decide) _

theorem factors (hi : A.i ≤ B.i) (hn : B.i ≤ n) : A.factor n = A.factor B.i * B.factor n := by
  rw [factor,factor,factor,← pow_add,show B.i-A.i+(n-B.i) = n-A.i by omega]

theorem exceptional_partition (hi : A.i ≤ B.i) (a : Phase) (u : Site) :
    Partition B (A.space*2) (A.time*2) (16*A.factor B.i) (A.factor B.i • origin a u) where
  even := A.even_cells
  positive := Nat.mul_pos (by decide) (A.factor_pos _)
  divides := dvd_mul_of_dvd_left (by decide) _
  origin i := by
    simp only [Pi.smul_apply]
    rw [nsmul_eq_mul]
    exact dvd_mul_of_dvd_right (origin_mod a u i) _
  width := by rw [← B.width,A.cell_width hi]
  height := by rw [← B.height,A.cell_height hi]

variable [NeZero N] [NeZero T]

def special (a b : Fin 8) (u : Site) (t : Fin (8*B.m)) (z : A.Cells) : Fin (8*B.m) :=
  B.index.symm (B.number (phase b) (copy (16*A.factor B.i)
    (A.factor B.i • origin (phase a) u) (corner (phase b) (B.index t)) (site z)))

@[simp] theorem site_zero {M L : ℕ} : site (0 : Point M L) = 0 := by
  simp [site]
  exact point_eta 0

theorem special_zero (a b : Fin 8) (u : Site) (t : Fin (8*B.m)) :
    A.special B a b u t 0 = t := by simp [special]

variable {A B} {a b : Fin 8} {u : Site} {t : Fin (8*B.m)}

def Contains (A B : Layout N T) (a b : Fin 8) (u : Site) (t : Fin (8*B.m)) :=
  Fits (16*A.factor B.i) (A.factor B.i • origin (phase a) u) (corner (phase b) (B.index t))

theorem contains_shift (A B : Layout N T) (a b : Fin 8) (t : Fin (8*B.m)) :
    ∃ u, A.Contains B a b u t :=
  place (A.factor_pos _) (phase a) (corner (phase b) (B.index t))

theorem special_injective (hi : A.i ≤ B.i) (hw : A.Contains B a b u t) :
    Function.Injective (A.special B a b u t) :=
  B.index.symm.injective.comp ((A.exceptional_partition B hi (phase a) u).number_injective
    (a := phase b) ⟨site (B.index t),rfl⟩ hw)

theorem special_pattern (hi : A.i ≤ B.i) (hn : B.i ≤ n) (hw : A.Contains B a b u t) (d : ℝ) :
    Pattern (A.factor n • origin (phase a) u) (16*A.factor n)
      (fun z : A.Cells => B.event n d b (A.special B a b u t z)) := by
  have h := (A.exceptional_partition B hi (phase a) u).event hn (b := b)
    ⟨site (B.index t),rfl⟩ hw d
  rw [smul_comm (B.factor n) (A.factor B.i),← mul_smul,mul_assoc,← A.factors B hi hn] at h
  exact h

end Layout
end KS.Tile
