import KSRefinement.AngularPrimitive

/-!
# Finite rows and translation covariance of the primitive

A translation by one parent cell on the coarse lattice acts
on the primitive by the corresponding translation on the fine
lattice. Each value uses finitely many fine links.
-/
noncomputable section
namespace KS.Flat
open Cover Stencil Cube
open scoped Classical

theorem straight_group_shift (k : ℕ) (z : Site) (A : Cochain) :
    straight^[k] (move ((2^k:ℕ) • z) A) = move z (straight^[k] A) := by
  induction k generalizing z with
  | zero => rw [pow_zero,one_smul]; rfl
  | succ k ih =>
    rw [pow_succ,mul_smul,Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    funext e
    exact straight_shift z _ _ _

theorem groupedMean_shift (k : ℕ) (z : Site) (B : Cochain) (x : Site) :
    groupedMean k (move ((2^k:ℕ) • z) B) x = groupedMean k B (z+x) := by
  induction k generalizing z x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ,mul_smul,groupedMean,groupedMean,Pi.add_apply,Pi.add_apply,
      straight_group_shift,mean_shift,ih,smul_add]

theorem groupedMean_rows (k : ℕ) : Rows (groupedMean k) := by
  induction k with
  | zero => exact fun _ => Form.zero
  | succ k ih =>
    exact fun x => ((mean_rows x).plug (straight_rows.iterate k)).add (ih (2 • x))

theorem liftPotential_rows (k : ℕ) : Rows (liftPotential k) := by
  let s := 2^k
  have h : Rows (fun A => straight^[k] A - raw^[k] A) :=
    fun e => ((straight_rows.iterate k) e).sub ((raw_rows.iterate k) e)
  have hh : Rows (fun A => A + copy s (straight^[k] A - raw^[k] A)) :=
    fun e => (Form.read e).add (((copy_rows s).comp h) e)
  exact fun x => (groupedMean_rows k (cell s x)).sub
    ((transport_form (origin s x) (offset s x)).plug hh)

theorem liftPotential_shift (k : ℕ) (z : Site) (B : Cochain) (x : Site) :
    liftPotential k (move ((2^k:ℕ) • z) B) x =
      liftPotential k B ((2^k:ℕ) • z+x) := by
  have hs : 0 < (2:ℕ)^k := by positivity
  rw [liftPotential,liftPotential,groupedMean_shift,cell_add hs,straight_group_shift,
    raw_group_shift,← potential_shift hs]
  rw [show move z (straight^[k] B) - move z (raw^[k] B) =
    move z (straight^[k] B - raw^[k] B) from rfl,copy_shift hs]
  rfl

end KS.Flat
