import KSRefinement.AngularGrid

/-!
# An explicit primitive of the change from averaged to tree-fixed lift

The raw blocking rule needs one correction potential per binary level.
The second potential is the axial integral on the final tree.
-/
noncomputable section
namespace KS.Flat
open Cover Stencil Cube

def groupedMean : ℕ → Cochain → Site → ℝ
  | 0, _ => 0
  | k+1, B => mean (straight^[k] B) + fun x => groupedMean k B (2 • x)

theorem groupedMean_grad (k : ℕ) (B : Cochain) :
    straight^[k] B - raw^[k] B = grad (groupedMean k B) := by
  induction k with
  | zero =>
    funext e
    simp [groupedMean,grad]
  | succ k ih =>
    have h := congrArg raw ih
    rw [raw_rows.minus,raw_grad] at h
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' raw,groupedMean]
    have hh (a b : Site → ℝ) : grad (a+b) = grad a + grad b := by
      funext e
      simp only [grad,Pi.add_apply]
      abel
    rw [hh,← h]
    unfold raw
    abel

def liftPotential (k : ℕ) (B : Cochain) (x : Site) :=
  groupedMean k B (cell (2^k) x) -
    potential (2^k) (B + copy (2^k) (straight^[k] B - raw^[k] B)) x

theorem liftPotential_grad (k : ℕ) {A B : Cochain} (h : straight^[k] B = A) :
    restore k A B = B + grad (liftPotential k B) := by
  rw [← h,restore,fix]
  have hw := congrArg (copy (2^k)) (groupedMean_grad k B)
  rw [copy_grad (by positivity)] at hw
  funext e
  simp only [liftPotential,grad,Pi.sub_apply,Pi.add_apply]
  have hx := congrFun hw e
  simp only [grad] at hx
  rw [hx]
  abel

end KS.Flat
