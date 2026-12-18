import KSRefinement.PeriodicTwist

/-!
# From variations on the cover to the finite derivative matrix
-/
noncomputable section
namespace KS.Flat
open Cover Cube Axial Grid
open scoped Classical Matrix

variable {N T k : ℕ} [NeZero N] [NeZero T] {B : Links} {x : Source N T k → ℝ}

def hardMatrix (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) (x : Source N T k → ℝ) :=
  jacobian (hard N T k B) x

theorem array_add (u v : Source N T k → ℝ) : array (u+v) = array u + array v := by
  funext e
  exact map_add (localColor N T k e) u v

theorem array_line (x y : Source N T k → ℝ) (t : ℝ) :
    array (x + t • y) = array x + t • array y := by
  rw [array_add]
  exact congrArg (array x + ·) (funext (array_smul y t))

theorem hardMatrix_apply (h : DifferentiableAt ℝ (hard N T k B) x)
    (v : Source N T k → ℝ) (e : Target N T) :
    (hardMatrix N T k B x *ᵥ v) e =
      variation k B (array x) (array v) (site e.1.1,e.1.2) e.2 := by
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have he : HasFDerivAt (hard N T k B) (fderiv ℝ (hard N T k B) x) (x + (0:ℝ) • v) := by
    rw [zero_smul,add_zero]
    exact h.hasFDerivAt
  have ha := (hasDerivAt_pi.mp (he.comp_hasDerivAt 0 hd) e).deriv
  rw [hardMatrix,jacobian_apply]
  simpa only [Function.comp_def,hard,array_line,variation] using ha.symm

theorem hardMatrix_entry (h : DifferentiableAt ℝ (hard N T k B) x)
    (e : Target N T) (a : Source N T k) :
    hardMatrix N T k B x e a =
      variation k B (array x) (array (unit a)) (site e.1.1,e.1.2) e.2 := by
  rw [← hardMatrix_apply h]
  simp [unit,Matrix.mulVec,dotProduct,Pi.single_apply]

theorem unit_le {I : Type} [Fintype I] [DecidableEq I] (i : I) : ‖unit i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  simp only [unit,Pi.single_apply]
  split <;> simp

theorem box_diff (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Axial.Regular r B →
      ∀ x : Source N T k → ℝ, ‖x‖ ≤ r → DifferentiableAt ℝ (hard N T k B) x := by
  obtain ⟨r,hr,h⟩ := smooth_box k
  refine ⟨r,hr,?_⟩
  intro N T _ _ B hb x hx
  exact (h N T B hb x hx 1).differentiableAt (by simp)

theorem in_array (x : Source N T k → ℝ) : InBox ‖x‖ (array x) := array_bound x

theorem entry_of_box {X : Coordinates} {r : ℝ} (h : InBox r X) (e : Edge) (i : Fin 3) :
    |X e i| ≤ r :=
  (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm _ _).trans (h e))

end KS.Flat
