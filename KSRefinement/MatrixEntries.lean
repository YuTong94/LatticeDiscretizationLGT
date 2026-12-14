import KSRefinement.HardJacobian

/-!
# Entry bounds uniform in both periods

The error bound on the composition is tunable. Local support estimates
will turn this into a bound in both Schur norms.
-/
noncomputable section
namespace KS
open Cover Cube Axial
open Grid (Repeats site project_site)
open scoped Classical Matrix

theorem Axial.Regular.weaken {r s : ℝ} {B : Links} (h : Axial.Regular r B) (hrs : r ≤ s) :
    Axial.Regular s B := fun x i j => (h x i j).trans hrs

namespace Flat

theorem lift_size (k : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ B Y, InBox 1 Y → InBox M (twisted k B Y) := by
  let s := (2:ℕ)^k
  let f (p : Links × Coordinates) (i : Residue s × Fin 3) := twisted k p.1 p.2 (toSite i.1,i.2)
  have hc : Continuous f :=
    continuous_pi fun i => (continuous_apply (toSite i.1,i.2)).comp (twisted_continuous k)
  obtain ⟨M,hm⟩ := (isCompact_univ.prod (box_compact 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|M|+1,by positivity,?_⟩
  rintro B Y hy ⟨x,i⟩
  obtain ⟨a,ha⟩ := as_residue (show 0 < s by unfold s; positivity) x
  let v := cell s x
  let p := (Binary.translate v B, moveBy v Y)
  have he : f p (a,i) = twisted k B Y (x,i) := by
    dsimp only [f,p]
    rw [twisted_move,moveBy,shift_apply,ha]
    exact congrArg (fun z => twisted k B Y (z,i)) (origin_add s x)
  rw [← he]
  exact (norm_le_pi_norm (f p) (a,i)).trans
    ((hm p ⟨Set.mem_univ _,hy.move v⟩).trans ((le_abs_self _).trans (by linarith)))

theorem push_size (k : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
    ∀ B i j, |pushMatrix N T k B i j| ≤ M := by
  obtain ⟨M,hm,h⟩ := lift_size k
  refine ⟨M,hm,?_⟩
  intro N T _ _ B i j
  exact entry_of_box (h B _ ((feed_bound (unit j)).mono (unit_le j)))
    (site i.1.val.1,i.1.val.2) i.2

theorem jacobian_size (k : ℕ) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ B, Axial.Regular r B → ∀ x : Source N T k → ℝ, ‖x‖ ≤ r →
        DifferentiableAt ℝ (hard N T k B) x ∧ ∀ i j, |hardMatrix N T k B x i j| ≤ M := by
  obtain ⟨r,M,hr,hm,h⟩ := variation_size k
  obtain ⟨s,hs,hd⟩ := box_diff k
  refine ⟨min r s,M,lt_min hr hs,hm,?_⟩
  intro N T _ _ B hb x hx
  have he := hd N T B (hb.weaken (min_le_right ..)) x (hx.trans (min_le_right ..))
  refine ⟨he,fun i j => ?_⟩
  rw [hardMatrix_entry he]
  exact entry_of_box (h _ _ _ (hb.weaken (min_le_left ..))
    ((in_array x).mono (hx.trans (min_le_left ..))) ((in_array (unit j)).mono (unit_le j))) _ _

theorem jacobian_change (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ B, Axial.Regular r B → ∀ x : Source N T k → ℝ, ‖x‖ ≤ r →
        ∀ i j, |(hardMatrix N T k B x - hardMatrix N T k B 0) i j| ≤ ε := by
  obtain ⟨r,hr,h⟩ := variation_change k hε
  obtain ⟨s,hs,hd⟩ := box_diff k
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro N T _ _ B hb x hx i j
  have he := hd N T B (hb.weaken (min_le_right ..))
  rw [Matrix.sub_apply,hardMatrix_entry (he x (hx.trans (min_le_right ..))),
    hardMatrix_entry (he 0 (by rw [norm_zero]; exact hs.le)),array_zero]
  exact entry_of_box (h _ _ _ (hb.weaken (min_le_left ..))
    ((in_array x).mono (hx.trans (min_le_left ..))) ((in_array (unit j)).mono (unit_le j)))
    (site i.1.1,i.1.2) i.2

theorem jacobian_defect (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ B, Repeats N T B → Axial.Regular r B → ∀ x : Source N T k → ℝ, ‖x‖ ≤ r →
        ∀ i j : Target N T, |(hardMatrix N T k B x * pushMatrix N T k B -
          (1 : Matrix (Target N T) (Target N T) ℝ)) i j| ≤ ε := by
  obtain ⟨r,hr,h⟩ := section_error k hε
  obtain ⟨s,hs,hd⟩ := box_diff k
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro N T _ _ B hp hb x hx i j
  have he := hd N T B (hb.weaken (min_le_right ..)) x (hx.trans (min_le_right ..))
  have hh := entry_of_box (h _ _ _ (hb.weaken (min_le_left ..))
    ((in_array x).mono (hx.trans (min_le_left ..))) ((feed_bound (unit j)).mono (unit_le j)))
    (site i.1.1,i.1.2) i.2
  have hc : (hardMatrix N T k B x * pushMatrix N T k B) i j =
      (hardMatrix N T k B x *ᵥ push k B (unit j)) i := rfl
  rw [Matrix.sub_apply,hc,hardMatrix_apply he,array_push hp]
  simpa only [Pi.sub_apply,feed,project_site,Prod.mk.eta,unit,Pi.single_apply,
    Matrix.one_apply] using hh

end Flat
end KS
