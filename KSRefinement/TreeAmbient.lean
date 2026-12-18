import KSRefinement.PhysicalRay

/-!
# The truncated axial field in the Taylor tensor space

All retained legs are measured on the cover. Evaluating the full
multilinear form on the truncated field is exactly the near tensor
sum, even though the full tensor can have infinite support.
-/
noncomputable section
namespace KS.Axial
open Cover Rooted Tile Tile.Box Cube
open scoped Classical
variable {μ R b : ℝ} {k : ℕ} {z : Site} {U : Links}

abbrev LogField := Ambient Component

def angles (x : LogField) : Angles := fun e i => x (e,i)

theorem angles_small {x : LogField} (h : ‖x‖ ≤ b) : Small b (angles x) :=
  fun e => (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).mpr fun i =>
    (lp.norm_apply_le_norm (by simp) x (e,i)).trans h

theorem angles_smul (x : LogField) (t : ℝ) : angles (t • x) = t • angles x := rfl

def cutField (R : ℝ) (z : Site) (U : Links) : LogField :=
  ⟨fun e => treeInput R z U e.1 e.2,memℓp_infty ⟨amplitude,by
    rintro _ ⟨e,rfl⟩
    simp only [treeInput]
    split
    · exact color_le U z e
    simpa using amplitude_pos.le⟩⟩

theorem angles_cut (R : ℝ) (z : Site) (U : Links) :
    angles (cutField R z U) = treeInput R z U := rfl

theorem norm_cut (hb : 0 ≤ b) (h : Small b (treeInput R z U)) :
    ‖cutField R z U‖ ≤ b := by
  apply lp.norm_le_of_forall_le hb
  intro e
  exact (norm_le_pi_norm _ e.2).trans (h e.1)

def Independent (x : LogField) :=
  ∀ e : Component, onTree e.1 → x e = 0

def LocalField (x : LogField) :=
  Independent x ∧ ∃ r : ℝ, ∀ e : Component, r < (Cover.radius e:ℝ) → x e = 0

theorem cut_apply (R : ℝ) (z : Site) (U : Links) (e : Component) :
    cutField R z U e = if (Cover.radius e:ℝ) ≤ R then color z e U else 0 := by
  change treeInput R z U e.1 e.2 = _
  unfold treeInput Cover.radius edgeRadius
  split <;> rfl

theorem cut_local (R : ℝ) (z : Site) (U : Links) : LocalField (cutField R z U) := by
  refine ⟨fun e h => ?_,R,fun e h => ?_⟩
  · rw [cut_apply,color_tree h,ite_self]
  rw [cut_apply,ite_eq_right (not_le.mpr h)]

theorem cut_product (hr : 0 ≤ R) (z : Site) (U : Links) (x : Tuple k) :
    ∏ i, cutField R z U (x i) =
      if (rangeOf x:ℝ) ≤ R then monomial z x U else 0 := by
  split
  next h =>
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [cut_apply,ite_eq_left ((Nat.cast_le.mpr (le_radius Cover.radius x i)).trans h)]
  next h =>
    have hh : ∃ i, R < (Cover.radius (x i):ℝ) := by
      by_contra! he
      apply h
      unfold rangeOf Rooted.radius
      rw [← Nat.le_floor_iff hr]
      exact Finset.sup_le (fun i _ => (Nat.le_floor_iff hr).mpr (he i))
    obtain ⟨i,hi⟩ := hh
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [cut_apply,ite_eq_right (not_le.mpr hi)])

theorem near_form (hm : 0 < μ) (hr : 0 ≤ R) (v : Coeff Component k) (z : Site) (U : Links) :
    near μ R v z U = form hm 0 Cover.radius k v (fun _ => cutField R z U) := by
  apply HasSum.tsum_eq
  refine (form_sum hm 0 Cover.radius v (fun _ => cutField R z U)).congr_fun fun x => ?_
  simp only [Rooted.growth,pow_zero,one_mul,cut_product hr,summand,iter,show rangeOf (k := k) = Rooted.radius Cover.radius from rfl]
  split <;> simp [mul_assoc]

end KS.Axial
