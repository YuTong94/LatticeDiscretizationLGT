import KSRefinement.AliasSymmetry

/-!
# Covariance of the constrained inverse under alias permutations
-/

noncomputable section
namespace KS.Strip.Relabel
open Fiber Finset Real Metric

variable {N : ℕ} {u z : Point} (S : Relabel N u z)

def vectors : Vector ≃ Vector where
  toFun v := eu fun i => S.φ (v i)
  invFun v := eu fun i => S.φ.symm (v i)
  left_inv v := by apply PiLp.ext; simp
  right_inv v := by apply PiLp.ext; simp

def fields : Links N ≃ Links N where
  toFun x := eu fun e => S.φ (x (S.σ.symm e.1,e.2))
  invFun x := eu fun e => S.φ.symm (x (S.σ e.1,e.2))
  left_inv x := by
    apply PiLp.ext
    rintro ⟨m,i⟩
    simp only [eu_apply,AlgEquiv.symm_apply_apply]
    exact congrArg (fun l => x (l,i)) (S.σ.symm_apply_apply m)
  right_inv x := by
    apply PiLp.ext
    rintro ⟨m,i⟩
    simp only [eu_apply,AlgEquiv.apply_symm_apply]
    exact congrArg (fun l => x (l,i)) (S.σ.apply_symm_apply m)

def pairs := Equiv.prodCongr S.fields S.vectors

theorem vectors_apply (v : Vector) (i : Dir) : S.vectors v i = S.φ (v i) := rfl

theorem fields_apply (x : Links N) (m : Alias N) (i : Dir) :
    S.fields x (S.σ m,i) = S.φ (x (m,i)) := by
  exact congrArg (fun l => S.φ (x (l,i))) (S.σ.symm_apply_apply m)

theorem flux_eq (x : Links N) (m : Alias N) :
    flux N z (S.fields x) (S.σ m) = S.φ (flux N u x m) := by
  simp only [flux_apply,S.difference,S.fields_apply,map_sum,map_mul]

theorem row_eq (x : Links N) : row N z (S.fields x) = S.φ (row N u x) := by
  rw [row_apply,← Equiv.sum_comp S.σ]
  simp only [row_apply,S.gram_eq,S.vertices,S.flux_eq,map_mul,map_sum,map_inv₀]

theorem elastic_eq (c : ℝ) (x : Links N) (m : Alias N) (i : Dir) :
    elastic N c z (S.fields x) (S.σ m,i) = S.φ (elastic N c u x (m,i)) := by
  simp only [elastic,fromFaces,ContinuousLinearMap.comp_apply,reverse_apply,faceMap_apply,
    rotate_apply,S.weights,S.difference,S.fields_apply,map_sum,map_div₀,map_sub,map_mul,S.real]

theorem elliptic_eq (c : ℝ) (x : Links N) (m : Alias N) (i : Dir) :
    elliptic N c z (S.fields x) (S.σ m,i) = S.φ (elliptic N c u x (m,i)) := by
  simp only [elliptic_apply,PiLp.add_apply,S.elastic_eq,gradient_apply,S.difference,S.flux_eq,
    map_mul,map_add]

theorem average_eq (x : Links N) : average N z (S.fields x) = S.vectors (average N u x) := by
  apply PiLp.ext
  intro i
  rw [average_apply,← Equiv.sum_comp S.σ]
  simp only [vectors_apply,average_apply,S.links,S.fields_apply,map_mul,map_sum]

theorem system_eq (c : ℝ) (p : Pair N) :
    system N c z (S.pairs p) = S.pairs (system N c u p) := by
  rw [system_apply,system_apply]
  apply Prod.ext
  · change elliptic N c z (S.fields p.1) - column N z (row N z (S.fields p.1)) +
        inject N z (S.vectors p.2) = S.fields _
    apply PiLp.ext
    rintro ⟨m,i⟩
    obtain ⟨l,rfl⟩ := S.σ.surjective m
    simp only [PiLp.add_apply,PiLp.sub_apply,S.elliptic_eq,column_apply,S.row_eq,S.difference,
      S.vertices,inject_apply,S.links,S.vectors_apply,S.fields_apply,map_add,map_sub,map_mul]
  exact S.average_eq _

include S in
theorem unit_iff (c : ℝ) : IsUnit (system N c z) ↔ IsUnit (system N c u) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective,ContinuousLinearMap.isUnit_iff_bijective]
  have hh : ⇑(system N c z) ∘ S.pairs = S.pairs ∘ ⇑(system N c u) := funext (S.system_eq c)
  rw [← Equiv.bijective_comp S.pairs,hh,Equiv.comp_bijective]

theorem inverse_eq (c : ℝ) (p : Pair N) :
    inverse N c z (S.pairs p) = S.pairs (inverse N c u p) := by
  by_cases h : IsUnit (system N c u)
  · have hz := (S.unit_iff c).mpr h
    apply (ContinuousLinearMap.isUnit_iff_bijective.mp hz).1
    rw [S.system_eq,inverse,← ContinuousLinearMap.mul_apply,Ring.mul_inverse_cancel _ hz,
      inverse,← ContinuousLinearMap.mul_apply,Ring.mul_inverse_cancel _ h]
    rfl
  have hz := (S.unit_iff c).not.mpr h
  rw [inverse,inverse,Ring.inverse_non_unit _ h,Ring.inverse_non_unit _ hz]
  change (0 : Pair N) = (S.fields 0,S.vectors 0)
  apply Prod.ext <;> apply PiLp.ext <;> simp [fields,vectors]

theorem lift_eq (c : ℝ) (v : Vector) (m : Alias N) (i : Dir) :
    lift N c z (S.vectors v) (S.σ m,i) = S.φ (lift N c u v (m,i)) := by
  have he : S.pairs (0,v) = (0,S.vectors v) := by
    refine Prod.ext ?_ rfl
    change S.fields 0 = 0
    apply PiLp.ext
    simp [fields]
  rw [lift,lift,response,response,← he,S.inverse_eq]
  exact S.fields_apply _ m i

end KS.Strip.Relabel
