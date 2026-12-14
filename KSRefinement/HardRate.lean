import KSRefinement.ConstraintMaps

/-!
# Identification of the real directional derivatives at identity

The coarse constraint uses the raw rule and angular units. In particular
there is no division of its derivative by the side of the cube.
-/
noncomputable section
namespace KS.Flat
open Cover Axial Grid
open scoped Matrix Classical

variable {N T k : ℕ} [NeZero N] [NeZero T]

theorem hard_rate (x : Source N T k → ℝ) :
    HasDerivAt (fun t : ℝ => hard N T k 1 (t • x))
      (constraintMatrix N T k *ᵥ x) 0 := by
  rw [constraintMatrix,matrix_action]
  apply hasDerivAt_pi.mpr
  rintro ⟨e,i⟩
  obtain ⟨B,hB,he⟩ := (varies x).group_rate (componentL i).toLinearMap k
  rw [field_color] at he
  let a := (site e.1,e.2)
  have hc : componentL i (B a) = down N T k (channel x i) e :=
    congrFun he a
  have h := angle_rate (hB a) i
  rw [hc] at h
  simp only [hard,Cube.constraint,Pi.one_apply,inv_one,mul_one]
  exact h

omit [NeZero N] [NeZero T] in
theorem face_rate (x : Source N T k → ℝ) (v : Site) (a b i : Fin 3) :
    HasDerivAt (fun t : ℝ => Cube.angle (face (background N T k 1 (t • x)) v a b) i)
      (curl (Flat.extend (channel x i)) (v,a,b)) 0 := by
  have h := varies x
  have hd := angle_rate ((((h (v,a)).mul (h (step v a,b))).mul (h (step v b,a)).inv).mul
    (h (v,b)).inv) i
  have he (e : Edge) : componentL i (field x e) = Flat.extend (channel x i) e :=
    congrFun (field_color x i) e
  simp only [map_add,map_neg,he] at hd
  simp only [curl,sub_eq_add_neg]
  exact hd

theorem plaquette_rate (x : Source N T k → ℝ) :
    HasDerivAt (fun t : ℝ => plaquettes N T k 1 (t • x)) (curlMatrix N T k *ᵥ x) 0 := by
  rw [curlMatrix,matrix_action]
  apply hasDerivAt_pi.mpr
  exact fun f => face_rate x (site f.1.1) f.1.2.1 f.1.2.2 f.2

theorem hard_origin (N T k : ℕ) : hard N T k 1 0 = 0 := by
  have he : Binary.raw^[k] (background N T k 1 0) = 1 := by
    obtain ⟨B,hB,_⟩ := (varies (0 : Source N T k → ℝ)).group_rate (componentL 0).toLinearMap k
    funext e
    have h := (hB e).flat
    simp only [zero_smul] at h
    exact h
  funext e
  unfold background at he
  simp only [hard,Cube.constraint,he,Pi.one_apply,inv_one,mul_one,Cube.angle_one]
  rfl

theorem plaquette_origin (N T k : ℕ) : plaquettes N T k 1 0 = 0 := by
  funext f
  simp only [plaquettes,base_one,face,Pi.one_apply,one_mul,inv_one,Cube.angle_one]
  rfl

end KS.Flat
