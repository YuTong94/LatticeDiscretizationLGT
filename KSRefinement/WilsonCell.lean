import KSRefinement.FlowGauge

/-!
# The elementary square and the two staple products

In the ambient Euclidean product the trace of the plaquette equals
the inner product of the two directed two-edge paths. The resulting
first variation has four terms even on tori with coincident edges.
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]

abbrev Quat := Quaternion ℝ

omit [NeZero N] in
private theorem cast_back (A : Ambient N) {x y z : Vertex N}
    (h : Wilson.Path x y = Wilson.Path x z) (p : Wilson.Path x z) (e : y = z) :
    transport A (h.mpr p) = transport A p := by
  subst z
  rfl

omit [NeZero N] in
private theorem cast_forth (A : Ambient N) {x y z : Vertex N}
    (h : Wilson.Path x y = Wilson.Path x z) (p : Wilson.Path x y) (e : y = z) :
    transport A (h.mp p) = transport A p := by
  subst z
  rfl

omit [NeZero N] in
theorem unit_edge (A : Ambient N) (x : Vertex N) (i : Fin 2) :
    transport A (straight x i 1) = A (x,i) := by
  rw [straight,cast_back _ _ _ (by rw [succ_nsmul]),cast_forth _ _ _ (by simp)]
  rw [transport,straight,cast_back _ _ _ (by simp),transport,transport]
  rw [one_mul,zero_smul ℕ,add_zero]

omit [NeZero N] in
theorem cell (A : Ambient N) (x : Vertex N) :
    transport A (rectangle x 1 1) =
      A (x,0) * A (x+axis 0,1) * star (A (x,1) * A (x+axis 1,0)) := by
  unfold rectangle
  dsimp only
  rw [transport,transport,transport,cast_back _ _ _ (by rw [add_right_comm]),transport]
  rw [unit_edge,unit_edge,unit_edge,unit_edge,one_smul ℕ,one_smul ℕ]

omit [NeZero N] in
theorem re_comm (a b : Quat) : (a*b).re = (b*a).re := by
  simp only [Quaternion.re_mul,mul_comm]

omit [NeZero N] in
theorem inner_left (a b c : Quat) : ⟪a*b,c⟫ = ⟪b,star a*c⟫ := by
  rw [Quaternion.inner_def,Quaternion.inner_def,star_mul,star_star,mul_assoc,re_comm a,
    mul_assoc b]

omit [NeZero N] in
theorem inner_right (a b c : Quat) : ⟪a*b,c⟫ = ⟪a,c*star b⟫ := by
  rw [Quaternion.inner_def,Quaternion.inner_def,star_mul,star_star,mul_assoc]

def half (A : Ambient N) (x : Vertex N) (i j : Fin 2) := A (x,i)*A (x+axis i,j)

def partialHalf (A W : Ambient N) (x : Vertex N) (i j : Fin 2) :=
  W (x,i)*A (x+axis i,j) + A (x,i)*W (x+axis i,j)

def near (A : Ambient N) (x : Vertex N) (i j : Fin 2) :=
  half A x j i * star (A (x+axis i,j))

def far (A : Ambient N) (x : Vertex N) (i j : Fin 2) :=
  star (A (x,j))*half A x i j

def staple (A : Ambient N) (x : Vertex N) (i j : Fin 2) :=
  near A x i j + far A (x-axis j) i j

theorem density (A : Ambient N) : ambientEnergy A =
    ∑ x, (1 - ⟪half A x 0 1,half A x 1 0⟫) := by
  simp only [ambientEnergy,cell,Quaternion.inner_def,half]

omit [NeZero N] in
theorem vary_half (A W : Ambient N) (x : Vertex N) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => half (A + t • W) x i j) (partialHalf A W x i j) 0 := by
  have h (e : Link N) :
      HasDerivAt (fun t : ℝ => (A + t • W) e) (W e) 0 := by
    simpa only [PiLp.add_apply,PiLp.smul_apply,one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (W e)).const_add (A e)
  simpa only [zero_smul,add_zero] using! (h (x,i)).fun_mul (h (x+axis i,j))

omit [NeZero N] in
theorem vary_cell (A W : Ambient N) (x : Vertex N) :
    HasDerivAt (fun t : ℝ => 1 - ⟪half (A+t • W) x 0 1,half (A+t • W) x 1 0⟫)
      (-(⟪partialHalf A W x 1 0,half A x 0 1⟫ + ⟪partialHalf A W x 0 1,half A x 1 0⟫)) 0 := by
  simpa only [zero_smul,add_zero,real_inner_comm (half A x 0 1)] using
    (((vary_half A W x 0 1).inner ℝ (vary_half A W x 1 0)).const_sub 1)

end KS.WilsonHeat
