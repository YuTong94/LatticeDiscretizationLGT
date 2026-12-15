import KSRefinement.TangentMinimum

/-!
# Differentiating the whole field of rooted tree coordinates

Divide each coordinate by the square of one plus its radius. The
quadratic path estimate then holds in the sup norm, with a remainder
uniform over the infinitely many tree loops. The tensor itself is
evaluated with the corresponding growth factors restored.
-/
noncomputable section
namespace KS.Flat
open Cover Axial Rooted Stencil Filter Topology Real Asymptotics
open scoped Classical
set_option synthInstance.maxSize 1024
variable {N T k n : ℕ} [NeZero N] [NeZero T] {μ : ℝ} {z : Site} {x : Source N T k → ℝ}

def treeRow (z : Site) (e : Component) (x : Source N T k → ℝ) :=
  tree (move z (linearInput x e.2)) e.1

omit [NeZero N] [NeZero T] in
theorem treeRow_form (z : Site) (e : Component) :
    Form (Source N T k) (treeRow z e) := by
  have hf : Form Edge (fun A => tree (move z A) e.1) :=
    (Form.read (shift z e.1)).sub ((transport_form z (step e.1.1 e.1.2)).sub
      (transport_form z e.1.1))
  exact hf.plug (u := fun x => linearInput (N := N) (T := T) (k := k) x e.2)
    ((extend_rows _ _ _).comp (fun i => Form.read (i,e.2)))

theorem treeRow_bound (z : Site) (e : Component) (x : Source N T k → ℝ) :
    ‖(Rooted.growth 2 Cover.radius e)⁻¹ * treeRow z e x‖ ≤ 8*‖x‖ := by
  have he := growth_pos 2 Cover.radius e
  rw [norm_mul,Real.norm_of_nonneg (inv_pos.mpr he).le,inv_mul_le_iff₀ he,mul_comm
    (Rooted.growth 2 Cover.radius e),Real.norm_eq_abs]
  exact (linear_tree_bound x z e.2 e.1).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by decide : 1 ≤ 2))
    (by positivity))

def treeDifferential (z : Site) : (Source N T k → ℝ) →L[ℝ] LogField :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun e => (Rooted.growth 2 Cover.radius e)⁻¹ * treeRow z e x,
        memℓp_infty ⟨8*‖x‖,by rintro _ ⟨e,rfl⟩; exact treeRow_bound z e x⟩⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext e
        exact (congrArg ((Rooted.growth 2 Cover.radius e)⁻¹ * ·)
          ((treeRow_form z e).plus x y)).trans (mul_add ..)
      map_smul' := by
        intro t x
        apply lp.ext
        funext e
        exact (congrArg ((Rooted.growth 2 Cover.radius e)⁻¹ * ·)
          ((treeRow_form z e).scale t x)).trans (mul_left_comm ..) }
    8 fun x => lp.norm_le_of_forall_le (by positivity) (fun e => treeRow_bound z e x)

theorem treeDifferential_apply (z : Site) (x : Source N T k → ℝ) (e : Component) :
    Rooted.growth 2 Cover.radius e * treeDifferential z x e = treeRow z e x :=
  mul_inv_cancel_left₀ (growth_pos _ _ _).ne' _

theorem weighted_color_le (z : Site) (U : Links) (e : Component) :
    ‖(Rooted.growth 2 Cover.radius e)⁻¹ * color z e U‖ ≤ amplitude := by
  rw [norm_mul,Real.norm_of_nonneg (inv_pos.mpr (growth_pos ..)).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (growth_one ..))).trans
    (color_le U z e)

def weightedColors (z : Site) (U : Links) : LogField :=
  ⟨fun e => (Rooted.growth 2 Cover.radius e)⁻¹ * color z e U,
    memℓp_infty ⟨amplitude,by rintro _ ⟨e,rfl⟩; exact weighted_color_le z U e⟩⟩

theorem weightedColors_apply (z : Site) (U : Links) (e : Component) :
    Rooted.growth 2 Cover.radius e * weightedColors z U e = color z e U :=
  mul_inv_cancel_left₀ (growth_pos _ _ _).ne' _

theorem density_weighted (hμ : 0 < μ) (v : Coeff Component n) (z : Site) (U : Links) :
    density μ v z U = form hμ 2 Cover.radius n v (fun _ => weightedColors z U) := by
  apply HasSum.tsum_eq
  refine (form_sum hμ 2 Cover.radius v (fun _ => weightedColors z U)).congr_fun fun x => ?_
  simp only [weightedColors_apply,summand,iter,Axial.monomial,mul_assoc]
  rfl

theorem weightedColors_error (hx : ‖x‖ < logRadius) (z : Site) :
    ‖weightedColors z (nonlinear x) - treeDifferential z x‖ ≤ 1764 * Axial.logCost * ‖x‖^2 := by
  have hp := Axial.logCost_pos
  refine lp.norm_le_of_forall_le (by positivity) fun e => ?_
  change ‖(Rooted.growth 2 Cover.radius e)⁻¹ * color z e (nonlinear x) -
    (Rooted.growth 2 Cover.radius e)⁻¹ * treeRow z e x‖ ≤ _
  have he := growth_pos 2 Cover.radius e
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg (inv_pos.mpr he).le,inv_mul_le_iff₀ he,
    mul_comm (Rooted.growth 2 Cover.radius e),Real.norm_eq_abs]
  exact tree_error hx z e.2 e.1

end KS.Flat
