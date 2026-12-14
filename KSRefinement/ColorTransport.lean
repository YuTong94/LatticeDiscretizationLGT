import KSRefinement.ConstraintMaps

/-!
# Parallel transport in the real Lie algebra coordinates

A frame acts linearly at the tail of a bond. All bounds use the
supremum norm of the three real coordinates.
-/
noncomputable section
namespace KS.Cube
open Axial Wilson NormedSpace Hamiltonian

theorem embed_injective : Function.Injective embed := by
  intro a b h
  funext i
  rw [← embed_coord a i, ← embed_coord b i,h]

theorem reconstruct {q : Q} (h : star q = -q) :
    embed (fun i => tangentCoord i q) = q := by
  have he := congrArg (fun z : Q => z.re) h
  simp only [Quaternion.star_re, Quaternion.neg_re] at he
  have hr : q.re = 0 := by linarith only [he]
  rw [embed_apply]
  ext <;> simp [Fin.sum_univ_three,tangentCoord,gen,axisQ,Quaternion.inner_def,
    Quaternion.mul_re,hr] <;> ring

theorem adj_star (g : SU2) (q : Q) : star (adj g q) = adj g (star q) := by
  rw [adj,adj,← unitary.coe_inv]
  change star ((g:Q) * q * star (g:Q)) = (g:Q) * star q * star (g:Q)
  rw [star_mul,star_mul,star_star,mul_assoc]

def transport (g : SU2) (a : Color) : Color := fun i => tangentCoord i (adj g (embed a))

theorem embed_transport (g : SU2) (a : Color) :
    embed (transport g a) = adj g (embed a) := by
  apply reconstruct
  rw [adj_star,embed_skew,adj,adj,mul_neg,neg_mul]

theorem transport_linear (g : SU2) : IsLinearMap ℝ (transport g) := by
  constructor
  · intro a b
    apply embed_injective
    rw [map_add,embed_transport,embed_transport,embed_transport,map_add,adj,adj,adj,mul_add,add_mul]
  intro t a
  apply embed_injective
  rw [map_smul,embed_transport,embed_transport,map_smul,adj,adj,mul_smul_comm,smul_mul_assoc]

def transportL (g : SU2) : Color →ₗ[ℝ] Color := (transport_linear g).mk' _

theorem transport_norm (g : SU2) (a : Color) : ‖transport g a‖ ≤ 6 * ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact (tangent_le i _).trans (by rw [adj_norm]; linarith only [embed_norm a])

theorem transport_continuous : Continuous (fun p : SU2 × Color => transport p.1 p.2) := by
  apply continuous_pi
  intro i
  simp only [transport,adj,← unitary.coe_inv]
  exact (Flat.componentL i).continuous.comp
    (((continuous_subtype_val.comp continuous_fst).mul (embed.continuous.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst).star)

def transportCL (g : SU2) : Color →L[ℝ] Color :=
  (transportL g).mkContinuous 6 (transport_norm g)

@[simp] theorem transport_one (a : Color) : transport 1 a = a := by
  apply embed_injective
  rw [embed_transport,adj]
  change (1:Q) * embed a * (1:Q)⁻¹ = embed a
  simp

theorem transport_mul (g h : SU2) (a : Color) :
    transport (g*h) a = transport g (transport h a) := by
  apply embed_injective
  simp only [embed_transport,adj,Submonoid.coe_mul,mul_inv_rev,mul_assoc]

theorem transport_left (g : SU2) (a : Color) :
    transport g⁻¹ (transport g a) = a := by rw [← transport_mul, inv_mul_cancel,transport_one]

theorem transport_right (g : SU2) (a : Color) :
    transport g (transport g⁻¹ a) = a := by rw [← transport_mul, mul_inv_cancel,transport_one]

theorem transport_angle (g h : SU2) :
    transport g (angle h) = angle (g*h*g⁻¹) := by
  apply embed_injective
  rw [embed_transport,angle_embed,angle_embed,← logQ_equivariant]
  simp only [adj,Submonoid.coe_mul,unitary.coe_inv]

theorem rotate_transport (g : SU2) (a : Color) :
    rotate (transport g a) = g * rotate a * g⁻¹ := by
  apply Subtype.ext
  rw [rotate_val,embed_transport,adj,exp_conj _ _ (unit_ne g)]
  simp only [Submonoid.coe_mul,rotate_val,unitary.coe_inv]

end KS.Cube
