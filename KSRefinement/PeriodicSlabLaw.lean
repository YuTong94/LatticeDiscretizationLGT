import KSRefinement.EndpointPower
import KSRefinement.AngularLift

/-!
# Uniqueness and scaling of a periodic slab solution

Periodicity supplies a finite bound for the velocity difference.
The contraction on bounded velocities then identifies the entire
signal. In particular, the mesh factor in the endpoint field can
be moved outside the signal before computing the action.
-/
noncomputable section
namespace KS.SlabTime
open Cover (Site Field)
open Grid (Point project)
open Block (scaledCurl)
open Finset

variable {M N T : ℕ} {c : ℝ} {B : Field} {u v : Signals}

theorem SlabLaw.difference (h : SlabLaw M c B u) (g : SlabLaw M c B v) :
    asVelocity u - asVelocity v = feedback c (asVelocity u - asVelocity v) := by
  have he : asFlux u - asFlux v = integrate (asVelocity u - asVelocity v) := by
    rw [h.spatial,g.spatial,field,field,add_sub_add_left_eq_sub,integrate_sub]
  change _ = correction c (integrate (asVelocity u - asVelocity v))
  rw [← he,h.electric,g.electric,add_sub_add_left_eq_sub,correction_sub]

theorem velocity_zero [NeZero N] [NeZero T] (hc : Short c) {X : Velocity}
    (h : X = feedback c X) (hp : Recurrent N T X) : X = 0 := by
  let Y := fun z : Point N T => X (Grid.site z)
  have hw : Weight (fun _ => 1) := ⟨fun _ => zero_le_one,fun _ _ => by norm_num,
    fun _ _ => by norm_num⟩
  apply response_unique hc hw (norm_nonneg Y) _ h
  intro x
  rw [mul_one,← hp.sample x]
  exact norm_le_pi_norm Y (project N T x)

theorem SlabLaw.unique [NeZero N] [NeZero T] (hc : Short c)
    (h : SlabLaw M c B u) (g : SlabLaw M c B v)
    (hp : Recurrent N T u) (hq : Recurrent N T v) : u = v := by
  have hh : Recurrent N T (asVelocity u - asVelocity v) := by
    intro x y he
    simp only [Pi.sub_apply,asVelocity,hp he,hq he]
  have hv := sub_eq_zero.mp (velocity_zero hc (h.difference g) hh)
  have hw : asFlux u = asFlux v := by rw [h.spatial,g.spatial,hv]
  funext x i
  fin_cases i
  · exact congrFun hw x
  · exact congrArg Prod.fst (congrFun hv x)
  exact congrArg Prod.snd (congrFun hv x)

theorem correction_smul (c r : ℝ) (W : Flux) :
    correction c (r • W) = r • correction c W := by
  funext x
  simp only [correction,adjoint,Pi.smul_apply,← smul_sub,pin_smul,smul_comm (c^2) r]
  rfl

theorem integrate_smul (r : ℝ) (X : Velocity) :
    integrate (r • X) = r • integrate X := by
  funext x
  simp only [integrate,curl,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,← smul_sub,map_smul]

theorem scaled_one (M : ℕ) (B : Field) (i j : Fiber.Dir) (x : Site) :
    scaledCurl M B i j x = (M:ℝ) * scaledCurl 1 B i j x := by
  simp only [scaledCurl,Slab.derivative,Nat.cast_one,one_mul,mul_sub]

theorem SlabLaw.scale (h : SlabLaw 1 c B v) (M : ℕ) :
    SlabLaw M c B ((M:ℝ) • v) := by
  have hu : asVelocity ((M:ℝ) • v) = (M:ℝ) • asVelocity v := rfl
  have hw : asFlux ((M:ℝ) • v) = (M:ℝ) • asFlux v := rfl
  have he : endVelocity M B = (M:ℝ) • endVelocity 1 B := by
    funext x
    unfold endVelocity
    rw [scaled_one M,scaled_one M]
    rfl
  have hb : startFlux M B = (M:ℝ) • startFlux 1 B := by
    funext x
    unfold startFlux
    rw [scaled_one M]
    rfl
  constructor
  · rw [hu,hw,h.spatial,field,field,hb,integrate_smul,smul_add]
  rw [hu,hw,h.electric,he,correction_smul,smul_add]

theorem extend_one (hc : 0 < c) (hb : Slab.boundedField B) : Slab.extend 1 c B = B := by
  funext e
  rw [← Binary.identity_block (Slab.extend 1 c B),Block.block_extend hc (by decide) hb]

theorem unit_law (hc : Short c) (hb : Slab.boundedField B) :
    SlabLaw 1 c B (signal 1 c B) := by
  have h := signal_law hc (by decide : 0 < 1) hb
  rwa [extend_one hc.1 hb] at h

end KS.SlabTime
