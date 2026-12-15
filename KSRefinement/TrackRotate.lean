import KSRefinement.TrackHierarchy

/-!
# Simultaneous spatial changes of frame

The endpoint action is a linear isometry on each copy of the quaternion
space, also for endpoints away from the unit spheres. It commutes with
both the primitive and its pinned version.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

variable {p : Data N} {e : Link N} {j : Fin 3} {n : ℕ}
  {F K : Data N → ℝ}
open Hamiltonian

def swing (u v : SU2) : Quat →ₗᵢ[ℝ] Quat where
  toFun x := (u:Quat) * x * star (v:Quat)
  map_add' x y := by simp only [mul_add,add_mul]
  map_smul' a x := by simp only [mul_smul_comm,smul_mul_assoc,RingHom.id_apply]
  norm_map' x := by
    change ‖(u:Quat) * x * star (v:Quat)‖ = ‖x‖
    rw [norm_mul,norm_mul,norm_star,Axial.unit_norm,Axial.unit_norm,one_mul,mul_one]

theorem swing_mul (u v w : SU2) (x y : Quat) :
    swing u v x * swing v w y = swing u w (x*y) := by
  change (u:Quat) * x * star (v:Quat) * ((v:Quat) * y * star (w:Quat)) =
    (u:Quat) * (x*y) * star (w:Quat)
  rw [← mul_assoc,← mul_assoc,mul_assoc _ (star _),
    unitary.star_mul_self_of_mem v.property,mul_one,mul_assoc (u:Quat)]

theorem star_swing (u v : SU2) (x : Quat) :
    star (swing u v x) = swing v u (star x) := by
  change star ((u:Quat) * x * star (v:Quat)) = (v:Quat) * star x * star (u:Quat)
  rw [star_mul,star_mul,star_star,mul_assoc]

def spinTrack (u v : SU2) (f : Track Quat) : Track Quat :=
  ⟨fun t => swing u v (f t), (swing u v).continuous.comp f.continuous⟩

theorem spinTrack_at (u v : SU2) (f : Track Quat) (t : Time) :
    spinTrack u v f t = swing u v (f t) := rfl

theorem spinTrack_norm (u v : SU2) (f : Track Quat) :
    ‖spinTrack u v f‖ = ‖f‖ := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
    rw [spinTrack_at,LinearIsometry.norm_map]
    exact f.norm_coe_le_norm t
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
  exact (swing u v).norm_map (f t) |>.symm.le.trans ((spinTrack u v f).norm_coe_le_norm t)

theorem spinTrack_J (u v : SU2) (f : Track Quat) :
    J (spinTrack u v f) = spinTrack u v (J f) := by
  apply ContinuousMap.ext
  intro t
  rw [spinTrack_at,J_apply,J_apply]
  exact (swing u v).toContinuousLinearMap.intervalIntegral_comp_comm
    ((continuous_extend f).intervalIntegrable 0 t.val)

theorem spinTrack_pin (u v : SU2) (f : Track Quat) :
    pin (spinTrack u v f) = spinTrack u v (pin f) := by
  rw [pin_eq,pin_eq,mean_at,mean_at,spinTrack_J,spinTrack_J]
  apply ContinuousMap.ext
  intro t
  simp only [spinTrack_at,ContinuousMap.sub_apply,flat_at,map_sub]

def spinFrame (g : Gauge N) : Frame N →L[ℝ] Frame N :=
  ContinuousLinearMap.pi fun e =>
    (swing (g e.1) (g (e.1 + axis e.2))).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj e)

def spinMotion (g : Gauge N) (P : Motion N) : Motion N := fun e =>
  spinTrack (g e.1) (g (e.1 + axis e.2)) (P e)

def spinData (g : Gauge N) : Data N →L[ℝ] Data N :=
  (spinFrame g).prodMap ((spinFrame g).prodMap (ContinuousLinearMap.id ℝ ℝ))

variable (g : Gauge N)

theorem spinFrame_at (X : Frame N) (e : Link N) :
    spinFrame g X e = swing (g e.1) (g (e.1 + axis e.2)) (X e) := rfl

theorem spinMotion_at (P : Motion N) (e : Link N) (t : Time) :
    spinMotion g P e t = swing (g e.1) (g (e.1 + axis e.2)) (P e t) := rfl

theorem spinFrame_norm [NeZero N] (X : Frame N) : ‖spinFrame g X‖ = ‖X‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e => ?_
    rw [spinFrame_at,LinearIsometry.norm_map]
    exact norm_le_pi_norm X e
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e => ?_
  simpa only [spinFrame_at,LinearIsometry.norm_map] using norm_le_pi_norm (spinFrame g X) e

theorem spinMotion_norm [NeZero N] (P : Motion N) : ‖spinMotion g P‖ = ‖P‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e => ?_
    rw [spinMotion,spinTrack_norm]
    exact norm_le_pi_norm P e
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e => ?_
  simpa only [spinMotion,spinTrack_norm] using norm_le_pi_norm (spinMotion g P) e

theorem spinData_at (p : Data N) :
    spinData g p = (spinFrame g p.1,spinFrame g p.2.1,p.2.2) := rfl

theorem spin_inputs (U W : Config N) (s : ℝ) :
    spinData g (inputs U W s) = inputs (Wilson.gauge g U) (Wilson.gauge g W) s := rfl

theorem spin_position (X : Frame N) (P : Motion N) :
    position (spinFrame g X) (spinMotion g P) = spinMotion g (position X P) := by
  funext e
  apply ContinuousMap.ext
  intro t
  simp only [position,Pi.add_apply,fix_eq,int_eq,spinMotion,spinTrack_J,ContinuousMap.add_apply,
    spinTrack_at,flat_at,spinFrame_at,map_add]

end KS.Microscopic.Path
