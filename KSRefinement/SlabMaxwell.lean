import KSRefinement.SlabTime

/-!
# The linear spatial curl and the velocity correction in a slab

All fields live on the cover. The two components of the velocity are
the outgoing spatial links. The plaquette curl and its adjoint use
unscaled lattice differences.
-/

noncomputable section
namespace KS.SlabTime
open Cover (Site step)
open Fiber (Dir)

abbrev Velocity := Site → Curve × Curve
abbrev Flux := Site → Curve

def back (x : Site) (i : Dir) := x - Pi.single i 1

@[simp] theorem step_back (x : Site) (i : Dir) : step (back x i) i = x :=
  sub_add_cancel _ _

@[simp] theorem back_step (x : Site) (i : Dir) : back (step x i) i = x :=
  add_sub_cancel_right _ _

def curl (X : Velocity) : Flux := fun x =>
  ((X (step x 1)).2 - (X x).2) - ((X (step x 2)).1 - (X x).1)

def adjoint (W : Flux) : Velocity := fun x => (W x - W (back x 2), W (back x 1) - W x)

def integrate (Y : Velocity) : Flux := fun x => J (curl Y x)

def correction (c : ℝ) (W : Flux) : Velocity := fun x =>
  (c^2 • pin (adjoint W x).1, c^2 • pin (adjoint W x).2)

theorem curl_sub (X Y : Velocity) : curl (X-Y) = curl X - curl Y := by
  funext x
  simp only [curl,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub]
  abel

theorem integrate_sub (X Y : Velocity) : integrate (X-Y) = integrate X - integrate Y := by
  funext x
  simp only [integrate,curl_sub,Pi.sub_apply,map_sub]

theorem correction_sub (c : ℝ) (W V : Flux) :
    correction c (W-V) = correction c W - correction c V := by
  funext x
  simp only [correction,adjoint,Pi.sub_apply,sub_sub_sub_comm (W _ ) (V _),pin_sub,smul_sub]
  rfl

theorem integrate_continuous : Continuous integrate := by
  apply continuous_pi
  intro x
  unfold integrate curl
  exact J.continuous.comp (((continuous_apply _).snd.sub (continuous_apply _).snd).sub
    ((continuous_apply _).fst.sub (continuous_apply _).fst))

theorem correction_continuous (c : ℝ) : Continuous (correction c) := by
  apply continuous_pi
  intro x
  unfold correction adjoint
  have hu (y : Site) : Continuous (fun W : Flux => W y) := continuous_apply y
  have ht : Continuous (fun _ : Flux => c^2) := continuous_const
  exact (ht.smul (pin_continuous.comp ((hu x).sub (hu (back x 2))))).prodMk
    (ht.smul (pin_continuous.comp ((hu (back x 1)).sub (hu x))))

def feedback (c : ℝ) : Velocity →+ Velocity :=
  AddMonoidHom.mk' (fun X => correction c (integrate X)) fun X Y => by
    have hh (Z : Velocity) :
        correction c (integrate (Z-X)) = correction c (integrate Z) - correction c (integrate X) := by
      rw [integrate_sub,correction_sub]
    have he := hh (X+Y)
    rw [add_sub_cancel_left,eq_sub_iff_add_eq,add_comm (correction c (integrate Y))] at he
    exact he.symm

theorem feedback_continuous (c : ℝ) : Continuous (feedback c) :=
  (correction_continuous c).comp integrate_continuous

structure Weight (w : Site → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  next : ∀ x i, w (step x i) ≤ 3 * w x
  prev : ∀ x i, w (back x i) ≤ 3 * w x

def Bound {E : Type} [Norm E] (w : Site → ℝ) (A : ℝ) (X : Site → E) :=
  ∀ x, ‖X x‖ ≤ A * w x

variable {w : Site → ℝ} {A c : ℝ} {X : Velocity} {W : Flux}

theorem curl_le (hw : Weight w) (ha : 0 ≤ A) (hx : Bound w A X) :
    Bound w (8*A) (curl X) := by
  intro x
  have hv (i : Dir) := (hx (step x i)).trans (mul_le_mul_of_nonneg_left (hw.next x i) ha)
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
  exact (add_le_add (add_le_add ((norm_snd_le _).trans (hv 1)) ((norm_snd_le _).trans (hx x)))
    (add_le_add ((norm_fst_le _).trans (hv 2)) ((norm_fst_le _).trans (hx x)))).trans_eq (by ring)

theorem adjoint_le (hw : Weight w) (ha : 0 ≤ A) (hx : Bound w A W) :
    Bound w (4*A) (adjoint W) := by
  intro x
  have hv (i : Dir) := (hx (back x i)).trans (mul_le_mul_of_nonneg_left (hw.prev x i) ha)
  rw [Prod.norm_def]
  exact max_le ((norm_sub_le _ _).trans ((add_le_add (hx x) (hv 2)).trans_eq (by ring)))
    ((norm_sub_le _ _).trans ((add_le_add (hv 1) (hx x)).trans_eq (by ring)))

theorem correction_le (c : ℝ) (hx : Bound w A (adjoint W)) :
    Bound w (2*c^2*A) (correction c W) := by
  intro x
  have hh (f : Curve) (hf : ‖f‖ ≤ ‖adjoint W x‖) : ‖c^2 • pin f‖ ≤ 2*c^2*A*w x := by
    refine (norm_smul_le (c^2:ℝ) (pin f)).trans ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left ((pin_le f).trans
      (mul_le_mul_of_nonneg_left (hf.trans (hx x)) zero_le_two)) (sq_nonneg _)).trans_eq (by ring)
  rw [Prod.norm_def]
  exact max_le (hh _ (norm_fst_le _)) (hh _ (norm_snd_le _))

def Short (c : ℝ) := 0 < c ∧ c ≤ 1/16

theorem Short.sq (hc : Short c) : c^2 ≤ 1/256 :=
  (pow_le_pow_left₀ hc.1.le hc.2 2).trans_eq (by norm_num)

theorem feedback_le (hc : Short c) (hw : Weight w) (ha : 0 ≤ A) (hx : Bound w A X) :
    Bound w (A/2) (feedback c X) := by
  have hi : Bound w (8*A) (integrate X) := fun x => (J_le _).trans (curl_le hw ha hx x)
  intro x
  refine (correction_le c (adjoint_le hw (by positivity) hi) x).trans ?_
  apply mul_le_mul_of_nonneg_right _ (hw.nonneg x)
  linarith only [mul_le_mul_of_nonneg_right hc.sq ha,ha]

end KS.SlabTime
