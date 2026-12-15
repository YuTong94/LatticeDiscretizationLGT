import KSRefinement.PeriodicStationary

/-!
# Reducing periodic slab energy to the endpoint curls

Only one magnetic moment of the time-dependent signal and the two
electric endpoint displacements enter the reduced quadratic form.
-/
noncomputable section
namespace KS.SlabTime
open Cover (Site Field step)
open Block (scaledCurl)
open Finset

variable {N T M : ℕ} {c : ℝ} {B : Field} {u : Signals}

def rightMoment (f : Curve) := pairing (J (constant 1)) f
def moment (W : Flux) (x : Site) :=
  mean (W x) - rightMoment (W x) + rightMoment (W (back x 0))

theorem pairing_chord (f : Curve) (a b : ℝ) :
    pairing f (chord a b) = a * (mean f - rightMoment f) + b * rightMoment f := by
  have he (r : ℝ) : J (constant r) = r • J (constant 1) := by
    ext t
    simp
    ring
  rw [pairing_comm,chord,pairing_add,pairing_constant,he,pairing_smul,rightMoment]
  ring

def endpointEnergy (M : ℕ) (c : ℝ) (B : Field) (W : Flux) (x : Site) :=
  scaledCurl M B 0 1 x ^ 2 + scaledCurl M B 0 2 x ^ 2 +
    c^2 * (scaledCurl M B 1 2 x * moment W x)

def boundaryWork (M : ℕ) (B : Field) (W : Flux) (x : Site) :=
  scaledCurl M B 1 2 x * rightMoment (W (back x 0))

theorem power_eq (hc : 0 < c) (w : Modes) :
    2*c * power c w = kinetic (w 1) + kinetic (w 2) + c^2 * kinetic (w 0) := by
  rw [power,Fin.sum_univ_three]
  norm_num [factor,show (2:Fin 3) ≠ 0 by decide]
  field_simp
  ring

theorem SlabLaw.local_energy (hc : 0 < c) (h : SlabLaw M c B u) (x : Site) :
    2*c * power c (u x) = endpointEnergy M c B (asFlux u) x +
      mixed c (asVelocity u) (asFlux u) (asVelocity u - endVelocity M B) x +
      c^2 * (boundaryWork M B (asFlux u) (step x 0) - boundaryWork M B (asFlux u) x) := by
  have hh (f : Curve) (r : ℝ) : pairing f (constant r) = r * mean f := by
    rw [pairing_comm,pairing_constant]
  rw [power_eq hc,mixed,h.flux_diff]
  simp only [Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,end_field,pairing_sub_right,
    endVelocity,asVelocity,hh,pairing_chord,endpointEnergy,moment,boundaryWork,back_step,
    (h.mean_velocity x).1,(h.mean_velocity x).2,kinetic,asFlux]
  ring

theorem recurrent_curl (M : ℕ) (hp : Flat.Periodic N T B) (i j : Fiber.Dir) :
    Recurrent N T (scaledCurl M B i j) := by
  intro x y he
  have hs (a : Fiber.Dir) : Grid.project N T (step x a) = Grid.project N T (step y a) := by
    rw [Grid.project_step,he,Grid.project_step]
  simp only [scaledCurl,Slab.derivative,hp _ _ he,hp _ _ (hs _)]

theorem boundary_periodic (M : ℕ) (hb : Flat.Periodic N T B) (hp : Recurrent N T u) :
    Recurrent N T (boundaryWork M B (asFlux u)) := by
  intro x y he
  have hh : u (back x 0) = u (back y 0) := hp.backward 0 he
  simp only [boundaryWork,asFlux,hh,recurrent_curl M hb 1 2 he]

variable [NeZero N] [NeZero T]

theorem SlabLaw.total_energy (hc : 0 < c) (h : SlabLaw M c B u)
    (hb : Flat.Periodic N T B) (hp : Recurrent N T u) :
    2*c * total N T (fun x => power c (u x)) = total N T (endpointEnergy M c B (asFlux u)) := by
  have hm := total_mixed h hp h.fixed (h.displacement hp)
  have hd := total_difference (boundary_periodic M hb hp) 0
  unfold total at *
  rw [mul_sum]
  simp_rw [h.local_energy hc]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,hm,hd,mul_zero,add_zero,add_zero]

theorem assigned_endpoint [NeZero M] (hc : Short c) (ha : Flat.Periodic N T B) :
    2*c * Flat.power N T M c B =
      total (N*M) (T*M) (endpointEnergy M c (Slab.extend M c B)
        (asFlux (signal M c B))) / (M:ℝ)^3 := by
  have hm := NeZero.pos M
  rw [total_signal hc ha,← mul_div_assoc,
    (signal_law hc hm ha.bounded).total_energy hc.1 (extend_periodic hm c ha)
      (signal_periodic hc hm ha)]

end KS.SlabTime
