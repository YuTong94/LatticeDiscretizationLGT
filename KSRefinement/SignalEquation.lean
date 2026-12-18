import KSRefinement.TorusPower
import KSRefinement.SlabMinimum

/-!
# Slab equations for the superposition on a bounded background

The correction of the two electric components is the pinned primitive
of the adjoint spatial curl. Absolute convergence gives this identity
for the entire signal, even when its total action on the cover diverges.
-/
noncomputable section
namespace KS.SlabTime
open Cover (Site Edge Field step)
open Fiber (Dir)
open Block (scaledCurl)

variable {M : ℕ} {c : ℝ} {A : Field}

def asVelocity (u : Signals) : Velocity := fun x => (u x 1,u x 2)
def asFlux (u : Signals) : Flux := fun x => u x 0

def endVelocity (M : ℕ) (B : Field) : Velocity := fun x =>
  (constant (scaledCurl M B 0 1 x),constant (scaledCurl M B 0 2 x))

def startFlux (M : ℕ) (B : Field) : Flux := fun x => constant (scaledCurl M B 1 2 x)

structure SlabLaw (M : ℕ) (c : ℝ) (B : Field) (u : Signals) : Prop where
  spatial : asFlux u = field (startFlux M B) (asVelocity u)
  electric : asVelocity u = endVelocity M B + correction c (asFlux u)

def pinL : Curve →L[ℝ] Curve where
  toFun := pin
  map_add' := by
    intro f g
    ext t
    simp [pin,mean_add]
    ring
  map_smul' := by
    intro a f
    ext t
    simp [pin,mean_smul,mul_sub]
  cont := pin_continuous

theorem pin_smul (a : ℝ) (u : Curve) : pin (a • u) = a • pin u := map_smul pinL _ _

theorem pin_sum {f : Edge → Curve} {g : Curve} (h : HasSum f g) :
    HasSum (fun b => c^2 • pin (f b)) (c^2 • pin g) :=
  (h.map pinL pinL.continuous).const_smul _

theorem signal_correction (hc : Short c) (hM : 0 < M) (ha : Slab.boundedField A) :
    asVelocity (signal M c A) =
      endVelocity M (Slab.extend M c A) + correction c (asFlux (signal M c A)) := by
  have hw (x : Site) : HasSum (fun b => A b • spatial M c b x)
      (asFlux (signal M c A) x) := signal_sum hc hM ha x 0
  have he (x : Site) (i : Dir) : HasSum (fun b => A b • constant (face M c b x 0 i))
      (constant (scaledCurl M (Slab.extend M c A) 0 i x)) := by
    have hh (a : ℝ) : a • constant 1 = constant a := by ext t; simp
    simpa only [mul_smul,hh] using! (face_sum hc.1 hM ha x 0 i).smul_const (constant 1)
  have hh (b : Edge) : electric M c b =
      endpoint M c b + correction c (spatial M c b) := (local_data hc.1 hM b).equation hc
  funext x
  apply Prod.ext
  · change signal M c A x 1 = _
    refine (signal_sum hc hM ha x 1).unique
      (((he x 1).add (pin_sum (c := c) ((hw x).sub (hw (back x 2))))).congr_fun ?_)
    intro b
    change A b • (electric M c b x).1 = _
    rw [hh,Pi.add_apply,Prod.fst_add,smul_add,← smul_sub,pin_smul,smul_comm (c^2) (A b)]
    rfl
  · change signal M c A x 2 = _
    refine (signal_sum hc hM ha x 2).unique
      (((he x 2).add (pin_sum (c := c) ((hw (back x 1)).sub (hw x)))).congr_fun ?_)
    intro b
    change A b • (electric M c b x).2 = _
    rw [hh,Pi.add_apply,Prod.snd_add,smul_add,← smul_sub,pin_smul,smul_comm (c^2) (A b)]
    rfl

theorem signal_law (hc : Short c) (hM : 0 < M) (ha : Slab.boundedField A) :
    SlabLaw M c (Slab.extend M c A) (signal M c A) :=
  ⟨funext (signal_evolves hc hM ha),signal_correction hc hM ha⟩

theorem SlabLaw.fixed {u : Signals} (h : SlabLaw M c A u) :
    fixedEnds (asVelocity u - endVelocity M A) := by
  rw [h.electric,add_sub_cancel_left]
  intro x
  simp only [correction,mean_smul,mean_pin,mul_zero,and_self]

end KS.SlabTime
