import KSRefinement.SlabPairing

/-!
# Stationarity under finite-energy endpoint-preserving variations

The mixed term is a spatial divergence after time integration by
parts. Each flux has an absolutely convergent sum on the cover. The
proof allows variations of infinite support.
-/

noncomputable section
namespace KS.SlabTime
open Cover (Site step)
open Fiber (Dir)

def Square (F : Flux) := Summable (fun x => kinetic (F x))

def squareSpeed (X : Velocity) :=
  Square (fun x => (X x).1) ∧ Square (fun x => (X x).2)

def fixedEnds (X : Velocity) :=
  ∀ x, mean (X x).1 = 0 ∧ mean (X x).2 = 0

def mixed (c : ℝ) (V : Velocity) (W : Flux) (H : Velocity) (x : Site) :=
  pairing (V x).1 (H x).1 + pairing (V x).2 (H x).2 + c^2 * pairing (W x) (integrate H x)

variable {N : ℕ} {c : ℝ} {F G : Flux} {H V : Velocity}

theorem Square.reindex (hf : Square F) (e : Site ≃ Site) : Square (fun x => F (e x)) :=
  e.summable_iff.mpr hf

theorem Square.prev (hf : Square F) (i : Dir) : Square (fun x => F (back x i)) :=
  hf.reindex (Equiv.subRight (Pi.single i 1))

theorem Square.next (hf : Square F) (i : Dir) : Square (fun x => F (step x i)) :=
  hf.reindex (Equiv.addRight (Pi.single i 1))

theorem Square.integral (hf : Square F) : Square (fun x => J (F x)) :=
  Summable.of_nonneg_of_le (fun _ => kinetic_nonneg _) (fun _ => kinetic_J _) hf

theorem Square.product (hf : Square F) (hg : Square G) :
    Summable (fun x => pairing (F x) (G x)) := by
  refine Summable.of_norm_bounded (Summable.add hf hg) ?_
  intro x
  rw [Real.norm_eq_abs]
  linarith only [pairing_le (F x) (G x),abs_nonneg (pairing (F x) (G x))]

theorem Square.sub (hf : Square F) (hg : Square G) : Square (fun x => F x - G x) := by
  unfold Square
  simp only [kinetic_sub]
  exact (Summable.sub hf ((hf.product hg).mul_left 2)).add hg

theorem Square.add (hf : Square F) (hg : Square G) : Square (fun x => F x + G x) := by
  unfold Square
  simp only [kinetic_add]
  exact (Summable.add hf ((hf.product hg).mul_left 2)).add hg

theorem squareSpeed.integrate (h : squareSpeed V) : Square (integrate V) :=
  (((h.2.next 1).sub h.2).sub ((h.1.next 2).sub h.1)).integral

theorem squareSpeed.sub (h : squareSpeed V) (g : squareSpeed H) : squareSpeed (V-H) :=
  ⟨h.1.sub g.1,h.2.sub g.2⟩

theorem zero_difference {f : Site → ℝ} (hf : Summable f) (i : Dir) :
    HasSum (fun x => f (step x i) - f x) 0 := by
  have hh := (Equiv.addRight (Pi.single i 1)).hasSum_iff.mpr hf.hasSum
  have h := hh.sub hf.hasSum
  rw [sub_self] at h
  exact h

def current (W : Flux) (Y : Flux) (i : Dir) (x : Site) :=
  pairing (W (back x i)) (J (Y x))

theorem current_sum (hf : Square F) (hg : Square G) (i : Dir) :
    HasSum (fun x => current F G i (step x i) - current F G i x) 0 :=
  zero_difference ((hf.prev i).product hg.integral) i

theorem mixed_eq (c : ℝ) (W : Flux) (E H : Velocity) (x : Site)
    (he : ∃ a b, E x = (constant a,constant b)) (hh : fixedEnds H) :
    mixed c (E + correction c W) W H x = c^2 *
      ((current W (fun y => (H y).2) 1 (step x 1) - current W (fun y => (H y).2) 1 x) -
       (current W (fun y => (H y).1) 2 (step x 2) - current W (fun y => (H y).1) 2 x)) := by
  obtain ⟨a,b,hab⟩ := he
  simp only [mixed,Pi.add_apply,hab,Prod.fst_add,Prod.snd_add,correction,pairing_add,
    pairing_constant,(hh x).1,(hh x).2,pairing_smul,pin_pair _ _ (hh x).1,pin_pair _ _ (hh x).2,
    adjoint,integrate,curl,map_sub,pairing_sub,pairing_sub_right,current,back_step]
  ring

theorem stationary {B : Flux} {E : Velocity} {w : Site → ℝ} {A : ℝ}
    (hc : Short c) (hd : LocalData w A B E) (he : ∀ x, ∃ a b, E x = (constant a,constant b))
    (hw : Square (magnetic c B E)) (hv : squareSpeed H) (hh : fixedEnds H) :
    HasSum (mixed c (speed c B E) (magnetic c B E) H) 0 := by
  have hu := ((current_sum hw hv.2 1).sub (current_sum hw hv.1 2)).mul_left (c^2)
  rw [sub_self,mul_zero] at hu
  rw [hd.equation hc]
  exact hu.congr_fun fun x => mixed_eq c _ _ _ x (he x) hh

end KS.SlabTime
