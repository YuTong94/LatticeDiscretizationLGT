import KSRefinement.TrackDifferentiate

/-!
# Terminal momentum and the derivative in duration

The scaled action is the physical dimensionless action times its
duration. The boundary formula for the scaled action is regular
also at zero duration.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

open Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {x : E}
  {A B C D : ℝ} {f g : E → Motion N} {a : E → ℝ}

variable {p : Data N} {v : ℝ → Motion N} {l : ℝ}

variable {W' : ℝ → Config N} {τ : ℝ → ℝ}

def inputs (U W : Config N) (s : ℝ) : Data N := (base U,base W,s)

def scaledAction (p : Data N) := principal p.2.2 (move p) (run p)

def momentum (p : Data N) := atTime 1 (run p)

def action (U : Config N) (s : ℝ) (W : Config N) := scaledAction (inputs U W s) / s

def partialTime (U : Config N) (s : ℝ) (W : Config N) :=
  4 * energy W - 2 * kinetic (run (inputs U W s)) 1 / s^2

theorem Within.critical (h : Within (inputs U W s)) :
    Critical s (move (inputs U W s)) (run (inputs U W s)) :=
  (Window.solves h).critical

theorem Within.spatial (h : Within (inputs U W s)) : Path.spatial (move (inputs U W s)) 1 =
    energy W := by
  rw [spatial_at]
  have he : atTime 1 (move (inputs U W s)) = base W := (Window.solves h).ends
  rw [he,magnetic_base]

theorem Within.identity (h : Within (inputs U W s)) :
    8*s^2 * mean (Path.spatial (move (inputs U W s))) - scaledAction (inputs U W s) =
      4*s^2 * energy W - 2*kinetic (run (inputs U W s)) 1 := by
  have he := h.critical.duration
  rw [h.spatial] at he
  exact he

theorem terminal_deriv (U : Config N) (τ : ℝ → ℝ) (W' : ℝ → Config N)
    (hw : Within (inputs U (W' l) (τ l))) (hτ : HasDerivAt τ r l)
    (hb : HasDerivAt (fun a => base (W' a)) Z l) :
    HasDerivAt (fun a => scaledAction (inputs U (W' a) (τ a)))
      (4 * innerSum (momentum (inputs U (W' l) (τ l))) Z +
        8 * τ l * r * mean (spatial (move (inputs U (W' l) (τ l))))) l := by
  let d := fun a => inputs U (W' a) (τ a)
  let v := fun a => run (d a)
  let q := fun a => move (d a)
  have hd : DifferentiableAt ℝ d l := (differentiableAt_const (base U)).prodMk
    (hb.differentiableAt.prodMk hτ.differentiableAt)
  have hr : DifferentiableAt ℝ run (d l) := (hw.run_jet 1).smooth.differentiableAt (by norm_num)
  have hv : DifferentiableAt ℝ v l := hr.comp l hd
  let R := deriv v l
  let H := integral R
  have hq : HasDerivAt q H l := by
    have hi := (integral (N := N)).hasFDerivAt.comp_hasDerivAt l hv.hasDerivAt
    exact hi.const_add (fix (base U))
  have ha : ∀ᶠ a in 𝓝 l, Within (d a) := hd.continuousAt.eventually hw.eventually
  have ht : Tangent (q l) H := tangent_deriv hq (ha.mono fun a h =>
    (Within.critical (U := U) (W := W' a) (s := τ a) h).unit)
  have hk : Moves H R := fun e => slope_J (R e)
  have he := principal_deriv (v := v) (q := q) hw.critical hk ht hq hv.hasDerivAt hτ
  have h₁ : atTime 1 H = Z :=
    (time_deriv hq 1).unique (hb.congr_of_eventuallyEq
      (ha.mono fun a h => (Window.solves h).ends))
  have h₀ : atTime 0 H = 0 := at_zero R
  rw [pairing_at,pairing_at,h₁,h₀,show innerSum (atTime 0 (v l)) 0 = 0 by
    simp [innerSum],sub_zero] at he
  exact he

theorem action_time (h : Within (inputs U W s)) (hs : s ≠ 0) :
    HasDerivAt (fun t => action U t W) (partialTime U s W) s := by
  have hi := terminal_deriv U id (fun _ => W) h (hasDerivAt_id s)
    (hasDerivAt_const _ (base W))
  have he := hi.div (hasDerivAt_id s) hs
  have hz : innerSum (momentum (inputs U W s)) 0 = 0 := by simp [innerSum]
  simp only [id_eq,hz,mul_zero,zero_add,mul_one] at he
  convert! he using 1
  unfold partialTime
  field_simp
  linarith only [h.identity]

theorem action_endpoint (h : Within (inputs U (W' l) s))
    (hb : HasDerivAt (fun a => base (W' a)) Z l) :
    HasDerivAt (fun a => action U s (W' a))
      (4 * innerSum (momentum (inputs U (W' l) s)) Z / s) l := by
  have he := terminal_deriv U (fun _ => s) W' h (hasDerivAt_const _ s) hb
  simp only [mul_zero,zero_mul,add_zero] at he
  exact he.div_const _

end KS.Microscopic.Path
