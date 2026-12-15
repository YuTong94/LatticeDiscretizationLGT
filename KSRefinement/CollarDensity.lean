import KSRefinement.CollarError

/-!
# The free singularity and the regular correction

We normalize with respect to Haar probability in the translated chart.
The space-dependent correction is evaluated on a global smooth extension
of the logarithm.
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}

variable {f g : Config N → ℝ} {e : Link N} {j : Fin 3}

namespace Collar
variable {b δ K D s : ℝ} {B : ℝ → Angular N → ℝ} {V U W : Config N}

def dimension (N : ℕ) [NeZero N] : ℝ := Fintype.card (Link N × Fin 3)

def normLog (N : ℕ) [NeZero N] (d G s : ℝ) :=
  -(dimension N/2) * log (2*Real.pi*(G*s)) - (Fintype.card (Link N) : ℝ) * log (linkScale d)

def candidate (d G : ℝ) (V : Config N) (B : ℝ → Angular N → ℝ) (s : ℝ) (W : Config N) :=
  normLog N d G s - Shell.squares (velocity V W)/2/(G*s) + B s (velocity V W)

theorem normal (N : ℕ) [NeZero N] (h : LinkBox d) (hg : 0 < G) (hs : 0 < s) :
    exp (normLog N d G s) = (√(2 * Real.pi * (G*s)))⁻¹ ^ Fintype.card (Link N × Fin 3)
      * (linkScale d ^ Fintype.card (Link N))⁻¹ := by
  have ht := h.scale_pos
  have hp : 0 < 2*Real.pi*(G*s) := by positivity
  rw [← Real.exp_log (show 0 < _ * _ from mul_pos (pow_pos (inv_pos.mpr (sqrt_pos.mpr hp))
    (Fintype.card (Link N × Fin 3))) (inv_pos.mpr (pow_pos ht (Fintype.card (Link N)))))]
  congr 1
  rw [Real.log_mul (by positivity) (by positivity),Real.log_inv,Real.log_pow,Real.log_inv,
    Real.log_pow,Real.log_sqrt hp.le]
  unfold normLog dimension
  ring

theorem normLog_deriv (N : ℕ) [NeZero N] (d : ℝ) (hg : 0 < G) (hs : 0 < s) :
    HasDerivAt (normLog N d G) (-(dimension N/2)/s) s := by
  have hd := (((hasDerivAt_id' s).const_mul G).const_mul (2*Real.pi)).log
    (by dsimp; positivity)
  convert (hd.const_mul (-(dimension N/2))).sub_const
    ((Fintype.card (Link N) : ℝ) * log (linkScale d)) using 1
  field_simp
  ring

theorem gaussian (h : LinkBox d) (hg : 0 < G) (hs : 0 < s)
    (x : Angular N) (hx : ‖x‖ < d) :
    exp (candidate d G V B s (terminal V x)) =
    Shell.density (variance G s) x * ((linkScale d ^ Fintype.card (Link N))⁻¹ * exp (B s x)) := by
  rw [candidate,velocity_terminal h V hx,exp_add,sub_eq_add_neg,exp_add,normal _ h hg hs,
    Shell.density_eq,variance_value hg hs,show -(Shell.squares x/2/(G*s)) =
      -(2*(G*s))⁻¹ * Shell.squares x by ring]
  ring

theorem initial (w : Width d b r δ) (h : LinkBox d) (hg : 0 < G)
    (hc : Continuous (uncurry B)) (h₀ : B 0 0 = 0) {Y : ℝ → Config N → ℝ}
    (k : LogTime (candidate d G V B) Y) :
    StartsAt (k.wave (regular b V)) V := by
  let A := fun s x => product b V (terminal V x) *
    ((linkScale d ^ Fintype.card (Link N))⁻¹ * exp (B s x))
  have hm : Continuous (uncurry A) :=
    ((prod_cont b V).comp ((terminal_cont V).comp continuous_snd)).mul
      (continuous_const.mul hc.rexp)
  refine starts_of_chart hg h A hm ?_ ?_
  · have hp : product b V V = 1 := one w.pos V V fun e => by
      simpa [relative] using w.pos.le
    simp [A,h₀,hp]
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine ⟨fun W hw => ?_,fun x hx => ?_⟩
  · have hp : product b V W = 0 := by_contra fun hn => hw (w.mem (near_of_ne w.pos hn))
    rw [k.wave_re,hp,zero_mul]
  · rw [k.wave_re,gaussian h hg hs x hx]
    dsimp [A]
    ring

theorem gain (w : Width d b r δ) (V W Z : Config N) (e : Link N)
    (hs : 0 < G*s) (hne : Near b V W) (he : b ≤ Axial.cost (relative V W e))
    (hz : Axial.cost (relative V Z e) ≤ 4*r)
    (hb : B s (velocity V W) - B s (velocity V (Bond.take e W Z)) ≤ δ/(G*s)) :
    candidate d G V B s W - candidate d G V B s (Bond.take e W Z) ≤ -(3*δ)/(G*s) := by
  have ha := w.drop _ _ he (hne e) hz
  rw [← change_action V W Z e] at ha
  have hf := div_le_div_of_nonneg_right ha hs.le
  rw [sub_div] at hf
  unfold candidate
  linarith only [hb,hf,show -(3*δ)/(G*s) = δ/(G*s) - 4*δ/(G*s) by ring]

end Collar
end KS.Microscopic
