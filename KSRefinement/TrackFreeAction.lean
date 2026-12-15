import KSRefinement.TrackPhysical

/-!
# Free action and radial time integration of the magnetic energy

At fixed physical endpoints the derivative of the scaled action
is eight times the duration times the mean magnetic energy.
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

variable {e : Link N} {j : Fin 3}
variable {H K : Data N → ℝ}
open Hamiltonian
variable {i : Link N × Fin 3}

theorem kinetic_constant (U : Config N) (x : Angular N) :
    kinetic (reference U x) = flat (kinetic (reference U x) 1) := by
  ext t
  rw [flat_at,kinetic_at,kinetic_at]
  refine sum_congr rfl fun e _ => ?_
  change ‖tangent (U e.1 e.2) (colors x e) t‖^2 =
    ‖tangent (U e.1 e.2) (colors x e) 1‖^2
  rw [tangent_norm,tangent_norm]

theorem free_action (U : Config N) {x : Angular N} (hx : ‖x‖ < 1/384) :
    scaledAction (inputs U (terminal U x) 0) = Shell.squares x / 2 := by
  have hp : Within (inputs U (terminal U x) 0) := window (s := 0) (by norm_num) U hx
  have hc (e : Link N) (j : Fin 3) :
      drive (inputs U (terminal U x) 0) (e,j) = x (e,j) := free_component U hx _
  have ha : Shell.squares x = 4 * kinetic (reference U x) 1 := by
    have ht := hp.drive_square
    rw [free_run U hx] at ht
    simp only [hc] at ht
    rw [Shell.squares,Fintype.sum_prod_type]
    exact ht
  rw [scaledAction,principal,free_run U hx,kinetic_constant,mean_flat,ha]
  change 2 * kinetic (reference U x) 1 + 4*(0:ℝ)^2 * _ = _
  ring

def dilate (p : Data N) : Track (Data N) :=
  joinTracks (flat p.1,joinTracks (flat p.2.1,elapsed p.2.2))

theorem dilate_at (p : Data N) (t : Time) :
    dilate p t = (p.1,p.2.1,t.val*p.2.2) := by rw [← elapsed_at]; rfl

theorem Within.dilate_jet (h : Within p) (n : ℕ) : AtBound n dilate p 2 := by
  have hi := AtBound.identity h.bound n
  exact (join_jet (hi.fst.contraction flat fun v => (flat_norm v).le)
    (join_jet (hi.snd.fst.contraction flat fun v => (flat_norm v).le)
      ((hi.snd.snd.contraction flat fun v => (flat_norm v).le).contraction J J_le))).mono
        (by norm_num)

theorem Within.dilated (h : Within p) (t : Time) : Within (dilate p t) := by
  rw [dilate_at]
  refine ⟨h.base,h.endpt,?_⟩
  change |t.val*p.2.2| < 1/128
  rw [abs_mul,abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans_lt h.time

def magneticMean (p : Data N) := mean (spatial (move p))

theorem Within.magnetic_smooth (h : Within p) (n : ℕ) :
    ContDiffAt ℝ n magneticMean p :=
  (mean : Track ℝ →L[ℝ] ℝ).contDiff.contDiffAt.comp
    (f := fun y => Path.spatial (move y)) p (spatial_smooth (h.move_jet n))

def magneticRay (p : Data N) := weight 1 * lift magneticMean (dilate p)

theorem Within.magnetic_at (h : Within p) (t : Time) :
    magneticRay p t = t.val * magneticMean (dilate p t) := by
  have ha : Along 0 magneticMean (dilate p) := fun t => (h.dilated t).magnetic_smooth 0
  rw [magneticRay,ContinuousMap.mul_apply,ha.eval,weight_at,pow_one]

def phaseCorrection (p : Data N) := 8 * mean (magneticRay p)

theorem Within.correction_smooth (h : Within p) (n : ℕ) :
    ContDiffAt ℝ n phaseCorrection p := by
  have ha : Along (n+1) magneticMean (dilate p) := fun t => (h.dilated t).magnetic_smooth _
  have hr : ContDiffAt ℝ n magneticRay p :=
    contDiffAt_const.mul (ha.smooth.comp (f := dilate) p (h.dilate_jet n).smooth)
  exact contDiffAt_const.mul ((mean : Track ℝ →L[ℝ] ℝ).contDiff.contDiffAt.comp
    (f := magneticRay) p hr)

end KS.Microscopic.Path
