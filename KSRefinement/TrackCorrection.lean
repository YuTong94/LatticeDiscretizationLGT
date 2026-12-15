import KSRefinement.TrackFreeAction

/-!
# A smooth phase correction at zero duration

The envelope identity avoids dividing an action difference by a
vanishing duration. It also gives a spatial decomposition into
smooth plaquette contributions.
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

theorem Within.magnetic_deriv (h : Within (inputs U W s)) (t : Time) :
    HasDerivAt (fun a => scaledAction (inputs U W (a*s)))
      ((8*s^2) * magneticRay (inputs U W s) t) t.val := by
  have hd : Within (inputs U W (t.val*s)) := by
    have hv := h.dilated t
    rw [dilate_at] at hv
    exact hv
  have hh := terminal_deriv U (fun a => a*s) (fun _ => W) hd
    ((hasDerivAt_id' t.val).mul_const s) (hasDerivAt_const _ (base W))
  simp only [one_mul,show innerSum (momentum (inputs U W (t.val*s))) 0 = 0 by
    simp [innerSum],mul_zero,zero_add] at hh
  rw [h.magnetic_at,dilate_at]
  change HasDerivAt _ (8*s^2*(t.val*magneticMean (inputs U W (t.val*s)))) _
  unfold magneticMean
  convert hh using 1
  ring

theorem Within.integrated (h : Within (inputs U W s)) :
    scaledAction (inputs U W s) - scaledAction (inputs U W 0) =
      s^2 * phaseCorrection (inputs U W s) := by
  let q := magneticRay (inputs U W s)
  have hd (a : ℝ) (ha : a ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun r => scaledAction (inputs U W (r*s))) (8*s^2 * extend q a) a := by
    rw [Set.uIcc_of_le zero_le_one] at ha
    let t : Time := ⟨a,ha⟩
    change HasDerivAt _ (8*s^2 * extend q t) t.val
    rw [extend_at]
    exact h.magnetic_deriv t
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (continuous_extend q)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,zero_mul,one_mul] at hi
  change 8*s^2 * mean q = _ at hi
  change _ = s^2 * (8 * mean q)
  rw [← hi]
  ring

theorem action_correction (U : Config N) {x : Angular N} (hx : ‖x‖ < 1/384)
    (hs : |s| < 1/128) :
    action U s (terminal U x) = Shell.squares x / 2 / s +
      s * phaseCorrection (inputs U (terminal U x) s) := by
  by_cases hz : s = 0
  · simp [hz,action]
  have hp : Within (inputs U (terminal U x) s) := window hs U hx
  have hd := hp.integrated
  rw [free_action U hx] at hd
  rw [action,sub_eq_iff_eq_add.mp hd,add_div,sq,mul_assoc,mul_div_cancel_left₀ _ hz,add_comm]

def faceMean (z : Vertex N) (p : Data N) := mean (square (move p) z)

def faceTerm (z : Vertex N) (p : Data N) :=
  8 * mean (weight 1 * lift (faceMean z) (dilate p))

def faceTermCost (n : ℕ) :=
  |(8:ℝ)| * (2^n * 1 * AtBound.compCost n (squareCost n (moveCost n)) 2)

theorem Within.faceMean_jet (h : Within p) (n : ℕ) (z : Vertex N) :
    AtBound n (faceMean z) p (squareCost n (moveCost n)) :=
  (square_jet (h.move_jet n) z).contraction mean mean_le

theorem Within.face_along (h : Within p) (n : ℕ) (z : Vertex N) :
    Along n (faceMean z) (dilate p) :=
  fun t => ((h.dilated t).faceMean_jet n z).smooth

theorem Within.faceTerm_jet (h : Within p) (n : ℕ) (z : Vertex N) :
    AtBound n (faceTerm z) p (faceTermCost n) := by
  have hc := (h.face_along (n+1) z).compose (v := dilate) (x := p) (h.dilate_jet n)
    (fun t => (h.dilated t).faceMean_jet n z)
  exact (((AtBound.const (weight_le 1)).ringMul hc).contraction mean mean_le).smul 8

theorem Within.correction_sum (h : Within p) :
    phaseCorrection p = ∑ z, faceTerm z p := by
  have he : lift magneticMean (dilate p) = ∑ z, lift (faceMean z) (dilate p) := by
    ext t
    have ha : Along 0 magneticMean (dilate p) := fun t => (h.dilated t).magnetic_smooth 0
    rw [ha.eval,ContinuousMap.sum_apply,magneticMean,Path.spatial,map_sum]
    exact sum_congr rfl fun z _ => ((h.face_along 0 z).eval t).symm
  simp only [phaseCorrection,magneticRay,he,mul_sum,map_sum,faceTerm]

end KS.Microscopic.Path
