import KSRefinement.DrivenGauge
import KSRefinement.WilsonPhysicalTime

/-!
# The Wilson force in a time-dependent gauge
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set
variable {U : Config N} {V : ℝ → Config N} {a b r t : ℝ} {s : Set ℝ}

omit [NeZero N] in
theorem flux_gauge (U : Config N) (g : Gauge N) (x : Vertex N) :
    flux (gauge g U) x = carry (g x) (flux U x) := by
  rw [flux,flux,square_holonomy,square_holonomy,holonomy_gauge,← carry_im]
  rfl

omit [NeZero N] in
theorem bwd_flux_gauge (U : Config N) (g : Gauge N) (x : Vertex N) (i : Fin 2) :
    bwd (gauge g U) x i (flux (gauge g U)) = carry (g x) (bwd U x i (flux U)) := by
  rw [bwd,bwd,flux_gauge,Wilson.gauge,sub_add_cancel,← carry_comp,← carry_comp]
  rw [mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc,mul_assoc,inv_mul_cancel,mul_one]

omit [NeZero N] in
theorem velocity_gauge (U : Config N) (g : Gauge N) (x : Vertex N) (i : Fin 2) :
    velocity (gauge g U) i x = carry (g x) (velocity U i x) := by
  simp only [velocity,speedX,speedY,bwd_flux_gauge,flux_gauge]
  split <;> rw [carry_sub]

omit [NeZero N] in
theorem force_velocity (U : Config N) (x : Vertex N) (i : Fin 2) :
    force U (x,i) = velocity U i x * (U x i : Quat) := by
  fin_cases i
  · exact force_X U x
  exact force_Y U x

omit [NeZero N] in
theorem Motion.moving (h : Motion V r s t)
    {g : ℝ → Gauge N} {w : Section N}
    (hg : ∀ x, Moves (fun u => g u x) (w x) r s t)
    (hw : ∀ x, star (w x) = -w x) (x : Vertex N) (i : Fin 2) :
    let W := fun u => gauge (g u) (V u)
    HasDerivWithinAt (fun u => (W u x i : Quat))
      (r • ((WilsonHeat.velocity (W t) i x + w x) * (W t x i : Quat) -
        (W t x i : Quat) * w (x+axis i))) s t := by
  dsimp only
  rw [velocity_gauge,add_comm]
  have hh := h x i
  rw [force_velocity] at hh
  exact ((hg x).mul (b := fun u => V u x i) hh).close (hg _) (hw _)

omit [NeZero N] in
theorem Motion.mono (h : Motion V r s t) {s' : Set ℝ} (hs : s' ⊆ s) :
    Motion V r s' t := fun x i => (h x i).mono hs

omit [NeZero N] in
theorem Motion.fixed (h : Motion V r s t) (g : Gauge N) :
    Motion (fun u => gauge g (V u)) r s t := by
  have hg (x : Vertex N) : Moves (fun _ => g x) 0 r s t := by
    simp only [Moves,zero_mul,smul_zero]
    exact (hasDerivAt_const t _).hasDerivWithinAt
  intro x i
  have hd := h.moving (g := fun _ => g) (w := 0) hg (fun _ => by simp) x i
  simp only [Pi.zero_apply,add_zero,mul_zero,sub_zero] at hd
  rw [force_velocity]
  exact hd

omit [NeZero N] in
theorem Evolves.fixed (h : Evolves V r a) (g : Gauge N) :
    Evolves (fun u => gauge g (V u)) r a := fun t ht => (h t ht).fixed g

omit [NeZero N] in
theorem Evolves.window_motion (h : Evolves V r a) (ht : t ∈ Icc a b) :
    Motion V r (Icc a b) t := (h t ht.1).mono Icc_subset_Ici_self

end KS.WilsonHeat
