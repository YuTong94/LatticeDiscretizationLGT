import KSRefinement.WilsonMovingGauge
import KSRefinement.WilsonNonlinear

/-!
# The divergence gauge with an optional reference field

The gauge acts on the actual Wilson solution. Its logarithms use
the globally smooth cutoff chart, which agrees with the true inverse
in a fixed neighborhood. Only the eventual rate identity needs that
neighborhood. The gauge itself exists on any finite time interval.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set
variable {V : ℝ → Config N} {X : ℝ → Data N} {a b t : ℝ} {s : Set ℝ}

abbrev Raw (N : ℕ) := Vertex N → Fin 2 → Quat
abbrev Argument (N : ℕ) := (Raw N × Data N) × Section N

def raw (U : Config N) : Raw N := fun x i => U x i

def coord (U : Config N) : Data N := fun o x => (N:ℝ) * Axial.component o.2 (U x o.1)

def rotated (z : Argument N) : Data N :=
  fun o x => (N:ℝ) * Axial.component o.2
    (z.2 x * z.1.1 x o.1 * star (z.2 (x+axis o.1)))

def drive (z : Argument N) : Section N := omega (rotated z - z.1.2)

theorem rotated_smooth (N : ℕ) [NeZero N] : ContDiff ℝ 1 (rotated (N := N)) := by
  have hg (x : Vertex N) : ContDiff ℝ 1 (fun z : Argument N => z.2 x) :=
    (contDiff_apply ℝ (fun _ => Quat) x).comp contDiff_snd
  have hu (x : Vertex N) (i : Fin 2) :
      ContDiff ℝ 1 (fun z : Argument N => z.1.1 x i) :=
    (contDiff_apply ℝ (fun _ => Quat) i).comp
      ((contDiff_apply ℝ (fun _ => (Fin 2 → Quat)) x).comp (contDiff_fst.comp contDiff_fst))
  exact contDiff_pi.mpr fun o => contDiff_pi.mpr fun x =>
    contDiff_const.mul ((Axial.component_smooth o.2 1).comp
      (((hg x).mul (hu x o.1)).mul (conjugate.contDiff.comp (hg (x+axis o.1)))))

theorem drive_smooth (N : ℕ) [NeZero N] : ContDiff ℝ 1 (drive (N := N)) :=
  contDiff_pi.mpr fun x => embed.contDiff.comp ((div none).contDiff.comp
    (contDiff_const.fun_smul ((patch x).contDiff.comp
      ((rotated_smooth N).sub (contDiff_snd.comp contDiff_fst)))))

structure Framed (V : ℝ → Config N) (X : ℝ → Data N) (a b : ℝ) where
  g : ℝ → Gauge N
  start : g a = 1
  motion : ∀ t ∈ Icc a b, ∀ x,
    Moves (fun u => g u x) (omega (coord (Wilson.gauge (g t) (V t)) - X t) x)
      ((N:ℝ)^2) (Icc a b) t

omit [NeZero N] in
theorem raw_cont (hv : Evolves V ((N:ℝ)^2) a) :
    ContinuousOn (fun t => raw (V t)) (Icc a b) :=
  continuousOn_pi.mpr fun x => continuousOn_pi.mpr fun i => fun _ ht =>
    (hv.window_motion ht x i).continuousWithinAt

theorem framed_exists (hv : Evolves V ((N:ℝ)^2) a) (hx : ContinuousOn X (Icc a b))
    (hab : a < b) : Nonempty (Framed V X a b) := by
  obtain ⟨g,hg,hd⟩ := driven_gauge ((N:ℝ)^2) hab ((raw_cont hv).prodMk hx)
    (drive_smooth N) (fun _ x => omega_skew x _)
  exact ⟨⟨g,hg,hd⟩⟩

namespace Framed
variable (H : Framed V X a b)

def U (t : ℝ) := Wilson.gauge (H.g t) (V t)
def field (t : ℝ) := coord (H.U t)

omit [NeZero N] in
theorem initial : H.U a = V a := by
  funext x i
  simp [U,H.start,Wilson.gauge]

omit [NeZero N] in
theorem field_initial : H.field a = coord (V a) := by rw [field,H.initial]

omit [NeZero N] in
theorem link_deriv (hv : Evolves V ((N:ℝ)^2) a) (ht : t ∈ Icc a b) (x : Vertex N) (i : Fin 2) :
    let w := omega (H.field t - X t)
    HasDerivWithinAt (fun u => (H.U u x i : Quat))
      ((N:ℝ)^2 • ((velocity (H.U t) i x + w x) * (H.U t x i : Quat) -
        (H.U t x i : Quat) * w (x+axis i))) (Icc a b) t :=
  (hv.window_motion ht).moving (g := H.g) (H.motion t ht) (fun _ => omega_skew _ _) x i

omit [NeZero N] in
theorem continuous (hv : Evolves V ((N:ℝ)^2) a) :
    ContinuousOn H.field (Icc a b) := by
  apply continuousOn_pi.mpr
  intro o
  refine continuousOn_pi.mpr fun x => ?_
  have hl : ContinuousOn (fun t => (H.U t x o.1 : Quat)) (Icc a b) :=
    fun _ ht => (H.link_deriv hv ht _ _).continuousWithinAt
  exact continuousOn_const.mul ((Axial.component_smooth o.2 1).continuous.comp_continuousOn hl)

end Framed
end KS.SpatialFlow.Local
