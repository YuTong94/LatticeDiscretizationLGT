import KSRefinement.TrackGlobal

/-!
# Concrete fields in the cutoff parametrix

These functions are globally regular for the left generators, and
smooth in time on the positive half-line. They agree with the physical
short solution on a fixed neighborhood of the diagonal.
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
variable {x₀ : Angular N} {δ : ℝ}

def fields (U : Config N) : WKB.Fields N where
  p s x := phaseCorrection (clipped U (s,x))
  v n s x := s^n * normalized n (clipped U (s,x))

def mesh (N : ℕ) [NeZero N] : WKB.Mesh N := fun _ => fields

theorem p_smooth (U : Config N) (n : ℕ) :
    ContDiff ℝ n (uncurry (fields U).p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact ((clipped_safe U z).domain.correction_smooth n).comp
    (f := clipped U) z (clipped_smooth U n).contDiffAt

theorem v_smooth (U : Config N) (k n : ℕ) :
    ContDiff ℝ n (uncurry ((fields U).v k)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (contDiffAt_fst.pow k).mul ((normalized_good k (clipped_safe U z) n).comp
    (f := clipped U) z (clipped_smooth U n).contDiffAt)

theorem v_origin (U : Config N) (k : ℕ) : (fields U).v k 0 0 = 0 := by
  have hx : ‖(0:Angular N)‖ < radius := by rw [norm_zero]; exact radius_pos
  have hs : |(0:ℝ)| < radius := by rw [abs_zero]; exact radius_pos
  change (0:ℝ)^k * normalized k (clipped U (0,0)) = 0
  rw [clipped_in U hx hs,terminal_zero]
  exact coeff_origin U k

def frameLog (U : Config N) (X : Frame N) : Angular N := fun i =>
  Axial.component i.2 (X i.1 * (((U i.1.1 i.1.2)⁻¹ : SU2) : Quat))

omit [NeZero N] in
theorem frameLog_eq (U W : Config N) : frameLog U (base W) = velocity U W := rfl

theorem frameLog_smooth (U : Config N) (n : ℕ) : ContDiff ℝ n (frameLog U) :=
  contDiff_pi.mpr fun i => (Axial.component_smooth _ n).comp
    ((contDiff_apply ℝ (fun _ => Quat) i.1).mul contDiff_const)

def phaseFrame (U : Config N) (z : ℝ × Frame N) :=
  Shell.squares (frameLog U z.2) / 2 / z.1 + z.1 * (fields U).p z.1 (frameLog U z.2)

def coeffFrame (U : Config N) (k : ℕ) (z : ℝ × Frame N) :=
  (fields U).v k z.1 (frameLog U z.2)

def phaseSlope (U : Config N) (s : ℝ) (W : Config N) := clockSlope (phaseFrame U) (s,base W)
def coeffSlope (U : Config N) (k : ℕ) (s : ℝ) (W : Config N) :=
  clockSlope (coeffFrame U k) (s,base W)

theorem free_smooth (U : Config N) (n : ℕ) :
    ContDiff ℝ n (fun X => Shell.squares (frameLog U X) / 2) :=
  (ContDiff.sum fun i _ => (contDiff_pi.mp (frameLog_smooth U n) i).pow 2).div_const _

theorem phase_of_smooth {R : Frame N → ℝ} {P : ℝ × Frame N → ℝ}
    (hr : ∀ n : ℕ, ContDiff ℝ n R) (hp : ∀ n : ℕ, ContDiff ℝ n P) :
    TimeSmooth (fun z => R z.2 / z.1 + z.1 * P z) := by
  constructor
  · intro s n
    have hc : ContDiff ℝ n (fun X => P (s,X)) :=
      (hp n).comp (contDiff_const.prodMk contDiff_id)
    exact ((hr n).div_const s).add (contDiff_const.mul hc)
  intro z hz n
  exact (((hr n).comp contDiff_snd).contDiffAt.div contDiffAt_fst hz.ne').add
    (contDiffAt_fst.mul (hp n).contDiffAt)

theorem phase_smooth (U : Config N) : TimeSmooth (phaseFrame U) := by
  apply phase_of_smooth (R := fun X => Shell.squares (frameLog U X) / 2)
    (P := uncurry (fields U).p ∘ (fun z => (z.1,frameLog U z.2))) (free_smooth U)
  intro n
  exact (p_smooth U n).comp (contDiff_fst.prodMk ((frameLog_smooth U n).comp contDiff_snd))

theorem coeff_smooth (U : Config N) (k : ℕ) : TimeSmooth (coeffFrame U k) := by
  have hc (n : ℕ) : ContDiff ℝ n (coeffFrame U k) :=
    (v_smooth U k n).comp (f := fun z : ℝ × Frame N => (z.1,frameLog U z.2))
      (contDiff_fst.prodMk ((frameLog_smooth U n).comp contDiff_snd))
  exact ⟨fun _ n => (hc n).comp (contDiff_const.prodMk contDiff_id),
    fun _ n => (hc n).contDiffAt⟩

theorem admissible (U : Config N) (J : ℕ) :
    (fields U).Admissible U J (phaseSlope U) (coeffSlope U) :=
  ⟨(p_smooth U 0).continuous,fun k _ => (v_smooth U k 0).continuous,fun k _ => v_origin U k,
    (phase_smooth U).restriction,fun i _ => (coeff_smooth U i).restriction⟩

end KS.Microscopic.Path
