import KSRefinement.LinkVolume
import KSRefinement.TorusSlices
import KSRefinement.TrialCoercivity

/-!
# Product Haar volume of an explicit trial set

At spatial side N take every link within chord distance 2/N of
the identity. This smaller set has the required volume, and all its
plaquettes lie within 8/N of the identity.
-/

noncomputable section
namespace KS.Trial
open Wilson Set MeasureTheory Real Grid Axial

set_option synthInstance.maxSize 1024

def cells (N T : ℕ) := (T:ℝ)*N*N

theorem cells_nonneg (N T : ℕ) : 0 ≤ cells N T := by unfold cells; positivity

def tiny (N T : ℕ) : Set (SpaceTime N T) :=
  (Torus.chart N T).read ⁻¹' univ.pi fun _ => ball (2/N)

variable {N T : ℕ} [NeZero N] [NeZero T]

theorem tiny_measurable (N T : ℕ) [NeZero N] [NeZero T] : MeasurableSet (tiny N T) :=
  (MeasurableSet.pi countable_univ (fun _ _ => measurable_ball _)).preimage
    (Torus.chart N T).cont.measurable

theorem tiny_mass (N T : ℕ) [NeZero N] [NeZero T] :
    (productHaar N T).real (tiny N T) =
      linkHaar.real (ball (2/N)) ^ Fintype.card (Torus.Bond N T) := by
  letI := Torus.product_left N T
  have hp := (Torus.chart N T).read_preserves (productHaar N T)
  have hs : MeasurableSet (univ.pi fun _ : Torus.Bond N T => ball (2/N)) :=
    MeasurableSet.pi countable_univ (fun _ _ => measurable_ball _)
  rw [tiny,hp.measureReal_preimage hs.nullMeasurableSet,Measure.real_def,RP.Cut.law,
    Measure.pi_pi,ENNReal.toReal_prod,Finset.prod_const,Finset.card_univ]
  rfl

theorem link_log (N : ℕ) [NeZero N] :
    exp (-(8*log (2+(N:ℝ)))) ≤ linkHaar.real (ball (2/N)) := by
  have h := log_le_log (by positivity : 0 < 2*(N:ℝ)+1)
    (show 2*(N:ℝ)+1 ≤ (2+(N:ℝ))^2 by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  rw [log_pow] at h
  push_cast at h
  refine le_trans (b := exp (-((4:ℕ)*log (2*(N:ℝ)+1)))) (exp_le_exp.mpr ?_) ?_
  · push_cast; linarith only [h]
  rw [exp_neg,exp_nat_mul,exp_log (by positivity)]
  exact link_volume (NeZero.pos _)

theorem tiny_volume (N T : ℕ) [NeZero N] [NeZero T] :
    exp (-(24 * cells N T * log (2+(N:ℝ)))) ≤ (productHaar N T).real (tiny N T) := by
  rw [tiny_mass]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (exp_pos _).le (link_log N) _)
  rw [← exp_nat_mul,cells]
  simp only [Torus.Bond,Fintype.card_prod,Grid.count,Fintype.card_fin,ZMod.card]
  push_cast
  congr 1
  ring

theorem tiny_pos (N T : ℕ) [NeZero N] [NeZero T] : 0 < productHaar N T (tiny N T) :=
  ENNReal.toReal_pos_iff.mp ((exp_pos _).trans_le (tiny_volume N T)) |>.1

omit [NeZero N] [NeZero T] in
theorem tiny_links {U : SpaceTime N T} (hu : U ∈ tiny N T) :
    Binary.Small (2/N) (Grid.lift U) :=
  fun e => mem_univ_pi.mp hu (project N T e.1,e.2)

omit [NeZero N] [NeZero T] in
theorem tiny_regular {U : SpaceTime N T} (hu : U ∈ tiny N T) :
    Axial.Regular (8/N) (Grid.lift U) := by
  intro x i j
  refine (face_gap _ _ _ _).trans ?_
  refine (add_le_add (add_le_add (add_le_add (tiny_links hu _) (tiny_links hu _))
    (tiny_links hu _)) (tiny_links hu _)).trans_eq ?_
  ring

theorem tiny_energy {U : SpaceTime N T} (hu : U ∈ tiny N T) :
    W U ≤ cells N T * (96/(N:ℝ)^2) := by
  have hp (x i j) := pow_le_pow_left₀ (gap_nonneg _) (tiny_regular hu x i j) 2
  have hc (x i j) : Axial.cost (face (Grid.lift U) x i j) ≤ 32 / (N:ℝ)^2 := by
    have h := hp x i j
    rw [gap_sq,div_pow,div_eq_mul_inv] at h
    rw [div_eq_mul_inv]
    linarith only [h]
  have hs (z : Point N T) : siteCost (Grid.lift U) (site z) ≤ 96 / (N:ℝ)^2 := by
    refine (add_le_add (add_le_add (hc (site z) 0 1) (hc (site z) 0 2))
      (hc (site z) 1 2)).trans_eq ?_
    ring
  refine (Finset.sum_le_sum fun z _ => hs z).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Grid.count,nsmul_eq_mul,cells]
  push_cast
  rfl

end KS.Trial
