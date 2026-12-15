import KSRefinement.TrackPull

/-!
# Integrands of the transport equations

The normalized higher coefficients require integration against powers
of time. The first one uses the derivative of the source along the ray.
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

def Good {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (H : Data N → F) :=
  ∀ ⦃p⦄, Safe p → ∀ n : ℕ, ContDiffAt ℝ n H p

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : Data N → F}

def alongPath (L : Data N → F) (p : Data N) := lift L (pull p)

def alongRate (H : Data N → ℝ) (p : Data N) :=
  applyOne (alongPath (fderiv ℝ H) p) (raySpeed p)

def firstTerm (H : Data N → ℝ) (p : Data N) :=
  mean (averaging (alongRate H p))

def nextTerm (j : ℕ) (H : Data N → ℝ) (p : Data N) :=
  mean (weight j * alongPath H p)

namespace Good

theorem diff (h : Good L) (hp : Safe p) : DifferentiableAt ℝ L p :=
  (h hp 1).differentiableAt (by norm_num)

theorem df (h : Good L) : Good (fderiv ℝ L) :=
  fun _ hp n => (h hp (n+1)).fderiv_right (by simp)

theorem along (h : Good L) (hp : Safe p) (n : ℕ) : Along n L (pull p) :=
  fun t => h (hp.shorter t) n

theorem path_at (h : Good L) (hp : Safe p) (t : Time) :
    alongPath L p t = L (pull p t) := (h.along hp 0).eval t

theorem path (h : Good L) : Good (alongPath L) :=
  fun _ hp n => (h.along hp (n+1)).smooth.comp (f := pull) _ (hp.domain.pull_jet n).smooth

theorem path_bound (h : Good L) (hp : Safe p)
    (hb : ∀ t, AtBound n L (pull p t) C) :
    AtBound n (alongPath L) p (AtBound.compCost n C (pullCost n)) :=
  (h.along hp (n+1)).compose (v := pull) (x := p) (g := L) (hp.domain.pull_jet n) hb

theorem rate_at (h : Good H) (hp : Safe p) (t : Time) :
    alongRate H p t = fderiv ℝ H (pull p t) (raySpeed p t) := by
  rw [alongRate,applyOne_eq,h.df.path_at hp]

theorem rate (h : Good H) : Good (alongRate H) := by
  intro p hp n
  have hl : ContDiffAt ℝ n (applyOne (E := Data N) (F := ℝ)) (alongPath (fderiv ℝ H) p) :=
    (applyOne_linear (E := Data N) (F := ℝ)).contDiff.contDiffAt
  exact (hl.comp (f := alongPath (fderiv ℝ H)) _ (h.df.path hp n)).clm_apply
    (hp.domain.raySpeed_jet n).smooth

theorem rate_bound (h : Good H) (hp : Safe p) (hb : ∀ t, AtBound (n+1) H (pull p t) C) :
    AtBound n (alongRate H) p (2^n * AtBound.compCost n C (pullCost n) * raySpeedCost n) := by
  have hd := h.df.path_bound hp (n := n) (fun t => (hb t).derivative)
  refine track_bound (h.rate hp n) (fun t => ?_)
  exact (track_eval hd t).clm_apply (track_eval (hp.domain.raySpeed_jet n) t)

theorem first (h : Good H) : Good (firstTerm H) := by
  intro p hp n
  have ht := h.rate hp n
  exact (mean.comp averaging : Track ℝ →L[ℝ] ℝ).contDiff.contDiffAt.comp
    (f := alongRate H) p ht

theorem next (h : Good H) (j : ℕ) : Good (nextTerm j H) := by
  intro p hp n
  have ht : ContDiffAt ℝ n (fun y => weight j * alongPath H y) p :=
    contDiffAt_const.mul (h.path hp n)
  exact (mean : Track ℝ →L[ℝ] ℝ).contDiff.contDiffAt.comp
    (f := fun y => weight j * alongPath H y) p ht

theorem first_bound (h : Good H) (hp : Safe p) (hb : ∀ t, AtBound (n+1) H (pull p t) C) :
    AtBound n (firstTerm H) p (2^n * AtBound.compCost n C (pullCost n) * raySpeedCost n) :=
  ((h.rate_bound hp hb).contraction averaging averaging_le).contraction mean mean_le

theorem next_bound (h : Good H) (hp : Safe p) (hb : ∀ t, AtBound n H (pull p t) C) (j : ℕ) :
    AtBound n (nextTerm j H) p (2^n * 1 * AtBound.compCost n C (pullCost n)) :=
  ((AtBound.const (weight_le j)).ringMul (h.path_bound hp hb)).contraction mean mean_le

theorem slope (h : Good H) (hp : Safe p) : Slope (alongPath H p) (alongRate H p) := by
  intro t ht
  let u : Time := projIcc 0 1 zero_le_one t
  have hh := (h.diff (hp.shorter u)).hasFDerivAt.comp_hasDerivAt t (pull_slope p t ht)
  change HasDerivAt _ (alongRate H p u) t
  rw [h.rate_at hp]
  refine hh.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  exact h.path_at hp _

end Good

end KS.Microscopic.Path
