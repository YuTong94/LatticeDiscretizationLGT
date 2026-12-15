import KSRefinement.EntryBound
import KSRefinement.IntervalJet

/-!
# Joint derivatives of a centered, segment-averaged Hessian

The center varies with the background. The displacement is kept as
an independent parameter until its derivatives are taken at zero.
-/
noncomputable section
namespace KS.Smooth
open Flat Decay Filter Topology Set
open scoped Matrix
variable {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : E × (I → ℝ) → ℝ} {c : E → I → ℝ} {x : E}
  {p : E × (I → ℝ)} {C D : ℝ} {n : ℕ}

def verticalHessian (P : E × (I → ℝ) → ℝ) (q : E × (I → ℝ)) :=
  hessian (fun w => P (q.1,w)) q.2

theorem AtBound.hessian (hp : AtBound (n+2) P p C) :
    EntryBound n (verticalHessian P) p C := by
  refine ⟨hp.nonneg,fun i j => ?_⟩
  have hu : ‖((0:E),unit j)‖ ≤ 1 := norm_prod_le_iff.mpr ⟨by simp,(unit_norm j).le⟩
  apply (((vertical_bound hp).fixedDir_le hu).proj i).congr
  filter_upwards [(hp.lower (show 2 ≤ n+2 by omega)).smooth.eventually (by simp),
    (vertical_bound hp).smooth.eventually (by simp)] with y hy hv
  rcases y with ⟨a,z⟩
  have he := (hv.differentiableAt (by simp)).hasFDerivAt.comp z
    ((hasFDerivAt_const a z).prodMk (hasFDerivAt_id z))
  have h₂ : ContDiffAt ℝ 2 P (a,z) := hy.of_le (by simp)
  have hs : ContDiffAt ℝ 2 (fun w => P (a,w)) z :=
    h₂.comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hx := DFunLike.congr_fun (he.unique (gradVec_derivative hs)) (unit j)
  change Flat.hessian (fun w => P (a,w)) z i j = fderiv ℝ (verticalGrad P) (a,z) (0,unit j) i
  have hu' : fderiv ℝ (verticalGrad P) (a,z) (0,unit j) =
      Flat.hessian (fun w => P (a,w)) z *ᵥ unit j := hx
  rw [hu']
  simp [unit,Matrix.mulVec_single]

def centeredAverage (P : E × (I → ℝ) → ℝ) (c : E → I → ℝ) (q : E × (I → ℝ)) :=
  morseMatrix (fun w => P (q.1,w)) (c q.1) q.2

def centeredCost (n : ℕ) (C D : ℝ) :=
  2 * AtBound.compCost n C (max 1 (AtBound.compCost n D 1 + 1))

theorem Subexponential.centeredCost {u v : ℕ → ℝ} (hu : Subexponential u)
    (hv : Subexponential v) (n : ℕ) :
    Subexponential (fun i => Smooth.centeredCost n (u i) (v i)) := by
  have h₁ := Subexponential.const zero_le_one
  exact (Subexponential.const zero_le_two).mul (hu.compose
    (h₁.max ((hv.compose h₁ n).add h₁)) n)

theorem centered_bound (hP : AtBound (n+3) P (x,c x) C)
    (hc : AtBound (n+1) c x D) (hx : ‖x‖ ≤ 1) :
    EntryBound n (centeredAverage P c) (x,0) (centeredCost n C D) := by
  refine ⟨mul_nonneg zero_le_two (AtBound.compCost_nonneg n hP.nonneg _),fun i j => ?_⟩
  let z : E × (I → ℝ) := (x,0)
  let F (p : (E × (I → ℝ)) × ℝ) := (p.1.1,c p.1.1 + p.2 • p.1.2)
  have hF (t) : F (z,t) = (x,c x) := by simp [F,z]
  let G (p : (E × (I → ℝ)) × ℝ) := 2*(1-p.2) * verticalHessian P (F p) i j
  have hH := (hP.hessian.entry i j)
  have hs : OnFiber (n+1) G z := by
    intro t _
    have hl : ContDiffAt ℝ (↑(n+1:ℕ)) F (z,t) :=
      (contDiffAt_fst.comp _ contDiffAt_fst).prodMk
        ((hc.smooth.comp _ (contDiffAt_fst.comp _ contDiffAt_fst)).add
          (contDiffAt_snd.smul (contDiffAt_snd.comp _ contDiffAt_fst)))
    have hb := hH.smooth
    rw [← hF t] at hb
    exact (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_snd)).mul (hb.comp _ hl)
  refine hs.mean_bound ?_
  intro t ht
  have hid := AtBound.unitBall (x := z)
    (norm_prod_le_iff.mpr ⟨hx,by simp [z]⟩) n
  have hg := AtBound.comp (f := Prod.fst) (x := z) (hc.lower (Nat.le_succ n)) hid.fst
  have hv := (hid.snd.smul t).mono (show |t| * 1 ≤ 1 by rw [mul_one,abs_of_nonneg ht.1]; exact ht.2)
  have hu := hid.fst.prod (hg.add hv)
  have hh := hH.lower (Nat.le_succ n)
  rw [← hF t] at hh
  have hw : |2*(1-t)| ≤ 2 := abs_le.mpr (by constructor <;> linarith [ht.1,ht.2])
  exact ((AtBound.comp (f := fun y => F (y,t)) (x := z) hh hu).smul (2*(1-t))).mono
    (mul_le_mul_of_nonneg_right hw (AtBound.compCost_nonneg n hP.nonneg _))

end KS.Smooth
