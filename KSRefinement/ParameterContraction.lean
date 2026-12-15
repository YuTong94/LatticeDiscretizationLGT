import KSRefinement.CubeTilt

/-!
# Differentiating one connected Gaussian contraction with a parameter

A coordinate derivative is vertical. The radial average is differentiated
on the compact interval with both the parameter and the Gaussian variable
free. We allow one spare differentiability order for the integral.
-/
noncomputable section
namespace KS.Shell
open Smooth Filter Topology Set
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J] [DecidableEq J]
  {F : E × Row J → ℝ} {v : ℕ → E × Row J → ℝ}
  {x : E} {n L : ℕ} {C D : ℝ}

def rayCost (n : ℕ) (C : ℝ) := AtBound.compCost n C (max 1 1)

omit [DecidableEq J] in
theorem ray_bound (h : AtBound (n+1) F (x,0) C) (hx : ‖x‖ ≤ 1) :
    AtBound n (fun q => RegularTest.ray 0 (fun w => F (q.1,w)) q.2) (x,0)
      (rayCost n C) := by
  let z : E × Row J := (x,0)
  let P (y : (E × Row J) × ℝ) := (y.1.1,y.2 • y.1.2)
  have he (t : ℝ) : P (z,t) = z := by simp [P,z]
  have hf : OnFiber (n+1) (F ∘ P) z := by
    intro t _
    have hP : ContDiffAt ℝ (↑(n+1:ℕ)) P (z,t) :=
      (contDiffAt_fst.comp _ contDiffAt_fst).prodMk
        (contDiffAt_snd.smul (contDiffAt_snd.comp _ contDiffAt_fst))
    have hs : ContDiffAt ℝ (↑(n+1:ℕ)) F (P (z,t)) := (he t).symm ▸ h.smooth
    exact hs.comp _ hP
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      AtBound n (fun y => (F ∘ P) (y,t)) z (rayCost n C) := by
    have hid := AtBound.unitBall (x := z) (norm_prod_le_iff.mpr ⟨hx,by simp [z]⟩) n
    have hs := (hid.snd.smul t).mono
      (show |t| * 1 ≤ 1 by rw [mul_one,abs_of_nonneg ht.1]; exact ht.2)
    have hh : AtBound n F (P (z,t)) C := by rw [he]; exact h.lower (Nat.le_succ _)
    exact AtBound.comp (f := fun y => P (y,t)) (x := z) hh (hid.fst.prod hs)
  refine (hf.mean_bound hp).congr (Eventually.of_forall fun y => ?_)
  simp only [RegularTest.ray,pow_zero,one_mul,intervalMean,Function.comp_apply,P]

def contractCost (n : ℕ) (C D : ℝ) :=
  let B := rayCost (n+1) C
  max B (2^n * B * D)

theorem contraction_bound (h : AtBound (n+3) F (x,0) C)
    (hv : ∀ j, AtBound (n+1) (v j) (x,0) D) (hx : ‖x‖ ≤ 1) (a : Contraction J L) :
    AtBound n (fun q => Contraction.act (fun j w => v j (q.1,w)) a
      (fun w => F (q.1,w)) q.2) (x,0) (contractCost n C D) := by
  have hl := ray_bound (h.vertical (Flat.unit_norm a.1).le) hx
  rcases a with ⟨i,_|j⟩
  · exact (hl.vertical (Flat.unit_norm i).le).mono (le_max_left ..)
  exact ((hl.lower (Nat.le_succ _)).mul
    ((hv j).vertical (Flat.unit_norm i).le)).mono (le_max_right ..)

end KS.Shell

namespace KS.Smooth.Subexponential
open Shell
variable {u v : ℕ → ℝ}

theorem contractCost (hu : Subexponential u) (hv : Subexponential v) (n : ℕ) :
    Subexponential (fun i => Shell.contractCost n (u i) (v i)) := by
  have h₁ := Subexponential.const zero_le_one
  have hb := hu.compose (h₁.max h₁) (n+1)
  have h₂ := Subexponential.const (by positivity : 0 ≤ (2:ℝ)^n)
  exact hb.max ((h₂.mul hb).mul hv)

end KS.Smooth.Subexponential
