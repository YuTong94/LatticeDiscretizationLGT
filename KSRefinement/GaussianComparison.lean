import KSRefinement.EulerStability

/-!
# Comparison of a nonlinear equilibrium with the exact Gaussian minimizer

The tail constant and decay rate precede the Taylor tolerance.
A larger patch can therefore compensate a linear growth of the
link bound with the radius in the local frame.
-/
noncomputable section
namespace KS.Flat
open Axial Block Decay Real Grid
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule}

theorem patch_comparison (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∃ u : ℝ, 0 < u ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ {m B} {x : Source N T k → ℝ} {p d V R},
      Equilibrium A m B x p d → Repeats N T V → 0 < d → d ≤ u → 0 ≤ R →
      Axial.Regular d B → Axial.Regular d V → (∀ e, gap (V e) ≤ d) →
      ∀ i, MatchAt (finePos N T k i) (9+3*R) B V →
      |(absoluteField V x - gaussLift (2^m) k S.c (coarseAngles N T V)) i| ≤
        C*(ε+exp (-η*R))*d := by
  obtain ⟨θ,M,hθ,hm,hM⟩ := uniform_euler_rows A hA k
  obtain ⟨F,hf,hF⟩ := force_residual A hA k
  let η := min θ (S.μ/4)
  let D := 4*coordCost
  let G := M*D+M+D
  have hd : 0 ≤ D := mul_nonneg (by norm_num) coordCost_nonneg
  have hg : 0 ≤ G := by unfold G; positivity
  have hη : 0 < η := lt_min hθ (by have := S.positive; positivity)
  refine ⟨2*M*(1+F+G),η,by positivity,hη,fun ε he => ?_⟩
  obtain ⟨u,hu,hl⟩ := hF ε he
  obtain ⟨s,hs,hh⟩ := block_residual k he
  refine ⟨min u s,lt_min hu hs,?_⟩
  intro N T _ _ m B x p d V R h hv hpos hle hr hB hV hw i hi
  let a := coarseAngles N T V
  have ha : ‖a‖ ≤ D*d := (coarseAngles_bound hw N T).trans
    (mul_le_mul_of_nonneg_right (by unfold D; linarith [coordCost_nonneg]) hpos.le)
  have hx : ‖absoluteField V x‖ ≤ D*d := absolute_size hw h.size
  have heq := gaussLift_euler (M := 2^m) S.short k a
  have ht := gaussLift_constraint S.short.1 (by positivity : 0 < (2:ℕ)^m) k a
  have hn := (hM N T m).stability (R := R) hθ.le hm.le
    (by positivity : 0 ≤ ε + F*exp (-(S.μ/4)*R)) hpos.le hd ht heq hx h.multiplier ha i
  have hc := hn (fun j hj => hl N T h hv hpos (hle.trans (min_le_left ..)) hr hB hV hw j
    (hi.shrink (by linarith only [hj]))) (fun j hj =>
      (hh N T h hv (hle.trans (min_le_right ..)) hw j (hi.shrink (by linarith only [hj,hr]))).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hpos.le))
  apply hc.trans
  have hu' : exp (-(S.μ/4)*R) ≤ exp (-η*R) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..)) hr)
  have ht' : exp (-θ*R) ≤ exp (-η*R) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) hr)
  apply mul_le_mul_of_nonneg_right _ hpos.le
  rw [mul_assoc (2*M)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change ε + F*exp (-(S.μ/4)*R) + exp (-θ*R)*G ≤ _
  refine (add_le_add (add_le_add (le_refl ε) (mul_le_mul_of_nonneg_left hu' hf))
    (mul_le_mul_of_nonneg_right ht' hg)).trans ?_
  nlinarith only [mul_nonneg hf he.le,mul_nonneg hg he.le,(exp_pos (-η*R)).le]

end KS.Flat
