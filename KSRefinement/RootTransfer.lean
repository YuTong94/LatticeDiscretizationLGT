import KSRefinement.FreeTransfer

/-!
# Stability of a rooted interaction at approximately matched coordinates

An exponentially small local perturbation of the displacement is allowed.
This applies to the classical density and to the incoming loop tensors.
-/
noncomputable section
namespace KS.Decay
open Flat Real Finset
open scoped Classical Matrix

variable {I Z : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace Z]
  {p : I → Z} {z b : Z} {R η θ C D G : ℝ} {x w : I → ℝ} {f : (I → ℝ) → ℝ}

theorem InteriorError.scalar (h : InteriorError p z R η D (x-w))
    (hf : Differentiable ℝ f) (hd : 0 ≤ D) (hc : 0 ≤ C)
    (hg : GrowthAt p θ G) (hη : 0 ≤ η) (ht : η ≤ θ)
    (ha : ∀ v i, |gradVec f v i| ≤ C*exp (-(2*θ)*dist (p i) b)) :
    innerWeight z R η b * |f x-f w| ≤ C*G*D := by
  let L := fun t : ℝ => w + t • (x-w)
  have he (t : ℝ) : HasDerivAt (f ∘ L) (fderiv ℝ f (L t) (x-w)) t := by
    apply (hf (L t)).hasFDerivAt.comp_hasDerivAt
    simpa [L] using ((hasDerivAt_id' t).smul_const (x-w)).const_add w
  obtain ⟨t,_,he'⟩ := exists_hasDerivAt_eq_slope (f ∘ L)
    (fun t => fderiv ℝ f (L t) (x-w)) zero_lt_one
    (fun u _ => (he u).continuousAt.continuousWithinAt) (fun u _ => he u)
  rw [Function.comp_apply,Function.comp_apply,show L 1 = x by simp [L],
    show L 0 = w by simp [L],sub_zero,div_one] at he'
  let A : Matrix Unit I ℝ := Matrix.of fun _ i => gradVec f (L t) i
  have hs : ExpRows (fun _ => b) p θ (C*G) A := by
    intro _
    refine (sum_le_sum (g := fun i => C * exp (-θ*dist b (p i))) ?_).trans ?_
    · intro i _
      refine (mul_le_mul_of_nonneg_left (ha _ i) (exp_pos _).le).trans_eq ?_
      rw [mul_left_comm,dist_comm (p i) b,← exp_add]
      congr 2
      ring
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hg _) hc
  rw [← he',fderiv_grad,dotProduct_comm]
  exact h.mulVec hs hη ht hd ()

end KS.Decay

namespace KS.Tile.Box
open Flat Cover Grid Axial ShellChart Decay Real Trial Block
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {z : Point N T} {y : Point M P} {R μ t D C L η : ℝ} {B V : Links}
  {x : Source N T k → ℝ} {w : Source M P k → ℝ}

theorem rooted_transfer (k : ℕ) (hμ : 0 < μ) (hd : 0 ≤ D) :
    ∃ C, 0 ≤ C ∧ ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P],
      ∀ (B V : Links), Repeats N T B → Repeats M P V →
      ∀ (z : Point N T) (y : Point M P) (R : ℝ) (hz : Fits N T R) (hy : Fits M P R),
      Agrees z y R B V → ∀ (v : Jets), (∀ d, ‖v d‖ ≤ D) → ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ (x : Source N T k → ℝ) (w : Source M P k → ℝ),
      ∀ {η L : ℝ}, 0 ≤ η → η ≤ μ/4 → 0 ≤ L →
      InteriorError (finePos N T k) (Flat.position z) R η L
        (x - (fineMap k z y hz hy).mat *ᵥ w) →
      ∀ i, dist (Flat.position z) (rootPos N T k i) ≤ R →
        |clippedRoot N T k μ t v B i x - clippedRoot M P k μ t v V (copyFine k z y i) w| ≤
          C * (L+1) * exp (-η*(R-dist (Flat.position z) (rootPos N T k i))) := by
  obtain ⟨C,hc,h₁⟩ := density_bound hμ
  obtain ⟨H,hh,h₂⟩ := density_bound (half_pos hμ)
  obtain ⟨G,hg,h₃⟩ := fine_growth k (by positivity : 0 < μ/4)
  refine ⟨D*C*G + 2*D*exp (μ/2)*H,by positivity,?_⟩
  intro N T M P _ _ _ _ B V hb hv z y R hz hy he v h t ht x w η L hη hr hL hx i hi
  let F := fineMap k z y hz hy
  have hm := he.value hz hb hv i hi hμ hd h ht h₂ (matches_copy hz hy w)
  have hl := hx.scalar (b := rootPos N T k i)
    (fun u => (h₁ N T k B hd h ht i u).1) hL (mul_nonneg hd hc) (h₃ N T) hη hr
    (fun u j => by rw [show 2*(μ/4) = μ/2 by ring]; exact (h₁ N T k B hd h ht i u).2.2 j)
  have hv' := innerWeight_bound hl
  rw [clearance,max_eq_right (sub_nonneg.mpr hi)] at hv'
  refine (abs_sub_le _ (clippedRoot N T k μ t v B i (F.mat *ᵥ w)) _).trans
    ((add_le_add hv' (hm.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : -(μ/2) ≤ -η)
        (sub_nonneg.mpr hi))) (by positivity)))).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  nlinarith only [show 0 ≤ D*C*G by positivity,show 0 ≤ 2*D*exp (μ/2)*H*L by positivity]

end KS.Tile.Box
