import KSRefinement.EquilibriumAction

/-!
# Periodic frame changes of a constrained critical point
-/
noncomputable section
namespace KS.Flat
open Axial Block Cube Decay Trial Finset Grid Wilson
open scoped Matrix Classical
set_option synthInstance.maxSize 1024

theorem spin_bound {I : Type} [Fintype I] (g : I → SU2) (x : Colored I → ℝ) :
    ‖spin g x‖ ≤ 6*‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e => ?_
  rw [spin_apply]
  exact (norm_le_pi_norm _ e.2).trans ((transport_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
      fun j => norm_le_pi_norm x (e.1,j)) (by norm_num)))

variable {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule} {A : Interaction S}
  {m : ℕ} {B : Links} {z : Source N T k → ℝ} {p : Target N T → ℝ}
  {b δ : ℝ} {g : Frame}

theorem lagrange_spin (hc : ColorInvariant S.μ (A.atRatio m)) (hg : Period N T g)
    (B : Links) (p : Target N T → ℝ) (x : Source N T k → ℝ) :
    lagrange A m (Axial.gauge g B) (spin (coarseFrame N T g) p)
      (spin (fineFrame N T k g) x) = lagrange A m B p x := by
  have he : ∀ v, mass (spin (coarseFrame N T g) v) = 1*mass v := by
    intro v
    rw [one_mul,spin_mass]
  simp only [lagrange,Pi.sub_apply,Function.comp_apply,freeEnergy,background_spin hg,
    rootedTotal,scaledRoot,hc.gauge,hard_spin hg,pairing_apply,map_pair _ _ he,one_mul]

theorem Equilibrium.gauge (h : Equilibrium A m B z p b) (hA : A.Regular)
    (hc : ColorInvariant S.μ (A.atRatio m)) (hg : Period N T g)
    (hB : Axial.Regular δ B) (hd : 0 ≤ δ) (hb : 6*b < 1/3)
    (hs : 48*(640^k*(12*b+δ)) < 1) :
    Equilibrium A m (Axial.gauge g B) (spin (fineFrame N T k g) z)
      (spin (coarseFrame N T g) p) (6*b) := by
  have hz := (spin_bound (fineFrame N T k g) z).trans
    (mul_le_mul_of_nonneg_left h.size (by norm_num))
  refine ⟨hz,(spin_bound _ p).trans (mul_le_mul_of_nonneg_left h.multiplier (by norm_num)),?_,?_⟩
  · rw [background_spin hg,Binary.raw_iterate,pull_coarse,h.feasible]
  have hu := background_regular hB hd h.size
  have hpos := (norm_nonneg _).trans h.size
  have hn : 0 ≤ 12*b+δ := by positivity
  have hv := (hard_smooth 1 hu hn hs).differentiableAt (by simp)
  have hw : DifferentiableAt ℝ (hard N T k (Axial.gauge g B)) (spin (fineFrame N T k g) z) :=
    (hard_smooth 1 (by rw [background_spin hg]; exact hu.gauge _) hn hs).differentiableAt (by simp)
  apply (stationary_iff hA (hz.trans_lt hb) hw).mpr
  have ht := (stationary_iff hA (by linarith [h.size] : ‖z‖ < 1/3) hv).mp h.stationary
  let F := spin (fineFrame N T k g)
  let G := spin (fineFrame N T k g)⁻¹
  have hgf : G (F z) = z := by
    simpa only [inv_inv] using spin_right (fineFrame N T k g)⁻¹ z
  have he : lagrange (k := k) A m (Axial.gauge g B) (spin (coarseFrame N T g) p) =
      lagrange A m B p ∘ G := by
    funext x
    exact (congrArg (lagrange A m (Axial.gauge g B) (spin (coarseFrame N T g) p))
      (spin_right (fineFrame N T k g) x).symm).trans (lagrange_spin hc hg B p (G x))
  rw [he]
  have hv' := ht
  rw [← hgf] at hv'
  simpa only [ContinuousLinearMap.zero_comp] using hv'.comp (F z) G.hasFDerivAt

end KS.Flat
