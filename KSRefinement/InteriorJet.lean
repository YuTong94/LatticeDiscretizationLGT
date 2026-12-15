import KSRefinement.MatrixJet

/-!
# Interpolation of a small scalar value on nested balls

The step size on each line is the available margin times the square
root of the spatial exponential. Only one extra derivative is needed.
-/
noncomputable section
namespace KS
open Smooth Decay Real Set

namespace Smooth
variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace Z]
  {x u : E} {f : E → ℝ} {R r B δ : ℝ} {a : KernelCost} {z w : Z}

theorem local_line {F G H : ℝ → ℝ} {A s : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (hf : ∀ t ∈ Icc 0 s, HasDerivAt F (G t) t) (hg : ∀ t ∈ Icc 0 s, HasDerivAt G (H t) t)
    (hv : ∀ t ∈ Icc 0 s, |F t| ≤ A) (hw : ∀ t ∈ Icc 0 s, |H t| ≤ B) :
    |G 0| ≤ 2*A/s+B*s := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope F G hs
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (fun t ht => hf t (Ioo_subset_Icc_self ht))
  have hsub : Icc 0 c ⊆ Icc 0 s := Icc_subset_Icc_right hc.2.le
  obtain ⟨d,hd,he'⟩ := exists_hasDerivAt_eq_slope G H hc.1
    (fun t ht => (hg t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht => hg t (hsub (Ioo_subset_Icc_self ht)))
  have h₁ : |G c| ≤ 2*A/s := by
    rw [he,sub_zero,abs_div,abs_of_pos hs]
    refine div_le_div_of_nonneg_right ?_ hs.le
    exact (abs_sub _ _).trans ((add_le_add (hv s ⟨hs.le,le_rfl⟩)
      (hv 0 ⟨le_rfl,hs.le⟩)).trans_eq (by ring))
  have h₂ : |G c-G 0| ≤ B*s := by
    have h := hw d (hsub (Ioo_subset_Icc_self hd))
    rw [he',sub_zero,abs_div,abs_of_pos hc.1,div_le_iff₀ hc.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left hc.2.le hB)
  have h₃ := abs_sub (G c) (G c-G 0)
  rw [sub_sub_cancel] at h₃
  exact h₃.trans (add_le_add h₁ h₂)

theorem line_dir (x u : E) {t : ℝ} (hf : DifferentiableAt ℝ f (x+t • u)) :
    HasDerivAt (fun s : ℝ => f (x+s • u)) (fixedDir f u (x+t • u)) t := by
  have hl : HasDerivAt (fun s : ℝ => x+s • u) u t := by
    simpa using ((hasDerivAt_id' t).smul_const u).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt _ hl

def interpolateCost (a : KernelCost) (hd : 0 < δ) (hb : 0 ≤ B) : KernelCost :=
  ⟨a.rate/2,2*a.size/δ+B*δ,half_pos a.pos,by
    have := a.nonneg
    positivity⟩

theorem local_dir (hd : 0 < δ) (hb : 0 ≤ B) (hx : ‖x‖+δ < R) (hu : ‖u‖ ≤ 1)
    (hf : ∀ y, ‖y‖ < R → AtBound 2 f y B)
    (hv : ∀ y, ‖y‖ < R → ‖f y‖ ≤ a.weight z w) :
    ‖fixedDir f u x‖ ≤ (interpolateCost a hd hb).weight z w := by
  let e := exp (-(a.rate/2)*dist z w)
  let s := δ*e
  have he : 0 < e := exp_pos _
  have hs : 0 < s := mul_pos hd he
  have h1 : e ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (half_pos a.pos).le) dist_nonneg)
  have ht (t : ℝ) (h : t ∈ Icc 0 s) : ‖x+t • u‖ < R := by
    have htu : ‖t • u‖ ≤ δ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h.1]
      exact (mul_le_of_le_one_right h.1 hu).trans (h.2.trans
        (mul_le_of_le_one_right hd.le h1))
    exact (norm_add_le _ _).trans_lt ((add_le_add le_rfl htu).trans_lt hx)
  have hf' (t : ℝ) (h : t ∈ Icc 0 s) := hf _ (ht t h)
  have hl := local_line hs hb
    (fun t h => line_dir x u ((hf' t h).smooth.differentiableAt (by norm_num)))
    (fun t h => line_dir x u (((hf' t h).fixedDir_le hu).smooth.differentiableAt (by norm_num)))
    (fun t h => hv _ (ht t h))
    (fun t h => (((hf' t h).fixedDir_le hu).fixedDir_le hu).value)
  rw [zero_smul,add_zero] at hl
  rw [Real.norm_eq_abs]
  refine hl.trans_eq ?_
  have he2 : exp (-a.rate * dist z w) = e^2 := by
    unfold e
    rw [sq,← exp_add]
    congr 1
    ring
  rw [KernelCost.weight,he2]
  change 2 * (a.size * e^2) / (δ*e) + B*(δ*e) = (2*a.size/δ+B*δ)*e
  field_simp
  ring

theorem interior_jet (n : ℕ) (hr : r < R) (a : KernelCost) (hb : 0 ≤ B) :
    ∃ b : KernelCost, ∀ (E Z : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [PseudoMetricSpace Z], ∀ (f : E → ℝ) (z w : Z),
      (∀ y, ‖y‖ < R → AtBound (n+1) f y B) →
      (∀ y, ‖y‖ < R → ‖f y‖ ≤ a.weight z w) →
      ∀ x, ‖x‖ < r → AtBound n f x (b.weight z w) := by
  induction n generalizing a R with
  | zero =>
    refine ⟨a,?_⟩
    intro E Z _ _ _ f z w hf hv x hx
    exact AtBound.zero ((hf x (hx.trans hr)).smooth.of_le (by simp)) (hv _ (hx.trans hr))
  | succ n ih =>
    let δ := (R-r)/2
    have hd : 0 < δ := half_pos (sub_pos.mpr hr)
    obtain ⟨b,hb'⟩ := ih (show r < r+δ by linarith) (interpolateCost a hd hb)
    refine ⟨a.add b,?_⟩
    intro E Z _ _ _ f z w hf hv x hx
    have hy (y : E) (h : ‖y‖ < r+δ) : ‖y‖+δ < R := by unfold δ at *; linarith
    have hh := hf x (hx.trans hr)
    refine (AtBound.succ (hh.lower (Nat.le_succ _)).smooth (hv _ (hx.trans hr))
      (b.weight_nonneg z w) (fun u hu => ?_)).mono ?_
    · exact hb' E Z (fixedDir f u) z w
        (fun y h => (hf y (by linarith [hy y h])).fixedDir_le hu)
        (fun y h => local_dir hd hb (hy y h) hu
          (fun y h => (hf y h).lower (by omega)) hv) x hx
    exact le_trans (max_le (le_add_of_nonneg_right (b.weight_nonneg _ _))
      (le_add_of_nonneg_left (a.weight_nonneg _ _))) (a.weight_add b _ _)

end Smooth
end KS
