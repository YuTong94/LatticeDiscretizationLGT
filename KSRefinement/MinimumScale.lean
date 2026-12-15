import KSRefinement.EnergySpectrum

/-!
# Uniform radii for minimization and the averaged Hessian
-/
noncomputable section
namespace KS.Flat
open Decay Metric Axial Block
open scoped Matrix Classical

variable {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule}
  {B : Links} {A : Interaction S} {m : ℕ} {t δ d r θ U V D M b a c η W : ℝ}

/-- The radius a is used twice, once to find the minimum and once for
displacements. Curvature is bounded by c. -/
structure MinimumScale (k : ℕ) (d θ U V D M b a c η W : ℝ) : Prop where
  rate : 0 < θ
  lip : 0 ≤ V
  error : 0 ≤ D
  cost : 0 ≤ M
  lower : 0 < b
  radius : 0 < a
  inside : 2*a < d
  threshold : 0 < c
  level : c ≤ d
  decay : 0 < η
  slower : η ≤ θ/2
  numerator : 0 < W
  shift : V*a < b/4
  offset : D*c ≤ b/4
  contraction : W/(b/4/2) * (V*a) ≤ 1/2
  gradient : W/(b/4/2) * (M*c) < a/2
  spectrum : FineSpectrum k θ (U+b/4) (b/4) η W

theorem minimum_scale (k : ℕ) (hd : 0 < d) (hθ : 0 < θ)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hD : 0 ≤ D) (hM : 0 ≤ M) (hb : 0 < b) :
    ∃ a c η W : ℝ, MinimumScale k d θ U V D M b a c η W := by
  obtain ⟨η,W,hη,hη',hw,hs⟩ := fine_spectrum k hθ
    (by positivity : 0 ≤ U+b/4) (by positivity : 0 < b/4)
  obtain ⟨a,ε,ha,ha',he,move,small,test⟩ :=
    choose_minimum_radius (by positivity : 0 < d/3) (by positivity : 0 < b/4) hw hV
  let c := min d (min ε (b/4)/(1+D+M))
  have hc : 0 < c := by unfold c; positivity
  have hl : c * (1+D+M) ≤ min ε (b/4) := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have hv := mul_nonneg hD hc.le
  have hm := mul_nonneg hM hc.le
  exact ⟨a,c,η,W,hθ,hV,hD,hM,hb,ha,by linarith only [ha',hd],hc,min_le_left ..,
    hη,hη',hw,move,by linarith only [hc,hm,hl.trans (min_le_right ..)],small,
    test _ (by linarith only [hc,hv,hl.trans (min_le_left ..)]),hs⟩

namespace MinimumScale
variable (h : MinimumScale k d θ U V D M b a c η W)
include h

theorem perturb (hδ : δ ≤ c) {u : ℝ} (hu : u ≤ a) :
    b/2 ≤ b-(V*u+D*δ) := by
  linarith only [(mul_le_mul_of_nonneg_left hu h.lip).trans_lt h.shift,
    (mul_le_mul_of_nonneg_left hδ h.error).trans h.offset]

theorem doubled (hδ : δ ≤ c) {u : ℝ} (hu : u ≤ 2*a) :
    b/4 ≤ b-(V*u+D*δ) := by
  linarith only [mul_le_mul_of_nonneg_left hu h.lip,h.shift,
    (mul_le_mul_of_nonneg_left hδ h.error).trans h.offset]

theorem at_point (he : EnergyBounds N T k B A m t δ r d θ U V D M)
    (hA : A.Regular) (ht : |t| ≤ 1) (hδ : δ ≤ c)
    (hf : Gap b (referenceHessian N T k B (freeEnergy A m t B)))
    {y : Source N T k → ℝ} (hy : ‖y‖ ≤ 2*a) :
    fineFunctions N T k η W (b/4) (U+b/4) (hessian (constrainedEnergy A m t B r) y) := by
  have hz := hy.trans h.inside.le
  have hs := hessian_symm (he.regular y hz 2)
  exact h.spectrum N T _ (fun i j => congrFun (congrFun hs j) i)
    ((he.gap hA ht h.rate.le hf hz).lower (h.doubled hδ hy))
    ((he.rows.bound y (mem_closedBall_zero_iff.mpr hz)).mono
      (le_add_of_nonneg_right (div_nonneg h.lower.le (by norm_num))))

def segment (he : EnergyBounds N T k B A m t δ r d θ U V D M)
    {x v : Source N T k → ℝ} (hx : ‖x‖ ≤ a) (hv : ‖v‖ ≤ a) :
    letI := fineMetric N T k
    Segment (fun u : ℝ => hessian (constrainedEnergy A m t B r) (x + u • v)) θ V a := by
  letI := fineMetric N T k
  exact energySegment (U := U) (fun z hz => he.regular z hz 3)
    ⟨he.rows.size,he.rows.slope,he.rows.bound,he.rows.change⟩ h.inside hx hv

theorem averaged (he : EnergyBounds N T k B A m t δ r d θ U V D M)
    (hA : A.Regular) (ht : |t| ≤ 1) (hδ : δ ≤ c)
    (hf : Gap b (referenceHessian N T k B (freeEnergy A m t B)))
    {x v : Source N T k → ℝ} (hx : ‖x‖ ≤ a) (hv : ‖v‖ ≤ a) :
    fineFunctions N T k η W (b/4) (U+b/4)
      (morseAverage (fun u : ℝ => hessian (constrainedEnergy A m t B r) (x + u • v))) := by
  letI := fineMetric N T k
  have hz := hx.trans (show a ≤ d by linarith only [h.radius,h.inside])
  have hu : Rows θ U (hessian (constrainedEnergy A m t B r) x) :=
    he.rows.bound x (mem_closedBall_zero_iff.mpr hz)
  have hg := (he.gap hA ht h.rate.le hf hz).lower (h.perturb hδ hx)
  let s := h.segment he hx hv
  obtain ⟨rows,gap⟩ := s.average (C := U) (g := b/2) h.rate.le h.radius.le
    (by simpa using hu) (by simpa using hg)
  exact h.spectrum N T _ s.average_symm (gap.lower (by linarith only [h.shift]))
    (rows.enlarge (add_le_add_left h.shift.le _))

end MinimumScale
end KS.Flat
