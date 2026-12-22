import KSRefinement.WilsonPatch

/-!
# First variation in the divergence gauge

We differentiate in each ray of the dimensionless patch, including
both transports and the differential of the cutoff logarithm.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable (a b : Arm) (i : Fin 2) (o : Component) (p : Patch)

def dCurl (b : Arm) (p : Patch) :=
  atLink none b 0 p + atLink (some 0) b 1 p -
    (atLink none b 1 p + atLink (some 1) b 0 p)

def dSpeed (i : Fin 2) (p : Patch) :=
  if i = 0 then dCurl (some 1) p - dCurl none p
    else dCurl none p - dCurl (some 0) p

def dTotal (i : Fin 2) (p : Patch) :=
  dSpeed i p + div none p - div (some i) p

theorem imag_embed (v : Color) : imag (embed v) = embed v := by
  have h := congrArg (fun q : Quat => q.re) (embed_skew v)
  simp only [Quaternion.re_star,Quaternion.re_neg] at h
  change (embed v).im = embed v
  rw [imag_eq,show (embed v).re = 0 by linarith]
  simp

theorem ray (p : Patch) : HasDerivAt (fun t : ℝ => t • p) p 0 := by
  simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const p

theorem link_ray : HasDerivAt (fun t : ℝ => link a b i (t • p)) (embed (atLink a b i p)) 0 := by
  let L := embed.comp (atLink a b i)
  have h : HasFDerivAt NormedSpace.exp (1 : Quat →L[ℝ] Quat) (L ((0:ℝ) • p)) := by
    rw [zero_smul,map_zero]
    exact Axial.Chart.diff.hasFDerivAt
  simp only [link,rotate_val]
  exact h.comp_hasDerivAt (f := fun t : ℝ => L (t • p)) 0
    (L.hasFDerivAt.comp_hasDerivAt 0 (ray p))

theorem curl_ray : HasDerivAt (fun t : ℝ => curl b (t • p)) (embed (dCurl b p)) 0 := by
  have hl := (link_ray none b 0 p).fun_mul (link_ray (some 0) b 1 p)
  have hr := (link_ray none b 1 p).fun_mul (link_ray (some 1) b 0 p)
  have h := imag.hasFDerivAt.comp_hasDerivAt 0
    (hl.fun_mul (conjugate.hasFDerivAt.comp_hasDerivAt 0 hr))
  simp only [Function.comp_apply,zero_smul,link_zero,mul_one,one_mul,
    show ∀ q, conjugate q = star q from fun _ => rfl,star_one,star_add,embed_skew] at h
  rw [← neg_add,← sub_eq_add_neg,← map_add,← map_add,← map_sub,imag_embed] at h
  exact h

theorem prev_ray : HasDerivAt (fun t : ℝ => prev i (t • p)) (embed (dCurl (some i) p)) 0 := by
  have hr := link_ray none (some i) i p
  have h := ((conjugate.hasFDerivAt.comp_hasDerivAt 0 hr).fun_mul (curl_ray (some i) p)).fun_mul hr
  simp only [Function.comp_apply,zero_smul,link_zero,curl_zero,mul_one,one_mul,mul_zero,
    zero_mul,zero_add,add_zero,show ∀ q, conjugate q = star q from fun _ => rfl,star_one] at h
  exact h

theorem speed_ray : HasDerivAt (fun t : ℝ => speed i (t • p)) (embed (dSpeed i p)) 0 := by
  by_cases h : i = 0
  · simp only [speed,dSpeed,ite_eq_left h,map_sub]
    exact (prev_ray 1 p).fun_sub (curl_ray none p)
  simp only [speed,dSpeed,ite_eq_right h,map_sub]
  exact (curl_ray none p).fun_sub (prev_ray 0 p)

theorem total_ray : HasDerivAt (fun t : ℝ => total i (t • p)) (embed (dTotal i p)) 0 := by
  have hd (a : Arm) : HasDerivAt (fun t : ℝ => embed (div a (t • p))) (embed (div a p)) 0 :=
    (embed.comp (div a)).hasFDerivAt.comp_hasDerivAt 0 (ray p)
  have hl := link_ray none none i p
  have h := (((speed_ray i p).fun_add (hd none)).fun_mul hl).fun_sub (hl.fun_mul (hd (some i)))
  simp only [zero_smul,link_zero,speed_zero,map_zero,mul_zero,zero_mul,zero_add,add_zero,
    one_mul,mul_one] at h
  rw [dTotal,map_sub,map_add]
  exact h

theorem component_deriv (c : Fin 3) :
    fderiv ℝ (Axial.component c) 1 = Flat.componentL c :=
  ((Flat.componentL c).hasFDerivAt.comp 1 Axial.logQ_deriv).fderiv

theorem law_first : fderiv ℝ (law o) 0 p = dTotal o.1 p o.2 := by
  apply Flat.derivative_value ((law_smooth 1 o).differentiable (by simp) _)
  have hd : Differentiable ℝ (fderiv ℝ (Axial.component o.2)) :=
    ((Axial.component_smooth o.2 2).fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have hc := (hd _).hasFDerivAt.comp_hasDerivAt
    (l := fderiv ℝ (Axial.component o.2))
    (f := fun t : ℝ => link none none o.1 (t • p)) 0 (link_ray none none o.1 p)
  have h := HasDerivAt.clm_apply (F := Quat) (G := ℝ)
    (c := fderiv ℝ (Axial.component o.2) ∘ fun t : ℝ => link none none o.1 (t • p))
    hc (total_ray o.1 p)
  rw [zero_smul,total_zero,map_zero,zero_add,Function.comp_apply,zero_smul,link_zero,component_deriv,
    Flat.componentL_eq,embed_coord] at h
  exact h

end KS.SpatialFlow.Local
