import KSRefinement.ProductQuantile

/-!
# The conditional Gaussian quantile bound (9)

All coordinates of the input vector have the unrestricted product
normal law. The pointwise comparison has no volume factor. The potential
needs only a bound in each finite volume and a uniform coordinate slope.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory ProbabilityTheory Real Set Quantile
open scoped NNReal

variable {J A : Type} [Fintype J] [MeasurableSpace A]
    {D u : ℝ} {t : ℝ≥0}

theorem scale (J : Type) [Fintype J] (t : ℝ≥0) :
    MeasurePreserving (fun x : Row J => fun i => √(t:ℝ) * x i)
      (Reconstruction.normals J) (law J t) := by
  refine measurePreserving_pi (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 t)
    (f := fun _ x => √(t:ℝ) * x) (fun _ => ⟨by fun_prop, ?_⟩)
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  exact NNReal.eq (Real.sq_sqrt t.val_nonneg)

variable [DecidableEq J] {V : Row J → ℝ}

def Slope (V : Row J → ℝ) (D : ℝ) :=
  ∀ x i, |fderiv ℝ V x (Pi.single i 1)| ≤ D

theorem basis_sum (f : Row J →L[ℝ] ℝ) (z : Row J) :
    f z = ∑ i, z i * f (Pi.single i 1) := by
  calc
    _ = f (∑ i, Pi.single i (z i)) := by rw [Finset.univ_sum_single]
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have he : (Pi.single i (z i) : Row J) = z i • (Pi.single i 1 : Row J) := by
        rw [← Pi.single_smul,smul_eq_mul,mul_one]
      rw [he,map_smul,smul_eq_mul]

theorem Slope.bound (h : Slope V D) (hv : Differentiable ℝ V) (x y : Row J) :
    |V x - V y| ≤ D * distance x y := by
  let L := fun a : ℝ => y + a • (x-y)
  have hd (a : ℝ) : HasDerivAt (V ∘ L) (fderiv ℝ V (L a) (x-y)) a := by
    apply (hv (L a)).hasFDerivAt.comp_hasDerivAt
    simpa [L] using ((hasDerivAt_id' a).smul_const (x-y)).const_add y
  have hb (a : ℝ) : ‖deriv (V ∘ L) a‖ ≤ D * distance x y := by
    rw [(hd a).deriv,Real.norm_eq_abs,basis_sum,distance,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul,mul_comm,Pi.sub_apply]
    exact mul_le_mul_of_nonneg_right (h _ i) (abs_nonneg _)
  have he := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun a _ => (hd a).differentiableAt) (fun a _ => hb a) (mem_univ 0) (mem_univ 1)
  simpa [L,Real.norm_eq_abs] using he

theorem Slope.weight_ratio (h : Slope V D) (hv : Differentiable ℝ V) (hu : u ∈ Icc (0:ℝ) 1)
    (x y : Row J) : weight V u x ≤ exp (D * distance x y) * weight V u y := by
  unfold weight
  rw [← Real.exp_add,exp_le_exp]
  have he : u * (V y - V x) ≤ D * distance x y := calc
    _ ≤ u * |V x - V y| := mul_le_mul_of_nonneg_left (by
      rw [abs_sub_comm]
      exact le_abs_self _) hu.1
    _ ≤ |V x - V y| := mul_le_of_le_one_left (abs_nonneg _) hu.2
    _ ≤ _ := h.bound hv x y
  linarith

theorem coupled_family {V : A → Row J → ℝ} (hm : Bounded (Function.uncurry V))
    (hv : ∀ a, Differentiable ℝ (V a)) (hs : ∀ a, Slope (V a) D)
    (hd : 0 ≤ D) (ht : t ≠ 0) (hu : u ∈ Icc (0:ℝ) 1) :
    ∃ F : A → Row J → Row J, Measurable (Function.uncurry F) ∧
      (∀ a, MeasurePreserving (F a) (Reconstruction.normals J) (tilt (law J t) (V a) u)) ∧
      ∀ a z i, |F a z i - √(t:ℝ) * z i| ≤ D*t := by
  have hp : Positive (weight (Function.uncurry V) u) := by
    obtain ⟨b,hb⟩ := hm.weight_bdd u
    exact ⟨⟨hm.weight_meas u,b,fun x => by simpa using hb x⟩,weight_pos _ _⟩
  obtain ⟨G,hG,hG',hc⟩ := draw (p := fun a => weight (V a) u) ht hd
    ⟨hp,fun a => (hs a).weight_ratio (hv a) hu⟩
  have he := scale J t
  refine ⟨fun a z => G a (fun i => √(t:ℝ) * z i),?_,fun a => (hG' a).comp he,
    fun a z => hc a _⟩
  exact hG.comp (measurable_fst.prodMk (he.measurable.comp measurable_snd))

theorem coupling (hm : Bounded V) (hv : Differentiable ℝ V) (hs : Slope V D)
    (hd : 0 ≤ D) (ht : t ≠ 0) (hu : u ∈ Icc (0:ℝ) 1) :
    ∃ F : Row J → Row J, MeasurePreserving F (Reconstruction.normals J) (tilt (law J t) V u) ∧
      ∀ z i, |F z i - √(t:ℝ) * z i| ≤ D*t := by
  obtain ⟨F,_,hf,hc⟩ := coupled_family (V := fun _ : Unit => V) (hm.comp measurable_snd)
    (fun _ => hv) (fun _ => hs) hd ht hu
  exact ⟨F (),hf (),hc ()⟩

end KS.Shell
