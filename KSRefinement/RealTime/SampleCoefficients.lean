import KSRefinement.RealTime.SamplePropagation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# A single choice of coefficients for all scalar matrix coefficients

Extend evaluation from the graph of the sampling map with the sample
coordinates scaled by exp(38N). Hahn–Banach splits the extension into
a small remainder and a linear combination of the prescribed samples.
-/
noncomputable section
namespace KS.RealTime.Sampling
open Real BoundedContinuousFunction
variable {D u T t r δ A ε : ℝ} {N : ℕ}

private abbrev Space (D : ℝ) (N : ℕ) := (strip D →ᵇ ℂ) × (Fin N → ℂ)

private def graph (D A : ℝ) (x : Fin N → ℂ) : Submodule ℂ (Space D N) where
  carrier := {p | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (strip D) ∧
    (∀ w : strip D, p.1 w = f w) ∧ (∀ i, p.2 i = (A:ℂ)*f (x i))}
  zero_mem' := ⟨fun _ => 0,differentiableOn_const _,fun _ => rfl,fun _ => by
    rw [mul_zero]; rfl⟩
  add_mem' := by
    rintro p q ⟨f,hf,he,h⟩ ⟨g,hg,he',h'⟩
    refine ⟨f+g,hf.add hg,fun w => congrArg₂ (· + ·) (he w) (he' w),?_⟩
    intro i
    change p.2 i + q.2 i = A*(f (x i)+g (x i))
    rw [h,h',mul_add]
  smul_mem' := by
    rintro c p ⟨f,hf,he,h⟩
    refine ⟨c • f,hf.const_smul c,fun w => congrArg (c • ·) (he w),?_⟩
    intro i
    change c*p.2 i = A*(c*f (x i))
    rw [h,mul_left_comm]

private def ev (D A : ℝ) (x : Fin N → ℂ) (z : strip D) : graph D A x →ₗ[ℂ] ℂ where
  toFun p := p.val.1 z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem extend (hA : 0 < A) (he : 0 ≤ ε) (x : Fin N → ℂ) (z : strip D)
    (h : ∀ (f : ℂ → ℂ) (M : ℝ), 0 ≤ M → DifferentiableOn ℂ f (strip D) →
      (∀ w ∈ strip D, ‖f w‖ ≤ M) → (∀ i, ‖f (x i)‖ ≤ M/A) → ‖f z‖ ≤ ε*M) :
    ∃ L : Space D N →L[ℂ] ℂ, ‖L‖ ≤ ε ∧ ∀ p : graph D A x, L p.val = p.val.1 z := by
  have hb (p : graph D A x) : ‖ev D A x z p‖ ≤ ε*‖p‖ := by
    obtain ⟨f,hf,hp,hs⟩ := p.property
    change ‖p.val.1 z‖ ≤ ε*‖p.val‖
    rw [hp,Prod.norm_def]
    refine h f _ (le_max_of_le_left (norm_nonneg _)) hf (fun w hw => ?_) (fun i => ?_)
    · rw [← hp ⟨w,hw⟩]
      exact (p.val.1.norm_coe_le_norm _).trans (le_max_left ..)
    · have hi := norm_le_pi_norm p.val.2 i
      rw [hs,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA] at hi
      rw [le_div_iff₀ hA,mul_comm]
      exact hi.trans (le_max_right ..)
  obtain ⟨L,hL,hn⟩ := exists_extension_norm_eq _ ((ev D A x z).mkContinuous ε hb)
  exact ⟨L,hn.le.trans ((ev D A x z).mkContinuous_norm_le he hb),hL⟩

theorem coefficients (hA : 0 < A) (he : 0 ≤ ε) (x : Fin N → ℂ) (z : strip D)
    (h : ∀ (f : ℂ → ℂ) (M : ℝ), 0 ≤ M → DifferentiableOn ℂ f (strip D) →
      (∀ w ∈ strip D, ‖f w‖ ≤ M) → (∀ i, ‖f (x i)‖ ≤ M/A) → ‖f z‖ ≤ ε*M) :
    ∃ c : Fin N → ℂ, (∑ i, ‖c i‖) ≤ N*(ε*A) ∧
      ∀ (f : ℂ → ℂ) (M : ℝ), 0 ≤ M → DifferentiableOn ℂ f (strip D) →
        (∀ w ∈ strip D, ‖f w‖ ≤ M) → ‖f z - ∑ i, c i*f (x i)‖ ≤ ε*M := by
  obtain ⟨L,hL,hp⟩ := extend hA he x z h
  let v (i : Fin N) : Space D N := (0,Pi.single i (A:ℂ))
  refine ⟨fun i => L (v i),?_,?_⟩
  · have h₁ (i : Fin N) : ‖L (v i)‖ ≤ ε*A := by
      have hv : ‖v i‖ = A := by
        unfold v
        rw [Prod.norm_mk,norm_zero,Pi.norm_single,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos hA,max_eq_right hA.le]
      exact (L.le_opNorm _).trans (mul_le_mul hL hv.le (norm_nonneg _) he)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₁ i)
  intro f M hm hf hM
  let F : strip D →ᵇ ℂ := ofNormedAddCommGroup (fun w => f w)
    (continuousOn_iff_continuous_domRestrict.mp hf.continuousOn) M (fun w => hM w w.property)
  let p : graph D A x := ⟨(F,fun i => (A:ℂ)*f (x i)),f,hf,fun _ => rfl,fun _ => rfl⟩
  have hv : p.val = (F,0) + ∑ i, f (x i) • v i := by
    ext w
    · simp [v,p,Prod.fst_sum]
    · simp [v,p,Prod.snd_sum,Finset.sum_apply,Pi.single_apply,mul_comm]
  have hq : L (F,0) + ∑ i, L (v i)*f (x i) = f z := by
    have hh : L p.val = f z := hp p
    rw [hv,map_add,map_sum] at hh
    simpa only [map_smul,smul_eq_mul,mul_comm] using hh
  rw [← hq,add_sub_cancel_right]
  refine (L.le_opNorm _).trans (mul_le_mul hL ?_ (norm_nonneg _) he)
  rw [Prod.norm_mk,norm_zero]
  exact max_le ((BoundedContinuousFunction.norm_le hm).mpr (fun w => hM w w.property)) hm

end KS.RealTime.Sampling
