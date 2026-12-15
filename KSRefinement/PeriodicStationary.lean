import KSRefinement.SignalPeriod

/-!
# Periodic first variation of the microscopic slab action

For a perturbation with fixed endpoints, the mixed action is a
discrete divergence. The periodic sum vanishes with no lower bound
on the two periods.
-/
noncomputable section
namespace KS.SlabTime
open Cover (Site Field step)
open Block (scaledCurl)
open Finset

variable {N T M : ℕ} {c : ℝ} {B : Field} {u : Signals}

theorem Recurrent.correction {W : Flux} (h : Recurrent N T W) (c : ℝ) :
    Recurrent N T (SlabTime.correction c W) := by
  intro x y he
  have h₁ : W (back x 1) = W (back y 1) := h.backward 1 he
  have h₂ : W (back x 2) = W (back y 2) := h.backward 2 he
  simp only [SlabTime.correction,adjoint,h he,h₁,h₂]

theorem Recurrent.current {W G : Flux} (h : Recurrent N T W) (g : Recurrent N T G)
    (i : Fiber.Dir) : Recurrent N T (SlabTime.current W G i) := by
  intro x y he
  have h' : W (back x i) = W (back y i) := h.backward i he
  rw [SlabTime.current,SlabTime.current,h',g he]

theorem SlabLaw.displacement (h : SlabLaw M c B u) (hp : Recurrent N T u) :
    Recurrent N T (asVelocity u - endVelocity M B) := by
  rw [h.electric,add_sub_cancel_left]
  apply Recurrent.correction
  intro x y he
  rw [asFlux,asFlux,hp he]

theorem total_mixed [NeZero N] [NeZero T] (h : SlabLaw M c B u) (hp : Recurrent N T u)
    {H : Velocity} (hh : fixedEnds H) (hr : Recurrent N T H) :
    total N T (mixed c (asVelocity u) (asFlux u) H) = 0 := by
  have hw : Recurrent N T (asFlux u) := fun _ _ he => congrFun (hp he) 0
  have ha : Recurrent N T (fun y => (H y).2) :=
    fun _ _ he => congrArg Prod.snd (hr he)
  have hb : Recurrent N T (fun y => (H y).1) :=
    fun _ _ he => congrArg Prod.fst (hr he)
  have hd := total_difference (hw.current ha 1) 1
  have he := total_difference (hw.current hb 2) 2
  have hf (x : Site) : ∃ a b, endVelocity M B x = (constant a,constant b) :=
    ⟨_,_,rfl⟩
  rw [h.electric]
  unfold total at *
  simp_rw [fun x => mixed_eq c (asFlux u) (endVelocity M B) H x (hf x) hh]
  rw [← mul_sum,sum_sub_distrib,hd,he,sub_zero,mul_zero]

theorem spatial_bianchi (M : ℕ) (B : Field) (x : Site) :
    curl (endVelocity M B) x = constant
      (scaledCurl M B 1 2 (step x 0) - scaledCurl M B 1 2 x) := by
  have he (i j : Fiber.Dir) : step (step x i) j = step (step x j) i :=
    add_right_comm ..
  simp only [curl,endVelocity,constant_sub,scaledCurl,Slab.derivative,
    he 1 0,he 2 0,he 2 1]
  congr 1
  ring

def chord (a b : ℝ) : Curve := constant a + J (constant (b-a))

theorem end_field (M : ℕ) (B : Field) (x : Site) :
    field (startFlux M B) (endVelocity M B) x =
      chord (scaledCurl M B 1 2 x) (scaledCurl M B 1 2 (step x 0)) := by
  rw [field,Pi.add_apply,integrate,spatial_bianchi]
  rfl

theorem SlabLaw.mean_velocity (h : SlabLaw M c B u) (x : Site) :
    mean (u x 1) = scaledCurl M B 0 1 x ∧ mean (u x 2) = scaledCurl M B 0 2 x := by
  have hx := h.fixed x
  simpa only [Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,asVelocity,endVelocity,mean_sub,
    mean_constant,sub_eq_zero] using hx

theorem SlabLaw.flux_diff (h : SlabLaw M c B u) :
    integrate (asVelocity u - endVelocity M B) =
      asFlux u - field (startFlux M B) (endVelocity M B) := by
  rw [integrate_sub,h.spatial,field,field,add_sub_add_left_eq_sub]

end KS.SlabTime
