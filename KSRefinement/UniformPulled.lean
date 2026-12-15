import KSRefinement.ReferenceCorrection

/-!
# A common domain and constants for the projected energy matrices
-/
noncomputable section
namespace KS.Flat
open Decay Metric Axial Block
open scoped Classical Matrix

set_option synthInstance.maxSize 1024

variable {S : Schedule} {r C η : ℝ}

theorem free_control (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ H L U V : ℝ, 0 ≤ H ∧ 0 ≤ L ∧ 0 ≤ U ∧ 0 ≤ V ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B m, ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ {a δ : ℝ}, 0 ≤ δ → δ ≤ a → a ≤ 1/13 → Axial.Regular δ B →
        let f := (freeEnergy A m t B : (Source N T k → ℝ) → ℝ)
        let p := finePos N T k
        RowControl p p (closedBall 0 a) (S.μ/12) H L (hessian f) ∧
        VectorControl (closedBall 0 a) U V (gradVec f) ∧ ‖gradVec f 0‖ ≤ U*δ := by
  obtain ⟨H,L,hh,hl,h⟩ := free_rows A hA k
  obtain ⟨U,hu,hg⟩ := free_gradient A hA k
  obtain ⟨V,hv,hd⟩ := free_grad_lipschitz A hA k
  refine ⟨H,L,U,V,hh,hl,hu,hv,?_⟩
  intro N T _ _ B m t ht a δ hδ hδa ha hb
  have hs {x : Source N T k → ℝ} (hx : x ∈ closedBall 0 a) : ‖x‖ < 1/3 :=
    (mem_closedBall_zero_iff.mp hx).trans_lt (ha.trans_lt (by norm_num))
  have he := hg N T B m ht hδ (hδa.trans ha) hb
  refine ⟨⟨hh,hl,fun x hx => (h N T B m ht x x (hs hx) (hs hx)).1,
    fun x hx y hy => (h N T B m ht x y (hs hx) (hs hy)).2⟩,
    ⟨hu,hv,fun x hx => ?_,fun x hx y hy => hd N T B m ht x y (hs hx) (hs hy)⟩,?_⟩
  · exact (he x (hs hx)).trans (mul_le_of_le_one_right hu
      (by linarith only [hδa,ha,mem_closedBall_zero_iff.mp hx]))
  simpa only [norm_zero,add_zero] using he 0 (by norm_num)

theorem uniform_pulled (A : Interaction S) (hA : A.Regular) (k : ℕ)
    (hr : 0 < r) (hc : 0 < C) (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ a θ U V D : ℝ, 0 < a ∧ a ≤ 1/13 ∧ 0 < θ ∧ 0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ D ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, ∀ {g : ℝ}, HardChart N T k B r g η C →
      ∀ m, ∀ {t : ℝ}, |t| ≤ 1 → ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ a → Axial.Regular δ B →
        let p := finePos N T k
        let f := (freeEnergy A m t B : (Source N T k → ℝ) → ℝ)
        let P := pulledMatrix N T k B f
        RowControl p p (closedBall 0 a) θ U V P ∧
          ExpRows p p θ (D*δ) (P 0 - referenceHessian N T k B f) := by
  obtain ⟨H,L,G,E,hH,hL,hG,hE,hf⟩ := free_control A hA k
  obtain ⟨j,J,hj,hJ,hj'⟩ := jacobian_change_rows k
  obtain ⟨b,Q,W,hb,hQ,hW,hw⟩ := form_control k
  let a := min (min r j) (min b (1/13))
  let θ := min η (S.μ/12)
  have hm := S.positive
  have ha : 0 < a := by unfold a; positivity
  have hθ : 0 < θ := by unfold θ; positivity
  have h₁ : a ≤ r := (min_le_left ..).trans (min_le_left ..)
  have h₂ : a ≤ j := (min_le_left ..).trans (min_le_right ..)
  have h₃ : a ≤ b := (min_le_right ..).trans (min_le_left ..)
  have h₄ : a ≤ 1/13 := (min_le_right ..).trans (min_le_right ..)
  let M := 2*C
  let P := 2*(C*J)*2*C
  refine ⟨a,θ,pulledSize C M H Q G,pulledSlope M P H L Q W G E,C*(Q*(C*G))*C,
    ha,h₄,hθ,by unfold pulledSize M; positivity,by unfold pulledSlope M P; dsimp; positivity,
    by positivity,?_⟩
  intro N T _ _ B g h m t ht δ hd hu hB
  have ht' : TangentControl N T k B a η M P := h.tangent_control hη' h₁ hJ.le
    (fun x y hx hy => hj' N T B (hB.weaken (hu.trans h₂)) x y (hx.trans h₂) (hy.trans h₂))
  have hW' := hw N T B (hB.weaken (hu.trans h₃))
  obtain ⟨hU,hV,hD⟩ := hf N T B m ht hd hu h₄ hB
  have hθ' : θ ≤ η := min_le_left ..
  have he := hθ'.trans hη'
  refine ⟨h.pulled_control hθ.le hθ' he ht' (hU.restrict (min_le_right ..)) hV h₃
    hQ.le hW.le hW',?_⟩
  apply (h.reference_rows _ hθ' he hθ.le hb.le hQ.le hW').mono
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hc.le) hQ.le) hc.le) hc.le).trans_eq ?_
  ring

end KS.Flat
