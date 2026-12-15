import KSRefinement.IncrementLocality

/-!
# Local gradient comparison at nonzero displacements

An increment of size δ times the square root of the exponential tail
balances the quadratic increment estimate with the Lipschitz error.
-/
noncomputable section
namespace KS.Flat
open Axial Cover Trial Block Grid Real Set Decay
open scoped Classical
set_option synthInstance.maxSize 1024

variable {I : Type} [Fintype I] [DecidableEq I] {f g : (I → ℝ) → ℝ}
  {L C s : ℝ} {x : I → ℝ}

theorem slope_compare (hs : 0 < s) (hl : 0 ≤ L) (i : I)
    (hf : ∀ r ∈ Icc 0 s, DifferentiableAt ℝ f (x + r • unit i))
    (hg : ∀ r ∈ Icc 0 s, DifferentiableAt ℝ g (x + r • unit i))
    (hL : ∀ r ∈ Icc 0 s, ‖gradVec f (x + r • unit i) - gradVec f x‖ ≤ L*r)
    (hM : ∀ r ∈ Icc 0 s, ‖gradVec g (x + r • unit i) - gradVec g x‖ ≤ L*r)
    (he : |(f (x+s • unit i)-f x) - (g (x+s • unit i)-g x)| ≤ C*s^2) :
    |gradVec f x i - gradVec g x i| ≤ (C+(L+L))*s := by
  let F := fun y => f (x+y) - g (x+y)
  have hh (r : ℝ) (hr : r ∈ Icc 0 s) :
      DifferentiableAt ℝ F (r • unit i) ∧ gradVec F (r • unit i) =
        gradVec f (x+r • unit i) - gradVec g (x+r • unit i) := by
    have ha : HasFDerivAt (fun y => x+y) (ContinuousLinearMap.id ℝ (I → ℝ)) (r • unit i) :=
      (hasFDerivAt_id (𝕜 := ℝ) _).const_add x
    have hb := (((hf r hr).hasFDerivAt.sub (hg r hr).hasFDerivAt).comp (r • unit i) ha)
    refine ⟨hb.differentiableAt,?_⟩
    funext j
    exact DFunLike.congr_fun hb.fderiv (unit j)
  have h0 := (hh 0 (left_mem_Icc.mpr hs.le)).2
  simp only [zero_smul,add_zero] at h0
  rw [← Pi.sub_apply,← h0]
  apply slope_from_increment hs (add_nonneg hl hl) i (fun r hr => (hh r hr).1)
  · intro r hr
    rw [(hh r hr).2,h0,sub_sub_sub_comm,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hL r hr) (hM r hr))
  simpa only [F,add_zero,sub_sub_sub_comm (f _) (g _) (f x) (g x)] using he

variable {S : Schedule}

theorem local_gradient (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B V : Links, ∀ m,
      ∀ {t : ℝ}, |t| ≤ 1 → ∀ {δ R : ℝ}, 0 < δ → δ ≤ 1/25 → 0 ≤ R →
        Axial.Regular δ B → Axial.Regular δ V →
        ∀ x : Source N T k → ℝ, ‖x‖ ≤ δ → ∀ i, MatchAt (finePos N T k i) (R+R) B V →
        |gradVec (freeEnergy A m t B) x i - gradVec (freeEnergy A m t V) x i| ≤
          C*exp (-(S.μ/4)*R)*δ := by
  obtain ⟨D,hd,hv⟩ := A.initial hA
  obtain ⟨C,hc,hi⟩ := increment_agreement S.positive k
  obtain ⟨L,hl,hh⟩ := free_grad_lipschitz A hA k
  refine ⟨D*C*25^2+(L+L),by positivity,?_⟩
  intro N T _ _ B V m t ht δ R hδ hu hr hB hV x hx i ha
  let s := exp (-(S.μ/4)*R)*δ
  have hs : 0 < s := mul_pos (exp_pos _) hδ
  have hle : s ≤ δ := mul_le_of_le_one_left hδ.le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by have := S.positive; positivity)) hr))
  have hn (r) (h : r ∈ Icc 0 s) : ‖r • unit i‖ = r := by
    rw [norm_smul,unit_norm,mul_one,Real.norm_eq_abs,abs_of_nonneg h.1]
  have hy (r) (h : r ∈ Icc 0 s) : ‖x + r • unit i‖ ≤ 2*δ :=
    (norm_add_le _ _).trans ((add_le_add hx ((hn r h).trans_le (h.2.trans hle))).trans_eq
      (two_mul δ).symm)
  have hz (r) (h : r ∈ Icc 0 s) : ‖x + r • unit i‖ < 1/3 :=
    (hy r h).trans_lt (by linarith)
  have hf (U) (r) (h : r ∈ Icc 0 s) :=
    (freeEnergy_smooth A hA m 1 ht U (hz r h)).differentiableAt (by simp)
  have hg (U) (r) (h : r ∈ Icc 0 s) :
      ‖gradVec (freeEnergy A m t U) (x + r • unit i) - gradVec (freeEnergy A m t U) x‖ ≤ L*r := by
    simpa only [add_sub_cancel_left,hn r h] using hh N T U m ht x _
      (by linarith only [hx,hu]) (hz r h)
  have hc' (U) (h : U ∈ ({B,V} : Set Links)) (y : Source N T k → ℝ) (hy : ‖y‖ ≤ 2*δ) :
      Axial.Regular (25*δ) (background N T k U y) := by
    have ht' : Axial.Regular δ U := by
      rcases h with rfl|h
      · exact hB
      rw [mem_singleton_iff.mp h]
      exact hV
    rw [show 25*δ = 12*(2*δ)+δ by ring]
    exact background_regular ht' hδ.le hy
  rw [mul_assoc _ (exp _) δ]
  refine slope_compare hs hl i (hf B) (hf V) (hg B) (hg V) ?_
  have he := hi N T B V (hv m) ht (δ := 25*δ) (by positivity) (by linarith) x i s R ha
    (fun U h => hc' U h x (by linarith)) (fun U h => hc' U h _ (hy s (right_mem_Icc.mpr hs.le)))
  refine he.trans_eq ?_
  unfold s
  rw [mul_pow (exp _),sq (exp _),← exp_add,show -(S.μ/4)*R + -(S.μ/4)*R = -(S.μ/2)*R by ring]
  ring

end KS.Flat
