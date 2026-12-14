import KSRefinement.HeatOrder

/-!
# Factorial bounds on all free displacement moments

The estimates use the generator on one bond and hold at every
positive time. The starting point is the group identity.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Function Real MeasureTheory Set Single

variable {G t : ℝ} {hG : 0 < G} (Q : Family 1 hG 0)

def disp (m : ℕ) (t : ℝ) :=
  (Q.S t (unitWave (distancePower m)) (both 1 1)).re

theorem disp_zero (ht : 0 ≤ t) : Q.disp 0 t = 1 := by
  have h : unitWave (distancePower 0) = 1 := by
    ext U : 1
    change distancePower 0 (pick U) = 1
    simp [distancePower_eval]
  simp [disp,h,Q.free_one ht]

theorem disp_initial (n : ℕ) : Q.disp (n+1) 0 = 0 := by
  rw [disp,initial]
  change (distancePower (n+1) (pick (both 1 1))).re = 0
  simp [distancePower_eval]

theorem disp_derivative (n : ℕ) (ht : 0 ≤ t) :
    ∃ d : ℝ, HasDerivWithinAt (Q.disp (n+1)) d (Ici 0) t ∧
      d ≤ G * (n+1:ℝ)^2 * Q.disp n t := by
  have hf : Single.Good (distancePower (n+1)) := radial_good _ _ _
  refine ⟨_,Q.real_generator (hf.graph G) _ ht,?_⟩
  let c := G * (n+1:ℝ)^2
  have hh : ∀ U : Config 1, ((-unitWave (hf.generator G)) U).re ≤
      (((c:ℂ) • unitWave (distancePower n) : CF 1) U).re := by
    intro U
    change (-(component G (distancePower (n+1)) (pick U))).re ≤
      ((c:ℂ) * distancePower n (pick U)).re
    rw [Complex.neg_re,distancePower_eval,← Complex.ofReal_mul,Complex.ofReal_re]
    exact distance_le hG _ _
  have h := Q.monotone ht (f := -unitWave (hf.generator G))
    (g := (c:ℂ) • unitWave (distancePower n)) hh (both 1 1)
  simp only [map_neg,map_smul,ContinuousMap.neg_apply,ContinuousMap.smul_apply,smul_eq_mul,
    Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  exact h

theorem disp_le (m : ℕ) (ht : 0 ≤ t) :
    Q.disp m t ≤ (m.factorial:ℝ) * (G*t)^m := by
  induction m generalizing t with
  | zero => simp [Q.disp_zero ht]
  | succ n ih =>
    let u := fun s => ((n+1).factorial:ℝ) * (G*s)^(n+1)
    let u' := fun s => ((n+1).factorial:ℝ) * ((n+1:ℝ)*(G*s)^n*G)
    have hd (s : ℝ) : HasDerivAt u (u' s) s := by
      simpa only [u,u',Nat.cast_succ,Nat.add_sub_cancel,mul_one] using
        ((((hasDerivAt_id' s).const_mul G).pow (n+1)).const_mul ((n+1).factorial:ℝ))
    choose! d hd' hb using fun s hs => Q.disp_derivative n (t := s) hs
    have hc (s : ℝ) (hs : 0 ≤ s) : 0 ≤ u' s - d s := by
      rw [sub_nonneg]
      refine (hb s hs).trans ((mul_le_mul_of_nonneg_left (ih hs) (by positivity)).trans_eq ?_)
      unfold u'
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      ring
    have h := along_mono (fun s hs => (hd s).hasDerivWithinAt.sub (hd' s hs)) hc
    have he := h left_mem_Ici ht ht
    simpa [u,Q.disp_initial] using he

theorem single_moment (n : ℕ) (ht : 0 < t) :
    (∫ v, Q.single t 1 v * Axial.cost v ^ n ∂linkHaar) ≤ (n.factorial:ℝ) * (G*t)^n := by
  have he : Q.S t (unitWave (distancePower n)) (both 1 1) =
      ((∫ v, Q.single t 1 v * Axial.cost v ^ n ∂linkHaar:ℝ):ℂ) := by
    rw [Q.single_action ht,← integral_complex_ofReal]
    simp only [distancePower_eval,Complex.ofReal_mul,Complex.ofReal_pow]
  have h := Q.disp_le n ht.le
  rwa [disp,he,Complex.ofReal_re] at h

end KS.Hamiltonian.Poly.Family
