import KSRefinement.Phase

/-!
# Exact energy identity for the Morse coordinates

Along the segment from a stationary point, the weighted directional
Hessian integrates to twice the increase of the phase. The positive
square root of this average therefore gives an exact quadratic energy.
-/

noncomputable section
namespace KS.Decay
open Matrix Metric Real Set
variable {X : Type} [Fintype X]

theorem mass_square {S : Matrix X X ℝ} (hs : S.PosDef) (v : X → ℝ) :
    quad (S*S) v = mass (S *ᵥ v) := by
  have ht : Sᵀ = S := by
    ext i j
    simpa using hs.isHermitian.apply i j
  have hq : quad (S*S) v = v ⬝ᵥ (S*S) *ᵥ v := by
    simp only [quad, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht]
  simp only [mass, dotProduct, sq]

variable [PseudoMetricSpace X] [DecidableEq X] {γ A B μ C M δ r : ℝ} {p : ℕ}

/-- Differentiate twice the sum of the phase and the remaining length
times the directional derivative. The terms involving the gradient cancel. -/
theorem morse_on_segment {x v : X → ℝ} (energy : (X → ℝ) → ℝ)
    (F : (X → ℝ) → X → ℝ) (H : (X → ℝ) → Matrix X X ℝ)
    (grad : ∀ z ∈ closedBall (0 : X → ℝ) (2*r), ∃ L : (X → ℝ) →L[ℝ] ℝ,
      HasFDerivAt energy L z ∧ ∀ w, L w = ∑ i, w i * F z i)
    (deriv : ∀ z ∈ closedBall (0 : X → ℝ) (2*r),
      HasFDerivAt F (Matrix.toLin' (H z)).toContinuousLinearMap z)
    (path : Segment (fun t : ℝ => H (x + t • v)) μ C r)
    (hx : ‖x‖ ≤ r) (hv : ‖v‖ ≤ r) (hfx : F x = 0) :
    energy (x+v) - energy x =
      quad (morseAverage (fun t : ℝ => H (x + t • v))) v / 2 := by
  let z := fun t : ℝ => x + t • v
  let u := fun t : ℝ => ∑ i, v i * F (z t) i
  let f := fun t : ℝ => 2 * ((1-t) * u t + energy (z t))
  let a := fun (i j : X) (t : ℝ) => v i * (2*(1-t)*H (z t) i j) * v j
  have ha (i j : X) : ContinuousOn (a i j) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hc : ContinuousOn (fun t => H (z t) i j) (Icc (0:ℝ) 1) :=
      fun t ht => (path.deriv t ht i j).continuousWithinAt
    exact (continuousOn_const.mul ((continuousOn_const.mul
      (continuousOn_const.sub continuousOn_id)).mul hc)).mul continuousOn_const
  have hb (i : X) : ContinuousOn (fun t => ∑ j, a i j t) (uIcc (0:ℝ) 1) :=
    continuousOn_finsetSum _ (fun j _ => ha i j)
  have hc : ContinuousOn (fun t => ∑ i, ∑ j, a i j t) (uIcc (0:ℝ) 1) :=
    continuousOn_finsetSum _ (fun i _ => hb i)
  have df (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt f (∑ i, ∑ j, a i j t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hz : z t ∈ closedBall (0 : X → ℝ) (2*r) := by
      rw [mem_closedBall, dist_zero_right]
      have hl := norm_add_le x (t • v)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hl
      unfold z
      linarith [mul_le_of_le_one_left (norm_nonneg v) ht.2]
    have dz : HasDerivAt z v t := by
      simpa [z] using ((hasDerivAt_id' t).smul_const v).const_add x
    have h₁ : HasDerivAt (energy ∘ z) (u t) t := by
      obtain ⟨L, hd, he⟩ := grad _ hz
      unfold u
      rw [← he]
      exact hd.comp_hasDerivAt t dz
    have h₂ : HasDerivAt u (quad (H (z t)) v) t := by
      have hd : HasDerivAt (F ∘ z) (H (z t) *ᵥ v) t :=
        (deriv _ hz).comp_hasDerivAt t dz
      have he : quad (H (z t)) v = ∑ i, v i * (H (z t) *ᵥ v) i := by
        simp only [quad, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [he]
      exact HasDerivAt.fun_sum (A := fun i s => v i * F (z s) i)
        (fun i _ => (hasDerivAt_pi.mp hd i).const_mul _)
    have he : ∑ i, ∑ j, a i j t = 2 * (1-t) * quad (H (z t)) v := by
      simp only [quad, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold a; ring
    rw [he]
    convert! (((((hasDerivAt_id' t).const_sub 1).mul h₂).add h₁).const_mul 2) using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt df hc.intervalIntegrable
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hb i).intervalIntegrable)] at h
  have int (i : X) : (∫ t in (0:ℝ)..1, ∑ j, a i j t) =
      ∑ j, v i * (morseAverage (fun t => H (z t)) i j) * v j := by
    rw [intervalIntegral.integral_finsetSum (fun j _ => (ha i j).intervalIntegrable)]
    simp only [a, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      morseAverage, Matrix.of_apply]
  have eq : quad (morseAverage (fun t => H (z t))) v = f 1 - f 0 := by
    simp_rw [int] at h
    exact h
  change _ = quad (morseAverage (fun t => H (z t))) v / 2
  rw [eq]
  simp [f, u, z, hfx]
  ring

namespace Phase
variable (d : Phase X γ A B μ C M δ r p) {x v : X → ℝ}

theorem morse_average (hx : ‖x‖ ≤ r) (hv : ‖v‖ ≤ r) (hfx : d.F x = 0) :
    d.energy (x+v) - d.energy x =
      quad (morseAverage (fun t : ℝ => d.H (x + t • v))) v / 2 :=
  morse_on_segment d.energy d.F d.H d.grad d.deriv (d.segment x v hx hv) hx hv hfx

theorem morse (hx : ‖x‖ ≤ r) (hv : ‖v‖ ≤ r) (hfx : d.F x = 0)
    {S : Matrix X X ℝ} (hs : S.PosDef)
    (hS : S*S = morseAverage (fun t : ℝ => d.H (x + t • v))) :
    d.energy (x+v) - d.energy x = mass (S *ᵥ v) / 2 := by
  rw [d.morse_average hx hv hfx, ← hS, mass_square hs]

/-- The stationary point and the row bounds come from the same solution.
The square root and its inverse can depend on the displacement. -/
theorem Solved.morse {η V g W : ℝ} (h : d.Solved η V g W) :
    ∃ x : X → ℝ, ‖x‖ < r ∧ d.F x = 0 ∧
    ∀ v : X → ℝ, ‖v‖ ≤ r → ∃ S T : Matrix X X ℝ, S.PosDef ∧
      S*S = morseAverage (fun t : ℝ => d.H (x + t • v)) ∧
      S*T = 1 ∧ T*S = 1 ∧ Rows η (W * (V / sqrt (g/2))) S ∧
      Rows η (V / sqrt (g/2)) T ∧ d.energy (x+v) - d.energy x = mass (S *ᵥ v) / 2 := by
  obtain ⟨y,hy,hfy,_,_,_,all⟩ := h
  refine ⟨y,hy,hfy,?_⟩
  intro w hw
  obtain ⟨S,T,_,_,hs,hS,hst,hts,rt,rs,_⟩ := (all w hw).2.2.2.2.2.2
  exact ⟨S,T,hs,hS,hst,hts,rs,rt,d.morse hy.le hw hfy hs hS⟩

end Phase
end KS.Decay
