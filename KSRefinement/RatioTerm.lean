import KSRefinement.RatioAxis

/-!
# The Haar and inherited terms of the normalized tilt

The actual reconstructed point is in the fixed compact Haar domain.
The inherited interaction is linear in each projected coefficient,
so its difference splits into a change of coefficient and a change of
argument. Neither contribution requires a loss of exponent.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

open Decay

open Cube Metric

theorem bond_comparison (hA : A.Regular) (h : A.ComparedAt p) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n y, ‖y‖ < s → ∀ d e,
      ‖Q.cubeTerm (j+S.k*n) d i (.inr (.inl e)) y -
        Q.cubeTerm (l+S.k*n) d i (.inr (.inl e)) y‖ ≤ u i * ((S.s:ℝ)^(-p))^n := by
  have hs (x : Color) (hx : x ∈ closedBall 0 Q.P.cap) : ContDiffAt ℝ 1 (logHaar Q.R.d) x :=
    Q.R.valid.size.box.log_smooth ((mem_closedBall_zero_iff.mp hx).trans_lt
      (Q.P.cap_inside.trans_le (min_le_left ..))) 1
  obtain ⟨C,hc,hC⟩ := AtBound.of_compact (isCompact_closedBall _ _) 1 hs
  obtain ⟨a,ha,u,hu,h₁⟩ := Q.free_comparison hA h
  refine ⟨_,lt_min ha Q.small_cube,_,(Subexponential.const hc).mul hu,?_⟩
  intro i j l n y hy d e
  obtain ⟨hy',hz⟩ := lt_min_iff.mp hy
  have hU := Q.cube_near i ((norm_fst_le y).trans hz.le)
  have he (m) : pickColor e (Q.cubeFree m i y) ∈ closedBall 0 Q.P.cap :=
    mem_closedBall_zero_iff.mpr ((pick_le e _).trans (Q.cap_bound hU m y.2))
  simp only [cubeTerm,bond_term]
  split
  · have hd := (convex_closedBall (0:Color) Q.P.cap).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hC z hz).smooth.differentiableAt (by simp))
      (fun z hz => (hC z hz).derivative.value) (he (l+S.k*n)) (he (j+S.k*n))
    rw [← map_sub] at hd
    rw [mul_assoc C]
    exact hd.trans (mul_le_mul_of_nonneg_left ((pick_le e _).trans (h₁ i j l n y hy')) hc)
  rw [sub_self,norm_zero]
  exact mul_nonneg (mul_nonneg hc (hu.nonneg i)) (by positivity)

theorem loop_change (h : A.ComparedAt p) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n y, ‖y‖ < s → ∀ d e,
      ‖Q.plantRoot i 1 (loopJet (A.atRatio (j+S.k*n)) d) e y -
        Q.plantRoot i 1 (loopJet (A.atRatio (l+S.k*n)) d) e y‖ ≤
          u i * ((S.s:ℝ)^(-p))^n := by
  obtain ⟨C,hc,hC⟩ := h.normalized
  obtain ⟨a,ha,u,hu,h₁⟩ := Q.plant_bound 0 hc
  refine ⟨a,ha,u,hu,fun i j l n y hy d e => ?_⟩
  obtain ⟨v,hv,he⟩ := hC j l n
  have he' (r) : loopJet (A.atRatio (j+S.k*n)) d r - loopJet (A.atRatio (l+S.k*n)) d r =
      ((S.s:ℝ)^(-p))^n • loopJet v d r := by
    simp only [loopJet]
    split
    · exact he r
    rw [sub_zero,smul_zero]
  have hb := (h₁ i (t := 1) (by simp) (fun r => (loopJet_bound v d r).trans (hv r))
    e y hy).value
  unfold plantRoot
  rw [scaled_difference (t := 1) S.positive he',norm_smul,Real.norm_of_nonneg
    (by positivity : 0 ≤ ((S.s:ℝ)^(-p))^n),mul_comm (u i)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem inherited_comparison (hA : A.Regular) (h : A.ComparedAt p) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n y, ‖y‖ < s → ∀ d e,
      ‖Q.cubeTerm (j+S.k*n) d i (.inr (.inr e)) y -
        Q.cubeTerm (l+S.k*n) d i (.inr (.inr e)) y‖ ≤ u i * ((S.s:ℝ)^(-p))^n := by
  obtain ⟨M,hm,hM⟩ := A.initial hA
  obtain ⟨a,ha,u,hu,h₁⟩ := Q.loop_change h
  obtain ⟨b,hb,v,hv,h₂⟩ := Q.plant_bound 1 hm.le
  obtain ⟨c,hc,w,hw,h₃⟩ := Q.argument_comparison hA h
  obtain ⟨s,hs,he⟩ := Q.argument_small (lt_min ha hb)
  refine ⟨_,lt_min hc hs,_,hu.add (hv.mul hw),?_⟩
  intro i j l n y hy d e
  let I := j+S.k*n
  let J := l+S.k*n
  let z (m : ℕ) := (y.1,Q.cubeArgument m i y)
  let f (m : ℕ) := Q.plantRoot i 1 (loopJet (A.atRatio m) (d+1)) e
  obtain ⟨hy',hz⟩ := lt_min_iff.mp hy
  have hI := lt_min_iff.mp (he I i y hz)
  have hJ := lt_min_iff.mp (he J i y hz)
  have hd := AtBound.ball_change (f := f J) (h₂ i (t := 1) (by simp)
    (fun r => (loopJet_bound _ (d+1) r).trans (hM J r)) e) hI.2 hJ.2
  rw [norm_vertical] at hd
  rw [add_mul (u i),mul_assoc (v i)]
  exact (norm_sub_le_norm_sub_add_norm_sub (f I (z I)) (f J (z I)) (f J (z J))).trans
    (add_le_add (h₁ i j l n _ hI.1 (d+1) e)
      (hd.trans (mul_le_mul_of_nonneg_left (h₃ i j l n y hy') (hv.nonneg i))))

end KS.Tile.ShellChart
