import KSRefinement.EulerTaylor

/-!
# Changing to absolute link logarithms

A right translation followed by the logarithm has differential
uniformly close to the identity near the identity link.
-/
noncomputable section
namespace KS.Cube
open Wilson Axial Filter Topology Metric Flat
open scoped Classical

theorem move_near {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (g : SU2) (x : Color), gap g ≤ r → ‖x‖ ≤ r →
    ‖fderiv ℝ (move g) x - ContinuousLinearMap.id ℝ Color‖ ≤ ε := by
  let F := fun (p : Q × Color) (x : Color) (j : Fin 3) => component j ((rotate x : Q)*p.1)
  have hc : ContDiff ℝ 1 (Function.uncurry F) := by
    have hr : ContDiff ℝ 1 (fun v => (rotate v : Q)) :=
      contDiff_iff_contDiffAt.mpr (Flat.rotate_smooth 1)
    exact contDiff_pi.mpr fun j => (component_smooth j 1).comp
      ((hr.comp contDiff_snd).mul (contDiff_fst.comp contDiff_fst))
  have hd : Continuous (fun p => fderiv ℝ (F p) p.2) :=
    Continuous.fderiv hc continuous_snd le_rfl
  have h0 : fderiv ℝ (F (1,0)) 0 = ContinuousLinearMap.id ℝ Color := by
    have ha : F (1,0) =ᶠ[𝓝 (0 : Color)] id := by
      filter_upwards [ball_mem_nhds (0 : Color) logRadius_pos] with x hx
      have hh := angle_rotate.choose_spec.2 x (mem_ball_zero_iff.mp hx)
      simpa only [F,mul_one,angle,id_eq] using! hh
    rw [ha.fderiv_eq,fderiv_id]
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp (hd.continuousAt (x := (1,0))) ε he
  refine ⟨r/2,half_pos hr,fun g x hg hx => ?_⟩
  have hp : dist ((g:Q),x) ((1,0) : Q × Color) < r := by
    rw [Prod.dist_eq,dist_zero_right,dist_eq_norm]
    exact (max_le hg hx).trans_lt (half_lt_self hr)
  have hh := h hp
  dsimp only at hh
  rw [h0,dist_eq_norm] at hh
  exact hh.le

variable {I : Type} [Fintype I]

def extract (i : I) : (I × Fin 3 → ℝ) →L[ℝ] Color :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i,j)

theorem extract_bound (x : I × Fin 3 → ℝ) (i : I) : ‖extract i x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j => norm_le_pi_norm x (i,j)

def recenterLinks (B : I → SU2) (x : I × Fin 3 → ℝ) (i : I × Fin 3) :=
  move (B i.1) (extract i.1 x) i.2

def recenterD (B : I → SU2) (x : I × Fin 3 → ℝ) :
    (I × Fin 3 → ℝ) →L[ℝ] (I × Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj i.2 : Color →L[ℝ] ℝ).comp
    ((fderiv ℝ (move (B i.1)) (extract i.1 x)).comp (extract i.1))

theorem recenter_slope (B : I → SU2) (x : I × Fin 3 → ℝ) :
    HasFDerivAt (recenterLinks B) (recenterD B x) x := by
  apply hasFDerivAt_pi.mpr
  intro i
  exact (ContinuousLinearMap.proj i.2 : Color →L[ℝ] ℝ).hasFDerivAt.comp x
    ((move_deriv (B i.1) (extract i.1 x)).hasFDerivAt.comp x (extract i.1).hasFDerivAt)

theorem recenter_bound {d : ℝ} {B : I → SU2} {x : I × Fin 3 → ℝ}
    (hb : ∀ i, gap (B i) ≤ d) (hx : ‖x‖ ≤ d) :
    ‖recenterLinks B x‖ ≤ (4*coordCost)*d := by
  have hc := coordCost_nonneg
  have hd := (norm_nonneg _).trans hx
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  refine (norm_le_pi_norm (move (B i.1) (extract i.1 x)) i.2).trans ?_
  refine (angle_le _).trans ((mul_le_mul_of_nonneg_left (gap_mul _ _) hc).trans ?_)
  have hh := (rotate_gap (extract i.1 x)).trans
    (mul_le_mul_of_nonneg_left ((extract_bound x i.1).trans hx) (by norm_num))
  exact (mul_le_mul_of_nonneg_left (add_le_add hh (hb i.1)) hc).trans_eq (by ring)

theorem recenter_force [DecidableEq I] {ε : ℝ} {B : I → SU2} {x : I × Fin 3 → ℝ}
    (he : 0 ≤ ε) (hs : ∀ i, ‖fderiv ℝ (move (B i)) (extract i x) -
      ContinuousLinearMap.id ℝ Color‖ ≤ ε)
    {f g : (I × Fin 3 → ℝ) → ℝ} (hf : DifferentiableAt ℝ f (recenterLinks B x))
    (hg : g =ᶠ[𝓝 x] f ∘ recenterLinks B) (i : I × Fin 3) :
    |gradVec g x i - gradVec f (recenterLinks B x) i| ≤
      3*ε*‖gradVec f (recenterLinks B x)‖ := by
  let v := recenterD B x (unit i) - unit i
  have hv (j : I) : extract j v =
      (fderiv ℝ (move (B j)) (extract j x) - ContinuousLinearMap.id ℝ Color)
        (extract j (unit i)) := rfl
  have hu : ‖extract i.1 v‖ ≤ ε := by
    rw [hv]
    exact (ContinuousLinearMap.le_of_opNorm_le _ (hs _) _).trans
      (mul_le_of_le_one_right he ((extract_bound _ _).trans (unit_le _)))
  have hz (j : I) (hj : j ≠ i.1) : extract j v = 0 := by
    have he' : extract j (unit i) = 0 := by
      funext l
      change unit i (j,l) = 0
      exact Pi.single_eq_of_ne (fun h => hj (congrArg Prod.fst h)) _
    rw [hv,he',map_zero]
  let w := gradVec f (recenterLinks B x)
  have heq : gradVec g x i - gradVec f (recenterLinks B x) i = v ⬝ᵥ w := by
    rw [gradVec,gradVec,hg.fderiv_eq,fderiv_comp x hf (recenter_slope B x).differentiableAt,
      (recenter_slope B x).fderiv,ContinuousLinearMap.comp_apply,← map_sub,fderiv_grad]
  rw [heq,dotProduct,Fintype.sum_prod_type,Finset.sum_eq_single i.1]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb (l : Fin 3) : |v (i.1,l) * w (i.1,l)| ≤ ε*‖w‖ := by
      rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
      exact mul_le_mul ((norm_le_pi_norm (extract i.1 v) l).trans hu) (norm_le_pi_norm _ _)
        (norm_nonneg _) he
    refine (Finset.sum_le_sum (fun l _ => hb l)).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,w]
    push_cast
    exact (mul_assoc _ _ _).symm.le
  · intro j _ hj
    exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left (congrFun (hz j hj) l) _
  · simp

end KS.Cube
