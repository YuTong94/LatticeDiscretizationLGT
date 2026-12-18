import KSRefinement.DrivenODE
import KSRefinement.WilsonMotion

/-!
# Vertex gauges driven by a continuous path

The parameter may include a second reference trajectory. A cutoff
in the joint finite-dimensional space is inactive on the entire
solution because every quaternion norm is conserved separately.
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {a b r : ℝ} {p : ℝ → F} {w : F × Section N → Section N}

def frame (g : Gauge N) : Section N := fun x => g x

private theorem orthogonal {w : Quat} (hw : star w = -w) (q : Quat) :
    ⟪q,w*q⟫ = 0 := by
  have he := inner_left w q q
  rw [hw,neg_mul,inner_neg_right,real_inner_comm] at he
  linarith

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem conserved {v : F × Section N → Section N}
    (hv : ∀ u x, ⟪u.2 x,v u x⟫ = 0) {u : ℝ → Section N} (hu : u a = 1)
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt u (v (p t,u t)) (Icc a b) t) (hab : a < b)
    {t : ℝ} (ht : t ∈ Icc a b) (x : Vertex N) : ‖u t x‖ = 1 := by
  have hd (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (fun r => ‖u r x‖ ^ 2) 0 (Icc a b) s := by
    have he : HasDerivWithinAt (fun r => u r x) (v (p s,u s) x) (Icc a b) s :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Vertex N => Quat) x).hasFDerivAt
        |>.comp_hasDerivWithinAt s (h s hs)
    have hz : ⟪u s x,v (p s,u s) x⟫ = 0 := hv (p s,u s) x
    simpa only [hz,mul_zero] using he.norm_sq
  have hz : ‖u t x‖^2 = ‖u a x‖^2 := by
    refine (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hd s hs).differentiableWithinAt) ?_ ht (left_mem_Icc.mpr hab.le)
    intro s hs
    rw [(hd s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab s hs)]
    ext
    simp
  rw [hu,Pi.one_apply,norm_one,one_pow] at hz
  nlinarith [norm_nonneg (u t x)]

theorem driven_gauge (r : ℝ) (hab : a < b) (hp : ContinuousOn p (Icc a b))
    (hw : ContDiff ℝ 1 w) (hs : ∀ z x, star (w z x) = -w z x) :
    ∃ g : ℝ → Gauge N, g a = 1 ∧ ∀ t ∈ Icc a b, ∀ x : Vertex N,
      Moves (fun s => g s x) (w (p t,frame (g t)) x) r (Icc a b) t := by
  obtain ⟨χ,hχ,hc,he⟩ := GlobalODE.cutoff ((isCompact_Icc.image_of_continuousOn hp).prod
    (isCompact_closedBall (0 : Section N) 1))
  let v : F × Section N → Section N := fun z => r • (w z * z.2)
  have hv : ContDiff ℝ 1 v := contDiff_const.fun_smul (hw.mul contDiff_snd)
  obtain ⟨u,hu,hd⟩ := GlobalODE.driven (hχ.smul hv) hc.smul_right hp hab.le (1 : Section N)
  have ho (z : F × Section N) (x : Vertex N) : ⟪z.2 x,(χ • v) z x⟫ = 0 := by
    change ⟪z.2 x,χ z • r • (w z x * z.2 x)⟫ = 0
    rw [real_inner_smul_right,real_inner_smul_right,orthogonal (hs z x),mul_zero,mul_zero]
  have hn {t : ℝ} (ht : t ∈ Icc a b) := conserved ho hu hd hab ht
  have hz {t : ℝ} (ht : t ∈ Icc a b) (x : Vertex N) : u t x ∈ unitary Quat := by
    have hh : Quaternion.normSq (u t x) = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self,hn ht,one_mul]
    simp [Unitary.mem_iff,Quaternion.star_mul_self,Quaternion.self_mul_star,hh]
  let g : ℝ → Gauge N := fun t x => if ht : t ∈ Icc a b then ⟨u t x,hz ht x⟩ else 1
  have hg (t : ℝ) (ht : t ∈ Icc a b) : frame (g t) = u t := by
    funext x
    simp only [frame,g,dite_eq_left ht]
  refine ⟨g,?_,fun t ht x => ?_⟩
  · funext x
    exact Subtype.ext (congrFun ((hg a (left_mem_Icc.mpr hab.le)).trans hu) x)
  have hh := hd t ht
  have hc₁ : χ (p t,u t) = 1 := he _ ⟨⟨t,ht,rfl⟩,mem_closedBall_zero_iff.mpr
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (hn ht i).le)⟩
  have hq := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Vertex N => Quat) x).hasFDerivAt
    |>.comp_hasDerivWithinAt t hh
  change HasDerivWithinAt (fun s => u s x)
    (χ (p t,u t) • r • (w (p t,u t) x * u t x)) _ _ at hq
  rw [hc₁,one_smul] at hq
  unfold Moves
  rw [hg _ ht,show (g t x : Quat) = u t x from congrFun (hg _ ht) x]
  exact hq.congr (fun s hs => congrFun (hg s hs) x) (congrFun (hg t ht) x)

end KS.WilsonHeat
