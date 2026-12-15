import KSRefinement.DerivativeSlice

/-!
# Interpolation of two nearby backgrounds in one extra variable

The interpolation is made at each link before multiplication in the
rooted words. No inverse derivative of the exponential chart is used.
-/
noncomputable section
namespace KS.Flat
open Axial Cube Cover Smooth Wilson Trial Block Grid Real
open scoped Classical

variable {N T k : ℕ} [NeZero N] [NeZero T] {B B' : Links} {h s μ D ε : ℝ}

def along (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) (Z : Coordinates)
    (p : (Source N T k → ℝ) × ℝ) : Links :=
  fun e => clip (array p.1 e) * (clip (p.2 • Z e) * reference (2^k) B e)

theorem along_zero (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) (Z : Coordinates) :
    (fun x => along N T k B Z (x,0)) = clipped N T k B := by
  funext x e
  simp only [along,zero_smul,clip_inside (a := 0) (by norm_num),rotate_zero,one_mul,clipped]

theorem along_controlled (n : ℕ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ N T k, ∀ [NeZero N] [NeZero T], ∀ B Z, InBox 1 Z →
      Smooth.Controlled n (along N T k B Z) a := by
  obtain ⟨a,ha,hu⟩ := clip_bound n
  refine ⟨a+(a+0),by linarith,?_⟩
  intro N T k _ _ B Z hZ e
  let E := Source N T k → ℝ
  let L := (localColor N T k e).comp (ContinuousLinearMap.fst ℝ E ℝ)
  let R := (ContinuousLinearMap.snd ℝ E ℝ).smulRight (Z e)
  have hl : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
    rw [one_mul]
    exact (array_bound p.1 e).trans (norm_fst_le p)
  have hr : ‖R‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
    change ‖p.2 • Z e‖ ≤ _
    rw [one_mul,norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hZ e)).trans (norm_snd_le p)
  exact (hu.linear L hl).mul ((hu.linear R hr).mul (Letter.const n _))

theorem reference_close (k : ℕ) (hh : 0 ≤ h) (hB : ∀ e, gap (B' e * (B e)⁻¹) ≤ h)
    (e : Edge) : gap (reference (2^k) B' e * (reference (2^k) B e)⁻¹) ≤ h := by
  simp only [reference]
  split
  · exact hB _
  simpa using hh

theorem along_join (k : ℕ) (hs : 0 < s) (hs' : s < 1/3) (hh : 0 ≤ h)
    (hw : h < Chart.width/4) (hd : coordCost*h ≤ s)
    (hB : ∀ e, gap (B' e * (B e)⁻¹) ≤ h) :
    ∃ Z, InBox 1 Z ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      (fun x => along N T k B Z (x,s)) = clipped N T k B' := by
  let q := fun e => reference (2^k) B' e * (reference (2^k) B e)⁻¹
  have hq (e) : gap (q e) ≤ h := reference_close k hh hB e
  have hb (e) : ‖angle (q e)‖ ≤ s :=
    (angle_le _).trans ((mul_le_mul_of_nonneg_left (hq e) coordCost_nonneg).trans hd)
  refine ⟨fun e => s⁻¹ • angle (q e),?_,?_⟩
  · intro e
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hs,inv_mul_le_iff₀ hs,mul_one]
    exact hb e
  intro N T _ _
  funext x e
  rw [along,smul_inv_smul₀ hs.ne',clip_inside ((hb e).trans_lt hs'),
    rotate_angle ((hq e).trans_lt hw),clipped]
  simp [q]

theorem root_interpolation (hm : 0 < μ) (n : ℕ) (hd : 0 ≤ D) (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ N T k, ∀ [NeZero N] [NeZero T], ∀ B B' : Links,
      (∀ e, gap (B' e * (B e)⁻¹) ≤ h) → ∀ {v : Jets}, (∀ d, ‖v d‖ ≤ D) →
      ∀ {t : ℝ}, |t| ≤ 1 → ∀ z, ∀ m : Fin n → (Source N T k → ℝ),
        ‖iteratedFDeriv ℝ n (clippedRoot N T k μ t v B' z) 0 m -
          iteratedFDeriv ℝ n (clippedRoot N T k μ t v B z) 0 m‖ ≤ ε * ∏ i, ‖m i‖ := by
  obtain ⟨a,ha,hu⟩ := along_controlled (n+1)
  obtain ⟨C,hc,hf⟩ := root_derivatives hm (n+1) ha
  let s := min (1/4) (ε/(1+D*C))
  have hs : 0 < s := by unfold s; positivity
  have hs' : s < 1/3 := (min_le_left ..).trans_lt (by norm_num)
  have ht : D*C*s ≤ ε := by
    have ht' := (le_div_iff₀ (show 0 < 1+D*C by positivity)).mp (show s ≤ _ from min_le_right ..)
    linarith only [ht',hs]
  let h := min (Chart.width/8) (s/(1+coordCost))
  have hw := Chart.width_pos
  have hq := coordCost_nonneg
  have hh : 0 < h := by unfold h; positivity
  have h₁ : h < Chart.width/4 := (min_le_left ..).trans_lt (by linarith)
  have h₂ : coordCost*h ≤ s := by
    have h₃ := (le_div_iff₀ (show 0 < 1+coordCost by positivity)).mp
      (show h ≤ _ from min_le_right ..)
    linarith only [h₃,hh]
  refine ⟨h,hh,?_⟩
  intro N T k _ _ B B' hb v hv t ht' z m
  obtain ⟨Z,hZ,hj⟩ := along_join k hs hs' hh.le h₁ h₂ hb
  have hl := (hf (hu N T k B Z hZ) hv ht' (site z)).slice_change s m
  rw [abs_of_pos hs] at hl
  unfold clippedRoot
  rw [← hj N T,← along_zero N T k B Z]
  exact hl.trans (mul_le_mul_of_nonneg_right ht (by positivity))

end KS.Flat
