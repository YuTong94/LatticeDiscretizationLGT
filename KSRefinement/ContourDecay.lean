import KSRefinement.ZoneAverage

/-!
# Uniform exponential decay on the infinite cover
-/

noncomputable section
namespace KS.Brillouin
open Fiber Strip Finset Real

variable {F : Point → ℂ} {A R α : ℝ}

def onAxis (θ : Momentum) (i : Dir) (z : ℂ) := Function.update (center θ) i z

theorem onAxis_real (θ : Momentum) (i : Dir) (t : ℝ) :
    center (Function.update θ i t) = onAxis θ i t := by
  funext j
  by_cases h : j = i
  · subst j; simp [onAxis,center]
  simp [h,onAxis,center]

theorem onAxis_tube (θ : Momentum) (i : Dir) {z : ℂ} (hz : |z.im| < R) :
    tube R (onAxis θ i z) := by
  intro j
  by_cases h : j = i
  · subst j; simpa [onAxis] using hz
  simpa [onAxis,h,center] using (abs_nonneg _).trans_lt hz

theorem onAxis_holo (θ : Momentum) (i : Dir) : Differentiable ℂ (onAxis θ i) := by
  intro z
  apply differentiableAt_pi.mpr
  intro j
  by_cases h : j = i
  · subst j; simp [onAxis]
  simp [onAxis,h]

theorem onAxis_period (θ : Momentum) (i : Dir) (z : ℂ) :
    onAxis θ i (z + 2 * (π:ℂ)) = onAxis θ i z + period (Pi.single i 1) := by
  funext j
  by_cases h : j = i
  · subst j; simp [onAxis,period]
  simp [h,onAxis,period]

theorem char_axis (θ : Momentum) (i : Dir) (z : ℂ) (n : Cover.Site) :
    ‖character (onAxis θ i z) n‖ = Real.exp (-z.im * (n i:ℝ)) := by
  rw [character,norm_prod,prod_eq_single i]
  · rw [onAxis,Function.update_self,← Complex.exp_intCast_mul,Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
      Complex.I_re,Complex.I_im]
    ring
  · intro j _ hj
    simp [onAxis,hj,center,norm_zpow,Complex.norm_exp_ofReal_mul_I]
  simp

theorem slice_shift (hF : Regular R F) (θ : Momentum) (i : Dir) {b : ℝ} (hb : |b| < R) :
    mean (fun t => F (center (Function.update θ i t))) =
      mean (fun t => F (onAxis θ i (line t b))) := by
  simp only [onAxis_real]
  apply shift (F := F ∘ onAxis θ i) hb
  · intro z hz
    exact (hF.holo _ (onAxis_tube _ _ hz)).comp z (onAxis_holo _ _ z)
  intro z
  simp only [Function.comp_apply,onAxis_period,hF.periodic]

theorem decay_axis (hF : Regular R F) (hA : ∀ z, tube R z → ‖F z‖ ≤ A)
    (hp : 0 < α) (ha : α < R) (n : Cover.Site) (i : Dir) :
    ‖coeff F n‖ ≤ A * Real.exp (-α * (n i).natAbs) := by
  let b := if (n i:ℝ) < 0 then -α else α
  have hb : |b| < R := by unfold b; split <;> simpa [abs_of_pos hp]
  have he : -b * (n i:ℝ) = -α * (n i).natAbs := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    unfold b
    split
    · rename_i h; rw [abs_of_neg h]; ring
    rename_i h
    rw [abs_of_nonneg (le_of_not_gt h)]
  have hr := (character_regular hF.pos n).mul hF
  refine avg_slice hr.continuous i ?_
  intro θ
  rw [slice_shift hr θ i hb]
  apply mean_norm
  intro t
  rw [norm_mul,char_axis,line_im,he,mul_comm]
  exact mul_le_mul_of_nonneg_right (hA _ (onAxis_tube _ _ (by rw [line_im]; exact hb)))
    (Real.exp_pos _).le

theorem decay (hF : Regular R F) (hA : ∀ z, tube R z → ‖F z‖ ≤ A)
    (hp : 0 < α) (ha : α < R) (n : Cover.Site) :
    ‖coeff F n‖ ≤ A * Real.exp (-α * Cover.size n) := by
  obtain ⟨i,_,he⟩ := exists_mem_eq_sup (univ : Finset Dir) univ_nonempty (fun i => (n i).natAbs)
  rw [Cover.size,he]
  exact decay_axis hF hA hp ha n i

end KS.Brillouin
