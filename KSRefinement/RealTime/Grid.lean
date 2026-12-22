import KSRefinement.RealTime.Rectangle

/-!
# Continuation from a Euclidean grid

Use Schwarz's lemma on a ball about each bottom point. Continue one
variable at a time while holding the previous variable *inside* the
strip. This makes two endpoint gaps cost just one regulator removal.
-/
noncomputable section
namespace KS.RealTime
open Real Set Metric

def OnGrid (δ x : ℝ) : Prop := ∃ n : ℕ, x = n*δ

theorem grid_floor {δ x : ℝ} (hd : 0 < δ) (hx : 0 ≤ x) :
    ∃ y, OnGrid δ y ∧ 0 ≤ y ∧ y ≤ x ∧ x-y < δ := by
  refine ⟨⌊x/δ⌋₊*δ,⟨_,rfl⟩,by positivity,
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hx hd.le)),?_⟩
  linarith only [(div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (x/δ))]

structure Regular (D : ℝ) (f : ℂ → ℂ) : Prop where
  analytic : DifferentiableOn ℂ f (strip D)
  bound : ∀ z ∈ strip D, ‖f z‖ ≤ 8

theorem Regular.from_grid {D T u B δ : ℝ} {f : ℂ → ℂ} (hf : Regular D f)
    (hu : 0 < u) (hud : u ≤ D) (ht : 0 ≤ T) (hb : 1 ≤ B)
    (hd : 0 < δ) (hδ : 16*δ ≤ u*exp (-B))
    (hsmall : ∀ y, OnGrid δ y → 0 < y → y < 2*D → ‖f y‖ ≤ 8 * exp (-(2*B)))
    {z : ℂ} (hx : z.re = u) (hy : |z.im| ≤ T) :
    ‖f z‖ ≤ 8 * exp (-(gain D T * u * B)) := by
  refine rectangle hu hud ht (by linarith) (by norm_num) hf.analytic hf.bound ?_ hx hy
  rintro x ⟨hl,hr⟩
  obtain ⟨y,hg,_,hxy,hyx⟩ := grid_floor hd ((half_pos hu).le.trans hl)
  have hε : exp (-B) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp B,hb])
  have hδ' : δ < u/4 := by linarith [mul_le_mul_of_nonneg_left hε hu.le]
  have sub : ball (x:ℂ) (u/4) ⊆ strip D := by
    intro w hw
    have he := (Complex.abs_re_le_norm (w-x)).trans_lt (show ‖w-x‖ < u/4 by
      rwa [← dist_eq_norm_sub])
    rw [Complex.sub_re,Complex.ofReal_re, abs_lt] at he
    exact ⟨by linarith,by linarith⟩
  have hm : MapsTo f (ball (x:ℂ) (u/4)) (closedBall (f x) 16) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm_sub]
    have h0 := hf.bound x (sub (mem_ball_self (by positivity)))
    exact (norm_sub_le _ _).trans (by linarith only [hf.bound w (sub hw),h0])
  have he : dist (y:ℂ) x = x-y := by
    rw [dist_comm,dist_eq_norm_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hc := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hf.analytic.mono sub) hm
    (show (y:ℂ) ∈ ball (x:ℂ) (u/4) by rw [mem_ball,he]; linarith)
  rw [he,dist_comm,dist_eq_norm_sub] at hc
  have hc' : ‖f x-f y‖ ≤ 4*exp (-B) := by
    apply hc.trans
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hyx,hδ]
  have hs := hsmall y hg (by linarith) (by linarith)
  rw [show -(2*B) = -B + -B by ring,exp_add] at hs
  linarith only [norm_le_norm_sub_add (f x) (f y),hs,hc',
    mul_le_mul_of_nonneg_right hε (exp_pos (-B)).le]

theorem grid_pair {D T u B δ : ℝ} {f : ℂ → ℂ → ℂ}
    (h₁ : ∀ y ∈ strip D, Regular D (fun x => f x y))
    (h₂ : ∀ x ∈ strip D, Regular D (f x))
    (hu : 0 < u) (hud : u ≤ D) (ht : 0 ≤ T) (hb : 1 ≤ B)
    (hd : 0 < δ) (hδ : 16*δ ≤ u*exp (-B))
    (hg : gain D T * u ≤ 1) (hlarge : 2 ≤ gain D T * u * B)
    (hsmall : ∀ x, OnGrid δ x → 0 < x → x < 2*D →
      ∀ y, OnGrid δ y → 0 < y → y < 2*D → ‖f x y‖ ≤ 8 * exp (-(2*B)))
    {z w : ℂ} (hx : z.re = u) (hy : |z.im| ≤ T) (hw : w.re = u) (ht' : |w.im| ≤ T) :
    ‖f z w‖ ≤ 8 * exp (-(gain D T * u * (gain D T * u * B / 2))) := by
  have hz : z ∈ strip D := ⟨by linarith,by linarith⟩
  refine (h₂ z hz).from_grid hu hud ht (by linarith only [hlarge] : 1 ≤ gain D T * u * B / 2)
    hd (hδ.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hu.le)) ?_ hw ht'
  · linarith only [mul_le_of_le_one_left (show 0 ≤ B by linarith) hg,hb]
  intro y gy ly uy
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (h₁ y ⟨by simpa,by simpa⟩).from_grid hu hud ht hb hd hδ
    (fun x gx lx ux => hsmall x gx lx ux y gy ly uy) hx hy

end KS.RealTime
