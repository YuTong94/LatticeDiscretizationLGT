import KSRefinement.ExtractedRate

/-!
# Recovering an arbitrarily large fraction of a value estimate

Suppose the values of a function are bounded by A exp(-t) and its
derivatives by A. A repeated two-derivative interpolation gives decay
exponent n/(n+2) for its first derivative when n+1 derivatives are
available. Constants are independent of the dimension and of t.
-/
noncomputable section
namespace KS.Smooth
open Real Set
variable {p q r R δ A B t : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x u : E} {f : E → ℝ}

def fraction (n : ℕ) := (n:ℝ) / (n+2)

theorem fraction_nonneg (n : ℕ) : 0 ≤ fraction n := by unfold fraction; positivity

theorem fraction_lt (n : ℕ) : fraction n < 1 := by
  rw [fraction,div_lt_one (by positivity)]
  linarith

theorem fraction_step (n : ℕ) : 2 * fraction (n+1) ≤ 1 + fraction n ^ 2 := by
  unfold fraction
  push_cast
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem fraction_close (hq : q < p) : ∃ n : ℕ, q ≤ fraction n * p := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*p/(p-q))
  have he := (div_lt_iff₀ (sub_pos.mpr hq)).mp hn
  refine ⟨n,?_⟩
  rw [fraction,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [he,hq]

theorem line_refinement (hd : 0 < δ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (ht : 0 ≤ t) (hq : q < 1) (he : 2*q ≤ 1+p)
    (hx : ‖x‖+δ < R) (hu : ‖u‖ ≤ 1)
    (hf : ∀ y, ‖y‖ < R → AtBound 2 f y A)
    (hv : ∀ y, ‖y‖ < R → ‖f y‖ ≤ A * exp (-t))
    (hw : ∀ y, ‖y‖ < R → ‖fixedDir (fixedDir f u) u y‖ ≤ B * A * exp (-p*t)) :
    ‖fixedDir f u x‖ ≤ (2/δ+B*δ) * A * exp (-q*t) := by
  let s := δ * exp (-(1-q)*t)
  have hs : 0 < s := by unfold s; positivity
  have h₁ : s ≤ δ := mul_le_of_le_one_right hd.le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hq.le)) ht))
  have h₂ (z : ℝ) (h : z ∈ Icc 0 s) : ‖x+z • u‖ < R := by
    refine (norm_add_le ..).trans_lt (lt_of_le_of_lt (add_le_add le_rfl ?_) hx)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h.1]
    exact (mul_le_of_le_one_right h.1 hu).trans (h.2.trans h₁)
  have hf' (z : ℝ) (h : z ∈ Icc 0 s) := hf _ (h₂ z h)
  have hl := local_line hs (by positivity : 0 ≤ B*A*exp (-p*t))
    (fun z h => line_dir x u ((hf' z h).smooth.differentiableAt (by norm_num)))
    (fun z h => line_dir x u (((hf' z h).fixedDir_le hu).smooth.differentiableAt (by norm_num)))
    (fun z h => hv _ (h₂ z h)) (fun z h => hw _ (h₂ z h))
  rw [zero_smul,add_zero] at hl
  rw [Real.norm_eq_abs]
  refine hl.trans ?_
  have h₃ : exp (-t) = exp (-(1-q)*t) * exp (-q*t) := by
    rw [← exp_add]
    ring_nf
  have h₄ : exp (-p*t) * exp (-(1-q)*t) ≤ exp (-q*t) := by
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right he ht]
  rw [add_mul,add_mul]
  refine add_le_add (le_of_eq ?_) ?_
  · unfold s
    rw [h₃]
    field_simp
    ring
  exact le_trans (le_of_eq (by unfold s; ring)) (mul_le_mul_of_nonneg_left h₄
    (by positivity : 0 ≤ B*δ*A))


theorem first_fraction (n : ℕ) (hr : r < R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
      ∀ {A t : ℝ}, 0 ≤ A → 0 ≤ t → ∀ (f : E → ℝ),
      (∀ y, ‖y‖ < R → AtBound (n+1) f y A) →
      (∀ y, ‖y‖ < R → ‖f y‖ ≤ A * exp (-t)) →
      ∀ x, ‖x‖ < r → ∀ u, ‖u‖ ≤ 1 →
        ‖fixedDir f u x‖ ≤ C * A * exp (-fraction n*t) := by
  induction n generalizing r R with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro E _ _ A t _ _ f hf _ x hx u hu
    simpa [fraction] using ((hf x (hx.trans hr)).fixedDir_le hu).value
  | succ n ih =>
    let δ := (R-r)/3
    have hd : 0 < δ := div_pos (sub_pos.mpr hr) (by norm_num)
    have h₁ : r+δ < r+2*δ := by linarith
    have h₂ : r+2*δ < R := by unfold δ; linarith
    obtain ⟨C,hc,hC⟩ := ih h₂
    obtain ⟨D,hd',hD⟩ := ih h₁
    have hc₀ := zero_le_one.trans hc
    have hd₀ := zero_le_one.trans hd'
    refine ⟨max 1 (2/δ+D*C*δ),le_max_left ..,?_⟩
    intro E _ _ A t ha ht f hf hv x hx u hu
    have h₀ : r+δ < R := h₁.trans h₂
    have hu₁ (y : E) (hy : ‖y‖ < r+2*δ) : AtBound (n+1) (fixedDir f u) y (C*A) :=
      ((hf y (hy.trans h₂)).fixedDir_le hu).mono (le_mul_of_one_le_left ha hc)
    have hu₂ (y : E) (hy : ‖y‖ < r+2*δ) :
        ‖fixedDir f u y‖ ≤ C*A*exp (-(fraction n*t)) := by
      rw [← neg_mul]
      exact hC E ha ht f (fun z hz => (hf z hz).lower (Nat.le_succ _)) hv y hy u hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) ha) (exp_pos _).le)
    apply line_refinement hd ha (mul_nonneg hd₀ hc₀) ht (fraction_lt _) (fraction_step _)
      (show ‖x‖+δ < r+δ from add_lt_add_right hx _) hu
      (fun y hy => (hf _ (hy.trans h₀)).lower (by omega))
      (fun y hy => hv _ (hy.trans h₀))
    intro y hy
    have hh := hD E (mul_nonneg hc₀ ha) (mul_nonneg (fraction_nonneg n) ht)
      (fixedDir f u) hu₁ hu₂ y hy u hu
    exact hh.trans_eq (by ring_nf)

theorem first_rate (hq : 0 < q) (hl : q < p) :
    ∃ n : ℕ, ∀ {r R : ℝ}, r < R → ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
      ∀ {A t : ℝ}, 0 ≤ A → 0 ≤ t → ∀ (f : E → ℝ),
      (∀ y, ‖y‖ < R → AtBound (n+1) f y A) →
      (∀ y, ‖y‖ < R → ‖f y‖ ≤ A * exp (-p*t)) →
      ∀ x, ‖x‖ < r → ∀ u, ‖u‖ ≤ 1 →
        ‖fixedDir f u x‖ ≤ C * A * exp (-q*t) := by
  obtain ⟨n,hn⟩ := fraction_close hl
  refine ⟨n,?_⟩
  intro r R hr
  obtain ⟨C,hc,hC⟩ := first_fraction n hr
  refine ⟨C,hc,?_⟩
  intro E _ _ A t ha ht f hf hv x hx u hu
  have hc₀ := zero_le_one.trans hc
  have he := hC E ha (mul_nonneg (hq.trans hl).le ht) f hf
    (by simpa only [neg_mul] using hv) x hx u hu
  refine he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (mul_nonneg hc₀ ha))
  linarith only [mul_le_mul_of_nonneg_right hn ht]


theorem higher_rate (n : ℕ) (hq : 0 < q) (hl : q < p) :
    ∃ m : ℕ, n ≤ m ∧ ∀ {r R : ℝ}, r < R → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
      ∀ {A t : ℝ}, 0 ≤ A → 0 ≤ t → ∀ (f : E → ℝ),
      (∀ y, ‖y‖ < R → AtBound m f y A) →
      (∀ y, ‖y‖ < R → ‖f y‖ ≤ A * exp (-p*t)) →
      ∀ x, ‖x‖ < r → AtBound n f x (C * A * exp (-q*t)) := by
  induction n generalizing p with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro r R hr
    refine ⟨1,le_rfl,?_⟩
    intro E _ _ A t ha ht f hf hv x hx
    rw [one_mul]
    refine AtBound.zero (hf _ (hx.trans hr)).smooth ((hv _ (hx.trans hr)).trans ?_)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg hl.le) ht)) ha
  | succ n ih =>
    obtain ⟨b,hb,hb'⟩ := exists_between hl
    obtain ⟨m,hm⟩ := first_rate (hq.trans hb) hb'
    obtain ⟨k,hk,hk'⟩ := ih hb
    refine ⟨max m k + 1,by omega,?_⟩
    intro r R hr
    obtain ⟨s,hs,hs'⟩ := exists_between hr
    obtain ⟨C,hc,hC⟩ := hm hs'
    obtain ⟨D,hd,hD⟩ := hk' hs
    have hc₀ := zero_le_one.trans hc
    have hd₀ := zero_le_one.trans hd
    have hu := one_le_mul_of_one_le_of_one_le hd hc
    refine ⟨D*C,hu,?_⟩
    intro E _ _ A t ha ht f hf hv x hx
    have he : ‖f x‖ ≤ D*C*A*exp (-q*t) := by
      refine (hv x (hx.trans hr)).trans (mul_le_mul (le_mul_of_one_le_left ha hu)
        (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity))
      exact mul_le_mul_of_nonneg_right (neg_le_neg hl.le) ht
    have hh := ((hf x (hx.trans hr)).lower (show n+1 ≤ max m k + 1 by omega)).smooth
    refine (AtBound.succ hh he (by positivity : 0 ≤ D*C*A*exp (-q*t)) ?_).mono (max_self _).le
    intro u hu
    rw [mul_assoc D C A]
    refine hD E (mul_nonneg hc₀ ha) ht (fixedDir f u) (fun y hy => ?_) (fun y hy => ?_) x hx
    · exact (((hf y (hy.trans hs')).fixedDir_le hu).lower (le_max_right ..)).mono
        (le_mul_of_one_le_left ha hc)
    exact hC E ha ht f (fun z hz => (hf _ hz).lower (by omega)) hv y hy u hu

end KS.Smooth
