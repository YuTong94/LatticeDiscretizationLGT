import KSRefinement.MinimumDensity

/-!
# Interpolation between the value and the highest derivative

On a fixed line interval, repeated mean value estimates give a point
in each prescribed subinterval where the intermediate derivative is
small. Starting with the highest derivative, propagate these bounds
to the whole interval. The constants depend only on the order.
-/
noncomputable section
namespace KS.Smooth
open Filter Topology Set
variable {n j : ℕ} {a b A B C D R s t : ℝ}

def LineDerivatives (n : ℕ) (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ j < n, ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (F j) (F (j+1) x) x

theorem LineDerivatives.mean {F : ℕ → ℝ → ℝ} (h : LineDerivatives n F)
    (hj : j < n) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ t ∈ Ioo a b, F (j+1) t = (F j b - F j a)/(b-a) := by
  have hi : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
  exact exists_hasDerivAt_eq_slope (F j) (F (j+1)) hab
    (fun t ht => (h j hj t (hi ht)).continuousAt.continuousWithinAt)
    (fun t ht => h j hj t (hi (Ioo_subset_Icc_self ht)))

theorem intermediate_point (j : ℕ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n}, j ≤ n → ∀ {F : ℕ → ℝ → ℝ}, LineDerivatives n F →
    ∀ {A : ℝ}, 0 ≤ A → (∀ x ∈ Icc (0:ℝ) 1, |F 0 x| ≤ A) →
      ∃ t ∈ Icc a b, |F j t| ≤ C*A := by
  induction j generalizing a b with
  | zero =>
    refine ⟨1,zero_le_one,fun {_} _ {_} _ {_} _ h => ⟨a,⟨le_rfl,hab.le⟩,?_⟩⟩
    rw [one_mul]
    exact h a ⟨ha,hab.le.trans hb⟩
  | succ j ih =>
    let r := (b-a)/3
    have hr : 0 < r := by unfold r; linarith
    obtain ⟨C,hc,h₁⟩ := ih ha (show a < a+r by linarith)
      (by unfold r; linarith)
    obtain ⟨D,hd,h₂⟩ := ih (show 0 ≤ b-r by unfold r; linarith)
      (by linarith) hb
    refine ⟨(D+C)/r,by positivity,?_⟩
    intro n hj F hf A hA hv
    have hle := le_trans (Nat.le_succ j) hj
    obtain ⟨x,hx,hx'⟩ := h₁ hle hf hA hv
    obtain ⟨y,hy,hy'⟩ := h₂ hle hf hA hv
    have hs : r ≤ y-x := by linarith [hx.2,hy.1,show 3*r=b-a by unfold r; ring]
    obtain ⟨z,hz,hz'⟩ := hf.mean hj (ha.trans hx.1) (sub_pos.mp (hr.trans_le hs))
      (hy.2.trans hb)
    refine ⟨z,⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩,?_⟩
    rw [hz',abs_div,abs_of_pos (hr.trans_le hs),div_mul_eq_mul_div,add_mul]
    exact div_le_div₀ (by positivity) ((abs_sub ..).trans (add_le_add hy' hx')) hr hs

theorem intermediate_bound (n j : ℕ) (hj : j ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : ℕ → ℝ → ℝ}, LineDerivatives n F → ∀ {A : ℝ}, 0 ≤ A →
      (∀ x ∈ Icc (0:ℝ) 1, |F 0 x| ≤ A) → (∀ x ∈ Icc (0:ℝ) 1, |F n x| ≤ A) →
      ∀ x ∈ Icc (0:ℝ) 1, |F j x| ≤ C*A := by
  induction hj using Nat.decreasingInduction with
  | self =>
    exact ⟨1,zero_le_one,fun {_} _ {_} _ _ h x hx => by rw [one_mul]; exact h x hx⟩
  | of_succ j hj ih =>
    obtain ⟨C,hc,h₁⟩ := ih
    obtain ⟨D,hd,h₂⟩ := intermediate_point j le_rfl zero_lt_one le_rfl
    refine ⟨C+D,by positivity,?_⟩
    intro F hf A hA hv hw x hx
    obtain ⟨y,hy,hy'⟩ := h₂ (Nat.le_of_succ_le hj) hf hA hv
    have hh (u v : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hv' : v ∈ Icc (0:ℝ) 1) (huv : u < v) :
        |F j v - F j u| ≤ C*A := by
      obtain ⟨t,ht,he⟩ := hf.mean hj hu.1 huv hv'.2
      have ht' := h₁ hf hA hv hw t ⟨hu.1.trans ht.1.le,ht.2.le.trans hv'.2⟩
      rw [he,abs_div,abs_of_pos (sub_pos.mpr huv),div_le_iff₀ (sub_pos.mpr huv)] at ht'
      exact ht'.trans (mul_le_of_le_one_right (by positivity) (by linarith [hu.1,hv'.2]))
    have he : |F j x - F j y| ≤ C*A := by
      rcases lt_trichotomy x y with h|h|h
      · rw [abs_sub_comm]; exact hh x y hx hy h
      · rw [h,sub_self,abs_zero]; positivity
      exact hh y x hy hx h
    rw [add_mul]
    simpa only [sub_add_cancel] using
      (abs_add_le (F j x-F j y) (F j y)).trans (add_le_add he hy')


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {x u : E} {δ : ℝ}

def directionalIterate (u : E) (f : E → ℝ) : ℕ → E → ℝ
  | 0 => f
  | j+1 => fixedDir (directionalIterate u f j) u

theorem AtBound.directionalIterate_bound (h : AtBound n f x A) (hu : ‖u‖ ≤ 1) (hj : j ≤ n) :
    AtBound (n-j) (directionalIterate u f j) x A := by
  induction j with
  | zero => simpa [directionalIterate] using h
  | succ j ih =>
    apply AtBound.fixedDir_le _ hu
    simpa only [show n-(j+1)+1=n-j by omega] using ih (by omega)

theorem scaled_line (h : ∀ z, ‖z‖ < R → AtBound n f z A)
    (hx : ‖x‖ ≤ δ) (hδ : 0 < δ) (hr : 2*δ < R) (hu : ‖u‖ ≤ 1) :
    (∀ t ∈ Icc (0:ℝ) 1, ‖x+(δ*t) • u‖ ≤ 2*δ) ∧
    LineDerivatives n (fun j t => δ^j * directionalIterate u f j (x+(δ*t) • u)) := by
  have h1 (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖x+(δ*t) • u‖ ≤ 2*δ := by
    have h2 := mul_nonneg hδ.le ht.1
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h2,two_mul]
    exact add_le_add hx ((mul_le_of_le_one_right h2 hu).trans
      (mul_le_of_le_one_right hδ.le ht.2))
  refine ⟨h1,fun j hj t ht => ?_⟩
  have hj' := ((h _ ((h1 t ht).trans_lt hr)).directionalIterate_bound hu hj.le).lower
    (show 1 ≤ n-j by omega)
  have h2 := ((line_dir x u (hj'.smooth.differentiableAt (by simp))).comp t
    ((hasDerivAt_id' t).const_mul δ)).const_mul (δ^j)
  simp only [mul_one,Function.comp_def] at h2
  dsimp only
  rw [pow_succ,directionalIterate,mul_assoc,mul_comm δ (fixedDir _ _ _)]
  exact h2

theorem polynomial_dir (h : ∀ z, ‖z‖ < R → AtBound (n+1) f z A)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hv : ∀ z, ‖z‖ < R → ‖f z‖ ≤ B*‖z‖^(n+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖ < R/2 → ‖fderiv ℝ f x‖ ≤ C*‖x‖^n := by
  obtain ⟨K,hk,hK⟩ := intermediate_bound (n+1) 1 (by omega)
  let D := A+B*2^(n+1)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨K*D,by positivity,fun x hx => ?_⟩
  have hh : Tendsto (fun δ : ℝ => K*D*δ^n) (𝓝[>] ‖x‖) (𝓝 (K*D*‖x‖^n)) :=
    (tendsto_const_nhds.mul (tendsto_id.pow n)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hh ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with δ hxδ hδR
  have hs : ‖x‖ < δ := hxδ
  have hr : δ < R/2 := hδR
  have hδ := (norm_nonneg _).trans_lt hs
  have hunit (u : E) (hu : ‖u‖ ≤ 1) : ‖fderiv ℝ f x u‖ ≤ K*D*δ^n := by
    have hl := scaled_line h hs.le hδ (by linarith) hu
    have h₁ (t) (ht : t ∈ Icc (0:ℝ) 1) :
        |δ^0 * directionalIterate u f 0 (x+(δ*t) • u)| ≤ D*δ^(n+1) := by
      rw [pow_zero,one_mul,directionalIterate,← Real.norm_eq_abs]
      refine (hv _ ((hl.1 t ht).trans_lt (by linarith))).trans ?_
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hl.1 t ht) _) hb).trans ?_
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) (by positivity)
    have h₂ (t) (ht : t ∈ Icc (0:ℝ) 1) :
        |δ^(n+1) * directionalIterate u f (n+1) (x+(δ*t) • u)| ≤ D*δ^(n+1) := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < δ^(n+1)),mul_comm,← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (((h _ ((hl.1 t ht).trans_lt (by linarith))).directionalIterate_bound hu le_rfl).value.trans
          (le_add_of_nonneg_right (by positivity))) (by positivity)
    have he := hK hl.2 (by positivity : 0 ≤ D*δ^(n+1)) h₁ h₂ 0 ⟨le_rfl,zero_le_one⟩
    simp only [mul_zero,zero_smul,add_zero,pow_one,directionalIterate,fixedDir,abs_mul,abs_of_pos hδ] at he
    rw [Real.norm_eq_abs]
    exact le_of_mul_le_mul_left (he.trans_eq (by ring)) hδ
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  by_cases hv' : v = 0
  · simp [hv']
  have hvu := hunit (‖v‖⁻¹ • v)
    (mem_closedBall_zero_iff.mp (inv_norm_smul_mem_unitClosedBall _))
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_le_iff₀
    (norm_pos_iff.mpr hv'),mul_comm] at hvu
  exact hvu

end KS.Smooth
