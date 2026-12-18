import KSRefinement.RealTime.EndpointSamples

/-!
# One simultaneous replacement at the two ends of a word

The norm estimate is applied before expanding the sums. The coefficients
on the left are conjugated. Only the error of the shorter word is
multiplied by the cost of the current samples.
-/
noncomputable section
namespace KS.RealTime.Sampling
open Real Finset ComplexConjugate
open scoped InnerProductSpace
variable {α : Type} {S P : System α} {N m q : ℕ} {D T δ K d u₀ η e : ℝ}

private theorem replace_pair (w : Word α) {x y u v : S.H}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hu : ‖x-u‖ ≤ η) (hv : ‖y-v‖ ≤ η) :
    ‖⟪x,S.core w y⟫_ℂ - ⟪u,S.core w v⟫_ℂ‖ ≤ 2*η+η^2 := by
  have ht := (norm_le_norm_add_norm_sub x u).trans (add_le_add hx hu)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪u,S.core w y⟫_ℂ _).trans ?_
  rw [← inner_sub_left,← inner_sub_right,← map_sub]
  refine (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_
  have h₁ := mul_le_mul hu ((S.core_le w _).trans hy) (norm_nonneg _)
    ((norm_nonneg _).trans hu)
  have h₂ := mul_le_mul ht ((S.core_le w _).trans hv) (norm_nonneg _)
    ((norm_nonneg _).trans ht)
  linarith only [h₁,h₂]

private theorem weighted {a f g : Fin N → ℂ} (he : 0 ≤ e)
    (ha : (∑ i, ‖a i‖) ≤ exp (41*N)) (h : ∀ i, ‖f i-g i‖ ≤ e) :
    ‖(∑ i, a i*f i) - (∑ i, a i*g i)‖ ≤ exp (41*N)*e := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right ha he))
  rw [sum_mul]
  exact sum_le_sum fun i _ => by
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

namespace Formula
variable (F : Formula D δ T N)

def pair (S : System α) (w : Word α) (l r : EndList α) (a b : α)
    {t s : ℝ} (ht : |t| ≤ T) (hs : |s| ≤ T) :=
  ⟪F.apply S (-t) (by simpa using ht) l a,S.core w (F.apply S s hs r b)⟫_ℂ

theorem pair_expand (S : System α) (w : Word α) (l r : EndList α) (a b : α)
    {t s : ℝ} (ht : |t| ≤ T) (hs : |s| ≤ T) :
    F.pair S w l r a b ht hs =
      ∑ i, conj (F.coeff (-t) (by simpa using ht) i) *
        ∑ j, F.coeff s hs j * S.mixed δ ((a,F.step i)::l) ((b,F.step j)::r) w := by
  simp only [pair,apply,sum_inner,inner_smul_left]
  simp only [map_sum,map_smul,inner_sum,inner_smul_right,System.mixed]

theorem pair_error (h : F.Accurate S m η) (hend : EndpointControl S m D δ K d u₀)
    (w : Word α) (l r : EndList α) (a b : α) {t s : ℝ} (ht : |t| ≤ T) (hs : |s| ≤ T)
    (hl : Short δ D l) (hr : Short δ D r) (h₁ : l.length < m) (h₂ : r.length < m) :
    ‖S.mixed δ l r (.wrap a t w s b) - F.pair S w l r a b ht hs‖ ≤ 2*η+η^2 := by
  have hx := (hend _ a hl h₁).1.unit
  have hy := (hend _ b hr h₂).1.unit
  rw [← S.two_real,System.two,conj_imaginary]
  exact replace_pair (S := S) w ((S.L.U_le _ _).trans hx) ((S.L.U_le _ _).trans hy)
    (h (-t) (by simpa using ht) _ _ hl h₁) (h s hs _ _ hr h₂)

theorem compare (hD : 0 < D) (he : 0 ≤ e) (hη : η ≤ 1)
    (hend : EndpointControl S m D δ K d u₀) (hend' : EndpointControl P m D δ K d u₀)
    (h : F.Accurate S m η) (h' : F.Accurate P m η)
    (prev : ComparisonAt S P m q D T δ e) :
    ComparisonAt S P m (q+1) D T δ (6*η+exp (82*N)*e) := by
  intro w l r hl hr hq hm hw
  cases w with
  | empty | one => simp [Word.size] at hq
  | wrap a t w s b =>
    simp only [Word.size] at hm hq
    obtain ⟨ht,hs,hw⟩ := hw
    have h₁ := F.pair_error h hend w l r a b ht hs hl hr (by omega) (by omega)
    have h₂ := F.pair_error h' hend' w l r a b ht hs hl hr (by omega) (by omega)
    have hg : ‖F.pair S w l r a b ht hs-F.pair P w l r a b ht hs‖ ≤ exp (82*N)*e := by
      rw [pair_expand,pair_expand,show 82*(N:ℝ) = 41*N+41*N by ring,exp_add,mul_assoc]
      refine weighted (by positivity) ?_ (fun i => weighted he (F.cost s hs) (fun j => ?_))
      · simp only [Complex.norm_conj]
        exact F.cost _ _
      have step (i) : F.step i*δ ≤ 2*D := (F.interior i).2.trans (by linarith)
      exact prev w _ _ (hl.cons (step i) a) (hr.cons (step j) b) (by omega)
        (by simp only [List.length_cons]; omega) hw
    have hpos : 0 ≤ η := (norm_nonneg _).trans (h s hs r b hr (by omega))
    rw [norm_sub_rev] at h₂
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F.pair S w l r a b ht hs) _).trans ?_
    refine (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _
      (F.pair P w l r a b ht hs) _).trans (add_le_add hg h₂))).trans ?_
    nlinarith only [mul_le_of_le_one_right hpos hη]

end Formula
end KS.RealTime.Sampling
