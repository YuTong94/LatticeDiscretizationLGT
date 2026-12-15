import KSRefinement.TrackAlign
import KSRefinement.HighInterpolation

/-!
# Local scalar observables on the characteristic domain

The estimates use two kinds of control. Derivatives of all fixed
orders are bounded on inner regions. Values at sites with matching
neighborhoods differ by an exponentially small amount.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Filter Topology Set Real Finset Metric Function Decay Smooth
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N M : ℕ} [NeZero N] [NeZero M] {x z : Vertex N} {y w : Vertex M}
  {p : Data N} {q : Data M} {R r s t A B C D η θ β : ℝ} {n k : ℕ}
  {e l : Link N} {i : Fin 2} {j : Fin 3}
variable {a b : Plane}

abbrev SiteFn := ∀ N, ∀ [NeZero N], Vertex N → Data N → ℝ

def UniformOn (F : SiteFn) (r : ℝ) (n : ℕ) (C : ℝ) :=
  ∀ ⦃N⦄ [NeZero N] ⦃p : Data N⦄, Zone r p → ∀ x : Vertex N, AtBound n (F N x) p C

def DecaysOn (F : SiteFn) (r η C : ℝ) :=
  ∀ ⦃N M⦄ [NeZero N] [NeZero M] ⦃x : Vertex N⦄ ⦃y : Vertex M⦄
    ⦃p : Data N⦄ ⦃q : Data M⦄ ⦃R : ℝ⦄, Zone r p → Zone r q → 0 ≤ R →
    Fits N M R → Match x y R p q → |F N x p - F M y q| ≤ C * exp (-η * R)

structure Local (F : SiteFn) : Prop where
  jets : ∀ ⦃r⦄, Room r → ∀ n, ∃ C, 1 ≤ C ∧ UniformOn F r n C
  values : ∀ ⦃r⦄, Room r → ∃ η C, 0 < η ∧ 1 ≤ C ∧ DecaysOn F r η C

variable {F G : SiteFn}

theorem UniformOn.le (h : UniformOn F r n C) (hc : C ≤ D) : UniformOn F r n D :=
  fun _ _ _ hp x => (h hp x).mono hc

theorem UniformOn.on_smaller (h : UniformOn F s n C) (hs : Room s) (hrs : r ≤ s) :
    UniformOn F r n C :=
  fun _ _ _ hp x => h (hp.enlarge hs hrs) x

theorem exp_rate (hr : 0 ≤ R) (h : η ≤ θ) : exp (-θ * R) ≤ exp (-η * R) :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) hr)

theorem DecaysOn.relax (h : DecaysOn F r η C) (hc : C ≤ D) (hd : 0 ≤ D) (ht : θ ≤ η) :
    DecaysOn F r θ D := by
  intro N M _ _ x y p q R hp hq hr hf hm
  exact (h hp hq hr hf hm).trans (mul_le_mul hc (exp_rate hr ht) (exp_pos _).le hd)

theorem UniformOn.lipschitz (h : UniformOn F r 1 C) {v : Data N}
    (hs : ∀ z ∈ ball p D, Zone r z) (hv : ‖v-p‖ < D) (x : Vertex N) :
    |F N x v - F N x p| ≤ C * ‖v-p‖ := by
  rw [← Real.norm_eq_abs]
  exact (convex_ball p D).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (h (hs z hz) x).smooth.differentiableAt (by norm_num))
    (fun z hz => (h (hs z hz) x).derivative.value) (mem_ball_self ((norm_nonneg _).trans_lt hv))
    (by rwa [mem_ball,dist_eq_norm])

namespace Local

theorem common (h : Local F) (hr : Room r) (n : ℕ) :
    ∃ η C, 0 < η ∧ 1 ≤ C ∧ UniformOn F r n C ∧ DecaysOn F r η C := by
  obtain ⟨η,A,hη,ha,hv⟩ := h.values hr
  obtain ⟨B,hb,hb'⟩ := h.jets hr n
  have hc : 1 ≤ max A B := ha.trans (le_max_left ..)
  exact ⟨η,max A B,hη,hc,hb'.le (le_max_right ..),
    hv.relax (le_max_left ..) (zero_le_one.trans hc) le_rfl⟩

theorem approximate (h : Local F) (hr : Room r) :
    ∃ η C, 0 < η ∧ 1 ≤ C ∧
    ∀ ⦃N M⦄ [NeZero N] [NeZero M] ⦃x : Vertex N⦄ ⦃y : Vertex M⦄
      ⦃p : Data N⦄ ⦃q : Data M⦄ ⦃R D : ℝ⦄, Zone r p → Zone r q → 0 ≤ R →
      Fits N M R → 0 ≤ D → NearData x y R D p q →
      |F N x p - F M y q| ≤ C * (D + exp (-η * R)) := by
  obtain ⟨s,hrs,hs⟩ := hr.larger
  obtain ⟨δ,hδ,hh⟩ := margin hr hs hrs
  obtain ⟨η,A,hη,ha,hj,hv⟩ := h.common hs 1
  have ha₀ := zero_le_one.trans ha
  let C := max A (2*A/δ)
  have hac : A ≤ C := le_max_left ..
  have hc := ha₀.trans hac
  refine ⟨η,C,hη,ha.trans hac,?_⟩
  intro N M _ _ x y p q R D hp hq hR hf hd hn
  have hq' := hq.enlarge hs hrs.le
  by_cases hD : D < δ
  · obtain ⟨v,hm,hw⟩ := hn.adjust hf hd
    have hδ' := hw.trans_lt hD
    have hm' := hv (hh _ _ _ hp hδ') hq' hR hf hm
    have hl := hj.lipschitz (fun z hz => hh _ _ _ hp (by rwa [mem_ball,dist_eq_norm] at hz))
      hδ' x
    rw [abs_sub_comm] at hl
    rw [mul_add]
    exact (abs_sub_le (F N x p) (F N x v) (F M y q)).trans
      (add_le_add (hl.trans (mul_le_mul hac hw (norm_nonneg _) hc))
        (hm'.trans (mul_le_mul_of_nonneg_right hac (exp_pos _).le)))
  have hv₁ := (hj (hp.enlarge hs hrs.le) x).value
  have hv₂ := (hj hq' y).value
  rw [Real.norm_eq_abs] at hv₁ hv₂
  have hh' : 2*A ≤ C*δ := (div_le_iff₀ hδ).mp (le_max_right ..)
  exact (abs_sub _ _).trans ((add_le_add hv₁ hv₂).trans ((show A+A ≤ C*δ by
    linarith only [hh']).trans (mul_le_mul_of_nonneg_left
      ((le_of_not_gt hD).trans (le_add_of_nonneg_right (exp_pos _).le)) hc)))

end Local

end KS.Microscopic.Path
