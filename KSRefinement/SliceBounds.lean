import KSRefinement.BackgroundChange
import KSRefinement.SharpRegion
import KSRefinement.ClassicalCoordinates

/-!
# Choosing a normal window and the two support margins

The normal radius is fixed. The input and output curvature tolerances
can tend to zero independently. The inner displacement radius is
proportional to the input plaquette radius.
-/
noncomputable section
namespace KS.Flat

variable {k : ℕ}

structure SliceBounds (R : Radii k) (d : MorseParameters) (δ ε ω ℓ : ℝ) : Prop where
  coarse : 0 ≤ δ
  fine : 0 < ε
  normal : 0 < ω
  radius : 0 < ℓ
  regular : δ ≤ R.σ
  tolerance : δ ≤ d.c
  range : ℓ ≤ d.a
  cutoff : sharpCost k*ε ≤ min d.r (R.d/4)
  outer : R.C*(sharpCost k*ε) + ω + d.L*δ < d.domain
  coordinate : 2*d.C*(ℓ + (d.L + originCost k)*δ) < min R.d (1/3)
  projection : R.C*ℓ ≤ ω
  perturbation : 4*(linkRate*(2*R.C*ℓ)) ≤ ε/4

theorem small_multiple (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t ≤ r → A*t < B := by
  have hp : 0 < |A|+1 := by positivity
  refine ⟨B/(|A|+1),by positivity,?_⟩
  intro t ht ha
  rcases ht.eq_or_lt with he|he
  · simpa [← he] using hB
  exact (mul_lt_mul_of_pos_right ((le_abs_self A).trans_lt (lt_add_one _)) he).trans_le
    ((mul_comm _ _).trans_le ((le_div_iff₀ hp).mp ha))

theorem slice_bounds (R : Radii k) (d : MorseParameters) :
    ∃ σ ω κ : ℝ, 0 < σ ∧ 0 < ω ∧ 0 < κ ∧
      ∀ {δ ε ℓ : ℝ}, 0 ≤ δ → δ ≤ σ → 0 < ε → ε ≤ σ → 0 < ℓ → ℓ ≤ κ*ε →
        SliceBounds R d δ ε ω ℓ := by
  have hr := d.domain_pos
  have hu := R.valid.size.box.pos
  have hv := originCost_nonneg k
  have hb := sharpCost_nonneg k
  have hd := d.bound
  have hl := d.size
  have hp := linkRate_pos
  let ω := d.domain/4
  have hw : 0 < ω := by unfold ω; positivity
  obtain ⟨p,hp',hf⟩ := small_multiple (sharpCost k) (lt_min d.hard (by positivity : 0 < R.d/4))
  obtain ⟨q,hq,hg⟩ := small_multiple (|R.C| *sharpCost k) hw
  obtain ⟨u,ht,hi⟩ := small_multiple d.L hw
  obtain ⟨v,he,hj⟩ := small_multiple (2*d.C*(1+(d.L+originCost k)))
    (lt_min hu (by norm_num : (0:ℝ) < 1/3))
  obtain ⟨w,hw',hn⟩ := small_multiple R.C hw
  obtain ⟨j,hj',hk⟩ := small_multiple (4*(linkRate*(2*|R.C|))) (by norm_num : (0:ℝ) < 1/4)
  let σ := min (min (min p q) (min u v)) (min (min w d.a) (min R.σ d.c))
  have hs : 0 < σ := lt_min (lt_min (lt_min hp' hq) (lt_min ht he))
    (lt_min (lt_min hw' d.radius) (lt_min R.valid.size.curvature d.tolerance))
  refine ⟨σ,ω,min j 1,hs,hw,lt_min hj' one_pos,?_⟩
  intro δ ε ℓ hδ hδ' hε hε' hℓ hℓ'
  have hbound := le_refl σ
  simp only [σ,le_min_iff] at hbound
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hbound
  have hl' := hℓ'.trans ((mul_le_of_le_one_left hε.le (min_le_right ..)).trans hε')
  refine ⟨hδ,hε,hw,hℓ,hδ'.trans h₄.1,hδ'.trans h₄.2,hl'.trans h₃.2,
    (hf ε hε.le (hε'.trans h₁.1)).le,?_,?_,(hn ℓ hℓ.le (hl'.trans h₃.1)).le,?_⟩
  · have ha : R.C*(sharpCost k*ε) < ω := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self R.C) hb)
        hε.le).trans_lt (hg ε hε.le (hε'.trans h₁.2))
    have hz := hi δ hδ (hδ'.trans h₂.1)
    unfold ω at *
    linarith
  · apply lt_of_le_of_lt _ (hj σ hs.le h₂.2)
    rw [mul_assoc (2*d.C)]
    exact mul_le_mul_of_nonneg_left (by
      rw [add_mul (1:ℝ),one_mul]
      exact add_le_add hl' (mul_le_mul_of_nonneg_left hδ' (add_nonneg hl hv))) (by positivity)
  have ha := hk (min j 1) (lt_min hj' one_pos).le (min_le_left ..)
  calc
    _ ≤ 4*(linkRate*(2*|R.C| *(min j 1*ε))) := by
      gcongr
      exact le_abs_self _
    _ = (4*(linkRate*(2*|R.C|))*min j 1)*ε := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right ha.le hε.le).trans_eq (by ring)

end KS.Flat
