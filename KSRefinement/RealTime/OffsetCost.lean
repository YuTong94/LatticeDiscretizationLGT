import KSRefinement.RealTime.TimeHistories
import KSRefinement.RealTime.ScaleBounds

/-!
# Paying for exceptional histories under the physical measure

At a given intermediate mesh the bounds are uniform over all finer lattices
and all offsets of at most one intermediate cell. The two comparisons to
the same coarse field yield the time increment by the triangle inequality.
-/
noncomputable section
namespace KS.PhysicalParameters.Trajectory
open Tile Trial Block MeasureTheory ProbabilityTheory Reconstruction RealTime Real
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T : ℕ} [NeZero N] [NeZero T] {p : PhysicalParameters N}
  (R : p.Trajectory T) (γ : List Wilson.Rectangle)
open Filter
attribute [local irreducible] Stability.amplitude

theorem offset_cost :
    ∃ B q K D : ℝ, 2 ≤ B ∧ 0 < q ∧ 1 ≤ K ∧
      ∀ n i j, i ≤ n → Grouped R.S.k i j → D ≤ level N j → K * level N j ≤ level N i →
        TimeWindow B q (level N i) (level N j) 1000000 → ∀ s ≤ 2^(n-i),
        (∫ U, offsetError p.model T γ n i s U ∂((p.model.lattice T).laws n).μ) ≤
          obsCost B (Stability.amplitude B) q (level N i) (level N j) := by
  obtain ⟨B,q,K,D,hB,hq,hist⟩ := R.offset_histories γ
  obtain ⟨i₀,a,ha,h⟩ := R.rules zero_lt_one
  obtain ⟨r,y,hr,hy⟩ := h.failure R.evolution.regular R.S.steps
    (mul_pos p.coupling_pos p.length_pos) zero_lt_one (R.width_ge zero_lt_one) ha
  let δ := min q r
  have hδ : 0 < δ := lt_min hq hr
  refine ⟨B,δ,max 1 K,max (level N (max 5 i₀)) (max y (max D (1+a))),hB,hδ,le_max_left ..,?_⟩
  intro n i j hi hj hd hk ht s hs
  obtain ⟨hs',hu⟩ := max_le_iff.mp hd
  obtain ⟨hj',h₀⟩ := max_le_iff.mp (level_reflect hs')
  obtain ⟨hy',hv⟩ := max_le_iff.mp hu
  obtain ⟨hD,ha'⟩ := max_le_iff.mp hv
  have hf := (hy j n (hj.le.trans hi) hj' h₀ hy').trans (rare_smaller (min_le_right q r) _)
  have hk' := (mul_le_mul_of_nonneg_right (le_max_right 1 K) (Trial.nonneg N j)).trans hk
  obtain ⟨E,hE,hp,he⟩ := hist n i j hi hj hj' hD hk' s hs
  let L := (p.model.lattice T).family γ
  let := ((p.model.lattice T).laws n).prob
  have hm := kept_measurable N T (hj.le.trans hi) hj' R.S.steps 1 (R.width 1)
  have hpos := mass_of_rare hδ hm hf
  let := cond_isProbabilityMeasure hpos
  have hb := one_le_two.trans hB
  have hb' := zero_le_one.trans hb
  have hcost : 0 ≤ (B+3) * growth (Stability.amplitude B) (level N i) (level N j) :=
    mul_nonneg (by positivity) (exp_pos _).le
  have hdom := Model.replay_event (F := R.evolution.F) (ρ := p.G*p.L) h ha hB
    (hj.le.trans hi) hj' h₀ ha' hpos
  have hl := Comparison.observable_error_le hm (fun t _ => Transport.conditional_real hpos hm t)
    (fun t _ => hdom t)
    (Comparison.integrable_unit ((p.model.lattice T).laws n).μ
      (observed_measurable p.model T γ n s) (observed_unit p.model T γ n s))
    (Comparison.integrable_unit _ ((L.measurable i).comp (Binary.measurable_endpoint N T n i))
      (fun _ => L.unit i _)) (offset_le p.model T γ n i s) hE hcost (fun U hU =>
        ((he U hU).enlarge (abs_nonneg _) le_rfl (min_le_left q r)).bound hb ht
          (Trial.nonneg _ _) (Trial.nonneg _ _))
  have hjoint := hp.trans (mul_le_mul_of_nonneg_left (rare_smaller (min_le_left q r) _) hb')
  exact hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add hf (mul_le_mul_of_nonneg_left hjoint hb')) zero_le_two))

theorem fine_offsets :
    ∀ᶠ x : ℝ in atTop, ∀ n i j, i ≤ n → Grouped R.S.k i j →
      Scales x (level N i) (level N j) 1 0 → ∀ s ≤ 2^(n-i),
      (∫ U, offsetError p.model T γ n i s U ∂((p.model.lattice T).laws n).μ) ≤ modulus 1 x := by
  obtain ⟨B,q,K,D,hB,hq,hK,h⟩ := R.offset_cost γ
  have hb := one_le_two.trans hB
  filter_upwards [strengthen_scales D hK,time_window (K := K) (T := D) hb hq 1000000,
    observable_decay hb (Stability.amplitude_pos hb) hq] with x hs ht ho n i j hi hj hx s hstep
  have h' := hs _ _ hx
  exact (h n i j hi hj h'.large h'.separated (ht _ _ h') s hstep).trans (ho _ _ hx)

private theorem through_common {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f g u : X → ℝ} {ε : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u)
    (hf' : ∀ x, |f x| ≤ 1) (hg' : ∀ x, |g x| ≤ 1) (hu' : ∀ x, |u x| ≤ 1)
    (h : (∫ x, |f x - u x| ∂μ) ≤ ε) (h' : (∫ x, |g x - u x| ∂μ) ≤ ε) :
    (∫ x, |f x - g x| ∂μ) ≤ 2*ε := by
  have fi := Comparison.integrable_unit μ hf hf'
  have gi := Comparison.integrable_unit μ hg hg'
  have ui := Comparison.integrable_unit μ hu hu'
  have h₀ := (fi.sub ui).abs
  have h₁ := (gi.sub ui).abs
  rw [two_mul]
  refine (integral_mono (fi.sub gi).abs (h₀.add h₁) ?_).trans ?_
  · intro x
    change |f x - g x| ≤ |f x - u x| + |g x - u x|
    rw [abs_sub_comm (g x)]
    exact abs_sub_le ..
  exact (integral_add h₀ h₁).le.trans (add_le_add h h')

include R in
theorem fine_increments (r : Wilson.Rectangle) :
    ∀ᶠ k : ℕ in atTop, ∃ i, i ≤ k ∧ level N i ≤ level N k/48 ∧
      ∀ n ≥ k, ∀ s ≤ 2^(n-i),
        (∫ U, increment p.model r T n s U ∂((p.model.lattice T).laws n).μ) ≤
          2*modulus 1 (level N k) := by
  filter_upwards [choose_scales N R.S.k R.S.steps 1 0 le_rfl,
    (level_top N).eventually (R.fine_offsets [r])] with k hk he
  obtain ⟨i,j,hi,hj,hs⟩ := hk
  refine ⟨i,hi.le,hs.fine,?_⟩
  intro n hn s hstep
  have h := he n i j (hi.le.trans hn) hj hs
  let := ((p.model.lattice T).laws n).prob
  let L := (p.model.lattice T).family [r]
  have hx := through_common ((p.model.lattice T).laws n).μ
    (observed_measurable p.model T [r] n 0) (observed_measurable p.model T [r] n s)
    ((L.measurable i).comp (Binary.measurable_endpoint N T n i))
    (observed_unit p.model T [r] n 0) (observed_unit p.model T [r] n s)
    (fun _ => L.unit i _) (h 0 (Nat.zero_le _)) (h s hstep)
  simp only [observed,Nat.cast_zero] at hx
  exact hx

end KS.PhysicalParameters.Trajectory
