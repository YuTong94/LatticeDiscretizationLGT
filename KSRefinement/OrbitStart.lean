import KSRefinement.OrbitSteps

/-!
# Preserving the physical initial comparison under a change of weight

The cutoff in a localized Taylor segment depends on the weight.
We finish the microscopic Taylor estimate before changing weights,
and transport just the resulting comparison of measures.
-/
noncomputable section
namespace KS
open Tile Trial Flat Block Grid Filter Transport Rooted
open scoped Classical
set_option synthInstance.maxSize 1024
variable {N T : ℕ} [NeZero N] [NeZero T]
  {S : Schedule} {F : Interaction S} {c b ρ B q K D : ℝ} {γ : List Wilson.Rectangle}
  {v w : Jets} {μ ν : ℝ}


theorem Trial.raw_same (h : ∀ e, SameTensor Cover.radius μ ν (v e) (w e))
    (hp : 0 < μ) (hq : 0 < ν) (N T : ℕ) [NeZero N] [NeZero T] (ρ : ℝ) (i : ℕ) (d : ℝ) :
    Trial.raw N T μ ρ i d v = Trial.raw N T ν ρ i d w := by
  have ha (U : States N T i) : logDensity μ ρ i U v = logDensity ν ρ i U w := by
    unfold logDensity action Trial.root
    simp_rw [fun e => (h e).density hp hq]
  unfold Trial.raw Trial.weight
  simp_rw [ha]

theorem Trial.jet_bound (v : Jets) : ∃ B, 0 ≤ B ∧ JetBound v B := by
  letI : Fintype (Iteration.Degree 5) := Fintype.ofFinite _
  have h (e) : 0 ≤ ‖v e‖ * Axial.amplitude^e.k :=
    mul_nonneg (norm_nonneg _) (pow_nonneg Axial.amplitude_pos.le _)
  exact ⟨∑ e, ‖v e‖ * Axial.amplitude^e.k,Finset.sum_nonneg (fun e _ => h e),
    fun e => Finset.single_le_sum (f := fun e => ‖v e‖ * Axial.amplitude^e.k)
      (fun e _ => h e) (Finset.mem_univ e)⟩

namespace Microscopic
variable {p : PhysicalParameters N}

/-- The actual periodic law at the initial scale is compared to a single
array of jets. Constants and the starting level may depend on the width. -/
def Start (p : PhysicalParameters N) (T : ℕ) [NeZero T] (μ : ℝ) (v : Jets) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
    Tile.initial p.model T n μ (p.G*p.L) (fun _ => v) c A

theorem Start.change (h : Start p T μ v)
    (he : ∀ e, SameTensor Cover.radius μ ν (v e) (w e))
    (hp : 0 < μ) (hq : 0 < ν) : Start p T ν w := by
  intro c hc
  obtain ⟨A,hA,ha⟩ := h c hc
  refine ⟨A,hA,?_⟩
  filter_upwards [ha] with n hn
  unfold Tile.initial at *
  rw [← raw_same he hp hq]
  exact hn

theorem Start.of_seed (hp : 0 < μ)
    (h : ∀ c : ℝ, 0 < c → ∃ C δ H : ℝ, 0 ≤ C ∧ 0 < δ ∧ 0 ≤ H ∧ ∀ᶠ n in atTop,
      Nonempty (SeedData p T n μ (fun _ => v) c C δ H)) :
    Start p T μ v := by
  intro c hc
  obtain ⟨C,δ,H,hC,hδ,hH,ha⟩ := h c hc
  obtain ⟨B,hB,hv⟩ := Trial.jet_bound v
  obtain ⟨m,hm⟩ := small_coupling N (p.G*p.L) zero_lt_one
  refine ⟨startCost p T C δ H B,startCost_nonneg p T hC hδ hH hB,?_⟩
  filter_upwards [ha,eventually_ge_atTop m] with n hn hn'
  exact hn.some.initial hp hC hδ hH hB hv (hm n hn')

end Microscopic

theorem Block.MatchedOrbit.rules {hf : F.Regular} (H : MatchedOrbit hf)
    {p : PhysicalParameters N} (hk : SufficientGroup S.c S.k) (hc : 0 < c)
    (hv : Microscopic.Start p T S.μ (F.atRatio 0)) :
    ∃ (i₀ : ℕ) (E : ℝ), 0 ≤ E ∧
      Rules p.model T S.k i₀ S.μ (p.G*p.L) F.atRatio c (preliminaryWidth (charts F hf) c) E := by
  obtain ⟨n,E,he⟩ := H.steps N T hk (mul_pos p.coupling_pos p.length_pos) hc
  obtain ⟨A,hA,ha⟩ := hv c hc
  obtain ⟨C,_,hb⟩ := hv _ (hc.trans_le (preliminaryWidth_ge (charts F hf) hc))
  obtain ⟨m,hm⟩ := eventually_atTop.mp (ha.and hb)
  refine ⟨max m n,max (max A C) E,hA.trans ((le_max_left ..).trans (le_max_left ..)),?_⟩
  constructor
  · intro i hi a h
    obtain ⟨ha,hb⟩ := hm i ((le_max_left ..).trans hi)
    rcases h with rfl|rfl
    · exact Ratio.weaken ha (residual_mono N i ((le_max_left ..).trans (le_max_left ..)))
    exact Ratio.weaken hb (residual_mono N i ((le_max_right ..).trans (le_max_left ..)))
  · intro i j hj hij hi
    exact Ratio.weaken (he j ((le_max_right ..).trans hj) i hij _ _ (.inl ⟨rfl,hi,rfl⟩))
      (residual_mono N i (le_max_right ..))
  intro j hj r
  exact Ratio.weaken (he j ((le_max_right ..).trans hj) _ (Nat.lt_add_of_pos_right S.steps)
    r _ (.inr ⟨rfl,rfl⟩)) (residual_mono N _ (le_max_right ..))

end KS
