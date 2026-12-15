import KSRefinement.LogBoxScale

/-!
# Exponential localization on the physical support

Select a logarithmic box large enough for both the coefficient tail
and the comparison between backgrounds. The same choice tends to
zero in link angle size, uniformly in the time period and the ratio.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Grid Decay Filter Topology Trial Block Cube Box Real
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {N T M P k m l : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {U : SpaceTime N T} {V X : Angles} {z : Point N T} {y : Point M P}
  {R s δ : ℝ} {Q : ShellChart A k} {Y : Q.Assignment}

namespace CoverControl
variable (H : CoverControl Y) {ρ c : ℝ}

def factor := 6 / min S.μ H.cost.rate

theorem factor_pos : 0 < H.factor := div_pos (by norm_num) (lt_min S.positive H.cost.pos)

theorem factor_left : 6 ≤ S.μ * H.factor := by
  rw [factor,← mul_div_assoc,le_div_iff₀ (lt_min S.positive H.cost.pos),mul_comm S.μ]
  exact mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)

theorem factor_right : 6 ≤ H.cost.rate * H.factor := by
  rw [factor,← mul_div_assoc,le_div_iff₀ (lt_min S.positive H.cost.pos),mul_comm H.cost.rate]
  exact mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num)

def linkConstant (ρ c : ℝ) := coordCost * (2*H.factor*shellScale ρ c)

theorem linkConstant_nonneg (hr : 0 < ρ) (hc : 0 < c) : 0 ≤ H.linkConstant ρ c :=
  mul_nonneg coordCost_nonneg (mul_nonneg (mul_nonneg zero_le_two H.factor_pos.le)
    (shellScale_pos hr hc).le)

theorem cutoff_bounds (N : ℕ) [NeZero N] (hr : 0 < ρ) (hc : 0 < c) (hs : 0 < s) :
    ∀ᶠ j in atTop,
      let t := localCoupling N ρ j
      let R := logBox H.factor t
      chordScale N j c ≤ H.radius ∧
      2*R*chordScale N j c < Chart.width/4 ∧
      H.linkConstant ρ c * Trial.displacement t ≤ min s (H.radius/12) ∧
      ∀ T, ∀ [NeZero T], Box.Fits (N*2^j) (T*2^j) (R+1) := by
  have h₁ : Tendsto (fun j => 2*H.factor*shellScale ρ c *
      Trial.displacement (localCoupling N ρ j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (displacement_zero N hr).const_mul (2*H.factor*shellScale ρ c)
  have h₂ : Tendsto (fun j => H.linkConstant ρ c *
      Trial.displacement (localCoupling N ρ j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (displacement_zero N hr).const_mul (H.linkConstant ρ c)
  filter_upwards [(chordScale_zero N c).eventually (ge_mem_nhds H.small),
    h₁.eventually (gt_mem_nhds (div_pos Chart.width_pos (by norm_num : (0:ℝ) < 4))),
    h₂.eventually (ge_mem_nhds (lt_min hs (div_pos H.small (by norm_num : (0:ℝ) < 12)))),
    logBox_fits N hr H.factor_pos] with j hj h₃ h₄ h₅
  exact ⟨hj,(logBox_chord N hr hc H.factor_pos.le j).trans_lt h₃,h₄,h₅⟩

theorem physical_ray (N : ℕ) [NeZero N] (hr : 0 < ρ) (hc : 0 < c) (hs : 0 < s) :
    ∃ n : ℕ, ∀ j ≥ n, ∀ T, ∀ [NeZero T], ∀ m, ColorInvariant S.μ (A.atRatio m) →
    ∀ U ∈ support (N*2^j) (T*2^j) (width N j c), ∀ z, ∀ l ∈ Finset.range 6,
      let t := localCoupling N ρ j
      let R := logBox H.factor t
      let V := treeInput R (site z) (lift U)
      6*|log t| ≤ S.μ*R ∧ 6*|log t| ≤ H.cost.rate*R ∧
      Small (H.linkConstant ρ c * Trial.displacement t) V ∧
      H.linkConstant ρ c * Trial.displacement t ≤ min s (H.radius/12) ∧
      |Y.outputRoot m U z l - Y.coverRay m l V 1| ≤
        H.cost.size * exp (-H.cost.rate*R) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (H.cutoff_bounds N hr hc hs)
  refine ⟨n,?_⟩
  intro j hj T _ m hm U hu z l hl
  let t := localCoupling N ρ j
  let R := logBox H.factor t
  have hp := chordScale_pos N j hc
  have hδ := Cube.belongs hp (chordScale_sq N j hc).le hu
  have hR : 0 < R := logBox_pos H.factor_pos t
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hn j hj
  have hv : Small (H.linkConstant ρ c * Trial.displacement t) (treeInput R (site z) (lift U)) := by
    intro e
    refine (tree_small hδ hp.le hR.le (site z) e).trans ?_
    rw [linkConstant,mul_assoc coordCost]
    exact mul_le_mul_of_nonneg_left (logBox_chord N hr hc H.factor_pos.le j) coordCost_nonneg
  exact ⟨logBox_lower H.factor_left S.positive.le H.factor_pos.le t,
    logBox_lower H.factor_right H.cost.pos.le H.factor_pos.le t,hv,h₃,
    H.tree_compare hm hδ hp.le h₁ hR.le (h₄ T) h₂
      (fun e => (hv e).trans (h₃.trans (min_le_right ..))) hl⟩

end CoverControl
end KS.Tile.ShellChart
