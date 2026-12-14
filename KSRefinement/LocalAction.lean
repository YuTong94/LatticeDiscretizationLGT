import KSRefinement.RootTaylor
import KSRefinement.SeedComparison

/-!
# From the rooted Taylor segments to an extensive action estimate

Each energy is decomposed over the actual periodic vertices. A separate
constant at every root and loop order is discarded only after summation.
All comparisons below use the full coefficient arrays on the cover.
-/
noncomputable section
namespace KS.Trial
open Finset Block Axial Segment Real
open Cover (Site)

def seriesValue (t : ℝ) (F : ℕ → ℝ) := ∑ ℓ ∈ range 6, loopFactor t ℓ * F ℓ

variable {μ t D B : ℝ} {v : Jets}

theorem root_remainder (hm : 0 < μ) (ht : 0 < t) (hu : t ≤ 1) (hd : 0 ≤ D)
    (hb : 0 ≤ B) (hv : JetBound v B) {U : Links} {z : Site} {F a : ℕ → ℝ}
    (h : ∀ ℓ ∈ range 6, Nonempty (Segment μ t D U v z ℓ (F ℓ) (a ℓ))) :
    |seriesValue t F - seriesValue t a - root μ t U v z| ≤ 6 * loopCost D B * t^5 := by
  rw [root_by_loop,seriesValue,seriesValue,← sum_sub_distrib,← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => loopCost D B * t^5) fun ℓ hℓ => ?_).trans_eq ?_)
  · obtain ⟨s⟩ := h ℓ hℓ
    simpa only [← mul_sub] using s.error hm ht hu hd hb hv (Nat.le_of_lt_succ (mem_range.mp hℓ))
  · rw [sum_const,card_range,nsmul_eq_mul]
    push_cast
    ring

variable {n m : ℕ} [NeZero n] [NeZero m]

def Localized (μ t D : ℝ) (v : Jets) (U : SpaceTime n m)
    (E : ℕ → ℝ) (a : Grid.Point n m → ℕ → ℝ) : Prop :=
  ∃ F : Grid.Point n m → ℕ → ℝ,
    (∀ ℓ ∈ range 6, E ℓ = ∑ z, F z ℓ) ∧
    (∀ z ℓ, ℓ ∈ range 6 →
      Nonempty (Segment μ t D (Grid.lift U) v (Grid.site z) ℓ (F z ℓ) (a z ℓ)))

def volume (n m : ℕ) := (m:ℝ)*n*n

theorem Localized.action_error {E : ℕ → ℝ} {U : SpaceTime n m}
    {a : Grid.Point n m → ℕ → ℝ} (h : Localized μ t D v U E a)
    (hm : 0 < μ) (ht : 0 < t) (hu : t ≤ 1) (hd : 0 ≤ D) (hb : 0 ≤ B) (hv : JetBound v B) :
    |seriesValue t E - ∑ z, seriesValue t (a z) - action μ t U v| ≤
      volume n m * (6 * loopCost D B * t^5) := by
  obtain ⟨F,hE,hf⟩ := h
  have hr : seriesValue t E = ∑ z, seriesValue t (F z) := by
    unfold seriesValue
    rw [sum_comm (s := univ)]
    exact sum_congr rfl fun ℓ hℓ => by rw [hE ℓ hℓ,mul_sum]
  rw [hr,action,← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun z _ => root_remainder hm ht hu hd hb hv (hf z)).trans_eq ?_)
  rw [sum_const,card_univ,Grid.count,nsmul_eq_mul,volume,Nat.cast_mul,Nat.cast_mul]

def fee (N T : ℕ) (ρ C : ℝ) := 2 * ((T:ℝ)/N*C*ρ^5)

theorem fee_nonneg (N T : ℕ) {ρ C : ℝ} (hr : 0 < ρ) (hc : 0 ≤ C) :
    0 ≤ fee N T ρ C := by unfold fee; positivity

theorem volume_fee (N T i : ℕ) [NeZero N] (ρ C : ℝ) :
    volume (N*2^i) (T*2^i) * (C * (ρ / exp (level N i))^5) =
      Tile.residual N i (fee N T ρ C) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [volume,fee,Tile.residual_eq,mesh]
  push_cast
  field_simp
  ring

end KS.Trial
