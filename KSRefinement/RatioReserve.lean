import KSRefinement.WeightOrbit

/-!
# Reserving a strict margin in the comparison exponent

The dyadic Gaussian comparison is valid at every exponent p strictly
between zero and one quarter if the spatial weight fits in the remaining
strip. Both the principal array and the diagonal operators have this
stronger estimate. The weight can always be reduced once to start the
degree induction.
-/
noncomputable section
namespace KS.Block
open Iteration Rooted Real Finset Axial
open Cover (Component)
open scoped Classical
variable {S : Schedule} {p q ν : ℝ} {d : Degree 5} {E : Type} [NormedAddCommGroup E]
  {f g : ℕ → E} {X : ℕ → Jets}

structure Schedule.Allows (S : Schedule) (p : ℝ) : Prop where
  pos : 0 < p
  small : p < 1/4
  room : S.μ < SlabTime.exponent S.c * (1-4*p)

def MeshRate (S : Schedule) (p : ℝ) (f : ℕ → E) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ i j n,
    ‖f (i+S.k*n) - f (j+S.k*n)‖ ≤ K * ((S.s:ℝ)^(-p))^n

theorem Schedule.large (S : Schedule) : 1 < (S.s:ℝ) := by exact_mod_cast S.grouping

theorem MeshRate.weaken (h : MeshRate S p f) (hq : q ≤ p) : MeshRate S q f := by
  obtain ⟨K,hk,h⟩ := h
  refine ⟨K,hk,fun i j n => (h i j n).trans (mul_le_mul_of_nonneg_left ?_ hk)⟩
  exact pow_le_pow_left₀ (by positivity) (rpow_le_rpow_of_exponent_le S.large.le (neg_le_neg hq)) _

theorem MeshRate.bound (h : MeshRate S p f) (hp : 1/8 ≤ p) : RatioBound S f := by
  obtain ⟨K,hk,h'⟩ := h
  refine ⟨⟨K+‖f 0‖,by positivity,fun i => ?_⟩,MeshRate.weaken ⟨K,hk,h'⟩ hp⟩
  exact (show ‖f i‖ ≤ ‖f i - f 0‖ + ‖f 0‖ by simpa using norm_add_le (f i - f 0) (f 0)).trans
    (add_le_add (show ‖f i - f 0‖ ≤ K by simpa using h' i 0 0) le_rfl)

theorem Schedule.Allows.lower (h : S.Allows p) (hq : 0 < q) (hl : q ≤ p) : S.Allows q := by
  refine ⟨hq,hl.trans_lt h.small,h.room.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith only [hl]) (SlabTime.exponent_pos S.short.1).le

theorem Schedule.Allows.change (h : S.Allows p) (hp : 0 < ν) (hl : ν ≤ S.μ) :
    (S.withWeight hp hl).Allows p := ⟨h.pos,h.small,hl.trans_lt h.room⟩

theorem Schedule.make_room (S : Schedule) (hp : 0 < p) (hu : p < 1/4) :
    ∃ ν : ℝ, ∃ hv : 0 < ν, ∃ hl : ν ≤ S.μ, (S.withWeight hv hl).Allows p := by
  have hx : 0 < SlabTime.exponent S.c * (1-4*p) :=
    mul_pos (SlabTime.exponent_pos S.short.1) (by linarith only [hu])
  exact ⟨_,lt_min S.positive (half_pos hx),min_le_left ..,hp,hu,
    (min_le_right ..).trans_lt (half_lt_self hx)⟩

theorem Schedule.Allows.quadratic_rate (h : S.Allows p) : MeshRate S p S.quadratic := by
  refine ⟨_,SlabTime.cost_nonneg (SlabTime.compareCost_nonneg S.short.1 p)
    (SlabTime.exponent S.c * (1-4*p)-S.μ),fun i j n => ?_⟩
  rw [S.quadratic_change i n,S.quadratic_change j n]
  exact SlabTime.coefficient_comparison S.short S.G.scale h.pos h.small S.positive
    S.G.decay h.room n i j

theorem Schedule.Allows.spatial (h : S.Allows p) :
    S.μ < Slab.decayRate S.c * (1-4*p) :=
  h.room.trans_le (mul_le_mul_of_nonneg_right (min_le_right ..)
    (by linarith only [h.small]))

open Cover in
set_option maxHeartbeats 700000 in
theorem Schedule.Allows.lift_rate (h : S.Allows p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a b : Endpoint) (n : ℕ) (c : Child S.s),
      LiftBound Cover.radius S.μ ((S.s:ℝ)^(0+1:ℕ)) (K * ((S.s:ℝ)^(-p))^n)
        (S.G.H.lift a n 0 (fun _ => c) - S.G.H.lift b n 0 (fun _ => c)) := by
  let α := Slab.decayRate S.c * (1-4*p)
  have hc := Block.compareCost_nonneg S.short.1 p
  refine ⟨treeConstant α S.μ * Block.compareCost S.c p,
    mul_nonneg (GaussianLifts.constant_nonneg _ _) hc,fun a b n c => ?_⟩
  have hd : Differences α (Block.compareCost S.c p * ((S.s:ℝ)^(-p))^n) (S.s^(0+1))
      (angles (2^logRatio a * S.s^n) (S.s^(0+1)) S.c -
       angles (2^logRatio b * S.s^n) (S.s^(0+1)) S.c) := by
    rw [Nat.zero_add,pow_one]
    exact differences_comparison S.short.1 S.G.scale S.grouping
      h.pos h.small n (logRatio a) (logRatio b)
  have he := tree_bound (GaussianLifts.scale S.grouping 0) (hd.move (box 1 (fun _ => c)))
    (by positivity) S.positive h.spatial
  rw [← mul_assoc,Nat.cast_pow] at he
  let P (a : Endpoint) := move (box 1 (fun _ => c)) (angles (2^logRatio a * S.s^n) (S.s^(0+1)) S.c)
  have hh : LiftBound edgeRadius S.μ ((S.s:ℝ)^(0+1:ℕ))
      (treeConstant α S.μ * Block.compareCost S.c p * ((S.s:ℝ)^(-p))^n) (rooted (P a - P b)) := he
  rw [GaussianLifts.rooted_sub] at hh
  have hx (a : Endpoint) : S.G.H.lift a n 0 (fun _ => c) = independent (color (rooted (P a))) := rfl
  rw [hx,hx,independent_sub,← color_sub]
  exact independent_bound (color_bound hh)

end KS.Block
