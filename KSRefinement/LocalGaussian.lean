import KSRefinement.LocalRule

/-!
# Physical coefficients as inputs to a nonlinear rule

The logarithmic ratio can be restarted at any dyadic level. A bound
relative to the shortest of the three ratios gives a difference bound
for any two of them. This makes the quadratic array and the diagonal
transport available as ordinary, uniformly controlled factors.
-/

noncomputable section
namespace KS.Block
open Rooted Iteration
open Cover (Component)

theorem Local.sequence {E : Type} [NormedAddCommGroup E] (S : Schedule) (d : Degree 5)
    (u : ℕ → E) (hu : ∃ A, 0 ≤ A ∧ ∀ r, ‖u r‖ ≤ A)
    (hd : ∃ K, 0 ≤ K ∧ ∀ j n, ‖u (S.k*n) - u (j+S.k*n)‖ ≤ K * (rate S.s)^n) :
    Local S (d := d) (fun r _ => u r) := by
  constructor
  · obtain ⟨A,ha,h⟩ := hu
    exact ⟨A,0,ha,fun j _ _ _ _ => by rw [pow_zero,mul_one]; exact h j⟩
  obtain ⟨K,hk,h⟩ := hd
  refine fun _ _ => ⟨K+K,add_nonneg hk hk,fun i j n _ _ δ hδ _ _ _ => ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (u (S.k*n)) _).trans ?_
  rw [norm_sub_rev _ (u (S.k*n)),add_mul]
  exact add_le_add ((h i n).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ) hk))
    ((h j n).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ) hk))

namespace Schedule
variable (S : Schedule)

theorem restart_ratio (a : Endpoint) (n : ℕ) :
    S.G.ratio (finer (S.stage a n)) 0 = S.G.ratio a n := by
  rw [S.ratio,S.ratio]
  simp only [stage,logRatio_finer,mul_zero,add_zero]

def quadratic (r : ℕ) : Coeff Component 2 :=
  SlabTime.coefficient S.short (by positivity : 0 < 2^r) S.positive S.G.decay

theorem quadratic_change (i n : ℕ) :
    S.quadratic (i+S.k*n) = SlabTime.coefficient S.short
      (by have := S.G.scale; change 0 < S.s at this; positivity : 0 < 2^i * S.s^n)
      S.positive S.G.decay := by
  ext x
  simp only [quadratic,SlabTime.coefficient_apply,s,pow_add,pow_mul]

theorem quadratic_rule (d : Degree 5) :
    Local S (d := d) (fun r _ => S.quadratic r) := by
  apply Local.sequence
  · exact ⟨_,SlabTime.cost_nonneg (SlabTime.densityCost_pos S.short.1).le _,
      fun _ => SlabTime.coefficient_bound S.short _ S.positive S.G.decay⟩
  refine ⟨_,SlabTime.cost_nonneg (SlabTime.compareCost_nonneg S.short.1 (1/8))
    (SlabTime.exponent S.c * (1-4*(1/8))-S.μ),?_⟩
  intro j n
  have h0 := S.quadratic_change 0 n
  rw [zero_add] at h0
  rw [h0,S.quadratic_change j n]
  have he : S.μ < SlabTime.exponent S.c * (1-4*(1/8)) := by linarith only [S.reserve]
  exact SlabTime.coefficient_comparison S.short S.G.scale (by norm_num : (0:ℝ) < 1/8)
    (by norm_num) S.positive S.G.decay he n 0 j

def transport (e : Degree 5) (r : ℕ) : Space Component e →L[ℝ] Space Component e :=
  S.G.H.diagonal e (finer r) 0

theorem transport_at (a : Endpoint) (n : ℕ) (e : Degree 5) (v : Space Component e) :
    S.transport e (S.stage a n) v = S.G.H.D e a n v :=
  S.G.equal_D (S.restart_ratio a n) e v

theorem transport_rule (d e : Degree 5) :
    Local S (d := d) (fun r _ => S.transport e r) := by
  apply Local.sequence
  · obtain ⟨C,hc,h⟩ := S.G.diagonal_products e
    have hp : 0 ≤ ((S.G.s:ℝ)^((0+1:ℕ)-0))^e.exponent :=
      Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _
    refine ⟨_,mul_nonneg hc hp,fun r => ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hc hp) fun v => ?_⟩
    have hh := h (finer r) 0 (0+1) (Nat.zero_le _) v
    rw [evolution_succ _ le_rfl,evolution_self] at hh
    exact hh
  obtain ⟨K,hk,h⟩ := S.G.diagonal_change e
  refine ⟨K,hk,fun j n => ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hk (S.nonneg n))
    fun v => ?_⟩
  have h₀ : S.stage ((0,j),false) n = S.k*n := by simp [stage,logRatio]
  have h₁ : S.stage ((0,j),true) n = j+S.k*n := by simp [stage,logRatio]
  rw [ContinuousLinearMap.sub_apply,← h₁,← h₀,S.transport_at,S.transport_at]
  exact h (0,j) n v

end Schedule
end KS.Block
