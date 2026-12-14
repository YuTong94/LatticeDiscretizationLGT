import KSRefinement.DyadicPoint

/-!
# The fourth-root comparison for point inputs on the infinite cover

The estimates are uniform in both sites. The exponential localization
of the two entries is available independently from (G3).
-/

noncomputable section
namespace KS.Dyadic
open Fiber Strip Finset Real Cover Brillouin

variable {N : ℕ} {θ : Momentum} {c : ℝ} {F G : Point → ℂ}

theorem coeff_error (hN : 0 < N) (hf : Regular (width c) F) (hg : Regular (width c) G)
    (h : ∀ (θ : Momentum), (∀ i, |θ i| ≤ π) →
      quarter N * ‖F (center θ) - G (center θ)‖ ≤ pointCost c) (k : Site) :
    quarter N * ‖coeff F k - coeff G k‖ ≤ pointCost c := by
  rw [← coeff_sub hf hg,Brillouin.coeff,mul_comm,← le_div_iff₀ (quarter_pos hN)]
  apply avg_norm
  intro θ
  obtain ⟨η,n,hη,hk⟩ := real_box θ
  rw [norm_mul,character_norm,one_mul,hk,hf.periodic,hg.periodic,
    le_div_iff₀ (quarter_pos hN),mul_comm]
  exact h η hη

theorem physical_error (hc : 0 < c) (hN : 0 < N) (x : Site) (i : Dir) (b : Edge) :
    quarter N * |Slab.physical N c (x,i) b -
      Slab.physical (2*N) c ((2:ℕ) • x,i) b| ≤ pointCost c := by
  have h2 := Nat.mul_pos (by decide : 0 < 2) hN
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Slab.physical_eq hN,
    Slab.physical_eq h2]
  apply coeff_error hN (reconstruct_regular hc hN _ _ _) (reconstruct_regular hc h2 _ _ _)
  intro θ hθ
  simpa only [axis_norm,mul_one] using field_error hc hN hθ x i (axis b.2)

theorem increment_error (hc : 0 < c) (hN : 0 < N) (x : Site) (i j : Dir) (b : Edge) :
    quarter N * |Slab.increment N c (x,i) j b -
      Slab.increment (2*N) c ((2:ℕ) • x,i) j b| ≤ pointCost c := by
  have h2 := Nat.mul_pos (by decide : 0 < 2) hN
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Slab.increment_eq hc hN,
    Slab.increment_eq hc h2]
  apply coeff_error hN (slope_regular hc hN _ _ _ _) (slope_regular hc h2 _ _ _ _)
  intro θ hθ
  simpa only [axis_norm,mul_one] using slope_error hc hN hθ x i j (axis b.2)

end KS.Dyadic
