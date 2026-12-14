import KSRefinement.TrialHamiltonian

/-!
# A uniform partition-function lower bound at fixed aspect ratio

For each fixed L, G and τ use the same integer k in the polynomial
of order k N. The cost per degree of freedom is logarithmic in N.
-/

noncomputable section
namespace KS.Micro
open Hamiltonian Wilson Energy Real Hamiltonian.Poly

variable {N T k : ℕ} [NeZero N] [NeZero T] {G L τ : ℝ}

def sizeFee (k : ℕ) : ℝ := (1 + 2*(k:ℝ))^4 + (12:ℕ)

theorem degree_fee (k N : ℕ) [NeZero N] :
    (1+(((k*N)*edges N:ℕ):ℝ))^degrees N ≤ exp (fee (sizeFee k) N) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (NeZero.pos N : 1 ≤ N)
  have hd : degrees N = 4*edges N := by
    simp [degrees,Index,edges,mul_comm]
  rw [hd,pow_mul]
  refine le_trans ?_ (poly_fee N (A := (1+2*(k:ℝ))^4) (by positivity) 12)
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [show 12 = 3*4 by rfl,pow_mul,← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [edges_card]
  push_cast
  linarith only [one_le_pow₀ (n := 3) hN]

theorem norm_floor (k N : ℕ) [NeZero N] :
    exp (-fee (sizeFee k) N) ≤ ‖liftC N (trial N (k*N))‖^2 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact (trial_norm N (k*N)).trans
    (mul_le_mul_of_nonneg_left (degree_fee k N) (sq_nonneg _))

theorem compensation (hg : 0 < G) (hl : 0 < L) (hk : 32/(G*L) ≤ (k:ℝ))
    (N : ℕ) [NeZero N] :
    4/(G*(L/N)^2)*16 ≤ G*((k*N:ℕ):ℝ)^2/16 := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [Nat.cast_mul]
  calc
    _ = G*(32/(G*L)*(N:ℝ))^2/16 := by field_simp; ring
    _ ≤ _ := by gcongr

theorem exponent_fee (hg : 0 < G) (ht : 0 < τ) (k N T : ℕ) [NeZero N] [NeZero T] :
    -(T * fee (τ*3*G*k/16 + sizeFee k) N) ≤
      -(τ/N*T)*(3*G*(↑(k*N):ℝ)/16 * edges N) + -fee (sizeFee k) N := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hT : (1:ℝ) ≤ T := by exact_mod_cast (NeZero.pos T : 1 ≤ T)
  have he : τ/N*T*(3*G*(↑(k*N):ℝ)/16 * edges N) = T*(τ*3*G*k/16 * edges N) := by
    rw [Nat.cast_mul]
    field_simp
    ring
  have h₁ : τ*3*G*k/16 * edges N ≤ fee (τ*3*G*k/16) N :=
    le_mul_of_one_le_right (by positivity) (log_floor N)
  have h₂ := le_mul_of_one_le_left (fee_nonneg (D := sizeFee k)
    (by unfold sizeFee; positivity) N) hT
  rw [fee_add,neg_mul,he]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hT)]

theorem partition_bound (hg : 0 < G) (hl : 0 < L) (ht : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N T : ℕ) [NeZero N] [NeZero T] (K : Heat N G (L/N)),
      exp (-(T * fee D N)) ≤ (slabPartition T (K.kernel (τ/N))).toReal := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 2 (32/(G*L)))
  have hk₂ : 2 ≤ k := by exact_mod_cast ((le_max_left _ _).trans hk.le : (2:ℝ) ≤ k)
  have hk₁ : 32/(G*L) ≤ (k:ℝ) := (le_max_right _ _).trans hk.le
  refine ⟨τ*3*G*k/16 + sizeFee k,by unfold sizeFee; positivity,fun N T _ _ K => ?_⟩
  obtain ⟨B⟩ := family N hg (L/N)
  obtain ⟨g,hg₁,hg₂⟩ := trial_graph (N := N) hg
    (hk₂.trans (Nat.le_mul_of_pos_right _ (NeZero.pos N))) (compensation hg hl hk₁ N)
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hT : (0:ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have h := B.partition_subsolution T (mul_pos (div_pos ht hn) hT) hg₁ hg₂
    (trial_nonneg _) (trial_le _) (trial_real _)
  rw [mul_div_cancel_right₀ _ hT.ne'] at h
  rw [K.unique B.heat hg (div_pos ht hn)]
  refine le_trans ?_ h
  have h₁ := exp_le_exp.mpr (exponent_fee hg ht k N T)
  rw [exp_add] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (norm_floor _ _) (exp_pos _).le)

end KS.Micro
