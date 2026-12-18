import KSRefinement.LiftBound

/-!
# Bounded tensor substitution in the original exponential norm

Represent a rooted Taylor tensor by the array of its coefficients times
the weight in (3). The matrix below removes the old weight and applies
the new one. All intermediate weights cancel upon composition.
-/

noncomputable section
namespace KS.Rooted
open Finset Real

variable {L : Type} {k : ℕ} {μ n : ℝ} {r : L → ℕ}

abbrev Coeff (L : Type) (k : ℕ) := Array₁ (Fin k → L)

def matrix (μ : ℝ) (r : L → ℕ) (P : Fin k → L → L → ℝ)
    (x y : Fin k → L) : ℝ :=
  (weight μ (radius r) x)⁻¹ * (weight μ (radius r) y * ∏ i, P i (x i) (y i))

private def reserve (hμ : 0 < μ) (k : ℕ) :=
  (Compression.reserve (2*k) hμ (show (4:ℝ) < 8 by norm_num) 0).choose

private theorem reserve_pos (hμ : 0 < μ) (k : ℕ) : 0 < reserve hμ k :=
  (Compression.reserve (2*k) hμ (show (4:ℝ) < 8 by norm_num) 0).choose_spec.1

private theorem absorb (hμ : 0 < μ) (hn : 2 ≤ n) (D k : ℕ) :
    (1+(D:ℝ))^(2*k) * offset μ n D ≤ reserve hμ k * exp (μ*D) := by
  have h : μ * D / n ≤ 2 * μ * (2 * D / 8 + 0) := by
    exact (div_le_div_of_nonneg_left (mul_nonneg hμ.le (Nat.cast_nonneg _))
      zero_lt_two hn).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by positivity :
    0 ≤ (1+(D:ℝ))^(2*k))).trans ?_
  exact (Compression.reserve (2*k) hμ (show (4:ℝ) < 8 by norm_num) 0).choose_spec.2
    D (Nat.cast_nonneg _)

def prefactor (hμ : 0 < μ) (k : ℕ) : ℝ := k * reserve hμ k

theorem prefactor_nonneg (hμ : 0 < μ) (k : ℕ) : 0 ≤ prefactor hμ k :=
  mul_nonneg (Nat.cast_nonneg _) (reserve_pos hμ k).le

theorem LiftBound.enlarge {P : L → L → ℝ} {C : ℝ} (h : LiftBound r μ n C P)
    {i : L} {D : ℕ} (hd : r i ≤ D) :
    Leg μ r (P i) (C * loss n D) (offset μ n D) := by
  have hn : 0 < n := lt_of_lt_of_le zero_lt_two h.scale
  have hd' : (r i:ℝ) ≤ D := by exact_mod_cast hd
  have hl : C * loss n (r i) ≤ C * loss n D :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hd' 1) 2)
      (by positivity : 0 ≤ n ^ (-2:ℝ))) h.constant
  refine ⟨(h.leg i).plain.mono hl,(h.leg i).weighted.mono ?_⟩
  exact mul_le_mul (exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd' h.decay.le) hn.le)) hl (h.leg i).plain.pos (exp_pos _).le

variable {P : Fin k → L → L → ℝ} {C : Fin k → ℝ}

theorem row_tensor (hk : 0 < k) (hμ : 0 < μ) (hn : 2 ≤ n)
    (h : ∀ i, LiftBound r μ n (C i) (P i)) (x : Fin k → L) :
    Mass (fun y => |matrix μ r P x y|)
      (prefactor hμ k * (∏ i, C i) * (n^(-2:ℝ))^k) := by
  let D := radius r x
  have hw := weight_pos μ (radius r) x
  have hf := tensor_weighted hk (F := fun i => P i (x i)) (a := fun i => C i * loss n D)
    (B := offset μ n D) fun i => (h i).enlarge (le_radius r x i)
  have ha := hf.scale (inv_pos.mpr hw).le
  refine (ha.smaller (fun _ => abs_nonneg _) ?_).mono ?_
  · intro y
    simp only [matrix,abs_mul,abs_of_pos (inv_pos.mpr hw),abs_of_pos (weight_pos _ _ _),tensor]
    exact le_rfl
  have hp : 0 ≤ ∏ i, C i := prod_nonneg (fun i _ => (h i).constant)
  have hn' : 0 < n := zero_lt_two.trans_le hn
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    inv_mul_le_iff₀ hw]
  have he := mul_le_mul_of_nonneg_left (absorb hμ hn D k)
    (by positivity : 0 ≤ k * (∏ i, C i) * (n^(-2:ℝ))^k)
  unfold prefactor weight loss
  rw [mul_pow,← pow_mul]
  unfold D at *
  convert he using 1 <;> ring

def tensorRows (hk : 0 < k) (hμ : 0 < μ) (hn : 2 ≤ n)
    (h : ∀ i, LiftBound r μ n (C i) (P i)) : Rows (Fin k → L) (Fin k → L) where
  val := matrix μ r P
  bound := prefactor hμ k * (∏ i, C i) * (n^(-2:ℝ))^k
  pos := by
    have hp := prefactor_nonneg hμ k
    have hc : 0 ≤ ∏ i, C i := prod_nonneg (fun i _ => (h i).constant)
    have hn' := zero_lt_two.trans_le hn
    positivity
  mass := row_tensor hk hμ hn h

namespace LiftBound
variable {C₀ : ℝ} {P₀ : L → L → ℝ} (h : LiftBound r μ n C₀ P₀)

def rows (hk : 0 < k) : Rows (Fin k → L) (Fin k → L) :=
  tensorRows (P := fun _ => P₀) (C := fun _ => C₀) hk h.decay h.scale (fun _ => h)

theorem norm_le (hk : 0 < k) (x : Coeff L k) :
    ‖(h.rows hk).op x‖ ≤ prefactor h.decay k * C₀^k * (n^(-2:ℝ))^k * ‖x‖ := by
  have he : (h.rows hk).bound = prefactor h.decay k * C₀^k * (n^(-2:ℝ))^k := by
    simp only [rows,tensorRows,prod_const,card_univ,Fintype.card_fin]
  exact ((h.rows hk).op_bound x).trans_eq (by rw [he])

end LiftBound
end KS.Rooted
