import KSRefinement.RatioSolution

/-!
# Combining the spatial decay and the two-cutoff rate

An estimate with subexponential volume cost on cubic periods passes
to the limit with arbitrarily small loss of comparison exponent. A
second interpolation retains exponential decay of the tuple entries
at a positive spatial rate uniform over both cutoff indices.
-/
noncomputable section
namespace KS.Smooth
open Real Decay
variable {u : ℕ → ℝ} {p q C D : ℝ}

theorem Subexponential.dilated (h : Subexponential u) (b : ℕ) (hb : 0 < b)
    (hq : q < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, u (b*n) * exp (-p*n) ≤ C * exp (-q*n) := by
  let δ := (p-q)/b
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hd : 0 < δ := div_pos (sub_pos.mpr hq) hb'
  have hn (i : ℕ) : 0 ≤ u i * exp (-δ*i) := mul_nonneg (h.nonneg _) (exp_pos _).le
  refine ⟨∑' i, u i * exp (-δ*i),tsum_nonneg hn,fun n => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((h.summable δ hd).le_tsum (b*n) (fun i _ => hn i))
    (exp_pos _).le)
  rw [mul_assoc,← exp_add,Nat.cast_mul]
  have he : -δ * ((b:ℝ)*n) + -q*n = -p*n := by
    unfold δ
    field_simp
    ring
  rw [he]

theorem Subexponential.choose_period (h : Subexponential u) (a : KernelCost)
    (hq : 0 < q) (hl : q < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : ℝ),
      (∀ i : ℕ, x ≤ a.size * exp (-a.rate*i) + u i * exp (-p*n)) →
      x ≤ C * exp (-q*n) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (q/a.rate)
  have hb' : 0 < (b:ℝ) := (div_pos hq a.pos).trans hb
  have hb'' : q ≤ a.rate * b := (div_lt_iff₀' a.pos).mp hb |>.le
  obtain ⟨C,hc,hC⟩ := h.dilated b (by exact_mod_cast hb') hl
  refine ⟨_,add_nonneg a.nonneg hc,fun n x hx => ?_⟩
  rw [add_mul]
  refine (hx (b*n)).trans (add_le_add (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) a.nonneg) (hC n))
  rw [Nat.cast_mul,← mul_assoc,neg_mul a.rate]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hb'') (Nat.cast_nonneg _)

theorem two_rates (a : KernelCost) (hD : 0 ≤ D) (hq : 0 < q) (hl : q < p) :
    ∃ b : KernelCost, ∀ (r n : ℝ), 0 ≤ r → 0 ≤ n → ∀ x : ℝ,
      x ≤ a.size * exp (-a.rate*r) → x ≤ D * exp (-p*n) →
      x ≤ b.size * exp (-q*n) * exp (-b.rate*r) := by
  have hp := hq.trans hl
  let t := q/p
  have ht : 0 < t := div_pos hq hp
  have hu : t < 1 := (div_lt_one hp).mpr hl
  have he : t*p = q := div_mul_cancel₀ _ hp.ne'
  refine ⟨⟨(1-t)*a.rate,a.size+D,mul_pos (sub_pos.mpr hu) a.pos,add_nonneg a.nonneg hD⟩,?_⟩
  intro r n _ _ x hx hy
  change _ ≤ (a.size+D) * exp (-q*n) * exp (-((1-t)*a.rate)*r)
  rw [mul_assoc,← exp_add]
  by_cases hc : a.rate*r ≤ p*n
  · refine hy.trans (mul_le_mul (le_add_of_nonneg_left a.nonneg) (exp_le_exp.mpr ?_)
      (exp_pos _).le (add_nonneg a.nonneg hD))
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hu.le)]
  refine hx.trans (mul_le_mul (le_add_of_nonneg_right hD) (exp_le_exp.mpr ?_)
    (exp_pos _).le (add_nonneg a.nonneg hD))
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left (not_le.mp hc).le ht.le]

end KS.Smooth

namespace KS.Block
open Iteration Rooted Real Finset Axial
open Cover (Component)
open scoped Classical
variable {S : Schedule} {p q ν : ℝ} {d : Degree 5} {E : Type} [NormedAddCommGroup E]
  {f g : ℕ → E} {X : ℕ → Jets}

def Schedule.logRate (S : Schedule) (p : ℝ) := p * log S.s

theorem Schedule.logRate_pos (S : Schedule) (hp : 0 < p) : 0 < S.logRate p :=
  mul_pos hp (log_pos S.large)

theorem Schedule.logRate_lt (S : Schedule) (h : q < p) : S.logRate q < S.logRate p :=
  mul_lt_mul_of_pos_right h (log_pos S.large)

theorem Schedule.logRate_exp (S : Schedule) (p : ℝ) (n : ℕ) :
    exp (-S.logRate p*n) = ((S.s:ℝ)^(-p))^n := by
  rw [rpow_def_of_pos (zero_lt_one.trans S.large),← exp_natCast_mul]
  unfold logRate
  ring_nf

end KS.Block
