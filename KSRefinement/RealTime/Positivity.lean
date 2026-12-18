import KSRefinement.RealTime.TwoPoint

/-!
# The positive two-point deficit

Pair opposite energy transfers before bounding the sum. Zero transfers
cancel even when two distinct indices have the same energy.
-/
noncomputable section
namespace KS.RealTime.Ensemble
open Real Set
variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (M : Ensemble α E)
  (a b : α) {u v : ℝ}

def paired (f : ℕ × ℕ → ℂ) (p : ℕ × ℕ) :=
  if 0 < M.jump p then f p + f p.swap else 0

theorem pair_sum_eq {f : ℕ × ℕ → ℂ} {c : ℂ} (hf : HasSum f c)
    (h₀ : ∀ p, M.jump p = 0 → f p = 0) : HasSum (M.paired f) c := by
  let e := Equiv.prodComm ℕ ℕ
  let g := {p | M.jump p < 0}.indicator f
  have hg : Summable g := hf.summable.indicator _
  have h := (hf.sub hg.hasSum).add (e.hasSum_iff.mpr hg.hasSum)
  rw [sub_add_cancel] at h
  apply h.congr_fun
  intro p
  change _ = f p - g p + g p.swap
  simp only [paired,g,Set.indicator_apply,Set.mem_ofPred_eq,jump_swap,neg_lt_zero]
  rcases lt_trichotomy (M.jump p) 0 with h|h|h
  · simp [h,not_lt.mpr h.le]
  · simp [h,h₀ p h]
  · simp [h,not_lt.mpr h.le]

theorem paired_difference {z w : ℂ} (hz : z.re ∈ Icc 0 M.β) (hw : w.re ∈ Icc 0 M.β) :
    HasSum (M.paired fun p => M.term a b z p - M.term a b w p)
      (M.twoPoint a b z - M.twoPoint a b w) := by
  apply M.pair_sum_eq ((M.term_sum a b hz).hasSum.sub (M.term_sum a b hw).hasSum)
  intro p hp
  simp [term,phase,hp]

def deficit (u : ℝ) := (M.twoPoint a a 0 - M.twoPoint a a u).re

def opening (u : ℝ) (p : ℕ × ℕ) :=
  if 0 < M.jump p then
    M.mass a p * (1 - exp (-u*M.jump p)) * (1 - exp (-(M.β-u)*M.jump p))
  else 0

private theorem opening_eq (u : ℝ) (p : ℕ × ℕ) :
    (M.opening a u p : ℂ) =
      M.paired (fun q => M.term a a 0 q - M.term a a u q) p := by
  unfold paired opening
  split
  · dsimp only
    rw [balance,balance,sub_zero,← Complex.ofReal_sub,← Complex.ofReal_zero,term_self,
      term_self,term_self,term_self,← Complex.ofReal_sub,← Complex.ofReal_sub,
      ← Complex.ofReal_add,Complex.ofReal_inj,neg_zero,zero_mul,exp_zero]
    have he : exp (-M.β*M.jump p) = exp (-u*M.jump p)*exp (-(M.β-u)*M.jump p) := by
      rw [← Real.exp_add]
      ring_nf
    rw [he]
    ring
  exact Complex.ofReal_zero

/-- Equation (7). The summand is zero unless the final energy is higher.
The complex difference itself is real and the series converges. -/
theorem spectral_deficit (hu : u ∈ Icc 0 M.β) :
    HasSum (M.opening a u) (M.deficit a u) ∧
      M.twoPoint a a 0 - M.twoPoint a a u = (M.deficit a u : ℂ) := by
  have h : HasSum (fun p => (M.opening a u p:ℂ)) (M.twoPoint a a 0 - M.twoPoint a a u) :=
    (M.paired_difference a a (by simpa using M.pos.le)
      (by exact_mod_cast hu)).congr_fun (M.opening_eq a u)
  have he := h.tsum_eq
  rw [← Complex.ofReal_tsum] at he
  unfold deficit
  rw [← he,Complex.ofReal_re]
  exact ⟨(Complex.summable_ofReal.mp h.summable).hasSum,rfl⟩

theorem opening_nonneg (hu : u ∈ Icc 0 M.β) (p : ℕ × ℕ) : 0 ≤ M.opening a u p := by
  unfold opening
  split
  · next hp =>
      have h (v : ℝ) (hv : 0 ≤ v) : 0 ≤ 1-exp (-v*M.jump p) :=
        sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hv) hp.le))
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (h _ hu.1)) (h _ (sub_nonneg.mpr hu.2))
  exact le_rfl

theorem deficit_nonneg (hu : u ∈ Icc 0 M.β) : 0 ≤ M.deficit a u :=
  (M.spectral_deficit a hu).1.tsum_eq ▸ tsum_nonneg (M.opening_nonneg a hu)

private theorem grow {t : ℝ} (ht : 0 ≤ t) (h : u ≤ v) (hv : v ≤ M.β/2) :
    (1-exp (-u*t))*(1-exp (-(M.β-u)*t)) ≤ (1-exp (-v*t))*(1-exp (-(M.β-v)*t)) := by
  have aux (s r : ℝ) : exp (-(M.β-s)*t) = exp (-r*t) * exp (-(M.β-s-r)*t) := by
    rw [← Real.exp_add]
    ring_nf
  rw [aux u v, aux v u,show M.β-v-u = M.β-u-v by ring]
  have h₁ := sub_nonneg.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) ht))
  have h₂ := sub_nonneg.mpr (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (show -(M.β-u-v) ≤ 0 by linarith) ht))
  linarith only [mul_nonneg h₁ h₂]

theorem deficit_mono : MonotoneOn (M.deficit a) (Icc 0 (M.β/2)) := by
  intro u hu v hv h
  have hb := M.pos
  have hs := (M.spectral_deficit a (u := u) ⟨hu.1,by linarith [hu.2]⟩).1
  have ht := (M.spectral_deficit a (u := v) ⟨hv.1,by linarith [hv.2]⟩).1
  rw [← hs.tsum_eq,← ht.tsum_eq]
  apply hs.summable.tsum_le_tsum _ ht.summable
  intro p
  unfold opening
  split
  · next hp =>
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (M.grow hp.le h hv.2) (sq_nonneg _)
  exact le_rfl

end KS.RealTime.Ensemble
