import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import KSRefinement.Gaussian

/-!
# Fourier multipliers of the centered block in §3

The longitudinal average is defined by a finite exponential sum, including
at zero frequency. Its squared magnitude is the symbol of the difference
of two independent uniform offsets, the one-dimensional discrete tent.
The bounds below are uniform over every integer refinement factor N ≥ 1.
-/

noncomputable section
namespace KS.Tent
open Real Finset
open scoped ComplexConjugate

def phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

def box (N : ℕ) (θ : ℝ) : ℂ := (∑ j ∈ range N, phase (θ / N) ^ j) / (N : ℂ)

def tent (N : ℕ) (θ : ℝ) : ℝ := ‖box N θ‖ ^ 2

def vertex (N : ℕ) (θ : Fin 3 → ℝ) := ∏ i, tent N (θ i)

def link (N : ℕ) (θ : Fin 3 → ℝ) (i : Fin 3) : ℂ :=
  (vertex N θ : ℂ) * box N (θ i)

theorem phase_norm (θ : ℝ) : ‖phase θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  simp [phase, ← Complex.exp_conj]

theorem phase_pow (x : ℝ) (m : ℕ) : phase x ^ m = phase (m*x) := by
  rw [phase, ← Complex.exp_natCast_mul, phase, Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_assoc]

theorem chord (x : ℝ) : ‖phase x - 1‖ = 2 * |sin (x/2)| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * |sin (x/2)|)).mp
  rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, sq_abs, sin_sq_eq_half_sub,
    show 2 * (x/2) = x by ring]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    phase, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq x]

theorem chord_upper (x : ℝ) : ‖phase x - 1‖ ≤ |x| := by
  rw [chord]
  have h := Real.abs_sin_le_abs (x := x/2)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith

theorem chord_lower {x : ℝ} (hx : |x| ≤ π) : 2/π * |x| ≤ ‖phase x - 1‖ := by
  rw [chord]
  have he : |x/2| = |x|/2 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := Real.mul_abs_le_abs_sin (x := x/2) (by rw [he]; linarith)
  rw [he] at h
  linarith

variable {N : ℕ}

@[simp] theorem box_zero (hN : 0 < N) : box N 0 = 1 := by
  have h : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [box, h]

theorem box_norm_le (hN : 0 < N) (x : ℝ) : ‖box N x‖ ≤ 1 := by
  rw [box, norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr hN)]
  exact (norm_sum_le _ _).trans (by simp [norm_pow, phase_norm])

/-- Longitudinal averaging intertwines the fine and coarse gradients.
The proof remains valid at frequencies at which both differences vanish. -/
theorem box_difference (hN : 0 < N) (x : ℝ) :
    box N x * ((N:ℂ) * (phase (x/N) - 1)) = phase x - 1 := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hn' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [box, ← mul_assoc, div_mul_cancel₀ _ hn, geom_sum_mul, phase_pow, mul_div_cancel₀ _ hn']

theorem box_lower (hN : 0 < N) {x : ℝ} (hx : |x| ≤ π) :
    2 / π ≤ ‖box N x‖ := by
  by_cases he : x = 0
  · rw [he, box_zero hN, norm_one]
    exact (div_le_one pi_pos).mpr two_le_pi
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have h := chord_lower hx
  rw [← box_difference hN x, norm_mul, norm_mul, Complex.norm_natCast] at h
  have hu := mul_le_mul_of_nonneg_left (chord_upper (x/N)) hn.le
  rw [abs_div, abs_of_pos hn, mul_div_cancel₀ _ hn.ne'] at hu
  exact le_of_mul_le_mul_right (h.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
    (abs_pos.mpr he)

/-- The zero-frequency value of the multiplier is the removable value one. -/
theorem tent_formula (hN : 0 < N) {x : ℝ} (hx : |x| ≤ π) :
    tent N x = if x = 0 then 1 else (sin (x/2) / (N * sin (x/(2*N))))^2 := by
  by_cases he : x = 0
  · simp [tent, he, box_zero hN]
  rw [ite_eq_right he, tent]
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hne : 0 < ‖phase (x/N) - 1‖ :=
    lt_of_lt_of_le (mul_pos (by positivity) (abs_pos.mpr (div_ne_zero he hn.ne')))
      (chord_lower (by
        rw [abs_div, abs_of_pos hn]
        exact (div_le_self (abs_nonneg _) hn').trans hx))
  have h := congrArg norm (box_difference hN x)
  rw [norm_mul, norm_mul, Complex.norm_natCast] at h
  rw [(eq_div_iff (mul_pos hn hne).ne').mpr h, chord, chord,
    show x/N/2 = x/(2*N) by ring, mul_left_comm (N:ℝ) 2, mul_div_mul_left _ _
      (by norm_num : (2:ℝ) ≠ 0)]
  rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs, sq_abs]

/-- The centered tent is the characteristic function of the difference
of two independent uniform offsets. -/
theorem tent_offsets (N : ℕ) (x : ℝ) :
    (tent N x : ℂ) =
      (∑ j ∈ range N, ∑ k ∈ range N, phase (((j:ℝ)-k) * (x/N))) / (N:ℂ)^2 := by
  rw [tent, Complex.ofReal_pow, ← Complex.mul_conj', box, map_div₀, map_natCast,
    div_mul_div_comm, ← sq, map_sum, Finset.sum_mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [phase_pow, phase_pow, ← phase_neg, ← phase_add, sub_mul, sub_eq_add_neg]

theorem vertex_nonneg (N : ℕ) (θ : Fin 3 → ℝ) : 0 ≤ vertex N θ :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem vertex_le (hN : 0 < N) (θ : Fin 3 → ℝ) : vertex N θ ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun i _ =>
    pow_le_one₀ (norm_nonneg _) (box_norm_le hN (θ i))

theorem vertex_formula (hN : 0 < N) {θ : Fin 3 → ℝ} (hθ : ∀ i, |θ i| ≤ π) :
    vertex N θ = ∏ i, if θ i = 0 then 1 else
      (sin (θ i/2) / (N * sin (θ i/(2*N))))^2 :=
  Finset.prod_congr rfl fun i _ => tent_formula hN (hθ i)

theorem vertex_lower (hN : 0 < N) {θ : Fin 3 → ℝ} (hθ : ∀ i, |θ i| ≤ π) :
    (2/π)^6 ≤ vertex N θ := by
  have h : (∏ _ : Fin 3, (2/π)^2) ≤ vertex N θ :=
    Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ =>
      pow_le_pow_left₀ (by positivity : 0 ≤ 2/π) (box_lower hN (hθ i)) 2
  simpa only [Finset.prod_const, card_univ, Fintype.card_fin, ← pow_mul] using h

theorem link_lower (hN : 0 < N) {θ : Fin 3 → ℝ} (hθ : ∀ i, |θ i| ≤ π) (i : Fin 3) :
    (2/π)^7 ≤ ‖link N θ i‖ := by
  rw [link, norm_mul, Complex.norm_of_nonneg (vertex_nonneg _ _), pow_succ]
  exact mul_le_mul (vertex_lower hN hθ) (box_lower hN (hθ i)) (by positivity)
    (vertex_nonneg _ _)

theorem link_le (hN : 0 < N) (θ : Fin 3 → ℝ) (i : Fin 3) :
    ‖link N θ i‖ ≤ vertex N θ := by
  rw [link, norm_mul, Complex.norm_of_nonneg (vertex_nonneg _ _)]
  exact mul_le_of_le_one_right (vertex_nonneg _ _) (box_norm_le hN _)

theorem gradient (hN : 0 < N) (θ : Fin 3 → ℝ) (i : Fin 3) :
    link N θ i * ((N:ℂ) * (phase (θ i/N) - 1)) = (phase (θ i) - 1) * (vertex N θ : ℂ) := by
  rw [link, mul_assoc, box_difference hN, mul_comm]

theorem phase_period (m : ℕ) : phase (2*π*m) = 1 := by
  rw [mul_comm, ← phase_pow, phase, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.exp_two_pi_mul_I, one_pow]

private theorem orthogonal (hN : 0 < N) {j k : ℕ} (hj : j < N) (hk : k < N) :
    ∑ m ∈ range N, phase (((j:ℝ)-k)*(2*π/N)) ^ m = if j = k then (N:ℂ) else 0 := by
  by_cases hjk : j = k
  · simp [hjk]
  rw [ite_eq_right hjk]
  let d : ℝ := ((j:ℝ)-k)*(2*π/N)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have he : phase d ^ N = 1 := by
    rw [phase_pow, show (N:ℝ) * d = 2*π*j + -(2*π*k) by unfold d; field_simp; ring,
      phase_add, phase_neg, phase_period, phase_period, map_one, mul_one]
  have hd : phase d ≠ 1 := by
    intro h
    obtain ⟨n, heq⟩ := Complex.exp_eq_one_iff.mp h
    have hd₁ : d = n * (2*π) := by
      apply Complex.ofReal_injective
      conv_rhs => rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_ofNat]
      exact mul_right_cancel₀ Complex.I_ne_zero (by rw [mul_assoc]; exact heq)
    have hd₂ : (j:ℝ) - k = n * (N:ℝ) := by
      apply mul_right_cancel₀ (by positivity : (2*π:ℝ) ≠ 0)
      dsimp [d] at hd₁
      rw [← mul_div_assoc] at hd₁
      rw [(div_eq_iff hn.ne').mp hd₁]
      ring
    have hji : (j:ℝ) < N := by exact_mod_cast hj
    have hki : (k:ℝ) < N := by exact_mod_cast hk
    rcases lt_trichotomy n 0 with hneg|hzero|hpos
    · have hn₀ : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      linarith [mul_le_mul_of_nonneg_right hn₀ hn.le, Nat.cast_nonneg (α:=ℝ) j]
    · rw [hzero, Int.cast_zero, zero_mul] at hd₂
      exact hjk (by exact_mod_cast sub_eq_zero.mp hd₂)
    · have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith [mul_le_mul_of_nonneg_right hn₁ hn.le, Nat.cast_nonneg (α:=ℝ) k]
  exact mul_right_cancel₀ (sub_ne_zero.mpr hd) (by rw [geom_sum_mul, he, sub_self, zero_mul])

private theorem offset_aliases (hN : 0 < N) (x : ℝ) {j k : ℕ} (hj : j < N) (hk : k < N) :
    ∑ m ∈ range N, phase (((j:ℝ)-k)*((x + 2*π*m) / N)) =
      if j = k then (N:ℂ) else 0 := by
  have h (m : ℕ) :
      phase (((j:ℝ)-k)*((x + 2*π*m) / N)) =
      phase (((j:ℝ)-k)*(x/N)) * phase (((j:ℝ)-k)*(2*π/N)) ^ m := by
    rw [phase_pow, ← phase_add]
    congr 1
    ring
  simp_rw [h, ← Finset.mul_sum, orthogonal hN hj hk]
  by_cases hjk : j = k <;> simp [hjk]

/-- The nonnegative tent multipliers sum to one over a complete set of
aliases. This bound does not discard high aliases. -/
theorem tent_alias_sum (hN : 0 < N) (x : ℝ) :
    ∑ m ∈ range N, tent N (x + 2*π*m) = 1 := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simp_rw [tent_offsets, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_comm]
  have h (j : ℕ) (hj : j ∈ range N) :
      (∑ m ∈ range N, ∑ k ∈ range N, phase (((j:ℝ)-k) * ((x + 2*π*m)/N))) = (N:ℂ) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl (fun k hk =>
      offset_aliases hN x (mem_range.mp hj) (mem_range.mp hk))).trans ?_
    simp [hj]
  simp only [← div_eq_mul_inv]
  rw [Finset.sum_congr rfl h]
  simp [sq, hn]

/-- Frequencies representing all N³ fine aliases of θ. -/
def shifted (θ : Fin 3 → ℝ) (m : Fin 3 → Fin N) (i : Fin 3) :=
  θ i + 2*π*(m i).val

def origin (hN : 0 < N) : Fin 3 → Fin N := fun _ => ⟨0, hN⟩

@[simp] theorem alias_origin (hN : 0 < N) (θ : Fin 3 → ℝ) :
    shifted θ (origin hN) = θ := by
  funext i
  simp [shifted, origin]

theorem gradient_alias (hN : 0 < N) (θ : Fin 3 → ℝ) (m : Fin 3 → Fin N) (i : Fin 3) :
    link N (shifted θ m) i * ((N:ℂ) * (phase (shifted θ m i/N) - 1)) =
      (phase (θ i) - 1) * (vertex N (shifted θ m) : ℂ) := by
  rw [gradient hN, shifted, phase_add, phase_period, mul_one]

theorem vertex_alias_sum (hN : 0 < N) (θ : Fin 3 → ℝ) :
    ∑ m : Fin 3 → Fin N, vertex N (shifted θ m) = 1 := by
  let f := fun i (j : Fin N) => tent N (θ i + 2*π*j.val)
  change (∑ m : Fin 3 → Fin N, ∏ i, f i (m i)) = 1
  rw [← Fintype.prod_sum f]
  refine Finset.prod_eq_one fun i _ => ?_
  exact (Fin.sum_univ_eq_sum_range (fun j => tent N (θ i + 2*π*j)) N).trans
    (tent_alias_sum hN (θ i))

/-- These are the diagonal entries of the Gram operator of the vertex block
in each fiber. In particular the upper bound does not grow like N³. -/
theorem vertex_gram (hN : 0 < N) {θ : Fin 3 → ℝ} (hθ : ∀ i, |θ i| ≤ π) :
    (2/π)^12 ≤ ∑ m : Fin 3 → Fin N, (vertex N (shifted θ m))^2 ∧
      ∑ m : Fin 3 → Fin N, (vertex N (shifted θ m))^2 ≤ 1 := by
  constructor
  · have hm := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (2/π)^6) (vertex_lower hN hθ) 2
    rw [← pow_mul] at hm
    have ho := Finset.single_le_sum (s := Finset.univ)
      (f := fun m => (vertex N (shifted θ m))^2) (fun _ _ => sq_nonneg _) (mem_univ (origin hN))
    simp only [alias_origin] at ho
    exact hm.trans ho
  · refine le_trans ?_ (vertex_alias_sum hN θ).le
    apply Finset.sum_le_sum
    intro m _
    rw [sq]
    exact mul_le_of_le_one_right (vertex_nonneg _ _) (vertex_le hN _)

/-- Each link direction has an additional longitudinal multiplier. -/
theorem link_gram (hN : 0 < N) {θ : Fin 3 → ℝ} (hθ : ∀ i, |θ i| ≤ π) (i : Fin 3) :
    (2/π)^14 ≤ ∑ m : Fin 3 → Fin N, ‖link N (shifted θ m) i‖^2 ∧
      ∑ m : Fin 3 → Fin N, ‖link N (shifted θ m) i‖^2 ≤ 1 := by
  constructor
  · have hm := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (2/π)^7) (link_lower hN hθ i) 2
    rw [← pow_mul] at hm
    have ho := Finset.single_le_sum (s := Finset.univ)
      (f := fun m => ‖link N (shifted θ m) i‖^2) (fun _ _ => sq_nonneg _) (mem_univ (origin hN))
    simp only [alias_origin] at ho
    exact hm.trans ho
  · exact le_trans (Finset.sum_le_sum fun m _ =>
      pow_le_pow_left₀ (norm_nonneg _) (link_le hN (shifted θ m) i) 2) (vertex_gram hN hθ).2

/-- Eigenvalue of the fine scalar Laplacian at wave vector θ, in coarse
units. The factor N is applied to each forward difference. -/
def lap (N : ℕ) (θ : Fin 3 → ℝ) : ℝ :=
  ∑ i, ‖(N:ℂ) * (phase (θ i/N) - 1)‖^2

def freqSq (θ : Fin 3 → ℝ) := ∑ i, (θ i)^2

theorem lap_nonneg (N : ℕ) (θ : Fin 3 → ℝ) : 0 ≤ lap N θ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem lap_upper (hN : 0 < N) (θ : Fin 3 → ℝ) : lap N θ ≤ freqSq θ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  refine Finset.sum_le_sum fun i _ => ?_
  have hu := mul_le_mul_of_nonneg_left (chord_upper (θ i/N)) hn.le
  rw [abs_div, abs_of_pos hn, mul_div_cancel₀ _ hn.ne'] at hu
  rw [norm_mul, Complex.norm_natCast]
  exact (pow_le_pow_left₀ (mul_nonneg hn.le (norm_nonneg _)) hu 2).trans_eq (sq_abs _)

/-- The averaged gradient cannot have larger magnitude than the original
gradient. The identical lower bound therefore works on *every* alias. -/
theorem lap_lower (hN : 0 < N) {θ : Fin 3 → ℝ} (hθ : ∀ i, |θ i| ≤ π)
    (m : Fin 3 → Fin N) :
    (2/π)^2 * freqSq θ ≤ lap N (shifted θ m) := by
  rw [freqSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : phase (shifted θ m i) = phase (θ i) := by rw [shifted, phase_add, phase_period, mul_one]
  have hs := chord_lower (hθ i)
  rw [← h, ← box_difference hN (shifted θ m i), norm_mul] at hs
  have hu := hs.trans (mul_le_of_le_one_left (norm_nonneg _) (box_norm_le hN _))
  have hl := pow_le_pow_left₀ (by positivity : 0 ≤ 2/π * |θ i|) hu 2
  rwa [mul_pow, sq_abs] at hl

theorem scalar_inverse (hN : 0 < N) {θ : Fin 3 → ℝ} (hθ : ∀ i, |θ i| ≤ π)
    (ht : 0 < freqSq θ) (m : Fin 3 → Fin N) :
    0 < freqSq θ / lap N (shifted θ m) ∧
      freqSq θ / lap N (shifted θ m) ≤ 1 / (2/π)^2 := by
  have hl := lap_lower hN hθ m
  have hp := lt_of_lt_of_le (by positivity : 0 < (2/π)^2 * freqSq θ) hl
  exact ⟨div_pos ht hp, (div_le_div_iff₀ hp (by positivity)).mpr (by rwa [one_mul, mul_comm])⟩

/-- The normalized M Δ⁻¹ M* scalar row on a nonzero fiber has a uniform
lower bound from the principal mode and an upper bound from the full Gram sum. -/
theorem scalar_row (hN : 0 < N) {θ : Fin 3 → ℝ} (hθ : ∀ i, |θ i| ≤ π)
    (ht : 0 < freqSq θ) :
    let S := ∑ m : Fin 3 → Fin N,
      (vertex N (shifted θ m))^2 * (freqSq θ / lap N (shifted θ m))
    (2/π)^12 ≤ S ∧ S ≤ 1 / (2/π)^2 := by
  intro S
  constructor
  · have hl := lap_lower hN hθ (origin hN)
    simp only [alias_origin] at hl
    have hp := lt_of_lt_of_le (by positivity : 0 < (2/π)^2 * freqSq θ) hl
    have ho : 1 ≤ freqSq θ / lap N θ := (one_le_div hp).mpr (lap_upper hN θ)
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun m => (vertex N (shifted θ m))^2 * (freqSq θ / lap N (shifted θ m)))
      (fun m _ => mul_nonneg (sq_nonneg _) (scalar_inverse hN hθ ht m).1.le)
      (mem_univ (origin hN))
    simp only [alias_origin] at h
    have hm := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (2/π)^6) (vertex_lower hN hθ) 2
    rw [← pow_mul] at hm
    exact hm.trans ((le_mul_of_one_le_right (sq_nonneg _) ho).trans h)
  · calc
      S ≤ ∑ m : Fin 3 → Fin N, (vertex N (shifted θ m))^2 * (1 / (2/π)^2) :=
        Finset.sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_left (scalar_inverse hN hθ ht m).2 (sq_nonneg _)
      _ ≤ 1 / (2/π)^2 := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (by positivity) (vertex_gram hN hθ).2


private theorem high_direction (hN : 0 < N) {x : ℝ} (hx : |x| ≤ π)
    (j : Fin N) (hj : j.val ≠ 0) :
    2 ≤ ‖(N:ℂ) * (phase ((x + 2*π*j.val)/N) - 1)‖ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have h1 : (1:ℝ) ≤ j.val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have h2 : (j.val:ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  let y := (x + 2*π*j.val)/N
  have hy : (N:ℝ)*y = x + 2*π*j.val := mul_div_cancel₀ _ hn.ne'
  have hy1 : π ≤ (N:ℝ)*y := by
    linarith [(abs_le.mp hx).1, mul_le_mul_of_nonneg_left h1 pi_pos.le]
  have hy2 : (N:ℝ)*y ≤ 2*π*N - π := by
    linarith [(abs_le.mp hx).2, mul_le_mul_of_nonneg_left h2 pi_pos.le]
  have hs (z : ℝ) (hl : π ≤ (N:ℝ)*z) (hu : z ≤ π) : 2 ≤ (N:ℝ)*‖phase z - 1‖ := by
    have hz : 0 ≤ z := nonneg_of_mul_nonneg_right (pi_pos.le.trans hl) hn
    have hc := chord_lower (show |z| ≤ π by rwa [abs_of_nonneg hz])
    rw [abs_of_nonneg hz] at hc
    calc
      (2:ℝ) = 2/π * π := (div_mul_cancel₀ _ pi_pos.ne').symm
      _ ≤ 2/π * (N*z) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (N:ℝ) * (2/π * z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc hn.le
  rw [norm_mul, Complex.norm_natCast]
  change 2 ≤ (N:ℝ) * ‖phase y - 1‖
  rcases le_total y π with h|h
  · exact hs y hy1 h
  have hp : phase (2*π-y) = conj (phase y) := by
    rw [sub_eq_add_neg, phase_add, phase_neg, show phase (2*π) = 1 by simpa using phase_period 1,
      one_mul]
  have ht := hs (2*π-y) (by linarith) (by linarith)
  rwa [hp, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj] at ht

/-- High aliases stay uniformly away from zero even at coarse frequency
zero. The bound is on the squared magnitude of the scaled gradient. -/
theorem high_gap (hN : 0 < N) {θ : Fin 3 → ℝ} (hθ : ∀ i, |θ i| ≤ π)
    {m : Fin 3 → Fin N} (hm : m ≠ origin hN) : 4 ≤ lap N (shifted θ m) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  have hj : (m i).val ≠ 0 := fun he => hi (Fin.ext he)
  have hl := high_direction hN (hθ i) (m i) hj
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 2
  rw [show (2:ℝ)^2 = 4 by norm_num] at hs
  exact hs.trans (Finset.single_le_sum
    (f := fun k => ‖(N:ℂ) * (phase (shifted θ m k/N) - 1)‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))


/-! ### Squared norm estimates for complex Fourier coefficients -/

private theorem row_bound {I : Type} [Fintype I] (a v : I → ℂ)
    (ha : ∑ m, ‖a m‖^2 ≤ 1) : ‖∑ m, a m * v m‖^2 ≤ ∑ m, ‖v m‖^2 := by
  have ht := norm_sum_le univ (fun m => a m * v m)
  simp only [norm_mul] at ht
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq univ (fun m => ‖a m‖) (fun m => ‖v m‖)).trans
      (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) ha))

theorem vertex_contraction (hN : 0 < N) {θ : Fin 3 → ℝ} (hθ : ∀ i, |θ i| ≤ π)
    (v : (Fin 3 → Fin N) → ℂ) :
    ‖∑ m, (vertex N (shifted θ m) : ℂ) * v m‖^2 ≤ ∑ m, ‖v m‖^2 := by
  apply row_bound
  simp only [Complex.norm_of_nonneg (vertex_nonneg _ _)]
  exact (vertex_gram hN hθ).2

theorem adjoint_contraction (hN : 0 < N) {θ : Fin 3 → ℝ} (hθ : ∀ i, |θ i| ≤ π)
    (z : ℂ) :
    ∑ m : Fin 3 → Fin N, ‖(vertex N (shifted θ m) : ℂ) * z‖^2 ≤ ‖z‖^2 := by
  simp only [norm_mul, Complex.norm_of_nonneg (vertex_nonneg _ _), mul_pow, ← Finset.sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (vertex_gram hN hθ).2

theorem link_contraction (hN : 0 < N) {θ : Fin 3 → ℝ} (hθ : ∀ i, |θ i| ≤ π)
    (v : (Fin 3 → Fin N) → Fin 3 → ℂ) :
    ∑ i, ‖∑ m, link N (shifted θ m) i * v m i‖^2 ≤ ∑ m, ∑ i, ‖v m i‖^2 := by
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => row_bound _ _ (link_gram hN hθ i).2

theorem link_low_bound (hN : 0 < N) {θ : Fin 3 → ℝ} (hθ : ∀ i, |θ i| ≤ π)
    (v : Fin 3 → ℂ) :
    (2/π)^14 * ∑ i, ‖v i‖^2 ≤ ∑ i, ‖link N θ i * v i‖^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, mul_pow]
  have hl := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (2/π)^7) (link_lower hN hθ i) 2
  rw [← pow_mul] at hl
  exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)

/-- The high-mode part of a Fourier array is bounded by its full gradient. -/
theorem high_bound (hN : 0 < N) {θ : Fin 3 → ℝ} (hθ : ∀ i, |θ i| ≤ π)
    (v : (Fin 3 → Fin N) → Fin 3 → ℂ) :
    4 * ∑ m ∈ univ.erase (origin hN), ∑ i, ‖v m i‖^2 ≤
      ∑ m, lap N (shifted θ m) * ∑ i, ‖v m i‖^2 := by
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset (origin hN) univ)
    fun m _ _ => mul_nonneg (lap_nonneg _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact Finset.sum_le_sum fun m hm =>
    mul_le_mul_of_nonneg_right (high_gap hN hθ (mem_erase.mp hm).1)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The Fourier Hodge identity includes the Hermitian adjoint in divergence.
The factor 1/2 counts each antisymmetric pair only once. -/
theorem hodge {I : Type} [Fintype I] (d v : I → ℂ) :
    (∑ i, ‖d i‖^2) * (∑ i, ‖v i‖^2) =
      (∑ i, ∑ j, ‖d i * v j - d j * v i‖^2) / 2 + ‖∑ i, conj (d i) * v i‖^2 := by
  have hh (i j : I) :
      (‖d i * v j - d j * v i‖^2 : ℝ) =
      ‖d i‖^2 * ‖v j‖^2 + ‖d j‖^2 * ‖v i‖^2 -
       ((conj (d i) * v i) * conj (conj (d j) * v j) +
        (conj (d j) * v j) * conj (conj (d i) * v i)).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  let w := fun i => conj (d i) * v i
  have hw : ∑ i, ∑ j, (w i * conj (w j)).re = ‖∑ i, w i‖^2 := by
    simp_rw [← Complex.re_sum, ← Finset.mul_sum, ← map_sum, ← Finset.sum_mul, Complex.mul_conj']
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hr (f : I → I → ℝ) :
      ∑ i, ∑ j, (f i j + f j i) = 2 * ∑ i, ∑ j, f i j := by
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => f j i), two_mul]
  simp only [hh, Complex.add_re, Finset.sum_sub_distrib]
  rw [hr (fun i j => ‖d i‖^2 * ‖v j‖^2), ← Finset.sum_mul_sum,
      hr (fun i j => (w i * conj (w j)).re), hw]
  change _ = _ + ‖∑ i, w i‖^2
  ring

end KS.Tent
