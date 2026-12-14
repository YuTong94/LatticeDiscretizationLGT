import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Grouped dyadic scales, Section 10

All logarithms are natural. If there are N spatial sites per direction at level
zero, the variable x at level n is log (N · 2ⁿ) = log (L / aₙ).
Rounding to a hierarchy is part of the proof. In particular it is unnecessary
to posit the existence of two real-valued scales obeying the estimates.
-/

open Filter Real Topology

noncomputable section
namespace KS

/-- Logarithmic inverse spacing in units of the spatial period. -/
def level (N n : ℕ) : ℝ := log N + (n : ℝ) * log 2

theorem level_eq (N n : ℕ) (hN : 0 < N) :
    level N n = log ((N : ℝ) * 2 ^ n) := by
  rw [log_mul (by positivity) (by positivity), log_pow, level]

theorem level_physical (N n : ℕ) {L a₀ : ℝ} (hL : 0 < L) (ha : 0 < a₀)
    (h : L / a₀ = (N : ℝ)) :
    level N n = log (L / (a₀ / 2 ^ n)) := by
  have hp : 0 < (N : ℝ) := h ▸ div_pos hL ha
  rw [level_eq N n (by exact_mod_cast hp), ← h]
  congr 1
  field_simp

theorem level_top (N : ℕ) : Tendsto (level N) atTop atTop :=
  tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const
    (log_pos (by norm_num : (1:ℝ) < 2)))

/-- The change of grid from level n down to m consists of whole groups of k halvings. -/
def Grouped (k n m : ℕ) : Prop := ∃ j : ℕ, n = m + k * j

theorem Grouped.le {k n m : ℕ} (h : Grouped k n m) : m ≤ n := by
  obtain ⟨j, rfl⟩ := h
  exact Nat.le_add_right _ _

theorem preliminary_step (k n m : ℕ) (hk : 0 < k) (hnm : n ≤ m) :
    ∃ d j : ℕ, d < k ∧ m = n + d + k * j := by
  refine ⟨(m-n)%k, (m-n)/k, Nat.mod_lt _ hk, ?_⟩
  rw [Nat.add_assoc, Nat.mod_add_div]
  omega

/-- Round upwards in log scale, using the prescribed congruence class of n. -/
theorem round_level (N n k : ℕ) (hk : 0 < k) {u : ℝ}
    (hu : log N ≤ u) (hun : u ≤ level N n) :
    ∃ m, Grouped k n m ∧ u ≤ level N m ∧ level N m < u + k * log 2 := by
  let D := (k : ℝ) * log 2
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hd : 0 < D := mul_pos (by exact_mod_cast hk) hl
  let j := ⌊(level N n - u) / D⌋₊
  have hj : (j:ℝ) * D ≤ level N n - u :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hun) hd.le))
  have hj' : level N n - u < ((j:ℝ) + 1) * D :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hkj : k * j ≤ n := by
    have hh : (k : ℝ) * (j : ℝ) ≤ (n : ℝ) := by
      apply le_of_mul_le_mul_right _ hl
      unfold level at hj
      dsimp [D] at hj
      linarith
    exact_mod_cast hh
  refine ⟨n - k * j, ⟨j, (Nat.sub_add_cancel hkj).symm⟩, ?_, ?_⟩ <;>
    unfold level at * <;> rw [Nat.cast_sub hkj, Nat.cast_mul] <;>
    dsimp [D] at * <;> linarith

/-- The two rounded intermediate levels, with x, y and z the logarithmic
inverse spacings of a, b and S respectively. K allows any fixed polynomial
small-time constraint. T is a fixed terminal regularity threshold. -/
structure Scales (x y z K T : ℝ) : Prop where
  large : T ≤ z
  coarse : x / 64 ≤ y
  fine : y ≤ x / 48
  lower : log x / 100000000 ≤ z
  upper : z ≤ 2 * log x / 100000000
  separated : K * z ≤ y
  order : z ≤ y

theorem log_eventually_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, log x ≤ c * x := by
  filter_upwards [((isLittleO_log_rpow_atTop (r := 1) (by norm_num)).bound hc),
    eventually_ge_atTop 1] with x h hx
  simpa only [rpow_one, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hx),
    abs_of_nonneg (show 0 ≤ x by linarith)] using h

theorem choose_scales_rounded (N k : ℕ) (hk : 0 < k) (K T : ℝ) (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∃ i j, Grouped k n i ∧ Grouped k i j ∧
      Scales (level N n) (level N i) (level N j) K T ∧
      level N i < level N n / 64 + k * log 2 := by
  let D := (k:ℝ) * log 2
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  have hK' : 0 < K := by linarith
  have haux := log_eventually_le (c := 1 / K) (by positivity)
  have top := level_top N
  have logs := tendsto_log_atTop.comp top
  filter_upwards [top.eventually (eventually_ge_atTop 1),
    top.eventually (eventually_ge_atTop (192*D)),
    top.eventually (eventually_ge_atTop (64 * log N)),
    logs.eventually (eventually_ge_atTop (100000000 * T)),
    logs.eventually (eventually_ge_atTop (100000000 * log N)),
    logs.eventually (eventually_ge_atTop (100000000 * D)),
    top.eventually haux] with n hx hD' hn hT hN hD'' hlog
  simp only [Function.comp_apply] at hT hN hD''
  have hxlog : K * log (level N n) ≤ level N n := by
    rw [one_div, inv_mul_eq_div] at hlog
    linarith [(le_div_iff₀ hK').mp hlog]
  have logpos := log_nonneg hx
  have logle : log (level N n) ≤ level N n :=
    le_trans (by simpa using mul_le_mul_of_nonneg_right hK logpos) hxlog
  obtain ⟨i, hi, hi₁, hi₂⟩ := round_level N n k hk (u := level N n / 64)
    (by linarith) (by linarith)
  obtain ⟨j, hj, hj₁, hj₂⟩ := round_level N i k hk
    (u := log (level N n) / 100000000) (by linarith) (by linarith)
  change level N i < level N n / 64 + D at hi₂
  change level N j < log (level N n) / 100000000 + D at hj₂
  have hup : level N j ≤ 2 * log (level N n) / 100000000 := by linarith
  refine ⟨i, j, hi, hj, ?_, hi₂⟩
  · constructor
    · linarith
    · exact hi₁
    · linarith
    · exact hj₁
    · exact hup
    · linarith [mul_le_mul_of_nonneg_left hup hK'.le]
    · linarith

theorem choose_scales (N k : ℕ) (hk : 0 < k) (K T : ℝ) (hK : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∃ i j, Grouped k n i ∧ Grouped k i j ∧
      Scales (level N n) (level N i) (level N j) K T := by
  filter_upwards [choose_scales_rounded N k hk K T hK] with n hn
  obtain ⟨i,j,hi,hj,h,_⟩ := hn
  exact ⟨i,j,hi,hj,h⟩

end KS
