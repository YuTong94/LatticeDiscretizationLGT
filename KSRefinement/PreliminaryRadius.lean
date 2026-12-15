import KSRefinement.UniformStep

/-!
# A simultaneous tolerance for preliminary groups

The finite list of preliminary steps permits one common enlargement
of the input tolerance. The full steps keep the same tolerance at both
ends and use a separate curvature contraction estimate.
-/
noncomputable section
namespace KS.Tile
open Flat Trial Block Real Finset
open scoped Classical
set_option synthInstance.maxSize 1024

def chordLoss (k : ℕ) := ((2:ℝ)^k)^(49/100:ℝ)

theorem chordLoss_pos (k : ℕ) : 0 < chordLoss k := by
  unfold chordLoss
  positivity

theorem chordLoss_sq (k : ℕ) : chordLoss k ^ 2 = ((2:ℝ)^k)^(49/50:ℝ) := by
  unfold chordLoss
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

variable {N i j k : ℕ} [NeZero N] {b c M : ℝ}

theorem chordScale_shift (N j k : ℕ) [NeZero N] (hc : 0 < c) :
    chordLoss k * chordScale N (j+k) c = chordScale N j c := by
  have hh : (chordLoss k * chordScale N (j+k) c)^2 = chordScale N j c ^ 2 := by
    have hn : 0 < ((N*2^j : ℕ):ℝ) := by have := NeZero.pos N; positivity
    have hn' : 0 < ((N*2^(j+k) : ℕ):ℝ) := by have := NeZero.pos N; positivity
    rw [mul_pow,chordLoss_sq,← chordScale_sq N _ hc,← chordScale_sq N _ hc,
      width,width,cutoff_eq _ hn',cutoff_eq _ hn,
      show N*2^(j+k) = N*2^j*2^k by rw [pow_add,mul_assoc],
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.mul_rpow hn.le (by positivity),
      Real.rpow_neg (by positivity : 0 ≤ (2:ℝ)^k)]
    have hp : 0 < ((2:ℝ)^k)^(49/50:ℝ) := by positivity
    field_simp
  exact (sq_eq_sq₀ (mul_pos (chordLoss_pos _) (chordScale_pos N _ hc)).le
    (chordScale_pos N _ hc).le).mp hh

theorem chordScale_enlarge (N i : ℕ) [NeZero N] (hm : 1 ≤ M) :
    chordScale N i (M^2*c) = M*chordScale N i c := by
  have h : 0 < M := zero_lt_one.trans_le hm
  rw [chordScale,chordScale,width,width,cutoff,cutoff,
    show 2*(M^2*c*Chessboard.scale (↑(N*2^i:ℕ))/(↑(N*2^i:ℕ))) =
      M^2*(2*(c*Chessboard.scale (↑(N*2^i:ℕ))/(↑(N*2^i:ℕ)))) by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq h.le]

variable {S : Schedule} {A : Interaction S}

def ShellChart.roughCost (Q : ShellChart A k) :=
  12*(2*Q.d.C*(Q.d.L+originCost k))+1

theorem ShellChart.rough_pos (Q : ShellChart A k) : 0 < Q.roughCost := by
  have := Q.d.bound
  have := Q.d.size
  have := originCost_nonneg k
  unfold roughCost
  positivity

def preliminaryFactor (Q : ∀ k, ShellChart A k) :=
  max 1 (∑ k ∈ range S.k, 2 * (Q k).roughCost * chordLoss k)

def preliminaryWidth (Q : ∀ k, ShellChart A k) (c : ℝ) :=
  (preliminaryFactor Q)^2*c

theorem preliminaryWidth_ge (Q : ∀ k, ShellChart A k) (hc : 0 < c) :
    c ≤ preliminaryWidth Q c := by
  have hm : 1 ≤ preliminaryFactor Q := le_max_left ..
  exact le_mul_of_one_le_left hc.le (one_le_pow₀ hm)

theorem preliminary_scale (Q : ∀ k, ShellChart A k) (hc : 0 < c)
    (hji : j ≤ i) (hij : i < j+S.k) :
    (Q (i-j)).roughCost * chordScale N j c ≤ chordScale N i (preliminaryWidth Q c)/2 := by
  have hl : i-j ∈ range S.k := mem_range.mpr (by omega)
  have hm : 2 * (Q (i-j)).roughCost * chordLoss (i-j) ≤ preliminaryFactor Q :=
    (single_le_sum (s := range S.k) (f := fun k => 2*(Q k).roughCost*chordLoss k)
      (fun k _ => (mul_pos (mul_pos zero_lt_two (Q k).rough_pos) (chordLoss_pos k)).le) hl).trans
      (le_max_right ..)
  have he := chordScale_shift N j (i-j) hc
  rw [Nat.add_sub_of_le hji] at he
  rw [preliminaryWidth,chordScale_enlarge N _ (show 1 ≤ preliminaryFactor Q from le_max_left ..),
    ← he]
  linarith only [mul_le_mul_of_nonneg_right hm (chordScale_pos N i hc).le]

end KS.Tile
