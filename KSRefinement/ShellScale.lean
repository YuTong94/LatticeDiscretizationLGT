import KSRefinement.TrimRegularity
import KSRefinement.FiberTrace

/-!
# Matching the strict physical cutoff to the Morse box

Both radii decay with exponent 49/100. The conversion constants are
independent of the periods and the incoming depth.
-/
noncomputable section
namespace KS.Tile
open Real Filter Topology Trial Flat
open scoped Classical

def chordScale (N i : ℕ) (b : ℝ) := √(2*width N i b)

def shellScale (ρ b : ℝ) := √(2*b)/ρ^(49/100:ℝ)

variable {N i j : ℕ} {ρ b c z : ℝ}

theorem shellScale_pos (hr : 0 < ρ) (hb : 0 < b) : 0 < shellScale ρ b := by
  unfold shellScale
  positivity

theorem shellScale_mono (hr : 0 < ρ) (hc : c ≤ b) : shellScale ρ c ≤ shellScale ρ b := by
  unfold shellScale
  gcongr

variable (N : ℕ) [NeZero N]

theorem chordScale_pos (i : ℕ) (hb : 0 < b) : 0 < chordScale N i b := by
  have hn := NeZero.pos N
  exact sqrt_pos.mpr (mul_pos zero_lt_two (cutoff_pos hb (by positivity)))

theorem chordScale_sq (i : ℕ) (hb : 0 < b) : 2*width N i b = chordScale N i b ^ 2 := by
  have hn := NeZero.pos N
  exact (sq_sqrt (mul_pos zero_lt_two (cutoff_pos hb (by positivity))).le).symm

theorem chordScale_zero (b : ℝ) : Tendsto (fun i => chordScale N i b) atTop (𝓝 0) := by
  simpa only [chordScale,mul_zero,sqrt_zero] using ((width_zero N b).const_mul 2).sqrt

theorem chordScale_eq (i : ℕ) (hr : 0 < ρ) (hb : 0 < b) :
    chordScale N i b = Shell.radius (shellScale ρ b) (localCoupling N ρ i) := by
  have hn := NeZero.pos N
  have hx : 0 < ((N*2^i : ℕ):ℝ) := by positivity
  rw [chordScale,width,cutoff_eq b hx,← mul_assoc,sqrt_mul (by positivity : 0 ≤ 2*b),
    sqrt_eq_rpow (↑(N*2^i : ℕ)^(-(49/50:ℝ))),← rpow_mul hx.le,
    show -(49/50:ℝ)*(1/2) = -(49/100:ℝ) by norm_num,rpow_neg hx.le,
    Shell.radius,shellScale,localCoupling,mesh,div_rpow hr.le hx.le]
  have he : 0 < ρ^(49/100:ℝ) := by positivity
  field_simp

omit [NeZero N] in
theorem shell_small (ρ z : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, Shell.radius z (localCoupling N ρ i) ≤ a := by
  have ht : Tendsto (fun i => localCoupling N ρ i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_exp_atTop.comp (level_top N))
  have he : Tendsto (fun i => Shell.radius z (localCoupling N ρ i)) atTop (𝓝 0) := by
    simpa only [Shell.radius,zero_rpow (by norm_num : (49/100:ℝ) ≠ 0),mul_zero] using
      (ht.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 49/100))).const_mul z
  exact he.eventually (ge_mem_nhds ha)

end KS.Tile
