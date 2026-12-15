import KSRefinement.SlabClock

/-!
# A phase correction and a sequence of transport amplitudes
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}

variable {f g : Config N → ℝ} {e : Link N} {j : Fin 3}

variable {h s δ b K D : ℝ} {J : ℕ} {E : Config N → ℝ} {u : ℕ → Config N → ℝ}

namespace WKB
variable {W V U : Config N}

structure Fields (N : ℕ) where
  p : ℝ → Angular N → ℝ
  v : ℕ → ℝ → Angular N → ℝ

namespace Fields
variable (P : Fields N)

def action (V : Config N) (s : ℝ) (W : Config N) :=
  Shell.squares (velocity V W)/2/s + s * P.p s (velocity V W)

def coeff (V : Config N) (i : ℕ) (s : ℝ) (W : Config N) := P.v i s (velocity V W)

def correction (J : ℕ) (G a t : ℝ) (x : Angular N) :=
  -(G*a)⁻¹ * (t/a * P.p (t/a) x) +
  ∑ i ∈ range (J+1), (G*a)^i * P.v i (t/a) x

theorem identity (V : Config N) (J : ℕ) (d G : ℝ) (ha : 0 < a) :
    Collar.candidate d G V (P.correction J G a) =
      fun t => value J d (G*a) (P.action V) (P.coeff V) (t/a) := by
  funext t W
  have he : G*a*(t/a) = G*t := by field_simp; ring
  have hi : (G*a)⁻¹ * (t/a)⁻¹ = (G*t)⁻¹ := by rw [← mul_inv,he]
  simp only [Collar.candidate,value,series,terms,Collar.normLog,action,coeff,correction,he]
  have hx (x : ℝ) : (G*a)⁻¹ * (x/(t/a)) = x/(G*t) := by
    rw [div_eq_mul_inv,mul_left_comm,hi,div_eq_mul_inv]
  rw [mul_add,neg_mul _ (_ / (t/a)),hx]
  ring

structure Admissible (V : Config N) (J : ℕ) (A : ℝ → Config N → ℝ)
    (Y : ℕ → ℝ → Config N → ℝ) : Prop where
  p : Continuous (uncurry P.p)
  v : ∀ i ≤ J, Continuous (uncurry (P.v i))
  origin : ∀ i ≤ J, P.v i 0 0 = 0
  phase : LogTime (P.action V) A
  coeff : ∀ i ≤ J, LogTime (P.coeff V i) (Y i)

variable {P} {A : ℝ → Config N → ℝ} {Y : ℕ → ℝ → Config N → ℝ}
    (H : P.Admissible V J A Y)

include H in
theorem Admissible.cont (G a : ℝ) : Continuous (uncurry (P.correction J G a)) := by
  have hc : Continuous (fun p : ℝ × Angular N => (p.1/a,p.2)) :=
    (continuous_fst.div_const _).prodMk continuous_snd
  exact (continuous_const.mul ((continuous_fst.div_const a).mul (H.p.comp hc))).add
    (continuous_finset_sum _ fun i hi => continuous_const.mul
      ((H.v i (Nat.le_of_lt_succ (mem_range.mp hi))).comp hc))

include H in
theorem Admissible.zero (G a : ℝ) : P.correction J G a 0 0 = 0 := by
  simp only [correction,zero_div,zero_mul,mul_zero,zero_add]
  exact sum_eq_zero fun i hi => by rw [H.origin i (Nat.le_of_lt_succ (mem_range.mp hi)),mul_zero]

include H in
theorem Admissible.clock (d : ℝ) (hg : 0 < G) (ha : 0 < a) :
    LogTime (Collar.candidate d G V (P.correction J G a))
      (fun t W => rate J (G*a) A Y (t/a) W / a) := by
  rw [P.identity _ _ _ _ ha]
  exact rescale ha (log_time (mul_pos hg ha) H.phase H.coeff d)

end Fields
end WKB
end KS.Microscopic
