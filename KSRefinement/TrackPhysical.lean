import KSRefinement.TrackAmplitude

/-!
# Physical transport through arbitrary finite order

The derivatives in this file are the actual derivatives of the solved
phase and coefficients on the short domain. The proof uses the ray integrals
and the three left generators per link.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

open Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {x : E}
  {A B C D : ℝ} {f g : E → Motion N} {a : E → ℝ}

variable {p : Data N} {v : ℝ → Motion N} {l : ℝ}

variable {e : Link N} {j : Fin 3}
variable {H K : Data N → ℝ}
open Hamiltonian
variable {i : Link N × Fin 3}

theorem Safe.initial (h : Safe (inputs U W s)) (hs : 0 < s) :
    coeffTime U 0 s W + Microscopic.pairing (action U s) (coeff U 0 s) W =
      (3 * (Micro.edges N:ℝ) / s - lap (action U s) W)/2 := by
  rw [coeffTime,cross,Nat.cast_zero,zero_mul,zero_mul,zero_add,pow_zero,one_mul,one_mul,
    (normalized_good 0).transport h hs,initial_ray h,h.action_lap]
  ring

theorem Safe.step_left (h : Safe (inputs U W s)) (hs : 0 < s) (n : ℕ) :
    coeffTime U (n+1) s W + Microscopic.pairing (action U s) (coeff U (n+1) s) W =
      s^n * ∑ e, source n normalized e (inputs U W s) := by
  rw [coeffTime,cross,add_assoc,← mul_add,(normalized_good _).transport h hs,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ,mul_assoc (s^n),
    mul_div_cancel₀ _ hs.ne',← higher_ray h n]
  ring

theorem source_sum (p : Data N) (n : ℕ) :
    ∑ e, source n normalized e p = (∑ e, layerLap (normalized n) e p +
      ∑ k ∈ range (n+1), ∑ e, layerPair (normalized k) (normalized (n-k)) e p)/2 := by
  simp only [source,← mul_sum,sum_add_distrib]
  rw [sum_comm (s := univ) (t := range (n+1))]
  ring

theorem Safe.step_right (h : Safe (inputs U W s)) (n : ℕ) :
    s^n * ∑ e, source n normalized e (inputs U W s) =
      (lap (coeff U n s) W + ∑ k ∈ range (n+1),
        Microscopic.pairing (coeff U k s) (coeff U (n-k) s) W)/2 := by
  have he (k : ℕ) (hk : k ∈ range (n+1)) :
      Microscopic.pairing (coeff U k s) (coeff U (n-k) s) W =
        s^n * ∑ e, layerPair (normalized k) (normalized (n-k)) e (inputs U W s) := by
    rw [h.coeff_pair,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [source_sum,h.coeff_lap,sum_congr rfl he,← mul_sum]
  ring

theorem Safe.transport (h : Safe (inputs U W s)) (hs : 0 < s) (J : ℕ) :
    Slab.Transport (WKB.dataAt W (action U s) (partialTime U s)
      (fun n => coeff U n s) (fun n => coeffTime U n s)) J (Micro.edges N) s :=
  ⟨h.domain.hamilton,h.initial hs,fun n _ => (h.step_left hs n).trans (h.step_right n)⟩

end KS.Microscopic.Path
