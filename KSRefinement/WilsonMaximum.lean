import KSRefinement.WilsonPeak
import KSRefinement.FiniteBarrier

/-!
# Preservation of small curvature under the Wilson flow

The maximum principle only needs the sign of the derivative at sites
where the loss is largest. A first crossing excludes leaving the
hemisphere on which this sign is valid.
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set
variable {V : ℝ → Config N} {t r : ℝ} {s : Set ℝ} {x : Vertex N}
  {a b : ℝ → SU2} {v w : Quat}
variable {a b B K : ℝ}

def Evolves (V : ℝ → Config N) (r a : ℝ) :=
  ∀ t ∈ Ici a, Motion V r (Ici a) t

omit [NeZero N] in
theorem Evolves.after (h : Evolves V r a) (hab : a ≤ b) : Evolves V r b := by
  intro t ht x i
  exact (h t (hab.trans ht) x i).mono (Ici_subset_Ici.mpr hab)

omit [NeZero N] in
theorem Evolves.continuous_loss (h : Evolves V r a) (x : Vertex N) :
    ContinuousOn (fun t => loss (V t) x) (Icc a b) :=
  fun t ht => ((h t ht.1).loss x).continuousWithinAt.mono Icc_subset_Ici_self

theorem Evolves.upper (h : Evolves V r a) (hr : 0 ≤ r) (ht : a ≤ t)
    (h₀ : ∀ x, loss (V a) x ≤ B) (hh : ∀ u ∈ Icc a t, ∀ x, loss (V u) x ≤ 1)
    (x : Vertex N) : loss (V t) x ≤ B := by
  have hd (u : ℝ) (hu : u ∈ Ioc a t) (y : Vertex N)
      (hy : ∀ z, loss (V u) z ≤ loss (V u) y) :
      ∃ v, HasDerivAt (fun s => loss (V s) y) v u ∧ v ≤ 0 := by
    refine ⟨_,((h u hu.1.le).loss y).hasDerivAt (Ici_mem_nhds hu.1),?_⟩
    exact neg_nonpos.mpr (mul_nonneg hr (rate_at_peak _ _ (hh u ⟨hu.1.le,hu.2⟩ y) hy))
  simpa only [zero_mul,add_zero] using finite_maximum ht h.continuous_loss h₀ hd x

theorem Evolves.maximum (h : Evolves V r a) (hr : 0 ≤ r) (ht : a ≤ t)
    (hB : B < 1) (h₀ : ∀ x, loss (V a) x ≤ B) (x : Vertex N) : loss (V t) x ≤ B := by
  have hh : ∀ u ∈ Icc a t, ∀ y, loss (V u) y < 1 :=
    finite_barrier h.continuous_loss (fun y => (h₀ y).trans_lt hB)
      fun _ hu he y => (h.upper hr hu.1.le h₀ he y).trans_lt hB
  exact h.upper hr ht h₀ (fun u hu y => (hh u hu y).le) x

theorem Evolves.curvature (h : Evolves V r a) (hr : 0 ≤ r) (ht : a ≤ t)
    (hK : K ≤ 1) (h₀ : ∀ x, ‖square (V a) x - 1‖ ≤ K) (x : Vertex N) :
    ‖square (V t) x - 1‖ ≤ K := by
  have hk := (norm_nonneg _).trans (h₀ x)
  have hb : K^2/2 < 1 := by nlinarith
  have ha (y : Vertex N) : loss (V a) y ≤ K^2/2 := by
    have he := pow_le_pow_left₀ (norm_nonneg _) (h₀ y) 2
    rw [gap_loss] at he
    linarith
  refine le_of_sq_le_sq ?_ hk
  rw [gap_loss]
  linarith only [h.maximum hr ht hb ha x]

theorem wilson_curvature {d : ℝ} {Φ : Flow N} (h : Solves d Φ) (U : Config N)
    (ht : 0 ≤ t) (hK : K ≤ 1) (h₀ : ∀ x, ‖square U x - 1‖ ≤ K) (x : Vertex N) :
    ‖square (Φ t U) x - 1‖ ≤ K := by
  have he : Evolves (fun u => Φ u U) (d^2)⁻¹ 0 := fun _ hu => motion_of_solves h U hu
  exact he.curvature (by positivity) ht hK (by simpa only [h.initial] using h₀) x

end KS.WilsonHeat
