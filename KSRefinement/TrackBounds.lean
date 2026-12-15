import KSRefinement.TrackOscillation

/-!
# Reduction of the uniform microscopic test to ambient column bounds

Everything except the spatial sums is evaluated on explicit functions.
The same constant works in the residual test and in the collar comparison.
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
variable {x₀ : Angular N} {δ : ℝ}
open Hamiltonian.Poly
variable {q : Data N} {u v₀ : Quat}

structure Estimates (N : ℕ) [NeZero N] (C : ℝ) : Prop where
  lower : 1 ≤ C
  phase : Columns (phaseCorrection (N := N)) C
  coeff : ∀ n ≤ 4, Columns (normalized (N := N) n) C

theorem correction_good : Good (phaseCorrection (N := N)) :=
  fun _ hp n => hp.domain.correction_smooth n

namespace Estimates

theorem point (h : Estimates N C) (hp : Interior U W s) (hs : 0 < s) :
    WKB.Pointwise ((fields U).action U s) (fun k => (fields U).coeff U k s) W 4 (8*C) s := by
  have hc := h.lower
  refine ⟨fun e j => (hp.action_bound hs e j).trans
    (div_le_div_of_nonneg_right (by linarith only [hc]) hs.le),fun k hk e j => ?_,fun e j => ?_⟩
  · rw [hp.first,abs_mul,abs_of_pos (pow_pos hs _),mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((physical_first (h.coeff k hk hp.core e) j).trans (by linarith only [hc])) (pow_pos hs _).le
  rw [hp.second,abs_mul,abs_of_pos (pow_pos hs _),mul_comm]
  exact mul_le_mul_of_nonneg_right
    (physical_second hp.safe.domain (h.coeff 4 le_rfl hp.core e) j) (pow_pos hs _).le

theorem oscillation (h : Estimates N C) (U : Config N) (hd : d ≤ radius)
    (ht : c ≤ radius) (hs : s ∈ Ioo 0 c) :
    (fields U).Oscillation U 4 (8*C) d s := by
  intro W hw e V hv
  have hp := Interior.of_le hd ht hw hs
  have hq := Interior.of_le hd ht hv hs
  have hc : C ≤ 8*C := by linarith only [h.lower]
  refine ⟨?_,fun k hk => ?_⟩
  · rw [hp.correction_eq,hq.correction_eq]
    exact (h.phase.take correction_good hp e V hq).trans hc
  rw [hp.coeff_eq,hq.coeff_eq,Path.coeff,Path.coeff,← mul_sub,abs_mul,abs_of_pos (pow_pos hs.1 _),mul_comm]
  exact mul_le_mul_of_nonneg_right
    (((h.coeff k hk).take (normalized_good _) hp e V hq).trans hc) (pow_pos hs.1 _).le

theorem test (h : Estimates N C) (U : Config N) (hd : d ≤ radius) (ht : c ≤ radius) :
    (fields U).Bounds U 4 (8*C) d c (phaseSlope U) (coeffSlope U) :=
  ⟨admissible U 4,fun _ hs _ hw => (Interior.of_le hd ht hw hs).transport hs.1 4,
    fun _ hs _ hw => h.point (Interior.of_le hd ht hw hs) hs.1,
    fun _ hs => h.oscillation U hd ht hs⟩

end Estimates

def AllPeriods (C : ℝ) := ∀ N, ∀ [NeZero N], Estimates N C

theorem AllPeriods.uniform (h : AllPeriods C) (P : PhysicalParameters N) (T : ℕ) [NeZero T]
    (hd : d ≤ radius) (ht : P.aspect T ≤ radius) :
    WKB.Uniform P T d (8*C) (mesh N) :=
  Eventually.of_forall fun _ U => ⟨_,_,(h _).test U hd ht⟩

theorem small_box : ∃ d, d ≤ radius ∧ LinkBox d := by
  obtain ⟨r,h⟩ := link_box
  have hm : min r radius ≤ r := min_le_left ..
  exact ⟨min r radius,min_le_right ..,lt_min h.pos radius_pos,
    fun x hx => h.inverse x (hx.trans_le hm),by linarith only [hm,h.small],
    fun x hx => h.lower x (hx.trans_le hm),fun x hx => h.upper x (hx.trans_le hm)⟩

open Tile Trial Block in
theorem AllPeriods.start (h : AllPeriods C) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {N T : ℕ} [NeZero N] [NeZero T] {P : PhysicalParameters N}
      {μ : ℝ} {v : Jets}, P.aspect T ≤ c₀ → 0 < μ →
        WKB.Identified P T μ v (mesh N) → Start P T μ v := by
  obtain ⟨d,hd,hw⟩ := small_box
  have hc : 0 ≤ 8*C := by linarith only [(h 1).lower]
  obtain ⟨c,hc,hr⟩ := WKB.start hw hc
  refine ⟨min c radius,lt_min hc radius_pos,?_⟩
  intro N T _ _ P μ v ht hm hv
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht
  exact hr h₁ hm (h.uniform P T hd h₂) hv

end KS.Microscopic.Path
