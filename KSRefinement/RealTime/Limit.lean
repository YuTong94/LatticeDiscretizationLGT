import KSRefinement.RealTime.Strong
import KSRefinement.RealTime.Regulator

/-!
# A continuous, locally uniform limit with the all-finer-mesh error

The time box may be enlarged without changing the limit. The argument
passes directly to the limit in a closed ball, avoiding summation of the
iterated-logarithmic error.
-/
noncomputable section
namespace KS.RealTime
open Real Filter Topology

variable {N m : ℕ}

def box (m : ℕ) (H : ℝ) : Set (Fin m → ℝ) := {t | ∀ i, |t i| ≤ H}

theorem mem_box {t : Fin m → ℝ} {H : ℝ} (h : ‖t‖ ≤ H) : t ∈ box m H := by
  intro i
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm t i).trans h

def error (N m : ℕ) (C c : ℝ) (n : ℕ) := C*modulus c (logs (m/2) (level N n))

theorem error_zero (N m : ℕ) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (error N m C c) atTop (𝓝 0) := by
  unfold error
  simpa only [Function.comp_apply,mul_zero] using
    ((modulus_tendsto hc).comp ((logs_top (m/2)).comp (level_top N))).const_mul C

def Refines (N : ℕ) (f : ℕ → (Fin m → ℝ) → ℂ) : Prop :=
  ∀ H : ℝ, 0 ≤ H → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ n' ≥ n, ∀ t ∈ box m H, ‖f n t - f n' t‖ ≤ error N m C c n

def limit (f : ℕ → (Fin m → ℝ) → ℂ) (t : Fin m → ℝ) := limUnder atTop fun n => f n t

namespace Refines
variable {f : ℕ → (Fin m → ℝ) → ℂ} (h : Refines N f)

include h

theorem pointwise (t : Fin m → ℝ) : Tendsto (fun n => f n t) atTop (𝓝 (limit f t)) := by
  obtain ⟨C,c,_,hc,hb⟩ := h ‖t‖ (norm_nonneg _)
  apply CauchySeq.tendsto_limUnder
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨n,hn,he⟩ := (hb.and ((error_zero N m C hc).eventually (gt_mem_nhds hε))).exists
  refine ⟨n,fun n' hn' => ?_⟩
  rw [dist_comm,dist_eq_norm]
  exact (hn n' hn' t (mem_box le_rfl)).trans_lt he

theorem both {H : ℝ} (hH : 0 ≤ H) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (∀ n' ≥ n, ∀ t ∈ box m H, ‖f n t - f n' t‖ ≤ error N m C c n) ∧
      ∀ t ∈ box m H, ‖f n t - limit f t‖ ≤ error N m C c n := by
  obtain ⟨C,c,hC,hc,hb⟩ := h H hH
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [hb] with n hn
  refine ⟨hn,fun t ht => ?_⟩
  exact le_of_tendsto (tendsto_const_nhds.sub (h.pointwise t)).norm
    (eventually_atTop.mpr ⟨n,fun n' hn' => hn n' hn' t ht⟩)

theorem uniform {H : ℝ} (hH : 0 ≤ H) :
    TendstoUniformlyOn f (limit f) atTop (box m H) := by
  obtain ⟨C,c,_,hc,hb⟩ := h.both hH
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hb,(error_zero N m C hc).eventually (gt_mem_nhds hε)] with n hn he t ht
  rw [dist_comm,dist_eq_norm]
  exact (hn.2 t ht).trans_lt he

theorem local_uniform : TendstoLocallyUniformly f (limit f) atTop := by
  refine Metric.tendstoLocallyUniformly_iff.mpr fun ε hε t => ?_
  have hm : box m (‖t‖+1) ∈ 𝓝 t := by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds (lt_add_one ‖t‖))] with y hy
    exact mem_box (le_of_lt hy)
  exact ⟨_,hm,Metric.tendstoUniformlyOn_iff.mp (h.uniform (by positivity)) ε hε⟩

theorem continuous (hf : ∀ n, Continuous (f n)) : Continuous (limit f) :=
  h.local_uniform.continuous (Eventually.of_forall hf).frequently

end Refines
end KS.RealTime
