import KSRefinement.HeatRatio

/-!
# Concentration at the initial endpoint

The test functions may vary in time and converge in uniform norm.
Splitting a fixed positive time in two makes the heat rows such tests.
-/
noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Real MeasureTheory Function Filter Topology Finset
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {G a t s r : ℝ} {hG : 0 < G}

open Set

def StartsAt (F : ℝ → CF N) (V : Config N) : Prop :=
  ∀ (g : ℝ → CF N) (u : CF N), Tendsto g (𝓝[>] 0) (𝓝 u) →
    Tendsto (fun s => ∫ W, (g s W).re * (F s W).re ∂spatialHaar N) (𝓝[>] 0) (𝓝 (u V).re)

namespace Family
variable (B : Family N hG a)

theorem row_limit (ht : 0 < t) (U : Config N) :
    Tendsto (fun s => (B.K (t-s)).curry U) (𝓝[>] 0) (𝓝 ((B.K t).curry U)) := by
  have hh : 0 < t/2 := half_pos ht
  have he : Tendsto (fun s => t/2-s) (𝓝[>] 0) (𝓝[Ici 0] (t/2)) := by
    rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hh)]
    simpa only [sub_zero,id_eq] using!
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_sub (t/2)
  have h := ((B.strong ((B.K (t/2)).curry U)) _ hh.le).tendsto.comp he
  rw [B.row_evolution hh hh,add_halves] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT hh] with s hs
  dsimp only [comp_apply]
  rw [B.row_evolution hh (sub_pos.mpr hs.2),← add_sub_assoc,add_halves]

theorem convolve_limit {F : ℝ → CF N} {V : Config N} (ht : 0 < t)
    (h : StartsAt F V) (U : Config N) :
    Tendsto (B.convolve F t U) (𝓝[>] 0) (𝓝 (B.k t U V)) := by
  apply (h _ _ (B.row_limit ht U)).congr'
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  rw [convolve,B.action_real (sub_pos.mpr hs.2)]
  rfl

end Family
end KS.Hamiltonian.Poly
