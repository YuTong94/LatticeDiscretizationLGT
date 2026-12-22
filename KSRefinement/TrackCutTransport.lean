import KSRefinement.TrackInterior

/-!
# Transfer to the physical jet of the extended fields

Only the germ at the terminal configuration enters the jet.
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

section
omit [NeZero N]
variable {f₁ f₂ : Config N → ℝ}

theorem turn_time (e : Link N) (j : Fin 3) (W : Config N) :
    Continuous (fun t => turn e j t W) := by
  have hc : Continuous (circle j) := by unfold circle; fun_prop
  apply continuous_pi
  intro x
  apply continuous_pi
  intro i
  by_cases he : (x,i) = e
  · simp only [turn,ite_eq_left he]
    exact (hc.subtype_mk _).mul continuous_const
  simp only [turn,ite_eq_right he]
  exact continuous_const

theorem diff_germ (h : f₁ =ᶠ[𝓝 W] f₂) (e : Link N) (j : Fin 3) :
    diff e j f₁ W = diff e j f₂ W := by
  apply Filter.EventuallyEq.deriv_eq
  have ht : Tendsto (fun t => turn e j t W) (𝓝 0) (𝓝 W) := by
    simpa only [turn_zero] using (turn_time e j W).tendsto 0
  exact h.comp_tendsto ht

theorem twice_germ (h : f₁ =ᶠ[𝓝 W] f₂) (e : Link N) (j : Fin 3) :
    diff e j (diff e j f₁) W = diff e j (diff e j f₂) W :=
  diff_germ ((eventually_eventually_nhds.mpr h).mono fun _ hy => diff_germ hy e j) e j

end

theorem data_germ {E F a₁ a₂ : Config N → ℝ} {u v y₁ y₂ : ℕ → Config N → ℝ}
    (he : E =ᶠ[𝓝 W] F) (ha : a₁ W = a₂ W) (hu : ∀ i, u i =ᶠ[𝓝 W] v i)
    (hy : ∀ i, y₁ i W = y₂ i W) :
    WKB.dataAt W E a₁ u y₁ = WKB.dataAt W F a₂ v y₂ := by
  simp only [WKB.dataAt,Microscopic.pairing,lap,diff_germ he,twice_germ he,ha,
    fun i => diff_germ (hu i),fun i => twice_germ (hu i),hy]

namespace Interior

theorem transport (h : Interior U W s) (hs : 0 < s) (J : ℕ) :
    Slab.Transport (WKB.dataAt W ((fields U).action U s) (phaseSlope U s)
      (fun k => (fields U).coeff U k s) (fun k => coeffSlope U k s)) J (Micro.edges N) s := by
  rw [data_germ (v := fun k => coeff U k s) (y₂ := fun k => coeffTime U k s)
    h.phase_germ (h.phase_time hs) h.coeff_germ (h.coeff_time hs)]
  exact h.safe.transport hs J

theorem action_bound (h : Interior U W s) (hs : 0 < s) (e : Link N) (j : Fin 3) :
    |diff e j ((fields U).action U s) W| ≤ 1/s := by
  rw [diff_germ h.phase_germ]
  have he : diff e j (action U s) W = drive (inputs U W s) (e,j) / s :=
    (h.safe.domain.action_diff e j).deriv
  rw [he,abs_div,abs_of_pos hs]
  exact div_le_div_of_nonneg_right (h.safe.domain.drive_bound e j) hs.le

theorem first (h : Interior U W s) (n : ℕ) (e : Link N) (j : Fin 3) :
    diff e j ((fields U).coeff U n s) W =
      s^n * leftD (e,j) (normalized n) (inputs U W s) :=
  (diff_germ (h.coeff_germ n) e j).trans (h.safe.coeff_first n e j)

theorem second (h : Interior U W s) (n : ℕ) (e : Link N) (j : Fin 3) :
    diff e j (diff e j ((fields U).coeff U n s)) W =
      s^n * leftD (e,j) (leftD (e,j) (normalized n)) (inputs U W s) :=
  (twice_germ (h.coeff_germ n) e j).trans (h.safe.coeff_second n e j)

end Interior
end KS.Microscopic.Path
