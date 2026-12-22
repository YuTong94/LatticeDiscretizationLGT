import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Forward trajectories for a compactly supported vector field

Picard–Lindelöf on an arbitrarily long finite interval applies once the radius
is chosen using the global speed bound. Grönwall makes the choices compatible.
-/

noncomputable section
namespace KS.GlobalODE
open Set Filter Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : E → E} {f g : ℝ → E} {K : ℝ≥0}

def SolvesOn (v : E → E) (f : ℝ → E) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt f (v (f t)) s t

theorem SolvesOn.mono {s t : Set ℝ} (hf : SolvesOn v f s) (ht : t ⊆ s) :
    SolvesOn v f t := fun x hx => (hf x (ht hx)).mono ht

theorem estimate (hv : LipschitzWith K v) {b : ℝ}
    (hf : SolvesOn v f (Icc 0 b)) (hg : SolvesOn v g (Icc 0 b)) (hb : 0 ≤ b) :
    dist (f b) (g b) ≤ dist (f 0) (g 0) * Real.exp (K * b) := by
  have hd {u : ℝ → E} (h : SolvesOn v u (Icc 0 b)) (t : ℝ) (ht : t ∈ Ico 0 b) :
      HasDerivWithinAt u (v (u t)) (Ici t) t :=
    (h t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  simpa only [sub_zero] using dist_le_of_trajectories_ODE (v := fun _ => v) (fun _ => hv)
    (fun t ht => (hf t ht).continuousWithinAt) (hd hf)
    (fun t ht => (hg t ht).continuousWithinAt) (hd hg) le_rfl b (right_mem_Icc.mpr hb)

theorem unique (hv : LipschitzWith K v) (hf : SolvesOn v f (Ici 0))
    (hg : SolvesOn v g (Ici 0)) (he : f 0 = g 0) {t : ℝ} (ht : 0 ≤ t) : f t = g t := by
  have h := estimate hv (hf.mono Icc_subset_Ici_self) (hg.mono Icc_subset_Ici_self) ht
  simpa [he] using h

variable [CompleteSpace E]

/-- All finite windows can be covered by increasing the Picard ball. -/
theorem exists_flow (hc : ContDiff ℝ 1 v) (hs : HasCompactSupport v) :
    ∃ Φ : ℝ → E → E, (∀ x, Φ 0 x = x) ∧
      (∀ x, SolvesOn v (fun t => Φ t x) (Ici 0)) ∧ (∀ t, Continuous (Φ t)) := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hc one_ne_zero
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hc.continuous
  have hC₀ := (norm_nonneg _).trans (hC 0)
  have window (x : E) (b : ℝ) : ∃ u : ℝ → E, u 0 = x ∧ SolvesOn v u (Icc 0 (max b 0)) := by
    have h : IsPicardLindelof (fun _ => v)
        (⟨0, le_rfl, le_max_right ..⟩ : Icc (0 : ℝ) (max b 0)) x
        ⟨C * max b 0, mul_nonneg hC₀ (le_max_right ..)⟩ 0 ⟨C, hC₀⟩ K :=
      { lipschitzOnWith := fun _ _ => hK.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ x _ => hC x
        mul_max_le := by
          change C * max (max b 0 - 0) (0 - 0) ≤ C * max b 0 - ↑(0 : NNReal)
          simp }
    exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose u init sol using window
  let Φ := fun t x => u x t (max t 0)
  have agree (x : E) (b t : ℝ) (ht : t ∈ Icc 0 b) : Φ t x = u x b t := by
    have h := estimate hK
      ((sol x t).mono (Icc_subset_Icc le_rfl (le_max_left ..)))
      ((sol x b).mono (Icc_subset_Icc le_rfl (ht.2.trans (le_max_left ..)))) ht.1
    simpa [Φ, max_eq_left ht.1, init] using h
  have hΦ (x : E) : SolvesOn v (fun t => Φ t x) (Ici 0) := by
    intro t ht
    have ht' : t < t+1 := lt_add_one t
    have hs' : Icc 0 (t+1) ∈ 𝓝[Ici 0] t :=
      inter_mem_nhdsWithin _ (Iic_mem_nhds ht')
    have hd := (sol x (t+1)).mono (Icc_subset_Icc le_rfl (le_max_left (t+1) 0)) t ⟨ht,ht'.le⟩
    dsimp only
    rw [agree x (t+1) t ⟨ht,ht'.le⟩]
    exact (hd.mono_of_mem_nhdsWithin hs').congr_of_eventuallyEq
      (Filter.mem_of_superset hs' fun y hy => agree x _ y hy) (agree x _ t ⟨ht,ht'.le⟩)
  refine ⟨Φ, by simp [Φ, init], hΦ, fun t => ?_⟩
  by_cases ht : 0 ≤ t
  · apply LipschitzWith.continuous (K := (Real.exp (K * t)).toNNReal)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
    simpa [Φ, init] using estimate hK ((hΦ x).mono Icc_subset_Ici_self)
      ((hΦ y).mono Icc_subset_Ici_self) ht
  · simpa [Φ, max_eq_right (le_of_not_ge ht), init] using! (continuous_id : Continuous (id : E → E))

end KS.GlobalODE
