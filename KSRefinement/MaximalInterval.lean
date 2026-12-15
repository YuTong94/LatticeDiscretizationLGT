import KSRefinement.MaximalPlane

/-!
# Maxima over the closed unit time interval

The index type can include all the sites of the grid and a previous
time interval. Only the maximum of the scalar family needs to vary
continuously for the next application.
-/
noncomputable section
namespace KS.Maximal
open MeasureTheory Set Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I J : Type} {m k : ℕ} {a b c r : ℝ} {f g : Ω → ℝ}

structure Attains (f : I → ℝ) (a : ℝ) : Prop where
  le : ∀ i, |f i| ≤ a
  eq : ∃ i, |f i| = a

theorem Attains.nonneg {F : I → ℝ} (h : Attains F a) : 0 ≤ a := by
  obtain ⟨i,hi⟩ := h.eq
  exact (abs_nonneg _).trans_eq hi

theorem Attains.scale {F : I → ℝ} (h : Attains F a) (hb : 0 ≤ b) :
    Attains (fun i => b * F i) (b*a) := by
  obtain ⟨i,hi⟩ := h.eq
  refine ⟨fun j => ?_,i,?_⟩
  · rw [abs_mul,abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (h.le _) hb
  rw [abs_mul,abs_of_nonneg hb,hi]

theorem Attains.pi [Fintype I] [Nonempty I] (f : I → ℝ) : Attains f ‖f‖ := by
  obtain ⟨i,hi⟩ := pi_attain f
  exact ⟨fun j => norm_le_pi_norm f j,i,hi.symm⟩

def peak (f : ℝ → ℝ) := ⨆ u : unitInterval, |f u|

theorem peak_continuous {X : Type} [TopologicalSpace X] {f : ℝ → X → ℝ}
    (h : Continuous (fun p : ℝ × X => f p.1 p.2)) :
    Continuous (fun x => peak (fun t => f t x)) := by
  let F : C(X × unitInterval, ℝ) :=
    ⟨fun p => f p.2 p.1,h.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)⟩
  have hh : (fun x => peak (fun t => f t x)) = fun x => ‖F.curry x‖ := by
    ext x
    rw [ContinuousMap.norm_eq_iSup_norm]
    rfl
  rw [hh]
  exact F.curry.continuous.norm

theorem peak_attain {f : ℝ → ℝ} (hf : Continuous f) :
    Attains (fun u : unitInterval => f u) (peak f) := by
  obtain ⟨u,hu,he⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hf.abs.continuousOn
  have h (v : unitInterval) : |f v| ≤ |f u| := he v.property
  have he' : peak f = |f u| := le_antisymm (ciSup_le h)
    (le_ciSup (show BddAbove (range fun v : unitInterval => |f v|)
      from ⟨|f u|,Set.forall_mem_range.mpr h⟩) (⟨u,hu⟩ : unitInterval))
  rw [he']
  exact ⟨h,⟨u,hu⟩,rfl⟩

theorem Attains.interval {F : ℝ → I → ℝ} {A : ℝ → ℝ} (hA : Continuous A)
    (h : ∀ t ∈ Icc (0:ℝ) 1, Attains (F t) (A t)) :
    Attains (fun z : unitInterval × I => F z.1 z.2) (peak A) := by
  have hp := peak_attain hA
  refine ⟨fun z => (h _ z.1.property).le z.2 |>.trans ((le_abs_self _).trans (hp.le z.1)),?_⟩
  obtain ⟨u,hu⟩ := hp.eq
  obtain ⟨i,hi⟩ := (h _ u.property).eq
  exact ⟨(u,i),hi.trans ((abs_of_nonneg (h _ u.property).nonneg).symm.trans hu)⟩

end KS.Maximal
