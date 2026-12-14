import KSRefinement.TorusStencil

/-!
# Uniform bounds on the flat section and the curl filling

The constants precede the choice of the periods. There is no exclusion
of zero momentum and no assumption about which side is longer.
-/
noncomputable section
namespace KS.Flat
open Cover Grid Finset

theorem section_energy (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B : Cochain,
      Periodic N T B → energy (N*2^k) (T*2^k) (sectionMap k B) ≤ D * energy N T B := by
  obtain ⟨D,hd,h⟩ := stencil_energy (s := 2^k) (section_rows k)
  refine ⟨D,hd,?_⟩
  intro N T _ _ B hb
  apply h N T _ (fun x => move (site x) B) _ (energy_nonneg _ _ _) (hb.sectionMap k)
  · rintro ⟨v,i⟩
    refine energy_subset hb (fun x : Point N T => site x + v) ?_ i
    intro x y he
    simpa only [Function.comp_apply,project_add,project_site,add_left_inj] using he
  exact fun x => section_shift k (site x) B

theorem error_energy (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ A : Cochain,
      Periodic (N*2^k) (T*2^k) A →
      energy (N*2^k) (T*2^k) (error k A) ≤ D * energy (N*2^k) (T*2^k) (curl A) := by
  obtain ⟨D,hd,h⟩ := stencil_energy (s := 2^k) (filling_rows k)
  refine ⟨D,hd,?_⟩
  intro N T _ _ A ha
  have he : Periodic (N*2^k) (T*2^k) (error k A) := by
    apply of_anchor_move (by positivity)
    intro v hv
    rw [← error_shift,ha.move_eq (project_smul hv _)]
  apply h N T _ (fun x => moveFace ((2^k:ℕ) • site x) (curl A)) _ (energy_nonneg _ _ _) he
  · rintro ⟨v,i⟩
    exact energy_subset ha.curl (fun x : Point N T => (2^k:ℕ) • site x + v)
      (spread_inj (by positivity) v) i
  exact fun x => filling_shift k (site x) A

theorem kernel_energy (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ A : Cochain,
      Periodic (N*2^k) (T*2^k) A → OnSlice (2^k) A → raw^[k] A = 0 →
      energy (N*2^k) (T*2^k) A ≤ D * energy (N*2^k) (T*2^k) (curl A) := by
  obtain ⟨D,hd,h⟩ := error_energy k
  refine ⟨D,hd,?_⟩
  intro N T _ _ A ha hs hb
  have he : copy (2^k) 0 = 0 := map_zero (copy_rows _).linear
  simpa only [error,fix_of_slice (by positivity : 0 < 2^k) hs,hb,he,sub_zero] using h N T A ha

end KS.Flat
