import KSRefinement.ScalarGrid

/-!
# Uniform rank and zero-block estimates in a single color
-/
noncomputable section
namespace KS.Flat
open Cover Stencil Cube Torus Grid
open scoped Classical

abbrev Fine (N T k : ℕ) := Free (N*2^k) (T*2^k) (2^k)
abbrev Plaquette (N T : ℕ) := Point N T × Fin 3 × Fin 3

def down (N T k : ℕ) (A : Fine N T k → ℝ) : Bond N T → ℝ :=
  readGrid N T (raw^[k] (extend A))

def up (N T k : ℕ) (B : Bond N T → ℝ) : Fine N T k → ℝ :=
  readFree _ _ _ (sectionMap k (liftGrid B))

def faces (N T k : ℕ) (A : Fine N T k → ℝ) : Plaquette (N*2^k) (T*2^k) → ℝ :=
  readGrid _ _ (curl (extend A))

theorem down_rows (N T k : ℕ) : Rows (down N T k) :=
  (read_rows _ _ _).comp ((raw_rows.iterate k).comp (extend_rows _ _ _))

theorem up_rows (N T k : ℕ) : Rows (up N T k) :=
  (readFree_rows _ _ _).comp ((section_rows k).comp (lift_rows _ _ _))

theorem curl_rows : Rows curl := fun f =>
  (((Form.read (f.1,f.2.1)).add (Form.read (step f.1 f.2.1,f.2.2))).sub
    (Form.read (step f.1 f.2.2,f.2.1))).sub (Form.read (f.1,f.2.2))

theorem faces_rows (N T k : ℕ) : Rows (faces N T k) :=
  (read_rows _ _ _).comp (curl_rows.comp (extend_rows _ _ _))

variable {N T k : ℕ} [NeZero N] [NeZero T]

theorem lift_down (A : Fine N T k → ℝ) :
    liftGrid (down N T k A) = raw^[k] (extend A) :=
  lift_read (Periodic.raw (lift_periodic _))

theorem extend_up (B : Bond N T → ℝ) (k : ℕ) :
    extend (up N T k B) = sectionMap k (liftGrid B) :=
  extend_read ((lift_periodic B).sectionMap k) (section_tree k _)

theorem down_up (B : Bond N T → ℝ) (k : ℕ) : down N T k (up N T k B) = B := by
  rw [down,extend_up,raw_section,read_lift]

theorem up_bound (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B : Bond N T → ℝ,
      Decay.mass (up N T k B) ≤ D * Decay.mass B := by
  obtain ⟨D,hd,h⟩ := section_energy k
  refine ⟨D,hd,?_⟩
  intro N T _ _ B
  rw [← extend_mass,extend_up,← lift_mass B]
  exact h N T _ (lift_periodic B)

theorem zero_bound (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ A : Fine N T k → ℝ,
      down N T k A = 0 → Decay.mass A ≤ D * Decay.mass (faces N T k A) := by
  obtain ⟨D,hd,h⟩ := kernel_energy k
  refine ⟨D,hd,?_⟩
  intro N T _ _ A ha
  have hb : raw^[k] (extend A) = 0 := by rw [← lift_down,ha]; rfl
  rw [← extend_mass A]
  exact h N T _ (lift_periodic _) (extend_slice (by positivity) (dvd_mul_left ..)
    (dvd_mul_left ..) A) hb

end KS.Flat
