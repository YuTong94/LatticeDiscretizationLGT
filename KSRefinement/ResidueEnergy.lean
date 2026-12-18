import KSRefinement.CubeTree

/-!
# Decomposing a finite torus into half-open cubes

A sum over all fine sites is the sum over residue vectors and coarse
anchors. For any fixed displacement the translated anchors are still
distinct, including when the displacement wraps through a period.
-/
noncomputable section
namespace KS.Flat
open Cover Grid Finset

abbrev Residue (s : ℕ) := Fin 3 → Fin s

variable {N T s : ℕ} {I : Type}

def toSite (a : Residue s) : Site := fun i => ((a i).val : ℤ)

def spread (v : Site) (s : ℕ) (x : Point N T) : Point (N*s) (T*s) :=
  project _ _ (s • site x + v)

def locate (p : Residue s × Point N T) := spread (toSite p.1) s p.2

theorem as_residue (hs : 0 < s) (x : Site) : ∃ a : Residue s, toSite a = offset s x := by
  have h := Cube.off_range hs x
  let a : Residue s := fun i => ⟨(offset s x i).toNat,by have := h i; omega⟩
  exact ⟨a,funext fun i => Int.toNat_of_nonneg (h i).1⟩

variable [NeZero N] [NeZero T]

theorem spread_inj (hs : 0 < s) (v : Site) :
    Function.Injective (spread (N := N) (T := T) v s) := by
  intro x y h
  simp only [spread,project_add,add_left_inj] at h
  have hp := (Cube.split hs h).1
  simpa only [Cube.anchor_cell hs,project_site] using hp

theorem locate_bijective [NeZero s] :
    Function.Bijective (locate (N := N) (T := T) (s := s)) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro x
    obtain ⟨a,ha⟩ := as_residue (NeZero.pos s) (site x)
    refine ⟨(a,project N T (cell s (site x))),?_⟩
    simp only [locate,spread,ha,project_add,same_scale (project_site _) s]
    rw [← project_add,← Cube.origin,Cube.origin_add,project_site]
  simp only [Residue,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  ring

def Periodic (N T : ℕ) (A : Site × I → ℝ) : Prop :=
  ∀ x y, project N T x = project N T y → ∀ i, A (x,i) = A (y,i)

def energy (N T : ℕ) [NeZero N] [NeZero T] [Fintype I] (A : Site × I → ℝ) :=
  ∑ p : Point N T × I, A (site p.1,p.2)^2

variable [Fintype I]

theorem energy_nonneg (N T : ℕ) [NeZero N] [NeZero T] (A : Site × I → ℝ) :
    0 ≤ energy N T A := sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype I] in
theorem Periodic.sample {A : Site × I → ℝ} (h : Periodic N T A) (x : Site) (i : I) :
    A (site (project N T x),i) = A (x,i) := h _ _ (project_site _) _

theorem energy_subset {A : Site × I → ℝ} (h : Periodic N T A) {X : Type} [Fintype X]
    (g : X → Site) (hg : Function.Injective (project N T ∘ g)) (i : I) :
    ∑ x, A (g x,i)^2 ≤ energy N T A := by
  classical
  let f : X → Point N T × I := fun x => (project N T (g x),i)
  have hf : Function.Injective f := fun _ _ he => hg (congrArg Prod.fst he)
  have hs := sum_le_sum_of_subset_of_nonneg
    (f := fun p : Point N T × I => A (site p.1,p.2)^2)
    (subset_univ (univ.image f)) (fun _ _ _ => sq_nonneg _)
  rw [sum_image hf.injOn] at hs
  simpa only [f,h.sample] using! hs

theorem energy_cells [NeZero s] {A : Site × I → ℝ} (h : Periodic (N*s) (T*s) A) :
    energy (N*s) (T*s) A = ∑ a : Residue s, ∑ i : I,
      ∑ x : Point N T, A (s • site x + toSite a,i)^2 := by
  rw [energy,Fintype.sum_prod_type,← locate_bijective.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp only [locate,spread,h.sample]

end KS.Flat
