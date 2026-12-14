import KSRefinement.ResidueEnergy
import KSRefinement.FlatKernel

/-!
# Squared norm of a stencil repeated in each cube

The bound depends on the finitely many rows in one cube. The argument
also covers a torus smaller than the support of a row.
-/
noncomputable section
namespace KS.Flat
open Cover Grid Stencil Finset

variable {N T s : ℕ} {I : Type}

theorem stencil_energy [NeZero s] {F : (I → ℝ) → Cochain} (hf : Rows F) :
    ∃ D : ℝ, 0 < D ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ (A : Cochain) (V : Point N T → I → ℝ) (M : ℝ), 0 ≤ M →
      Periodic (N*s) (T*s) A → (∀ i, ∑ x, (V x i)^2 ≤ M) →
      (∀ x, F (V x) = move (s • site x) A) → energy (N*s) (T*s) A ≤ D * M := by
  choose C hc h using fun a : Residue s => fun i : Fin 3 => (hf (toSite a,i)).energy
  let D := ∑ a, ∑ i, C a i
  have hd : 0 ≤ D := sum_nonneg fun a _ => sum_nonneg fun i _ => hc a i
  refine ⟨D+1,by positivity,?_⟩
  intro N T _ _ A V M hm ha hv he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hm)
  rw [energy_cells ha]
  simp only [D,sum_mul]
  refine sum_le_sum fun a _ => sum_le_sum fun i _ => ?_
  have hb := h a i _ V M hm hv
  simp only [he,move_apply] at hb
  exact hb

theorem Periodic.move_eq {A : Cochain} (h : Periodic N T A)
    {v : Site} (hv : project N T v = 0) : move v A = A := by
  funext e
  rcases e with ⟨x,i⟩
  rw [move_apply]
  exact h _ _ (by rw [project_add,hv,zero_add]) _

theorem of_move {A : Cochain} (h : ∀ v, project N T v = 0 → move v A = A) :
    Periodic N T A := by
  intro x y he i
  have hd := congrFun (h (x-y) (by rw [project_sub,he,sub_self])) (y,i)
  rwa [move_apply,sub_add_cancel] at hd

theorem of_anchor_move (hs : 0 < s) {A : Cochain}
    (h : ∀ v, project N T v = 0 → move (s • v) A = A) : Periodic (N*s) (T*s) A := by
  intro x y he i
  obtain ⟨ha,ho⟩ := Cube.split hs he
  have hx : s • (cell s x - cell s y) + y = x := by
    rw [smul_sub,← Cube.origin,← Cube.origin,sub_add_eq_add_sub,add_sub_assoc,
      Cube.residue,← ho,Cube.origin_add]
  have hd := congrFun (h (cell s x - cell s y) (by rw [project_sub,ha,sub_self])) (y,i)
  rwa [move_apply,hx] at hd

theorem Periodic.sectionMap {A : Cochain} (h : Periodic N T A) (k : ℕ) :
    Periodic (N*2^k) (T*2^k) (Flat.sectionMap k A) :=
  of_anchor_move (by positivity) fun v hv => by rw [← section_shift,h.move_eq hv]

theorem Periodic.raw {k : ℕ} {A : Cochain} (h : Periodic (N*2^k) (T*2^k) A) :
    Periodic N T (Flat.raw^[k] A) :=
  of_move fun v hv => by rw [← raw_group_shift,h.move_eq (project_smul hv _)]

theorem Periodic.curl {A : Cochain} (h : Periodic N T A) : Periodic N T (Cover.curl A) := by
  intro x y he i
  have hp (j : Fin 3) : project N T (step x j) = project N T (step y j) := by
    rw [project_step,he,project_step]
  simp only [Cover.curl,h _ _ he,h _ _ (hp _)]

end KS.Flat
