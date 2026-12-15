import KSRefinement.MeshInterpolation

/-!
# Cutoff comparison of a single normalized Taylor derivative

The finite tori may have comparison constants growing subexponentially
in the side length. Choose the period proportional to the common
refinement depth, independently of both initial cutoffs.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Axial Cover Trial Block Rooted Iteration Envelope Decay Smooth Finset Filter Topology
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m l : ℕ} {s μ : ℝ}
  {Q : ShellChart A k} {Y : Q.Assignment} {a : KernelCost} {u : ℕ → ℝ} {v : Jets}

open Real
variable {p q : ℝ} {d : Degree 5}

def Assignment.cubicJet (Y : Q.Assignment) (m i : ℕ) (d : Degree 5) : Form LogField d.k :=
  iteratedFDeriv ℝ d.k (Y.approximant m d.ell i) 0

def Assignment.coverJet (Y : Q.Assignment) (m : ℕ) (d : Degree 5) : Form LogField d.k :=
  iteratedFDeriv ℝ d.k (Y.backgroundRoot m d.ell) 0

def Assignment.PeriodicRate (Y : Q.Assignment) (p : ℝ) (d : Degree 5) : Prop :=
  ∃ u : ℕ → ℝ, Subexponential u ∧ ∀ i j n b,
    ‖Y.cubicJet (i+S.k*n) b d - Y.cubicJet (j+S.k*n) b d‖ ≤
      u b * ((S.s:ℝ)^(-p))^n

theorem CoverControl.cubic_error (H : CoverControl Y) (hs : 0 < s) (hu : Subexponential u)
    (hb : PeriodicBounds Y 14 s u) :
    ∃ a : KernelCost, ∀ m d i, ‖Y.coverJet m d - Y.cubicJet m i d‖ ≤
      a.size * exp (-a.rate*i) := by
  obtain ⟨r,hr,a,h⟩ := H.convergence (n := 13) hs hu hb
  refine ⟨a,fun m d i => ?_⟩
  have := d.budget
  have := d.minDeg
  have hl : d.ell ∈ range 6 := mem_range.mpr (by omega)
  have hk : d.k ≤ 13 := by omega
  have hc := (h m d.ell hl 0 (by simpa using hr.le)).2 i
  have hg := (hb m d.ell hl i 0 (by simpa using hs)).lower (show d.k ≤ 14 by omega)
  have he := iteratedFDeriv_add_apply' (hc.lower hk).smooth hg.smooth
  simp only [sub_add_cancel] at he
  rw [Assignment.coverJet,Assignment.cubicJet,he,add_sub_cancel_right]
  exact hc.estimate d.k hk

theorem CoverControl.cover_rate (H : CoverControl Y) (hs : 0 < s) (hu : Subexponential u)
    (hb : PeriodicBounds Y 14 s u) (h : Y.PeriodicRate p d) (hq : 0 < q) (hl : q < p) :
    MeshRate S q (fun m => Y.coverJet m d) := by
  obtain ⟨a,ha⟩ := H.cubic_error hs hu hb
  obtain ⟨v,hv,h⟩ := h
  let b : KernelCost := ⟨a.rate,a.size+a.size,a.pos,add_nonneg a.nonneg a.nonneg⟩
  obtain ⟨C,hc,hC⟩ := hv.choose_period b (S.logRate_pos hq) (S.logRate_lt hl)
  refine ⟨C,hc,fun i j n => ?_⟩
  rw [← S.logRate_exp]
  refine hC n _ fun t => ?_
  let I := i+S.k*n
  let J := j+S.k*n
  rw [S.logRate_exp]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Y.cubicJet I t d) _).trans ?_
  have hj := ha J d t
  rw [norm_sub_rev] at hj
  have he := (norm_sub_le_norm_sub_add_norm_sub (Y.cubicJet I t d) (Y.cubicJet J t d)
    (Y.coverJet J d)).trans (add_le_add (h i j n t) hj)
  exact (add_le_add (ha I d t) he).trans_eq (by simp only [b]; ring)

theorem CoverControl.normalized_rate (H : CoverControl Y) (hs : 0 < s) (hu : Subexponential u)
    (hb : PeriodicBounds Y 14 s u) (h : Y.PeriodicRate p d) (hq : 0 < q) (hl : q < p) :
    MeshRate S q (fun m => Y.taylorForm m d) := by
  obtain ⟨C,hc,hC⟩ := H.cover_rate hs hu hb h hq hl
  refine ⟨C,hc,fun i j n => ?_⟩
  have h₁ : 1 ≤ (d.k.factorial:ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  simp only [Assignment.taylorForm]
  rw [← smul_sub,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (d.k.factorial:ℝ)⁻¹)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h₁)).trans (hC i j n)

end KS.Tile.ShellChart
