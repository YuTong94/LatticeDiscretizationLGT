import KSRefinement.ConcreteStep

/-!
# The trace criterion with explicit shell functions

Neither a representation of a mass by a second probability space nor
a choice of an energy or loop coefficients is an input to this theorem.
-/
noncomputable section
namespace KS.PhysicalParameters
open Tile Trial Block
set_option synthInstance.maxSize 1024

variable {N T : ℕ} [NeZero N] [NeZero T] (p : PhysicalParameters N)
  {S : Schedule} {F : Interaction S} {c b B q K D : ℝ} {γ : List Wilson.Rectangle}

theorem concrete_trace {i₀ : ℕ} {C δ A H : ℝ}
    (hf : F.Regular) (Q : ∀ k, ShellChart F k)
    (hs : ∀ m, ColorInvariant S.μ (F.atRatio m))
    (hC : 0 ≤ C) (hδ : 0 < δ) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (seed : ∀ n ≥ i₀, ∀ w, w = c ∨ w = b →
      Nonempty (SeedData p T n S.μ F.atRatio w C δ H))
    (first : ∀ i j, i₀ ≤ j → j < i → i < j+S.k →
      StepEstimates N T i j 0 (Q (i-j)) (p.G*p.L) b c A H)
    (full : ∀ j ≥ i₀, ∀ m,
      StepEstimates N T (j+S.k) j m (Q (j+S.k-j)) (p.G*p.L) c c A H)
    (hw : p.model.Success T γ F (p.G*p.L) c b B q K D)
    (hc : 0 < c) (hb : c ≤ b) (hB : 0 ≤ B) (hq : 0 < q)
    (basis : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (basis n)).re) p.L p.a₀ := by
  have hr := mul_pos p.coupling_pos p.length_pos
  obtain ⟨z,hz,n,hn⟩ := common_shell N S.k (fun s => (Q s).P) hr hc hb
  refine p.fiber_trace (i₀ := max i₀ n) (fun k => (Q k).R) hf hC hδ hz hA
    (by norm_num : (0:ℝ) ≤ 9) hH (fun i hi => seed i ((le_max_left ..).trans hi))
    ?_ ?_ hw hc hb hB hq basis
  · intro i j hj hij hi
    obtain ⟨hj',hj''⟩ := max_le_iff.mp hj
    exact (first i j hj' hij hi).expansion hij.le hr hc (hc.trans_le hb) hz
      (hn i j hj'' hij.le (by omega) b (Or.inl rfl)) (hs 0)
  intro j hj m
  obtain ⟨hj',hj''⟩ := max_le_iff.mp hj
  exact (full j hj' m).expansion (Nat.le_add_right j S.k) hr hc hc hz
    (hn _ _ hj'' (Nat.le_add_right j S.k) (by omega) c (Or.inr rfl)) (hs m)

end KS.PhysicalParameters
