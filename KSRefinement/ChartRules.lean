import KSRefinement.StepIntegral

/-!
# Uniform single-step estimates

Choose the starting grid after fixing the physical parameters and
the regularity constants. Uniformity in the incoming ratio comes
from the triangular coefficient iteration.
-/
noncomputable section
namespace KS.Tile
open Trial Block Transport

variable {N T : ℕ} [NeZero N] [NeZero T] {p : PhysicalParameters N}
  {S : Schedule} {F : Interaction S} {c b : ℝ}

structure Charts (p : PhysicalParameters N) (T : ℕ) [NeZero T]
    {S : Schedule} (F : Interaction S) (c b : ℝ) where
  i₀ : ℕ
  C : ℝ
  γ : ℝ
  z : ℝ
  D : ℝ
  V : ℝ
  H : ℝ
  slab : 0 ≤ C
  exit : 0 < γ
  box : 0 < z
  rows : 0 ≤ D
  size : 0 ≤ V
  derivatives : 0 ≤ H
  seed : ∀ n ≥ i₀, ∀ a, a = c ∨ a = b →
    Nonempty (SeedData p T n S.μ F.atRatio a C γ H)
  first : ∀ i j, i₀ ≤ j → j < i → i < j+S.k →
    Nonempty (StepData N T i j 0 S.μ (p.G*p.L) F.atRatio b c z D V H)
  full : ∀ j ≥ i₀, ∀ r,
    Nonempty (StepData N T (j+S.k) j r S.μ (p.G*p.L) F.atRatio c c z D V H)

theorem Charts.rules (h : Charts p T F c b) (hf : F.Regular) :
    ∃ i₀ A, 0 ≤ A ∧ Rules p.model T S.k i₀ S.μ (p.G*p.L) F.atRatio c b A := by
  have hr := mul_pos p.coupling_pos p.length_pos
  obtain ⟨B,hb,hv⟩ := uniform_jet F hf
  obtain ⟨A,τ,ha,ht,hu,hA⟩ := Shell.canonical_fifth_order h.box h.rows
  obtain ⟨n₀,hn⟩ := small_coupling N (p.G*p.L) ht
  let a := startCost p T h.C h.γ h.H B
  let d := groupedCost N T S.k (p.G*p.L) A h.V h.H B
  have h₀ : 0 ≤ a := startCost_nonneg p T h.slab h.exit h.derivatives hb.le
  refine ⟨max h.i₀ n₀,max a d,h₀.trans (le_max_left ..),?_⟩
  have normal (i j r : ℕ) (w : ℝ) (hij : j ≤ i) (hi : i ≤ j+S.k) (hj : n₀ ≤ j)
      (s : StepData N T i j r S.μ (p.G*p.L) F.atRatio w c h.z h.D h.V h.H) :
      integrate N T i j r S.μ (p.G*p.L) F.atRatio w c (max a d) :=
    Ratio.weaken (s.integrate hA ha S.positive hr h.derivatives hb.le (hv _) hi
      (hn i (hj.trans hij)) ((hn j hj).trans hu)) (residual_mono N i (le_max_right a d))
  constructor
  · intro i hi w hw
    obtain ⟨hi₀,hi'⟩ := max_le_iff.mp hi
    obtain ⟨s⟩ := h.seed i hi₀ w hw
    exact Ratio.weaken (s.initial S.positive h.slab h.exit h.derivatives hb.le (hv 0)
      ((hn i hi').trans hu)) (residual_mono N i (le_max_left a d))
  · intro i j hj hij hi
    obtain ⟨hj₀,hj'⟩ := max_le_iff.mp hj
    exact normal i j 0 b hij.le hi.le hj' (h.first i j hj₀ hij hi).some
  intro j hj r
  obtain ⟨hj₀,hj'⟩ := max_le_iff.mp hj
  exact normal (j+S.k) j r c (Nat.le_add_right ..) le_rfl hj' (h.full j hj₀ r).some

end KS.Tile
