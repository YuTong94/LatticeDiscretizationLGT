import KSRefinement.SpatialDecay

/-!
# Spatial envelopes on colored edge arrays

The size is the spatial sum divided by the number of sites. This
normalization is preserved when copying over the children of a cell.
-/
noncomputable section
namespace KS.Reconstruction.Spatial
open Flat KS.Grid Cover Wilson Decay Finset Real Tile Tile.Box Tile.ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T M P s n i j l k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {μ r a b C D : ℝ}
variable {I J : Type} {pos : I → Center N T} {v w : I → ℝ} {f g : Vertex N → ℝ}

theorem Envelope.mono (h : Envelope f C) (hc : C ≤ D) : Envelope f D :=
  ⟨h.nonneg,h.total.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))⟩

theorem Envelope.scale (h : Envelope f C) (ha : 0 ≤ a) :
    Envelope (fun y => a * f y) (a*C) := by
  refine ⟨fun _ => mul_nonneg ha (h.nonneg _),?_⟩
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h.total ha

theorem Envelope.add (h : Envelope f C) (h' : Envelope g D) :
    Envelope (fun y => f y + g y) (C+D) := by
  refine ⟨fun _ => add_nonneg (h.nonneg _) (h'.nonneg _),?_⟩
  rw [sum_add_distrib,mul_add]
  exact add_le_add h.total h'.total

def Spread (pos : I → Center N T) (v : I → ℝ) (C : ℝ) :=
  ∃ f, Envelope f C ∧ ∀ i, |v i| ≤ f (foot (pos i))

omit [NeZero T] in
theorem Spread.mono (h : Spread pos v C) (hc : C ≤ D) : Spread pos v D := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf.mono hc,he⟩

omit [NeZero T] in
theorem Spread.smul (h : Spread pos v C) (a : ℝ) : Spread pos (a • v) (|a| * C) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨_,hf.scale (abs_nonneg a),fun i => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (he _) (abs_nonneg _)

omit [NeZero T] in
theorem Spread.scale (h : Spread pos v C) (ha : 0 ≤ a) : Spread pos (a • v) (a*C) := by
  simpa only [abs_of_nonneg ha] using h.smul a

omit [NeZero T] in
theorem Spread.zero (pos : I → Center N T) (hc : 0 ≤ C) : Spread pos 0 C := by
  refine ⟨fun _ => 0,⟨fun _ => le_rfl,?_⟩,fun _ => by simp⟩
  simpa using mul_nonneg (sq_nonneg (N:ℝ)) hc

omit [NeZero T] in
theorem Spread.add (h : Spread pos v C) (h' : Spread pos w D) :
    Spread pos (v+w) (C+D) := by
  obtain ⟨f,hf,h₁⟩ := h
  obtain ⟨g,hg,h₂⟩ := h'
  exact ⟨_,hf.add hg,fun i => (abs_add_le ..).trans (add_le_add (h₁ i) (h₂ i))⟩

omit [NeZero T] in
theorem Spread.unit [DecidableEq I] (pos : I → Center N T) (i : I) :
    Spread pos (Flat.unit i) ((N:ℝ)⁻¹ ^ 2) := by
  let f (x : Vertex N) := if x = foot (pos i) then (1:ℝ) else 0
  refine ⟨f,⟨fun x => by unfold f; split <;> norm_num,?_⟩,?_⟩
  · have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    simp [f,← mul_pow,mul_inv_cancel₀ hn]
  intro j
  by_cases h : j = i
  · subst j
    simp [Flat.unit,f]
  simp only [Flat.unit,Pi.single_eq_of_ne h,abs_zero,f]
  split <;> norm_num

omit [NeZero T] in
theorem Spread.column (h : Spread pos v C) (e : Vertex N → I)
    (he : ∀ x, foot (pos (e x)) = x) :
    ∑ x, |v (e x)| ≤ (N:ℝ)^2*C := by
  obtain ⟨f,hf,hv⟩ := h
  exact (sum_le_sum (fun x _ => (hv (e x)).trans_eq (congrArg f (he x)))).trans hf.total

omit [NeZero P] in
theorem spread_output {v : Target M P → ℝ} (hf : Envelope f C)
    (hμ : 0 < μ) (hm : M = N*s) (hs : 0 < s) (hd : 0 ≤ D)
    (h : ∀ e, |v e| ≤ D * average μ f (parent N s e.1.1.2)) :
    Spread (coarsePos M P) v (D * (kernelCost μ * C)) :=
  ⟨_,((hf.averaged hμ).refine hm hs).scale hd,h⟩

end KS.Reconstruction.Spatial
