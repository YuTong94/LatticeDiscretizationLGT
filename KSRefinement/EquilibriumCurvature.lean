import KSRefinement.InteriorPlaquette

/-!
# Nonlinear curvature improvement for every period and every ratio

The error in the leading coefficient can be made arbitrarily small
at each fixed depth. A period enlargement supplies a consistent local
tree frame even on tori carrying nontrivial global holonomy.
-/
noncomputable section
namespace KS.Flat
open Axial Cube Cover Block Grid Real Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {D ε : ℝ}

theorem equilibrium_curvature (A : Interaction S) (hA : A.Regular) (k : ℕ)
    (hD : 0 < D) (he : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ {m B} {x : Source N T k → ℝ} {p δ},
      Trial.ColorInvariant S.μ (A.atRatio m) →
      0 < δ → δ ≤ s → Repeats N T B → Axial.Regular δ B → Equilibrium A m B x p (D*δ) →
      Axial.Regular ((plaquetteFactor S.c k + ε)*δ) (background N T k B x) := by
  obtain ⟨K,hK⟩ := interior_plaquette A hA k (by positivity : 0 < 6*D) he
  have hh := (hK.and (small_factor (6*D) (by norm_num : (0:ℝ) < 1/3))).and
    (small_factor (48*(640^k*(12*D+1))) zero_lt_one)
  obtain ⟨s,hs,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  refine ⟨s,hs,?_⟩
  intro N T _ _ m B x p δ hc hd hu hp hb ha v i j
  obtain ⟨⟨ht,h6⟩,h48⟩ := h (show δ ∈ Set.Ioc 0 s from ⟨hd,hu⟩)
  have h6' : 6*(D*δ) < 1/3 := by rwa [← mul_assoc]
  have h48' : 48*(640^k*(12*(D*δ)+δ)) < 1 := by linarith only [h48]
  let L := 2*(4*K+1)+1
  haveI : NeZero L := ⟨Nat.succ_ne_zero _⟩
  have hn : 2*(4*K+1) < N*L :=
    (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ (NeZero.pos N))
  have ht' : 2*(4*K+1) < T*L :=
    (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ (NeZero.pos T))
  have hp' := hp.enlarge (dvd_mul_right N L) (dvd_mul_right T L)
  let a := project (N*L) (T*L) (cell (2^k) v)
  let g := (patchFrame a B)⁻¹
  have hg : Period (N*L) (T*L) g := (patch_period a B).inverse
  have hl := ha.enlarge hA hp hb hd.le (by nlinarith only [h6',mul_pos hD hd]) h48' L
  have hf := hl.gauge hA hc hg hb hd.le h6' h48'
  rw [← mul_assoc] at hf
  have hr := ht (N*L) (T*L) hf (hp'.gauge hg) (hb.gauge g) v
    (tree_patch hp' hb hd.le hn ht' a) i j
  rw [background_spin hg,face_gauge,gap_conj,background,array_repeat] at hr
  exact hr

end KS.Flat
