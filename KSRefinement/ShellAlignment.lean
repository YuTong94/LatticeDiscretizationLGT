import KSRefinement.RootComparison
import KSRefinement.ShellPairTail

/-!
# Comparing paired sources between charts

Identify the inside coordinates and the inside scalar roots. The only
background comparison concerns scalar root values at corresponding
increments. No comparison of the exterior coordinates is assumed.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Trial Block Grid Decay Finset Real
open scoped Classical
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {k m N T M P : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {U : SpaceTime N T} {V : SpaceTime M P} (Q : ShellChart A k)
  {z : Point N T} {y : Point M P} {R C η : ℝ}

abbrev LocalAxis (k : ℕ) (z : Point N T) (R : ℝ) :=
  Shell.LocalIndex (finePos N T k) (Flat.position z) R

abbrev LocalRoot (k : ℕ) (z : Point N T) (R : ℝ) :=
  Shell.LocalIndex (tiltPos N T k) (Flat.position z) (2*R)

structure Alignment (k : ℕ) (z : Point N T) (y : Point M P) (R : ℝ) where
  axis : LocalAxis k z R ≃ LocalAxis k y R
  roots : LocalRoot k z R ≃ LocalRoot k y R
  center : ∀ i, pairRoot N T k i.val = z ↔ pairRoot M P k (axis i).val = y

namespace Alignment

def rel (b : Alignment k z y R) (i : Source N T k) (j : Source M P k) :=
  ∃ a, a.val = i ∧ (b.axis a).val = j

theorem within (b : Alignment k z y R) (i j) (h : b.rel i j) :
    dist (Flat.position z) (finePos N T k i) ≤ R ∧
      dist (Flat.position y) (finePos M P k j) ≤ R := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨a.property,(b.axis a).property⟩

end Alignment

def MatchedTerms (m : ℕ) (U : SpaceTime N T) (V : SpaceTime M P)
    (b : Alignment k z y R) (d : ℕ) (η C : ℝ) :=
  ∀ j < d, ∀ r, ScalarMatch b.rel (C * exp (-η*R))
    (Q.term m U j r.val) (Q.term m V j (b.roots r).val)

theorem matched_tensors (hA : A.Regular) (hR : Q.R.Adequate) (hη : 0 < η) (hc : 0 ≤ C) :
    ∃ a : KernelCost,
    ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m,
    ∀ U : SpaceTime N T, ∀ V : SpaceTime M P, Q.near U → Q.near V →
    ∀ z : Point N T, ∀ y : Point M P, ∀ R ≥ 0, ∀ b : Alignment k z y R, ∀ d ≤ 4,
      Q.MatchedTerms m U V b d η C →
      Shell.TensorMatch b.rel (exp (-a.rate*R)) a.size (Q.tilt m U) (Q.tilt m V) d := by
  obtain ⟨a,ha⟩ := Q.root_control hA hR 8
  let θ := min (sumRate 8 a.rate / 2) (η/2^8/3)
  have hs := sumRate_pos 8 a.pos
  have ht : 0 < θ := lt_min (half_pos hs) (by positivity)
  have hl : 2*θ ≤ sumRate 8 a.rate := by
    linarith [show θ ≤ sumRate 8 a.rate/2 from min_le_left ..]
  have hu : 3*θ ≤ η/2^8 := by linarith [show θ ≤ η/2^8/3 from min_le_right ..]
  obtain ⟨G,hg,h⟩ := tilt_growth k ht
  refine ⟨⟨θ,compareCost a 8 C G,ht,compareCost_nonneg _ _ hc hg.le⟩,?_⟩
  intro N T M P _ _ _ _ m U V hU hV z y R hr b d hd hm j hj n hn hn' w w' hw
  rw [Q.tilt_eq (Q.regular hU),Q.tilt_eq (Q.regular hV)]
  exact coordinate_root_compare ht.le hl hc hr (h N T) (h M P) (ha N T m j U hU)
    (ha M P m j V hV) b.roots hu (hm j hj) b.within _ _ w w' hn (by omega) hw

theorem uniform_tests (hA : A.Regular) (hR : Q.R.Adequate) :
    ∃ s D : ℝ, 0 < s ∧ 0 ≤ D ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m,
      ∀ U : SpaceTime N T, Axial.Regular s (lift U) →
      Q.near U ∧ Shell.TensorBound (Q.tilt m U) D ∧
      ∀ j ∈ range 5, Shell.RegularTest 10 (Q.tilt m U j) := by
  obtain ⟨a,ha⟩ := Q.pair_control hA hR 10
  obtain ⟨s,M,hs,_,hh⟩ := Q.uniform_perturbation hA hR
  refine ⟨min s (Q.P.σ/2),a.size,lt_min hs (half_pos Q.P.small),a.nonneg,?_⟩
  intro N T _ _ m U hu
  have hx : Q.near U := hu.weaken (min_le_right ..)
  have hv := hh N T m U (hu.weaken (min_le_left ..))
  refine ⟨hx,?_,fun j hj => (Shell.Perturbation.terms hv j hj).test⟩
  intro j _ n hn hl w
  let i : Fin n := ⟨0,hn⟩
  simpa only [dist_self,mul_zero,exp_zero,mul_one] using ha N T m j U hx n hl w i i 0


theorem pair_comparison (hA : A.Regular) (hR : Q.R.Adequate) (hη : 0 < η) (hc : 0 ≤ C) :
    ∃ s : ℝ, 0 < s ∧ ∃ a : KernelCost,
    ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m,
    ∀ U : SpaceTime N T, ∀ V : SpaceTime M P,
      Axial.Regular s (lift U) → Axial.Regular s (lift V) →
    ∀ z : Point N T, ∀ y : Point M P, ∀ R ≥ 0, ∀ b : Alignment k z y R, ∀ d ≤ 4,
      Q.MatchedTerms m U V b d η C →
      |Q.pairSource m U d z - Q.pairSource m V d y| ≤ a.size * exp (-a.rate*R) := by
  obtain ⟨s,B,hs,hB,hf⟩ := Q.uniform_tests hA hR
  obtain ⟨a,ha⟩ := Q.matched_tensors hA hR hη hc
  obtain ⟨θ,D,hθ,hd,ht⟩ := Q.pair_tail hA hR
  obtain ⟨G,hg,h⟩ := fine_growth k (div_pos a.pos (by norm_num : (0:ℝ) < 8))
  have hm : 0 ≤ max a.size B := le_max_of_le_right hB
  have hp := Shell.pairCost_nonneg hm hg.le
  refine ⟨s,hs,⟨min θ (a.rate/2),D+Shell.pairCost (max a.size B) G+D,
    lt_min hθ (half_pos a.pos),by positivity⟩,?_⟩
  intro N T M P _ _ _ _ m U V hU hV z y R hr b d hd' hh
  obtain ⟨hu,hb,hu'⟩ := hf N T m U hU
  obtain ⟨hv,hb',hv'⟩ := hf M P m V hV
  have hm' := ha N T M P m U V hu hv z y R hr b d hd' hh
  have he := hm'.vertex hd' (fun j _ => by simpa using Q.tilt_smooth hu m j 10)
    (fun j _ => by simpa using Q.tilt_smooth hv m j 10) hu' hv' hb hb' (exp_pos _).le
  exact Shell.source_comparison he hm b.axis (fun i => ⟨i,rfl,rfl⟩) b.center a.pos.le hr
    (h N T) hd ((ht N T m U hu d z).2 R) ((ht M P m V hv d y).2 R)

end KS.Tile.ShellChart
