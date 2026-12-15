import KSRefinement.HardDerivatives
import KSRefinement.ClippedLinks

/-!
# Dimension-independent calculus for finite orders at a point

The common constant controls orders zero through `n`. All norms are operator
norms, so a bound for a product-space map can be assembled componentwise
when the target carries the maximum norm.
-/
noncomputable section
namespace KS.Smooth
open Finset Filter Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n j : ℕ} {x : E} {A B : ℝ} {f g : E → F}

structure AtBound (n : ℕ) (f : E → F) (x : E) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  smooth : ContDiffAt ℝ n f x
  estimate : ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j f x‖ ≤ A

theorem multilinear_on_unit (L : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    {m : Fin n → E} (hm : ∀ i, ‖m i‖ ≤ 1) : ‖L m‖ ≤ ‖L‖ := by
  simpa using L.le_opNorm_mul_prod_of_le hm

namespace AtBound

theorem zero (h : ContDiffAt ℝ 0 f x) (he : ‖f x‖ ≤ A) : AtBound 0 f x A := by
  refine ⟨(norm_nonneg _).trans he,by simpa using h,fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  rw [norm_iteratedFDeriv_zero]
  exact he

theorem value (h : AtBound n f x A) : ‖f x‖ ≤ A := by
  simpa [norm_iteratedFDeriv_zero] using h.estimate 0 (Nat.zero_le _)

theorem apply (h : AtBound n f x A) (hj : j ≤ n) {m : Fin j → E} (hm : ∀ i, ‖m i‖ ≤ 1) :
    ‖iteratedFDeriv ℝ j f x m‖ ≤ A :=
  (multilinear_on_unit _ hm).trans (h.estimate _ hj)

theorem lower (h : AtBound n f x A) (hj : j ≤ n) : AtBound j f x A :=
  ⟨h.nonneg,h.smooth.of_le (by exact_mod_cast hj),fun k hk => h.estimate k (hk.trans hj)⟩

theorem mono (h : AtBound n f x A) (hab : A ≤ B) : AtBound n f x B :=
  ⟨h.nonneg.trans hab,h.smooth,fun k hk => (h.estimate k hk).trans hab⟩

theorem congr (h : AtBound n f x A) (he : g =ᶠ[𝓝 x] f) : AtBound n g x A := by
  refine ⟨h.nonneg,h.smooth.congr_of_eventuallyEq he,fun k hk => ?_⟩
  rw [iterated_eq he k]
  exact h.estimate k hk

theorem const {c : F} (hc : ‖c‖ ≤ A) : AtBound n (fun _ : E => c) x A := by
  have ha := (norm_nonneg _).trans hc
  refine ⟨ha,contDiffAt_const,fun k _ => ?_⟩
  by_cases h : k = 0
  · subst k
    rw [norm_iteratedFDeriv_zero]
    exact hc
  simp [iteratedFDeriv_const_of_ne h,ha]

theorem add (hf : AtBound n f x A) (hg : AtBound n g x B) :
    AtBound n (fun y => f y + g y) x (A+B) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg,hf.smooth.add hg.smooth,fun k hk => ?_⟩
  rw [iteratedFDeriv_add_apply' (hf.lower hk).smooth (hg.lower hk).smooth]
  exact (norm_add_le _ _).trans (add_le_add (hf.estimate k hk) (hg.estimate k hk))

theorem neg (hf : AtBound n f x A) : AtBound n (fun y => -f y) x A := by
  refine ⟨hf.nonneg,hf.smooth.neg,fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (-f) x‖ ≤ A
  rw [iteratedFDeriv_neg_apply, norm_neg]
  exact hf.estimate k hk

theorem sub (hf : AtBound n f x A) (hg : AtBound n g x B) :
    AtBound n (fun y => f y - g y) x (A+B) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem smul (hf : AtBound n f x A) (c : ℝ) :
    AtBound n (fun y => c • f y) x (|c| * A) := by
  refine ⟨mul_nonneg (abs_nonneg _) hf.nonneg,hf.smooth.const_smul _,fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (c • f) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hf.lower hk).smooth]
  refine (norm_smul c (iteratedFDeriv ℝ k f x)).le.trans ?_
  rw [Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.estimate k hk) (abs_nonneg _)

theorem sum {I : Type} {s : Finset I} {u : I → E → F} {a : I → ℝ}
    (hu : ∀ i ∈ s, AtBound n (u i) x (a i)) :
    AtBound n (fun y => ∑ i ∈ s, u i y) x (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (x := x) (n := n) (le_refl ‖(0 : F)‖))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i (mem_insert_self _ _)).add (ih fun l hl => hu l (mem_insert_of_mem hl))

theorem pi {I : Type} [Fintype I] {u : E → I → F}
    (ha : 0 ≤ A) (hu : ∀ i, AtBound n (fun y => u y i) x A) :
    AtBound n u x A := by
  have hs : ContDiffAt ℝ n u x := contDiffAt_pi.mpr fun i => (hu i).smooth
  refine ⟨ha,hs,fun k hk => Flat.multilinear_unit_bound ha _ fun m hm =>
    (pi_norm_le_iff_of_nonneg ha).mpr fun i => ?_⟩
  let L : (I → F) →L[ℝ] F := ContinuousLinearMap.proj i
  have h : ‖iteratedFDeriv ℝ k (L ∘ u) x m‖ ≤ A := (hu i).apply hk hm
  rw [L.iteratedFDeriv_comp_left hs (by exact_mod_cast hk)] at h
  exact h

theorem proj {I : Type} [Fintype I] {u : E → I → F} (h : AtBound n u x A) (i : I) :
    AtBound n (fun y => u y i) x A := by
  let L : (I → F) →L[ℝ] F := ContinuousLinearMap.proj i
  refine ⟨h.nonneg,contDiffAt_pi.mp h.smooth i,fun k hk =>
    Flat.multilinear_unit_bound h.nonneg _ fun m hm => ?_⟩
  change ‖iteratedFDeriv ℝ k (L ∘ u) x m‖ ≤ _
  rw [L.iteratedFDeriv_comp_left h.smooth (by exact_mod_cast hk)]
  exact (pi_norm_le_iff_of_nonneg h.nonneg).mp (h.apply hk hm) i


theorem mul {u v : E → ℝ} (hu : AtBound n u x A) (hv : AtBound n v x B) :
    AtBound n (fun y => u y * v y) x (2^n * A * B) := by
  have ha := hu.nonneg
  have hb := hv.nonneg
  refine ⟨by positivity,hu.smooth.mul hv.smooth,fun k hk => ?_⟩
  obtain ⟨s,hs,hus⟩ := hu.smooth.contDiffOn le_rfl (by simp)
  obtain ⟨t,ht,hvt⟩ := hv.smooth.contDiffOn le_rfl (by simp)
  obtain ⟨w,hw,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have hu' := hus.mono (show w ⊆ s from fun y hy => (hw hy).1)
  have hv' := hvt.mono (show w ⊆ t from fun y hy => (hw hy).2)
  have hd := ho.uniqueDiffOn (𝕜 := ℝ)
  have hkn : (k : WithTop ℕ∞) ≤ n := by exact_mod_cast hk
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hd ((hu.smooth.mul hv.smooth).of_le hkn) hx]
  refine (norm_iteratedFDerivWithin_mul_le hu' hv' hd hx hkn).trans ?_
  calc
    _ ≤ ∑ i ∈ range (k+1), (k.choose i : ℝ) * A * B := by
      refine sum_le_sum fun i hi => ?_
      have hil : i ≤ n := (Nat.le_of_lt_succ (mem_range.mp hi)).trans hk
      have hki := (Nat.sub_le k i).trans hk
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hd (hu.lower hil).smooth hx,
        iteratedFDerivWithin_eq_iteratedFDeriv hd (hv.lower hki).smooth hx]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hu.estimate i hil) (by positivity))
        (hv.estimate _ hki) (by positivity) (by positivity)
    _ = 2^k * A * B := by
      rw [← sum_mul,← sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ _ := by gcongr; norm_num

def compCost (n : ℕ) (B A : ℝ) : ℝ := n.factorial * B * (max 1 A)^n

theorem comp {v : F → G} (hv : AtBound n v (f x) B) (hf : AtBound n f x A) :
    AtBound n (v ∘ f) x (compCost n B A) := by
  have ha := hf.nonneg
  have hb := hv.nonneg
  refine ⟨by unfold compCost; positivity,hv.smooth.comp _ hf.smooth,fun k hk => ?_⟩
  obtain ⟨s,hs,hfs⟩ := hf.smooth.contDiffOn le_rfl (by simp)
  obtain ⟨t,ht,hvt⟩ := hv.smooth.contDiffOn le_rfl (by simp)
  obtain ⟨v',hvt',ho',hx'⟩ := mem_nhds_iff.mp ht
  obtain ⟨w,hw,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hs
    (hf.smooth.continuousAt.preimage_mem_nhds (ho'.mem_nhds hx')))
  have hf' := hfs.mono (show w ⊆ s from fun y hy => (hw hy).1)
  have hm : Set.MapsTo f w v' := fun _ hy => (hw hy).2
  have hd := ho.uniqueDiffOn (𝕜 := ℝ)
  have hd' := ho'.uniqueDiffOn (𝕜 := ℝ)
  have hkn : (k : WithTop ℕ∞) ≤ n := by exact_mod_cast hk
  have h1 : 1 ≤ max 1 A := le_max_left _ _
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hd
    ((hv.smooth.comp _ hf.smooth).of_le hkn) hx]
  refine (norm_iteratedFDerivWithin_comp_le (hvt.mono hvt') hf' hkn hd' hd hm hx
    (C := B) (D := max 1 A) ?_ ?_).trans ?_
  · intro i hi
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hd' (hv.lower (hi.trans hk)).smooth hx']
    exact hv.estimate _ (hi.trans hk)
  · intro i h1i hi
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hd (hf.lower (hi.trans hk)).smooth hx]
    refine (hf.estimate _ (hi.trans hk)).trans ((le_max_right 1 A).trans ?_)
    simpa using pow_le_pow_right₀ h1 h1i
  · unfold compCost
    gcongr
    exact h1


end AtBound

/-- Derivative applied to a fixed direction. -/
def fixedDir (f : E → F) (u : E) (y : E) := fderiv ℝ f y u

theorem smooth_fixedDir (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f x) (u : E) :
    ContDiffAt ℝ n (fixedDir f u) x :=
  (ContinuousLinearMap.apply ℝ F u).contDiff.contDiffAt.comp x
    (hf.fderiv_right (m := n) (by simp))

theorem iterated_fixedDir (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f x) (u : E) (m : Fin n → E) :
    iteratedFDeriv ℝ n (fixedDir f u) x m =
      iteratedFDeriv ℝ (n+1) f x (Fin.snoc m u) := by
  let L := ContinuousLinearMap.apply ℝ F u
  change iteratedFDeriv ℝ n (L ∘ fderiv ℝ f) x m = _
  have hd : ContDiffAt ℝ n (fderiv ℝ f) x := hf.fderiv_right (by simp)
  rw [L.iteratedFDeriv_comp_left hd le_rfl,iteratedFDeriv_succ_apply_right]
  simp only [Fin.init_snoc,Fin.snoc_last]
  rfl

theorem AtBound.fixedDir_le (hf : AtBound (n+1) f x A) {u : E} (hu : ‖u‖ ≤ 1) :
    AtBound n (fixedDir f u) x A := by
  refine ⟨hf.nonneg,smooth_fixedDir hf.smooth u,fun k hk =>
    Flat.multilinear_unit_bound hf.nonneg _ fun m hm => ?_⟩
  have h := Nat.succ_le_succ hk
  rw [iterated_fixedDir (hf.lower h).smooth]
  refine hf.apply h ?_
  intro i
  cases i using Fin.lastCases with
  | last => simpa using hu
  | cast i => simpa using hm i

theorem AtBound.succ (hs : ContDiffAt ℝ (↑(n+1 : ℕ)) f x)
    (h0 : ‖f x‖ ≤ A) (hb : 0 ≤ B)
    (hd : ∀ u : E, ‖u‖ ≤ 1 → AtBound n (fixedDir f u) x B) :
    AtBound (n+1) f x (max A B) := by
  refine ⟨hb.trans (le_max_right _ _),hs,fun k hk => ?_⟩
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact h0.trans (le_max_left _ _)
  | succ k =>
    refine le_trans (b := B) (Flat.multilinear_unit_bound hb _ fun m hm => ?_)
      (le_max_right _ _)
    have hs' : ContDiffAt ℝ (↑(k+1 : ℕ)) f x := hs.of_le (by exact_mod_cast hk)
    have he := iterated_fixedDir hs' (m (Fin.last k)) (Fin.init m)
    rw [Fin.snoc_init_self] at he
    rw [← he]
    exact (hd _ (hm _)).apply (Nat.le_of_succ_le_succ hk) fun i => hm i.castSucc


end KS.Smooth
