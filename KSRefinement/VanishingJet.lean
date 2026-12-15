import KSRefinement.MatrixJet

/-!
# One extra order for a product of two vanishing factors

In the top-order Leibniz formula the two uncontrolled end terms vanish.
-/
noncomputable section
namespace KS
open Smooth Decay Finset Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  {A B : ℝ} {u v : E → ℝ} {x : E}

theorem Smooth.AtBound.mul_gain (hu : AtBound n u x A) (hv : AtBound n v x B)
    (hu' : ContDiffAt ℝ (↑(n+1 : ℕ)) u x) (hv' : ContDiffAt ℝ (↑(n+1 : ℕ)) v x)
    (hu0 : u x = 0) (hv0 : v x = 0) :
    AtBound (n+1) (fun y => u y * v y) x (2^(n+1) * A * B) := by
  have ha := hu.nonneg
  have hb := hv.nonneg
  refine ⟨by positivity,hu'.mul hv',fun k hk => ?_⟩
  by_cases hn : k ≤ n
  · exact ((hu.mul hv).estimate _ hn).trans (by gcongr <;> norm_num)
  obtain rfl : k = n+1 := by omega
  obtain ⟨s,hs,hus⟩ := hu'.contDiffOn le_rfl (by simp)
  obtain ⟨t,ht,hvt⟩ := hv'.contDiffOn le_rfl (by simp)
  obtain ⟨w,hw,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have h1 := hus.mono (show w ⊆ s from fun y hy => (hw hy).1)
  have h2 := hvt.mono (show w ⊆ t from fun y hy => (hw hy).2)
  have hd := ho.uniqueDiffOn (𝕜 := ℝ)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hd (hu'.mul hv') hx]
  refine (norm_iteratedFDerivWithin_mul_le h1 h2 hd hx le_rfl).trans ?_
  calc
    _ ≤ ∑ i ∈ range (n+1+1), ((n+1).choose i : ℝ) * A * B := by
      refine sum_le_sum fun i hi => ?_
      have hil := Nat.le_of_lt_succ (mem_range.mp hi)
      have hki := Nat.sub_le (n+1) i
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hd (hu'.of_le
        (by exact_mod_cast hil : (i : WithTop ℕ∞) ≤ (↑(n+1 : ℕ)))) hx,
        iteratedFDerivWithin_eq_iteratedFDeriv hd (hv'.of_le
        (by exact_mod_cast hki : (↑(n+1-i : ℕ) : WithTop ℕ∞) ≤ (↑(n+1 : ℕ)))) hx]
      by_cases hzero : i = 0
      · subst i
        rw [norm_iteratedFDeriv_zero,hu0,norm_zero,mul_zero,zero_mul]
        positivity
      by_cases htop : i = n+1
      · subst i
        rw [Nat.sub_self,norm_iteratedFDeriv_zero,hv0,norm_zero,mul_zero]
        positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hu.estimate i (by omega)) (by positivity))
        (hv.estimate _ (by omega)) (by positivity) (by positivity)
    _ = _ := by
      rw [← sum_mul,← sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      rfl

theorem Decay.MatrixJet.mul_gain {I J K Z : Type} [Fintype J] [PseudoMetricSpace Z]
    {p : I → Z} {q : J → Z} {r : K → Z} {a b : KernelCost} {V : VolumeProfile}
    {M : E → Matrix I J ℝ} {H : E → Matrix J K ℝ} (h : MatrixJet n p q a M x)
    (h' : MatrixJet n q r b H x) (hq : V.Controls q)
    (hs : ∀ i j, ContDiffAt ℝ (↑(n+1 : ℕ)) (fun y => M y i j) x)
    (hs' : ∀ j k, ContDiffAt ℝ (↑(n+1 : ℕ)) (fun y => H y j k) x)
    (h0 : M x = 0) (h0' : H x = 0) :
    MatrixJet (n+1) p r (a.product b V (n+1)) (fun y => M y * H y) x := by
  intro i k
  simp only [Matrix.mul_apply]
  exact (AtBound.sum (s := univ) fun j _ =>
    (h i j).mul_gain (h' j k) (hs i j) (hs' j k)
      (by rw [h0]; rfl) (by rw [h0']; rfl)).mono
      (KernelCost.convolution hq a b _ _ _)

end KS
