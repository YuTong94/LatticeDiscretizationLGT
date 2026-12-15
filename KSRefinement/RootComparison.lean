import KSRefinement.SumBox
import KSRefinement.KernelCost

/-!
# Comparing tensors of sums of scalar roots

One derivative is enough to control the exterior part. Finite-dimensional
interpolation handles the retained roots. Additive constants on either
torus may be arbitrary.
-/
noncomputable section
namespace KS.Flat
open Shell Decay Real Finset
open scoped Classical

variable {I J X Y Z W : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype X] [Fintype Y] [PseudoMetricSpace Z] [PseudoMetricSpace W]
  {p : I → Z} {p' : J → W} {b : X → Z} {b' : Y → W}
  {z : Z} {z' : W} {R θ G A : ℝ} {a : KernelCost}
  {q : I → J → Prop} {n l : ℕ} {F : X → (I → ℝ) → ℝ} {H : Y → (J → ℝ) → ℝ}

def tensorCost (a : KernelCost) (l : ℕ) := (a.size+a.size)*3^l

theorem tensorCost_nonneg (a : KernelCost) (l : ℕ) : 0 ≤ tensorCost a l :=
  mul_nonneg (add_nonneg a.nonneg a.nonneg) (by positivity)

theorem RootControlAt.entry {f : (I → ℝ) → ℝ}
    (hf : RootControlAt p z a.rate a.size a.size l f) (ht : 2*θ ≤ sumRate l a.rate)
    (w : Fin n → I) (u : Fin n) (hn : n ≤ l) :
    |coordinateValue f w 0| ≤ tensorCost a l * exp (-(2*θ) * dist (p (w u)) z) := by
  have hh := hf.two a.pos.le a.nonneg a.nonneg hn w u u 0
  rw [dist_self,mul_zero,exp_zero,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) dist_nonneg))
    (tensorCost_nonneg a _))

theorem coordinate_root_sum (h : ∀ r, RootControlAt p (b r) a.rate a.size a.size l (F r))
    (c : ℝ) (w : Fin n → I) (hn : 0 < n) (hl : n ≤ l) :
    coordinateValue (fun x => c + ∑ r, F r x) w 0 = ∑ r, coordinateValue (F r) w 0 := by
  have hh (r : X) (_ : r ∈ univ) : ContDiff ℝ n (F r) :=
    (h r).smooth.of_le (by exact_mod_cast hl.trans (Nat.le_succ l))
  have hv : coordinateValue (fun x => c + ∑ r, F r x) w 0 =
      coordinateValue (fun x => ∑ r, F r x) w 0 := by
    cases n with
    | zero => omega
    | succ n => simp only [coordinateValue,iteratedFDeriv_succ_apply_right,fderiv_const_add]
  rw [hv,coordinateValue,iteratedFDeriv_sum hh,sum_apply,ContinuousMultilinearMap.sum_apply]
  rfl

def compareCost (a : KernelCost) (l : ℕ) (A G : ℝ) :=
  tensorCost a l * G + (A+a.size)*4^l * G + tensorCost a l * G

theorem compareCost_nonneg (a : KernelCost) (l : ℕ) (ha : 0 ≤ A) (hg : 0 ≤ G) :
    0 ≤ compareCost a l A G := by
  have := tensorCost_nonneg a l
  have := a.nonneg
  unfold compareCost
  positivity

theorem coordinate_root_compare (hθ : 0 ≤ θ) (ht : 2*θ ≤ sumRate l a.rate)
    (ha : 0 ≤ A) (hr : 0 ≤ R) (hg : GrowthAt b θ G) (hg' : GrowthAt b' θ G)
    (hf : ∀ r, RootControlAt p (b r) a.rate a.size a.size l (F r))
    (hh : ∀ r, RootControlAt p' (b' r) a.rate a.size a.size l (H r))
    (e : LocalIndex b z (2*R) ≃ LocalIndex b' z' (2*R))
    {η : ℝ} (hη : 3*θ ≤ η/2^l)
    (he : ∀ r, ScalarMatch q (A * exp (-η*R)) (F r.val) (H (e r).val))
    (hp : ∀ i j, q i j → dist z (p i) ≤ R ∧ dist z' (p' j) ≤ R)
    (c c' : ℝ) (w : Fin n → I) (w' : Fin n → J) (hn : 0 < n) (hl : n ≤ l)
    (hw : ∀ t, q (w t) (w' t)) :
    |coordinateValue (fun x => c + ∑ r, F r x) w 0 -
      coordinateValue (fun y => c' + ∑ r, H r y) w' 0| ≤ compareCost a l A G * exp (-θ*R) := by
  rw [coordinate_root_sum hf _ _ hn hl,coordinate_root_sum hh _ _ hn hl]
  let t : Fin n := ⟨0,hn⟩
  have hm := hp _ _ (hw t)
  have hA : 0 ≤ (A+a.size)*4^l := mul_nonneg (add_nonneg ha a.nonneg) (by positivity)
  refine box_compare hθ hA (tensorCost_nonneg a l) hg hg' hm.1 hm.2
    (fun r => (hf r).entry ht w t hl) (fun r => (hh r).entry ht w' t hl) e ?_
  intro r
  have hx := hf r.val
  have hy := hh (e r).val
  have hu : 0 ≤ η := by
    simpa using (le_div_iff₀ (by positivity : (0:ℝ) < 2^l)).mp ((by positivity : 0 ≤ 3*θ).trans hη)
  exact ((he r).all hx.smooth hy.smooth ha a.nonneg hu hr hx.bounded hy.bounded hl w w' hw).trans
    (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hη) hr)) hA)

end KS.Flat
