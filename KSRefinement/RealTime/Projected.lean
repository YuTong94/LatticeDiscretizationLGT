import KSRefinement.RealTime.Encode
import KSRefinement.Projection
import KSRefinement.Parseval

/-!
# Projecting temporal gauge links with insertions on both half-circles
-/
noncomputable section
namespace KS.RealTime
open MeasureTheory Wilson Projection Function
open scoped ENNReal
variable {α : Type} {N T n : ℕ} [NeZero N] [NeZero T]

theorem projection (d : SlabLaw N T) (F : (ZMod T → Config N) → ℝ)
    (hf : Continuous F) :
    (∫ x, F x.1 ∂d.μ) =
    (∫ U, F U * ∏ j : ZMod T, projectedKernel d.kernel (U j) (U (j + 1))
      ∂Projection.spatialHaar N T) / (slabPartition T d.kernel).toReal := by
  have hi : Integrable (fun x => F x.1 * slabWeight d.kernel x) (productHaar N T) :=
    ((hf.comp continuous_fst).mul (continuous_slabWeight d.kernel d.continuous)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, F x.1 * slabWeight d.kernel x ∂productHaar N T) =
      ∫ U, F U * ∏ j : ZMod T, projectedKernel d.kernel (U j) (U (j + 1))
        ∂Projection.spatialHaar N T := by
    rw [productHaar_eq] at hi ⊢
    rw [integral_prod _ hi]
    apply integral_congr_ae
    refine ae_of_all _ fun U => ?_
    change (∫ v, F U * slabWeight d.kernel (U, v) ∂temporalHaar N T) = _
    rw [integral_const_mul,temporal_integral]
  have hn : ∀ᵐ x ∂productHaar N T, slabDensity d.kernel x < ⊤ := by
    refine ae_of_all _ fun x => ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    exact ENNReal.inv_lt_top.mpr (slabPartition_pos T d.kernel d.continuous d.positive)
  rw [d.density,slabMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_slabDensity d.kernel d.continuous) hn,
    ← he,div_eq_mul_inv,← integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [slabDensity,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (slabWeight_pos d.kernel d.positive x).le,smul_eq_mul]
  ring

def readAt (f : α → Config N → ℝ) (b : ℕ) (a : α) (t : ℤ) (x : SpaceTime N T) :=
  f a (x.1 ((t:ZMod T)*(b:ZMod T)))

def onCircle (f : α → Config N → ℝ) (b : ℕ) (l r : EndList α)
    (u : ZMod T → Config N) :=
  Arc.sample f b l (-1) u * Arc.sample f b r 1 u

namespace Arc
variable {f : α → Config N → ℝ} {F : Samples α (SpaceTime N T)} {b : ℕ}
    (he : F.read = readAt f b)

include he

omit [NeZero N] [NeZero T] in
theorem test_eq (l r : EndList α) (x : SpaceTime N T) :
    F.test l r x = onCircle f b l r x.1 := by
  have h : ∀ a (i : ℤ), F.read a i x = f a (x.1 ((i:ZMod T)*(b:ZMod T))) :=
    fun a i => by rw [he]; rfl
  simpa [Samples.test,onCircle] using congrArg₂ (· * ·)
    (read_sample f b l (-1) 0 x.1 F x h) (read_sample f b r 1 0 x.1 F x h)

omit [NeZero N] in
theorem weighted (K : SlabKernel N) (hs : ∀ u v, K u v = K v u)
    {l r : EndList α} {i j : ℕ}
    (ht : T = n+n) (hl : edges (encode b i l) = n) (hr : edges (encode b j r) = n)
    (x : ZMod T → Config N) :
    onCircle f b l r x * ∏ t : ZMod T, K (x t) (x (t+1)) =
      eval K f (encode b i l) (minus T) x * eval K f (encode b j r) (plus T) x := by
  let y : SpaceTime N T := (x,1)
  rw [show onCircle f b l r x = F.test l r y from (test_eq he l r y).symm,Samples.test,
    ← line_cycle ht hs,eval_encode K f b i l x F y (-1) 0 (minus T),
    eval_encode K f b j r x F y 1 0 (plus T),hl,hr]
  · ring
  · intro a k
    simp [he,readAt,plus,y]
  · intro a k
    simp [he,readAt,minus,y]

def half (K : SlabKernel N) (f : α → Config N → ℝ) (b k : ℕ) (l : EndList α) :=
  kernel (KS.spatialHaar N) K f (encode b k l)

theorem cut (d : SlabLaw N T) (hf : ∀ a, Continuous (f a))
    (hs : ∀ u v, projectedKernel d.kernel u v = projectedKernel d.kernel v u)
    {l r : EndList α} {i j : ℕ} (ht : T = n+n)
    (hl : steps l*b + (i+1) = n) (hr : steps r*b + (j+1) = n) :
    F.expect d.μ l r =
      (∫ u, ∫ v, half (projectedKernel d.kernel) f b i l u v *
        half (projectedKernel d.kernel) f b j r u v ∂KS.spatialHaar N ∂KS.spatialHaar N) /
        (slabPartition T d.kernel).toReal := by
  let := Parseval.spatial_left N
  let := Parseval.spatial_right N
  let : IsProbabilityMeasure (KS.spatialHaar N) := config_probability N
  have hp := (edges_encode b i l).trans hl
  have hq := (edges_encode b j r).trans hr
  unfold Samples.expect
  simp_rw [test_eq he l r]
  rw [projection d (onCircle f b l r) ((sample_cont hf b l (-1)).mul (sample_cont hf b r 1))]
  congr 1
  refine Eq.trans ?_ (circle (μ := KS.spatialHaar N)
    (Parseval.projected_continuous _ d.continuous) hf _ _ ht hp hq)
  exact integral_congr_ae (ae_of_all _ (weighted he _ hs ht hp hq))

end Arc
end KS.RealTime
