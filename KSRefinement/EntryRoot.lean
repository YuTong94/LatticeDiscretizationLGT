import KSRefinement.EntryBound
import KSRefinement.SelectedGraph
import KSRefinement.RootSmooth

/-!
# Parameter derivatives through the positive matrix square root

Regard the entries as a single vector. Continuity of the chosen
positive branch and the inverse Sylvester row bound then allow
implicit differentiation without estimating individual eigenvectors.
-/
noncomputable section
namespace KS.Smooth
open Decay Filter Topology
open scoped Matrix
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S H : E → Matrix I I ℝ} {x : E}
  {η U D ρ G W C : ℝ} {n : ℕ}

theorem EntryBound.packed (h : EntryBound n H x C) :
    AtBound n (entries ∘ H) x C :=
  AtBound.pi h.nonneg fun i => h.entry i.1 i.2

def rootEquation (H : E → Matrix I I ℝ) (y : E × (I × I → ℝ)) :=
  matrixSquare y.2 - entries (H y.1)

def rootEqCost (n : ℕ) (d C U : ℝ) :=
  let V := max (max 1 U) 1
  productCost n d V V + AtBound.compCost n C V

def rootSolveCost (n : ℕ) (d C U W : ℝ) :=
  implicitCost (rootEqCost n d C U) (max 1 U) W n

theorem Subexponential.rootSolveCost {u v : ℕ → ℝ}
    (hu : Subexponential u) (hv : Subexponential v) (hU : 0 ≤ U) (hW : 0 ≤ W) (n : ℕ) :
    Subexponential (fun i => Smooth.rootSolveCost n (u i) (v i) U W) := by
  have h₁ := Subexponential.const zero_le_one
  have hb := h₁.max (Subexponential.const hU)
  have h := hb.max h₁
  exact ((hu.productCost h h n).add (hv.compose h n)).implicitCost hb (Subexponential.const hW) n

theorem root_equation_bound (h : EntryBound n H x C) (hx : ‖x‖ ≤ 1)
    {z : I × I → ℝ} (hz : ‖z‖ ≤ U) :
    AtBound n (rootEquation H) (x,z) (rootEqCost n (Fintype.card I) C U) := by
  have hp : ‖(x,z)‖ ≤ max 1 U :=
    norm_prod_le_iff.mpr ⟨hx.trans (le_max_left ..),hz.trans (le_max_right ..)⟩
  have hi := AtBound.identity hp n
  have ha : EntryBound n (fun y => assemble y.2) (x,z) (max (max 1 U) 1) :=
    ⟨hi.nonneg,fun i j => hi.snd.proj (i,j)⟩
  exact (ha.mul ha).packed.sub (AtBound.comp (f := Prod.fst) (x := (x,z)) h.packed hi.fst)

variable [DecidableEq I] [PseudoMetricSpace I] [CompleteSpace E]

theorem EntryBound.squareRoot (h : EntryBound (n+1) H x C)
    (hc : RootControl I η U D ρ G W) (hx : ‖x‖ ≤ 1)
    (hs : ∀ᶠ y in 𝓝 x, RootBound η U D (S y))
    (he : ∀ᶠ y in 𝓝 x, S y*S y = H y) :
    EntryBound (n+1) S x (rootSolveCost (n+1) (Fintype.card I) C U W) := by
  have hb := hs.self_of_nhds
  have hz : ‖entries (S x)‖ ≤ U := by
    refine (pi_norm_le_iff_of_nonneg hc.size.le).mpr fun p => ?_
    rw [Real.norm_eq_abs]
    exact (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg hc.exponent.le dist_nonneg))).trans (hb.rows.entry p.1 p.2)
  have hp := root_equation_bound h hx hz
  let L := sylvester (S x) (S x)
  let T := (Matrix.toLin' L⁻¹).toContinuousLinearMap
  have hd (v : I × I → ℝ) :
      alongGraph (rootEquation H) (entries ∘ S) x (0,v) = L *ᵥ v := by
    have ha := (hp.smooth.differentiableAt (by simp)).hasFDerivAt.comp (entries (S x))
      ((hasFDerivAt_const x (entries (S x))).prodMk (hasFDerivAt_id (entries (S x))))
    have ht := (matrixSquare_derivative (transpose_posDef hb.pos)).sub_const (entries (H x))
    exact DFunLike.congr_fun (ha.unique ht) v
  have hg := (hb.pair hb hc.exponent.le hc.invSize).1
  have hi : 0 < D⁻¹ + D⁻¹ := by have hD := hc.invSize; positivity
  have hT : ‖T‖ ≤ W := T.opNorm_le_bound hc.cost.le
    ((hc.inverse _ _ hb hb).sup_bound (mul_nonneg (by norm_num) hc.rate.le) hc.cost.le)
  have hl (v) : T (alongGraph (rootEquation H) (entries ∘ S) x (0,v)) = v := by
    rw [hd]
    change L⁻¹ *ᵥ L *ᵥ v = v
    rw [Matrix.mulVec_mulVec,show L⁻¹ * L = 1 from hg.inv_mul hi,Matrix.one_mulVec]
  have hr (v) : alongGraph (rootEquation H) (entries ∘ S) x (0,T v) = v := by
    rw [hd]
    change L *ᵥ L⁻¹ *ᵥ v = v
    rw [Matrix.mulVec_mulVec,show L * L⁻¹ = 1 from hg.mul_inv hi,Matrix.one_mulVec]
  have hf := selected_bound (P := rootEquation H) (f := entries ∘ S) (T := T) hp
    (he.mono fun _ hy => sub_eq_zero.mpr (congrArg entries hy))
    (Or.inl (hc.continuous hs he h.packed.smooth.continuousAt))
    hl hr hT (hx.trans (le_max_left ..)) (hz.trans (le_max_right ..))
  exact ⟨hf.nonneg,fun i j => hf.proj (i,j)⟩

end KS.Smooth
