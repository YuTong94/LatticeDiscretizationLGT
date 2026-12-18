import KSRefinement.AssignedForm
import KSRefinement.AxialControl

/-!
# Identifying the Gaussian density at a nonlinear configuration

The color sum uses an identity in color space. Deleting the on-tree
entries does not change the value because the nonlinear coordinates
vanish there identically.
-/

noncomputable section
namespace KS.SlabTime
open Finset
open Cover (Site Edge Field Component)
open Fiber (Dir)
open Axial (Links color)

variable {N : ℕ} {c μ : ℝ}

def coordinates (z : Site) (U : Links) (i : Dir) : Field := fun b => color z (b,i) U

theorem coordinates_bounded (z : Site) (U : Links) (i : Dir) :
    Slab.boundedField (coordinates z U i) :=
  ⟨Axial.amplitude,Axial.amplitude_pos.le,fun b => (Real.norm_eq_abs _).symm.le.trans
    (Axial.color_le U z (b,i))⟩

def colorPower (N : ℕ) (c : ℝ) (z : Site) (U : Links) :=
  ∑ i, assigned N c 0 (coordinates z U i)

theorem colorPower_nonneg (hc : 0 < c) (N : ℕ) (z : Site) (U : Links) :
    0 ≤ colorPower N c z U := sum_nonneg fun _ _ => assigned_nonneg hc _ _ _

def pairAt (i : Dir) (b : Edge × Edge) : List₂ := ![(b.1,i),(b.2,i)]

theorem pairAt_inj (i : Dir) : Function.Injective (pairAt i) := by
  intro a b h
  exact Prod.ext (congrArg (fun x : List₂ => (x 0).1) h) (congrArg (fun x : List₂ => (x 1).1) h)

def pairValue (F : Matrix₂) (z : Site) (U : Links) (i : Dir) (x : List₂) :=
  if (x 0).2 = i ∧ (x 1).2 = i then
    F (x 0).1 (x 1).1 * (color z (x 0) U * color z (x 1) U) else 0

theorem pairValue_sum (hc : Short c) (hN : 0 < N) (z : Site) (U : Links) (i : Dir) :
    HasSum (pairValue (rooted N c 0) z U i) (assigned N c 0 (coordinates z U i)) := by
  refine ((pairAt_inj i).hasSum_iff ?_).mp ?_
  · intro x hx
    rw [pairValue,ite_eq_right]
    intro h
    refine hx ⟨((x 0).1,(x 1).1),?_⟩
    funext j
    fin_cases j
    · exact Prod.ext rfl h.1.symm
    exact Prod.ext rfl h.2.symm
  refine (assigned_sum hc hN (Cover.tempered_of_bounded (coordinates_bounded z U i))).congr_fun ?_
  intro b
  simp [Function.comp_apply,pairValue,pairAt,coordinates]

theorem pairValue_eq (F : Matrix₂) (z : Site) (U : Links) (x : List₂) :
    (∑ i, pairValue F z U i x) =
      scalar F (x 0) (x 1) * (color z (x 0) U * color z (x 1) U) := by
  classical
  rw [sum_eq_single (x 0).2]
  · by_cases ha : Cover.onTree (x 0).1
    · simp [pairValue,Axial.color_tree ha]
    by_cases hb : Cover.onTree (x 1).1
    · simp [pairValue,Axial.color_tree hb]
    by_cases he : (x 0).2 = (x 1).2
    · simp [pairValue,scalar,live,he,ha,hb]
    simp [pairValue,scalar,live,he,Ne.symm he]
  · intro i _ hi
    simp [pairValue,Ne.symm hi]
  simp

theorem gaussian_value (hc : Short c) (hN : 0 < N) (hm : 0 < μ) (hg : μ < exponent c)
    (z : Site) (U : Links) :
    Axial.density μ (coefficient hc hN hm hg) z U = colorPower N c z U := by
  apply HasSum.tsum_eq
  have h := hasSum_sum (s := univ) fun i _ => pairValue_sum hc hN z U i
  refine h.congr_fun fun x => ?_
  rw [pairValue_eq]
  change coefficient hc hN hm hg x * (Rooted.weight μ (Rooted.radius Cover.radius) x)⁻¹ *
    Axial.monomial z x U = _
  rw [coefficient_apply,encode,Axial.monomial,Fin.prod_univ_two,mul_comm
    (Rooted.weight μ (Rooted.radius Cover.radius) x),mul_inv_cancel_right₀ (Rooted.weight_pos _ _ _).ne']

end KS.SlabTime
