import KSRefinement.VanishingJet
import KSRefinement.ImplicitJet

/-!
# Matrix jets through a fixed Sylvester inverse

For a square root S and a fixed base value T, use
`T (S-T) + (S-T) T = H - H₀ - (S-T)²`.
The last term vanishes to second order. Thus an estimate up to order
n for S controls that term up to order n+1.
-/
noncomputable section
namespace KS.Decay
open Smooth Finset Real Filter Topology
open scoped Matrix

variable {I E : Type} [Fintype I] [PseudoMetricSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {η U D ρ G W : ℝ} {a b : KernelCost} {n : ℕ}
  {H S : E → Matrix I I ℝ} {V : VolumeProfile}

def KernelCost.pairSolve (a : KernelCost) (hr : 0 < ρ) (hw : 0 ≤ W) : KernelCost :=
  ⟨min a.rate (2*ρ),W*a.size,lt_min a.pos (by positivity),mul_nonneg hw a.nonneg⟩

omit [Fintype I] in
theorem KernelCost.pair_weight (a : KernelCost) (hr : 0 < ρ) (p q : I × I) :
    a.weight q.1 q.2 ≤ exp (4*ρ * dist p q) *
      (a.size * exp (-(min a.rate (2*ρ)) * dist p.1 p.2)) := by
  let θ := min a.rate (2*ρ)
  have ht : 0 < θ := lt_min a.pos (by positivity)
  have h1 := pair_increment (half_pos ht).le p q
  have h2 := mul_le_mul_of_nonneg_right (show θ ≤ 2*ρ from min_le_right ..)
    (dist_nonneg (x := p) (y := q))
  have h3 := mul_le_mul_of_nonneg_right (show θ ≤ a.rate from min_le_left ..)
    (dist_nonneg (x := q.1) (y := q.2))
  rw [mul_left_comm,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) a.nonneg
  change -a.rate * dist q.1 q.2 ≤ 4*ρ * dist p q + -θ*dist p.1 p.2
  linarith only [h1,h2,h3]

theorem MatrixJet.pairSolve {L : Matrix (I × I) (I × I) ℝ}
    (h : MatrixJet n id id a H x) (hr : 0 < ρ) (hw : 0 ≤ W) (hl : Rows (4*ρ) W L)
    (he : ∀ᶠ y in 𝓝 x, entries (S y) = L *ᵥ entries (H y)) :
    MatrixJet n id id (a.pairSolve hr hw) S x := by
  intro i j
  have ha := a.nonneg
  let p : I × I := (i,j)
  have hh := AtBound.sum (s := univ) fun q _ => (h q.1 q.2).smul (L p q)
  refine (hh.mono ?_).congr ?_
  · change _ ≤ W*a.size * exp (-(min a.rate (2*ρ)) * dist i j)
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hl p) (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun q _ => ?_
    rw [mul_comm (exp _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (a.pair_weight hr p q) (abs_nonneg _)
  · filter_upwards [he] with y hy
    exact congrFun hy p

variable [DecidableEq I]

def KernelCost.rootStep (a b c : KernelCost) (V : VolumeProfile) (n : ℕ)
    (hr : 0 < ρ) (hw : 0 ≤ W) : KernelCost :=
  c.add (((a.add a).add ((b.add b).product (b.add b) V (n+1))).pairSolve hr hw)

theorem RootControl.step_jet (hc : RootControl I η U D ρ G W) (hp : V.Controls (id : I → I))
    (hs : RootBound η U D (S x)) (h0 : MatrixJet n id id b S x)
    (hh : MatrixJet (n+1) id id a H x)
    (hd : ∀ i j, ContDiffAt ℝ (↑(n+1 : ℕ)) (fun y => S y i j) x)
    (he : ∀ᶠ y in 𝓝 x, S y * S y = H y) :
    MatrixJet (n+1) id id (a.rootStep b ⟨η,U,hc.exponent,hc.size.le⟩ V n hc.rate hc.cost.le)
      S x := by
  let M (y : E) := S y - S x
  have hm : MatrixJet n id id (b.add b) M x := h0.sub h0.freeze
  have hd' (i j) : ContDiffAt ℝ (↑(n+1 : ℕ)) (fun y => M y i j) x :=
    (hd i j).sub contDiffAt_const
  have hz : M x = 0 := sub_self _
  have hM := hm.mul_gain hm hp hd' hd' hz hz
  have ht := (hh.sub hh.freeze).sub hM
  have hL := hc.inverse _ _ hs hs
  have ha : MatrixJet (n+1) id id ⟨η,U,hc.exponent,hc.size.le⟩ (fun _ => S x) x :=
    MatrixJet.const hs.rows
  have he' : ∀ᶠ y in 𝓝 x, entries (M y) = (sylvester (S x) (S x))⁻¹ *ᵥ
      entries (H y - H x - M y * M y) := by
    filter_upwards [he] with y hy
    apply hc.solve hs hs
    rw [sylvester_matrix,transpose_posDef hs.pos,← he.self_of_nhds,← hy]
    apply congrArg entries
    unfold M
    noncomm_ring
  refine (ha.add (ht.pairSolve hc.rate hc.cost.le hL he')).congr ?_
  exact Eventually.of_forall fun y => by simp [M]

end KS.Decay
