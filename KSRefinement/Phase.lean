import KSRefinement.Functions
import KSRefinement.Minimum

/-!
# All depths including the construction of the stationary point

The input here does not specify a minimizer or paths to a minimizer.
We first apply the estimates to two constant paths. Then we solve the
stationarity equation in a dimension-independent ball and reapply the
same result with the same constants, now at the actual minimizer.
-/

noncomputable section
namespace KS.Decay
open Matrix Metric Finset Real
variable {X : Type} [Fintype X] [PseudoMetricSpace X] [DecidableEq X]
  {γ A B μ C M δ r : ℝ} {p : ℕ}

/-- The physical phase, its first two derivatives and local estimates.
The segments start inside the radius r and can have length up to r. -/
structure Phase (X : Type) [Fintype X] [PseudoMetricSpace X] [DecidableEq X]
    (γ A B μ C M δ r : ℝ) (p : ℕ) where
  energy : (X → ℝ) → ℝ
  F : (X → ℝ) → X → ℝ
  H : (X → ℝ) → Matrix X X ℝ
  grad : ∀ z ∈ closedBall (0 : X → ℝ) (2*r), ∃ L : (X → ℝ) →L[ℝ] ℝ,
    HasFDerivAt energy L z ∧ ∀ v, L v = ∑ i, v i * F z i
  deriv : ∀ z ∈ closedBall (0 : X → ℝ) (2*r),
    HasFDerivAt F (Matrix.toLin' (H z)).toContinuousLinearMap z
  flat : X → Matrix X X ℝ
  symm : ∀ a i j, flat a i j = flat a j i
  geometry : ∀ a, FlatGeometry (flat a) γ A B
  terms : LocalTerms (H 0) flat μ C M δ p
  segment : ∀ z v : X → ℝ, ‖z‖ ≤ r → ‖v‖ ≤ r →
    Segment (fun t : ℝ => H (z + t • v)) μ C r

namespace Phase
variable (d : Phase X γ A B μ C M δ r p)

def radial (hr : 0 ≤ r) (x : X → ℝ) (hx : ‖x‖ ≤ r) :
    Segment (fun t : ℝ => d.H (t • x)) μ C r := by
  simpa only [zero_add] using d.segment 0 x (by simpa using hr) hx

def chart (hr : 0 ≤ r) (x v : X → ℝ) (hx : ‖x‖ ≤ r) (hv : ‖v‖ ≤ r) :
    LocalChart (fun t : ℝ => d.H (t • x)) (fun t : ℝ => d.H (x + t • v))
      γ A B μ C M δ r p where
  flat := d.flat
  symm := d.symm
  geometry := d.geometry
  terms := by simpa only [zero_smul] using d.terms
  toMin := d.radial hr x hx
  atMin := d.segment x v hx hv
  join := by simp

/-- The field x is constructed before quantifying over displacements. -/
def Solved (η V g W : ℝ) : Prop :=
  ∃ x : X → ℝ, ‖x‖ < r ∧ d.F x = 0 ∧ ‖x‖ ≤ 2 * (V/(g/2)) * ‖d.F 0‖ ∧
    (∀ y : X → ℝ, ‖y‖ ≤ r → d.F y = 0 → y = x) ∧
    (∀ y : X → ℝ, ‖y‖ ≤ r → y ≠ x → d.energy x < d.energy y) ∧
    ∀ v : X → ℝ, ‖v‖ ≤ r → AtFour (Functions η V g W)
      (fun t : ℝ => d.H (t • x)) (fun t : ℝ => d.H (x + t • v))

theorem solve {η V g W D : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hη : 0 < η) (hV : 0 < V) (hg : 0 < g) (hC : C ≤ D)
    (move : D*r < g) (small : V/(g/2) * (D*r) ≤ 1/2)
    (hF : V/(g/2) * ‖d.F 0‖ < r/2)
    (all : ∀ x v : X → ℝ, ‖x‖ ≤ r → ‖v‖ ≤ r → AtFour (Functions η V g W)
      (fun t : ℝ => d.H (t • x)) (fun t : ℝ => d.H (x + t • v))) :
    d.Solved η V g W := by
  have hz : ‖(0 : X → ℝ)‖ ≤ r := by simpa using hr.le
  have ho : Functions η V g W (d.H 0) := by
    simpa only [smul_zero] using (all 0 0 hz hz).1
  have hd := mul_le_mul_of_nonneg_right hC hr.le
  have sub := closedBall_subset_closedBall (x := (0 : X → ℝ)) (by linarith : r ≤ 2*r)
  obtain ⟨x,hx,he,hb,hun,_,hmin,_⟩ := ho.2.1.minimum (A := d.H) (D := C)
    hη.le hV hg hr hμ.le d.energy d.F (fun z hz => d.grad z (sub hz))
    (fun z hz => d.deriv z (sub hz))
    (fun z hz => d.radial hr.le z (by simpa [mem_closedBall] using hz))
    (d.terms.rows hμ) ho.1 (hd.trans_lt move)
    ((mul_le_mul_of_nonneg_left hd (by positivity)).trans small) hF
  exact ⟨x,hx,he,hb,hun,hmin,fun v hv => all x v hx.le hv⟩

end Phase

/-- Uniform existence, uniqueness and matrix estimates in the same ball.
All constants precede both the refinement depth and every side count. -/
theorem uniform_phase {ι : Type} (J : KS.JetData ι)
    (L : Type) [Fintype L] [DecidableEq L] (hγ : 0 < γ) (hA : 0 < A)
    (hB : 0 < B) (hμ : 0 < μ) {a : ℝ} (ha : 0 ≤ a) (b p : ℕ) :
    ∃ M ρ η V W r ε : ℝ, 0 < M ∧ 0 < ρ ∧ 0 < η ∧ η ≤ μ/2 ∧ 0 < V ∧ 0 < W ∧
      0 < r ∧ r ≤ ρ ∧ 0 < ε ∧
      ∀ (i : ι) (j : ℕ) (n m k : ℕ) [NeZero n] [NeZero m] [NeZero k]
        (C δ : ℝ) (d : Phase (TorusIndex n m k L) γ A B μ C M δ r p),
        C ≤ a * (1 + J.size i j)^b → 0 ≤ δ → δ ≤ ρ → ‖d.F 0‖ ≤ ε →
        d.Solved η V (flatGap γ A B / 4) W := by
  obtain ⟨M,ρ,η,V,W,hM,hρ,hη,hη',hV,hW,all⟩ :=
    all_functions J L hγ hA hB hμ ha b p
  obtain ⟨D,hD,hJ⟩ := J.uniform_polynomial ha b
  have hg : 0 < flatGap γ A B / 4 :=
    div_pos (lt_min one_pos (div_pos hγ (mul_pos hA hB))) (by norm_num)
  obtain ⟨r,ε,hr,hr',hε,move,small,test⟩ := choose_minimum_radius hρ hg hV hD.le
  refine ⟨M,ρ,η,V,W,r,ε,hM,hρ,hη,hη',hV,hW,hr,hr',hε,?_⟩
  intro i j n m k _ _ _ C δ d hC hδ hδ' hF
  apply d.solve hμ hr hη hV hg (hC.trans (hJ i j)) move small (test _ hF)
  intro x v hx hv
  exact all i j n m k _ _ C δ r hC hδ hδ' hr.le hr' (d.chart hr.le x v hx hv)

end KS.Decay
