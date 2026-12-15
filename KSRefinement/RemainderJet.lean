import KSRefinement.CorrectionControl

/-!
# Locality of the nonsymmetric factor in the Morse Jacobian
-/
noncomputable section
namespace KS
open Decay Flat Smooth Filter Topology Grid Block
open scoped Matrix Classical
set_option synthInstance.maxSize 1024

namespace Decay
variable {I : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace I]
  {S R J : (I → ℝ) → Matrix I I ℝ} {x : I → ℝ} {a b c d : KernelCost}

/-- Solve for the derivative of R in S R = J using a fixed left inverse. -/
theorem RowResponse.factor (hj : RowResponse a J x) (hs : RowResponse b S x)
    (he : J =ᶠ[𝓝 x] (fun y => S y * R y))
    (hd : ∀ i j, DifferentiableAt ℝ (fun y => S y i j) x)
    (hf : ∀ i j, DifferentiableAt ℝ (fun y => R y i j) x)
    (hi : (S x)⁻¹ * S x = 1)
    (hr : Rows c.rate c.size (S x)⁻¹) (ht : Rows d.rate d.size (R x)ᵀ) :
    RowResponse ((a.add (b.chain d)).chain c) R x := by
  intro k
  have hh := matDir_congr he (unit k)
  rw [matDir_mul hd hf] at hh
  have hm := ((hj k).sub ((hs k).right (b := d) ht)).left (b := c) hr
  rw [hh,add_sub_cancel_right,← Matrix.mul_assoc,hi,Matrix.one_mul] at hm
  exact hm

end Decay

namespace Flat.MorseParameters
variable (d : MorseParameters)

def averageResponse : KernelCost := ⟨2*d.ρ,d.V,mul_pos zero_lt_two d.decay,d.slope⟩
def rootResponse : KernelCost :=
  ⟨2*d.ρ,d.Q*d.V,mul_pos zero_lt_two d.decay,mul_nonneg d.paired.le d.slope⟩
def rootInverse : KernelCost := ⟨d.η,d.inverse,d.rate,d.inverse_pos.le⟩
def remainderColumns : KernelCost := ⟨d.ρ,1+1/2,d.decay,by norm_num⟩
def averagePencil : KernelCost :=
  ⟨d.η,pencilCost d.W d.b,d.rate,zero_le_one.trans (le_max_left ..)⟩
def remainderPencil : KernelCost := ⟨d.ρ,2,d.decay,zero_le_two⟩

end Flat.MorseParameters

namespace Tile.ShellChart
variable {S : Schedule} {A : Interaction S} {k N T m : ℕ} [NeZero N] [NeZero T]
  {U : SpaceTime N T} {v : Source N T k → ℝ} (Q : ShellChart A k)

def remainder (m : ℕ) (U : SpaceTime N T) (v : Source N T k → ℝ) :=
  1 + morseRemainder (Q.energy m U) (Q.center m U) v

theorem factor (hu : Q.near U) (hv : ‖v‖ < Q.innerRadius) (m : ℕ) :
    jacobian (Q.forward m U) =ᶠ[𝓝 v] (fun z => Q.root m U z * Q.remainder m U z) := by
  letI := fineMetric N T k
  have hx := (hv.trans Q.inner_lt).trans_le Q.P.top.inner_range
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hx)] with w hw
  exact (Q.center_control hu m).2.factor hw

theorem remainder_jet (hA : A.Regular) (hR : Q.R.Adequate) (n : ℕ) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ v, ‖v‖ < Q.innerRadius →
        MatrixJet n (finePos N T k) (finePos N T k) a (Q.remainder m U) v := by
  obtain ⟨V,hV⟩ := cell_profile k
  obtain ⟨a,ha⟩ := Q.root_jet hA hR n
  obtain ⟨b,hb⟩ := Q.jacobian_jet hA hR n
  refine ⟨(a.inverse Q.d.rootInverse V n).product b V n,?_⟩
  intro N T _ _ m U hu v hv
  letI := fineMetric N T k
  have hf := (Q.center_control hu m).2
  have hx := hv.trans Q.inner_lt
  have hh := hf.roots _ (hx.le.trans Q.P.top.inner_range)
  have hi := (ha N T m U hu _ hx).inverse (hV N T).1 hh.pos.det_pos.ne'
    (b := Q.d.rootInverse) hh.inverse
  refine (hi.mul (hb N T m U hu v hv) (hV N T).1).congr ?_
  filter_upwards [Q.factor hu hv m,continuousAt_id.norm.eventually
    (gt_mem_nhds (hx.trans_le Q.P.top.inner_range))] with z hz hz'
  have he : (Q.root m U z)⁻¹ * Q.root m U z = 1 :=
    (posDef_inverse (hf.roots z (le_of_lt hz')).pos).2
  rw [hz,← Matrix.mul_assoc,he,Matrix.one_mul]

theorem root_response (hu : Q.near U) (hv : ‖v‖ < Q.innerRadius) (m : ℕ) :
    letI := fineMetric N T k
    RowResponse Q.d.rootResponse (Q.root m U) v := by
  letI := fineMetric N T k
  have hf := (Q.center_control hu m).2
  have hx := (hv.trans Q.inner_lt).trans_le Q.P.top.inner_range
  apply RowResponse.velocity ((hf.root_smooth hx 1).differentiableAt (by simp))
  intro i j l
  simpa only [MorseParameters.rootResponse,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    using hf.derivative_slot hx i j l

theorem average_response (hu : Q.near U) (hv : ‖v‖ < Q.innerRadius) (m : ℕ) :
    letI := fineMetric N T k
    RowResponse Q.d.averageResponse (morseMatrix (Q.energy m U) (Q.center m U)) v := by
  letI := fineMetric N T k
  have hf := (Q.center_control hu m).2
  have hx := (hv.trans Q.inner_lt).trans_le Q.P.top.inner_range
  apply RowResponse.velocity ((morse_smooth hf.smooth hf.center hx 1).differentiableAt (by simp))
  intro i j l
  simpa only [MorseParameters.averageResponse,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    using hf.slot_bound hx i j l


def factorResponse (a : KernelCost) :=
  (a.add (Q.d.rootResponse.chain Q.d.remainderColumns)).chain Q.d.rootInverse

theorem remainder_response {a b : KernelCost}
    (hu : Q.near U) (hv : ‖v‖ < Q.innerRadius)
    (hj : MatrixJet 1 (finePos N T k) (finePos N T k) a (jacobian (Q.forward m U)) v)
    (hr : MatrixJet 1 (finePos N T k) (finePos N T k) b (Q.remainder m U) v) :
    letI := fineMetric N T k
    RowResponse (Q.factorResponse a) (Q.remainder m U) v := by
  letI := fineMetric N T k
  have hf := (Q.center_control hu m).2
  have hx := (hv.trans Q.inner_lt).trans_le Q.P.top.inner_range
  have hd := (hv.trans Q.inner_lt).trans Q.domain_lt
  have hs := hf.roots v hx.le
  have ht : Rows Q.d.ρ (1+1/2) (Q.remainder m U v)ᵀ := by
    rw [remainder,Matrix.transpose_add,Matrix.transpose_one]
    exact rows_one.add (hf.bracket Q.d.window hd.le).2
  have hh : MatrixJet 1 id id a (jacobian (Q.forward m U)) v := hj
  have hg : ContDiffAt ℝ 2 (Q.forward m U) v := hf.forward_smooth hx 2
  exact (RowResponse.jacobian hg hh).factor (Q.root_response hu hv m)
    (c := Q.d.rootInverse) (d := Q.d.remainderColumns) (Q.factor hu hv m)
    (fun i j => (Q.root_smooth hu (hv.trans Q.inner_lt) m 1 i j).differentiableAt (by simp))
    (fun i j => (hr i j).smooth.differentiableAt (by simp))
    (posDef_inverse hs.pos).2 hs.inverse ht

theorem morse_control (hA : A.Regular) (hR : Q.R.Adequate) {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : KernelCost, ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ v, ‖v‖ < Q.innerRadius → ∀ i,
        PointControl n (finePos N T k) (finePos N T k i) a
          (fun z => morseLogEntry (Q.energy m U) (Q.center m U) z i) v := by
  obtain ⟨V,hV⟩ := cell_profile k
  obtain ⟨a,ha⟩ := Q.average_jet hA hR (n+1)
  obtain ⟨b,hb⟩ := Q.remainder_jet hA hR (n+1)
  obtain ⟨c,hc⟩ := Q.jacobian_jet hA hR 1
  let d := a.logCost Q.d.averagePencil Q.d.averageResponse V n
  let e := b.logCost Q.d.remainderPencil (Q.factorResponse c) V n
  refine ⟨d.add e,?_⟩
  intro N T _ _ m U hu v hv i
  letI := fineMetric N T k
  have hp : V.Controls (id : Source N T k → Source N T k) :=
    fun θ hθ l => (hV N T).1 θ hθ (finePos N T k l)
  obtain ⟨h1,h2⟩ := (Q.center_control hu m).logarithms
    ((hv.trans Q.inner_lt).trans Q.domain_lt).le
  have hx : MatrixJet (n+1) id id a (morseMatrix (Q.energy m U) (Q.center m U)) v :=
    ha N T m U hu v (hv.trans Q.inner_lt)
  have hy := hb N T m U hu v hv
  have hz : MatrixJet (n+1) id id b (Q.remainder m U) v := hy
  have hr := Q.remainder_response hu hv (hc N T m U hu v hv)
    (hy.lower (Nat.succ_le_succ (Nat.zero_le _)))
  have hA' := hx.diagonal (b := Q.d.averagePencil) hp h1 (Q.average_response hu hv m) i
  have hB' := hz.diagonal (b := Q.d.remainderPencil) hp h2 hr i
  have h := (hA'.half hn).add hB' hn
  exact ⟨h.bound,h.first⟩


end Tile.ShellChart
end KS
