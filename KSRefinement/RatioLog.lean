import KSRefinement.RatioJacobian

/-!
# Both logarithms of the Morse Jacobian between incoming ratios

The defect of the nonsymmetric factor is computed from the product
identity. Uniform bounds for the two pencils then give a comparison
at each diagonal entry.
-/
noncomputable section
namespace KS.Block
open Trial
variable {S : Schedule} {A : Interaction S} {p q : ℝ}

theorem Interaction.ComparedAt.lower (h : A.ComparedAt p) (hl : q ≤ p) :
    A.ComparedAt q := fun d => (h d).weaken hl

end KS.Block

namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

open Decay

variable {U : SpaceTime N T} {v : Source N T k → ℝ} {j l : ℕ}

def logRatioCost :=
  let P := pencilCost Q.d.W Q.d.b
  P*P/2 + 2*(Q.d.inverse*(1+(1+1/2)))*2

theorem logRatioCost_nonneg : 0 ≤ Q.logRatioCost := by
  have hp : 0 ≤ pencilCost Q.d.W Q.d.b := zero_le_one.trans (le_max_left ..)
  have := Q.d.inverse_pos
  unfold logRatioCost
  positivity

theorem log_change (hu : Q.near U) (hv : ‖v‖ < Q.innerRadius) (hc : 0 ≤ C)
    (ha : Transfers (finePos N T k) (Flat.position 0) 0 0 C 1 1
      (morseMatrix (Q.energy j U) (Q.center j U) v)
      (morseMatrix (Q.energy l U) (Q.center l U) v))
    (hs : Transfers (finePos N T k) (Flat.position 0) 0 0 C 1 1
      (Q.root j U v) (Q.root l U v))
    (hj : Transfers (finePos N T k) (Flat.position 0) 0 0 C 1 1
      (jacobian (Q.forward j U) v) (jacobian (Q.forward l U) v)) (e : Source N T k) :
    ‖morseLogEntry (Q.energy j U) (Q.center j U) v e -
      morseLogEntry (Q.energy l U) (Q.center l U) v e‖ ≤ Q.logRatioCost * C := by
  letI := fineMetric N T k
  have hd := ((hv.trans Q.inner_lt).trans Q.domain_lt).le
  have hx := (Q.center_control hu j).2.roots v (hd.trans Q.d.window.inside.le)
  have hy := ((Q.center_control hu l).2.bracket Q.d.window hd).1
  have hr : ExpRows (finePos N T k) (finePos N T k) Q.d.ρ (1+1/2) (Q.remainder l U v) :=
    (ExpRows.one _ _).add hy
  rw [(Q.factor hu hv j).eq_of_nhds,(Q.factor hu hv l).eq_of_nhds] at hj
  have h₁ := hj.factor hs (posDef_inverse hx.pos).2 (θ := Q.d.η) hx.inverse
    (hr.plain Q.d.decay.le) le_rfl Q.d.rate.le hc hc (by norm_num)
  obtain ⟨h₂,h₃⟩ := (Q.center_control hu j).logarithms hd
  obtain ⟨h₄,h₅⟩ := (Q.center_control hu l).logarithms hd
  have hA := ha.log h₄ h₂.regular (θ := Q.d.η)
    (fun t ht => h₂.inverse t ht) le_rfl Q.d.rate.le hc
  have := Q.d.inverse_pos
  have hJ := h₁.log h₅ h₃.regular (θ := Q.d.ρ)
    (fun t ht => h₃.inverse t ht) le_rfl Q.d.decay.le (by positivity)
  rw [morseLogEntry,morseLogEntry,add_sub_add_comm,← sub_div]
  refine (norm_add_le ..).trans ?_
  rw [norm_div,Real.norm_of_nonneg zero_le_two]
  refine (add_le_add (div_le_div_of_nonneg_right (hA.entry_one e e) zero_le_two)
    (hJ.entry_one e e)).trans_eq ?_
  unfold logRatioCost
  ring

theorem inner_pos : 0 < Q.innerRadius := by
  have hd := Q.domainRadius_pos
  unfold innerRadius
  positivity

theorem common_log (hA : A.Regular) (ha : Q.R.Adequate)
    (h : A.ComparedAt p) (hq : 0 < q) (hl : q < p) :
    ∃ s r : ℝ, 0 < s ∧ 0 < r ∧ s ≤ Q.P.σ/2/12 ∧
    ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n x, ‖x‖ < s → ∀ v : CubeSlice i k, ‖v‖ < r → ∀ e,
    let U := cubeInput i x
    ‖morseLogEntry (Q.energy (j+S.k*n) U) (Q.center (j+S.k*n) U) v e -
      morseLogEntry (Q.energy (l+S.k*n) U) (Q.center (l+S.k*n) U) v e‖ ≤
      u i * ((S.s:ℝ)^(-q))^n := by
  obtain ⟨a,r,ha',hr,ht,_,u,hu,h₁⟩ := Q.average_comparison hA (h.lower hl.le)
  obtain ⟨b,s,hb,hs,_,_,v,hv,h₂⟩ := Q.root_comparison hA (h.lower hl.le)
  obtain ⟨c,t,hc,ht',_,w,hw,h₃⟩ := Q.jacobian_comparison hA ha h hq hl
  have hh := hu.max (hv.max hw)
  refine ⟨_,_,lt_min ha' (lt_min hb hc),lt_min Q.inner_pos (lt_min hr (lt_min hs ht')),
    (min_le_left ..).trans ht,_,(Subexponential.const Q.logRatioCost_nonneg).mul hh,?_⟩
  intro i j l n x hx z hz e U
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp hx
  obtain ⟨h₆,h₇⟩ := lt_min_iff.mp h₅
  obtain ⟨hi,hy⟩ := lt_min_iff.mp hz
  obtain ⟨hr',hy'⟩ := lt_min_iff.mp hy
  obtain ⟨hs',ht''⟩ := lt_min_iff.mp hy'
  have hn : 0 ≤ ((S.s:ℝ)^(-q))^n := by positivity
  rw [mul_assoc Q.logRatioCost]
  exact Q.log_change (Q.cube_near i (h₄.le.trans ht)) hi (mul_nonneg (hh.nonneg i) hn)
    ((h₁ i j l n x h₄ z hr').weaken le_rfl le_rfl (mul_le_mul_of_nonneg_right
      (le_max_left ..) hn))
    ((h₂ i j l n x h₆ z hs').weaken le_rfl le_rfl (mul_le_mul_of_nonneg_right
      ((le_max_left ..).trans (le_max_right ..)) hn))
    ((h₃ i j l n x h₇ z ht'').weaken le_rfl le_rfl (mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans (le_max_right ..)) hn)) e

end KS.Tile.ShellChart
