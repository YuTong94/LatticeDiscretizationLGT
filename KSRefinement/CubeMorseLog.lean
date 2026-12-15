import KSRefinement.CubeBackward

/-!
# Mixed derivatives of the two parts of the Morse log Jacobian

The nonsymmetric factor is the product of the inverse positive
square root and the forward derivative. We use this identity only
in the neighborhood where the Morse chart is valid.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)


open Decay
variable {i : ℕ} {x : LogField}

def cubeBracket (m i : ℕ) (p : CubeData i k) :=
  1 + morseRemainder (Q.energy m (cubeInput i p.1)) (Q.cubeCenter m i p.1) p.2

def cubeMorseLog (m i : ℕ) (j : CubeSource i k) (p : CubeData i k) :=
  morseLogEntry (Q.energy m (cubeInput i p.1)) (Q.cubeCenter m i p.1) p.2 j

theorem bracket_eq (hx : ‖x‖ < Q.P.σ/2/12) (m i : ℕ) :
    Q.cubeBracket m i =ᶠ[𝓝 (x,0)] fun y => (Q.cubeRoot m i y)⁻¹ * Q.cubeJacobian m i y := by
  letI := fineMetric (i+1) (i+1) k
  filter_upwards [Q.root_neighborhood i hx] with y hy
  have hm := (Q.center_control hy.1 m).2
  have he : Q.cubeJacobian m i y = Q.cubeRoot m i y * Q.cubeBracket m i y := hm.factor hy.2
  have hl : (Q.cubeRoot m i y)⁻¹ * Q.cubeRoot m i y = 1 :=
    (posDef_inverse (hm.roots y.2 hy.2.le).pos).2
  rw [he,← Matrix.mul_assoc,hl,Matrix.one_mul]

theorem bracket_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s → EntryBound n (Q.cubeBracket m i) (x,0) (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.root_derivatives hA n
  obtain ⟨b,hb,v,hv,hq⟩ := Q.jacobian_derivatives hA n
  have hr := (source_majorant k).inverseCost hu (Subexponential.const Q.d.inverse_pos.le) n
  refine ⟨min a (min b (Q.P.σ/2/12)),lt_min ha (lt_min hb Q.small_cube),_,
    (source_majorant k).productCost hr hv n,fun m i x hx => ?_⟩
  letI := fineMetric (i+1) (i+1) k
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  have hm := (Q.center_control (Q.cube_near i h₄.le) m).2
  have hs := hm.roots 0 (by simpa using Q.d.radius.le)
  have hi := (hp m i x h₁).inverse_rows (p := id) hs.pos.det_pos.ne' Q.d.rate.le
    Q.d.inverse_pos.le hs.inverse
  exact (hi.mul (hq m i x h₃)).congr (Q.bracket_eq h₄ m i)

theorem morse_log_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i j x, ‖x‖ < s → AtBound n (Q.cubeMorseLog m i j) (x,0) (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.average_derivatives hA (n+1)
  obtain ⟨b,hb,v,hv,hq⟩ := Q.bracket_derivatives hA (n+1)
  have hD : 0 ≤ pencilCost Q.d.W Q.d.b := zero_le_one.trans (le_max_left ..)
  have h₁ := (source_majorant k).logCost hu (Subexponential.const hD) n
  have h₂ := (source_majorant k).logCost hv (Subexponential.const zero_le_two) n
  refine ⟨min a (min b (Q.P.σ/2/12)),lt_min ha (lt_min hb Q.small_cube),_,
    ((Subexponential.const (abs_nonneg (1/2:ℝ))).mul h₁).add h₂,fun m i j x hx => ?_⟩
  letI := fineMetric (i+1) (i+1) k
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hx
  obtain ⟨h₅,h₆⟩ := lt_min_iff.mp h₄
  obtain ⟨hl,hr⟩ := (Q.center_control (Q.cube_near i h₆.le) m).logarithms
    (v := 0) (by simpa using Q.d.domain_pos.le)
  have hL := (hp m i x h₃).logarithm Q.d.rate.le hD hl
  have hR := (hq m i x h₅).logarithm Q.d.decay.le zero_le_two hr
  refine (((hL.entry j j).smul (1/2)).add (hR.entry j j)).congr (Eventually.of_forall fun y => ?_)
  simp only [cubeMorseLog,morseLogEntry,smul_eq_mul,cubeAverage,centeredAverage,
    cubeEnergy,cubeCenter,cubeBracket]
  ring

theorem shifted_log_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i j x, ‖x‖ < s → AtBound n (fun y : CubeData i k =>
      Q.cubeMorseLog m i j (y.1,Q.cubeShift m i y)) (x,0) (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.morse_log_derivatives hA n
  obtain ⟨b,hb,v,hv,hq⟩ := Q.shift_derivatives hA n
  have hc := hu.compose ((Subexponential.const zero_le_one).max hv) n
  refine ⟨min (min a b) (min 1 (Q.P.σ/2/12)),lt_min (lt_min ha hb)
    (lt_min zero_lt_one Q.small_cube),_,hc,fun m i j x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (lt_min_iff.mp hx).1
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp (lt_min_iff.mp hx).2
  have hz : ‖(x,(0:CubeSlice i k))‖ ≤ 1 := norm_prod_le_iff.mpr ⟨h₃.le,by simp⟩
  have hf := (AtBound.unitBall hz n).fst.prod (hq m i x h₂)
  have he := hp m i j x h₁
  have ht : AtBound n (Q.cubeMorseLog m i j) (x,Q.cubeShift m i (x,0)) (u i) := by
    rw [Q.shift_zero (Q.cube_near i h₄.le)]
    exact he
  exact AtBound.comp (f := fun y => (y.1,Q.cubeShift m i y)) (x := (x,0)) ht hf

end KS.Tile.ShellChart
