import KSRefinement.CubeMorse

/-!
# Background derivatives of the inverse Morse map

At zero displacement the clipping is the identity in a neighborhood.
Local uniqueness within the Morse window selects the physical branch
of the equation for every nearby background.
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

def cubeShift (m i : ℕ) (p : CubeData i k) := Q.shiftInput m (cubeInput i p.1) p.2

def inverseEquation (m i : ℕ) (q : CubeData i k × CubeSlice i k) :=
  Q.cubeForward m i (q.1.1,q.2) - q.1.2

theorem shift_zero (h : Q.near (cubeInput i x)) (m : ℕ) : Q.cubeShift m i (x,0) = 0 := by
  have hg := Q.input_origin h m
  exact add_left_cancel (show Q.cubeCenter m i x + Q.cubeShift m i (x,0) =
    Q.cubeCenter m i x + 0 from hg.trans (add_zero _).symm)

theorem inverse_equation (hx : ‖x‖ < Q.P.σ/2/12) (m i : ℕ) :
    ∀ᶠ p in 𝓝 ((x,0) : CubeData i k), Q.near (cubeInput i p.1) ∧
    Q.inverseEquation m i (p,Q.cubeShift m i p) = 0 := by
  have h₀ : ‖(0:CubeSlice i k)‖ < Q.P.u/2 := by simpa using half_pos Q.P.cutoff
  filter_upwards [Q.root_neighborhood i hx,
    continuousAt_snd.norm.eventually (gt_mem_nhds h₀)] with p hp ht
  exact ⟨hp.1,sub_eq_zero.mpr ((Q.forward_shift hp.1 m p.2).trans
    (trimBox_inside Q.P.cutoff (le_of_lt ht)))⟩

theorem shift_selected (hx : ‖x‖ < Q.P.σ/2/12) (m i : ℕ) :
    Selected (Q.inverseEquation m i) (Q.cubeShift m i) (x,0) := by
  letI := fineMetric (i+1) (i+1) k
  right
  have h₀ : ‖Q.cubeShift m i (x,0)‖ < Q.d.domain := by
    rw [Q.shift_zero (Q.cube_near i hx.le),norm_zero]
    exact Q.d.domain_pos
  filter_upwards [continuousAt_fst.eventually (Q.inverse_equation hx m i),
    continuousAt_snd.norm.eventually (gt_mem_nhds h₀)] with p hp ht
  intro he
  have hi := (Q.center_control hp.1 m).2.injective Q.d.window
  exact hi (mem_closedBall_zero_iff.mpr
    ((Q.shift_inside hp.1 m p.1.2).trans (Q.inner_lt.trans Q.domain_lt)).le)
    (mem_closedBall_zero_iff.mpr (le_of_lt ht))
    ((sub_eq_zero.mp hp.2).trans (sub_eq_zero.mp he).symm)

def shiftCost (n : ℕ) (A D : ℝ) :=
  implicitCost (AtBound.compCost n A (max 1 1) + 1) 1 (2*D) n

theorem shift_derivative (hx : ‖x‖ < Q.P.σ/2/12) (h₀ : ‖x‖ ≤ 1)
    (hf : AtBound (n+1) (Q.cubeForward m i) (x,0) C) :
    AtBound (n+1) (Q.cubeShift m i) (x,0) (shiftCost (n+1) C Q.d.inverse) := by
  letI := fineMetric (i+1) (i+1) k
  let z : CubeData i k := (x,0)
  let M := Q.cubeJacobian m i z
  let T := (Matrix.toLin' M⁻¹).toContinuousLinearMap
  have hu := Q.cube_near i hx.le
  have hz : Q.cubeShift m i z = 0 := Q.shift_zero hu m
  have h₁ : ‖z‖ ≤ 1 := norm_prod_le_iff.mpr ⟨h₀,by simp [z]⟩
  have h₂ : ‖Q.cubeShift m i z‖ ≤ 1 := by rw [hz]; simp
  have hp : AtBound (n+1) (Q.inverseEquation m i) (z,Q.cubeShift m i z)
      (AtBound.compCost (n+1) C (max 1 1) + 1) := by
    rw [hz]
    have hh : ‖(z,(0:CubeSlice i k))‖ ≤ 1 := norm_prod_le_iff.mpr ⟨h₁,by simp⟩
    have hid := AtBound.unitBall hh (n+1)
    exact (AtBound.comp (f := fun q => (q.1.1,q.2)) (x := (z,0)) hf
      (hid.fst.fst.prod hid.snd)).sub hid.fst.snd
  have hd (w : CubeSlice i k) :
      alongGraph (Q.inverseEquation m i) (Q.cubeShift m i) z (0,w) = M *ᵥ w := by
    have ht := (hp.smooth.differentiableAt (by simp)).hasFDerivAt.comp (Q.cubeShift m i z)
      ((hasFDerivAt_const z (Q.cubeShift m i z)).prodMk (hasFDerivAt_id (Q.cubeShift m i z)))
    have ha := (hf.smooth.differentiableAt (by simp)).hasFDerivAt.comp (0:CubeSlice i k)
      ((hasFDerivAt_const x (0:CubeSlice i k)).prodMk (hasFDerivAt_id (0:CubeSlice i k)))
    have hb := ha.sub_const z.2
    rw [hz] at ht
    have he := DFunLike.congr_fun (ht.unique hb) w
    rw [alongGraph,hz]
    exact he.trans ((DFunLike.congr_fun ha.fderiv w).symm.trans
      (jacobian_apply (Q.forward m (cubeInput i x)) 0 w).symm)
  obtain ⟨ha,hb,hc,_⟩ := (Q.center_control hu m).2.inverse_rows Q.d.window
    (v := 0) (by simpa using Q.d.domain_pos.le)
  have hT : ‖T‖ ≤ 2*Q.d.inverse := T.opNorm_le_bound (mul_pos zero_lt_two Q.d.inverse_pos).le
    (hc.sup_bound Q.d.decay.le (mul_pos zero_lt_two Q.d.inverse_pos).le)
  refine selected_bound (T := T) hp ((Q.inverse_equation hx m i).mono fun _ h => h.2)
    (Q.shift_selected hx m i) ?_ ?_ hT h₁ h₂
  · intro w
    rw [hd]
    change M⁻¹ *ᵥ M *ᵥ w = w
    rw [Matrix.mulVec_mulVec,show M⁻¹ * M = 1 from hb,Matrix.one_mulVec]
  intro w
  rw [hd]
  change M *ᵥ M⁻¹ *ᵥ w = w
  rw [Matrix.mulVec_mulVec,show M * M⁻¹ = 1 from ha,Matrix.one_mulVec]

theorem shift_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s → AtBound n (Q.cubeShift m i) (x,0) (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.forward_derivatives hA (n+1)
  have h₁ := Subexponential.const zero_le_one
  have hc := ((hu.compose (h₁.max h₁) (n+1)).add h₁).implicitCost h₁
    (Subexponential.const (mul_pos zero_lt_two Q.d.inverse_pos).le) (n+1)
  refine ⟨min a (min (Q.P.σ/2/12) 1),lt_min ha (lt_min Q.small_cube zero_lt_one),
    _,hc,fun m i x hx => ?_⟩
  obtain ⟨h₀,h₂⟩ := lt_min_iff.mp hx
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  exact (Q.shift_derivative h₃ h₄.le (hp m i x h₀)).lower (Nat.le_succ _)

def cubeArgument (m i : ℕ) (p : CubeData i k) := Q.input m (cubeInput i p.1) p.2

def cubeFree (m i : ℕ) (p : CubeData i k) := Q.free m (cubeInput i p.1) p.2

theorem argument_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s → AtBound n (Q.cubeArgument m i) (x,0) (u i) := by
  obtain ⟨a,ha,u,hu,hc⟩ := Q.center_derivatives hA n
  obtain ⟨b,hb,v,hv,hd⟩ := Q.shift_derivatives hA n
  refine ⟨min a (min b 1),by positivity,_,
    (hu.compose (Subexponential.const zero_le_one) n).add hv,fun m i x hx => ?_⟩
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp hx
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₁
  have hz : ‖(x,(0:CubeSlice i k))‖ ≤ 1 := norm_prod_le_iff.mpr ⟨h₃.le,by simp⟩
  exact (AtBound.comp (f := Prod.fst) (x := (x,0)) (hc m i x h₀)
    (AtBound.unitBall hz n).fst).add (hd m i x h₂)

theorem argument_graph (hA : A.Regular) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s →
      let F := fun y : CubeData i k => (y.1,Q.cubeArgument m i y)
      ‖F (x,0)‖ < r ∧ AtBound n F (x,0) (u i) := by
  obtain ⟨a,ha,hs,hc⟩ := Q.small_center_graph hr
  obtain ⟨b,hb,v,hv,hd⟩ := Q.argument_derivatives hA n
  refine ⟨min a (min b 1),by positivity,_,
    (Subexponential.const zero_le_one).max hv,fun m i x hx => ?_⟩
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp hx
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₁
  have hz : ‖(x,(0:CubeSlice i k))‖ ≤ 1 := norm_prod_le_iff.mpr ⟨h₃.le,by simp⟩
  refine ⟨?_,(AtBound.unitBall hz n).fst.prod (hd m i x h₂)⟩
  change ‖(x,Q.input m (cubeInput i x) 0)‖ < r
  rw [Q.input_origin (Q.cube_near i (h₀.le.trans hs))]
  exact hc m i x h₀

theorem free_graph (hA : A.Regular) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s →
      let F := fun y : CubeData i k => (y.1,Q.cubeFree m i y)
      ‖F (x,0)‖ < r ∧ AtBound n F (x,0) (u i) := by
  obtain ⟨a,ha,hs⟩ := Q.solve_small hr
  obtain ⟨b,hb,v,hv,hd⟩ := Q.solve_bound n
  obtain ⟨s,ht,u,hu,hf⟩ := Q.argument_graph hA n (lt_min hr (lt_min ha hb))
  refine ⟨s,ht,_,hu.max (hv.compose hu n),fun m i x hx => ?_⟩
  obtain ⟨hz,hg⟩ := hf m i x hx
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp hz
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₁
  refine ⟨?_,hg.fst.prod (AtBound.comp (f := fun y => (y.1,Q.cubeArgument m i y))
    (x := (x,0)) (hd i _ h₃) hg)⟩
  rw [Prod.norm_def]
  let q := (x,Q.cubeArgument m i (x,0))
  exact max_lt ((norm_fst_le q).trans_lt h₀) (hs i q h₂)

end KS.Tile.ShellChart
