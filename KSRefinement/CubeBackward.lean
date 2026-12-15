import KSRefinement.CubeMorse

/-!
# Background derivatives of the inverse Morse map

On a fixed product ball the clipping is the identity. Local uniqueness
within the Morse window selects the physical branch of the equation
for every nearby background and every small displacement.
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

theorem shift_small (hr : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ ∀ m i y, ‖y‖ < r → ‖Q.cubeShift m i y‖ < s := by
  have hd := mul_pos zero_lt_two Q.d.inverse_pos
  refine ⟨min (Q.P.σ/2/12) (min (Q.P.u/2) (s/(2*Q.d.inverse))),
    lt_min Q.small_cube (lt_min (half_pos Q.P.cutoff) (div_pos hr hd)),?_⟩
  intro m i y hy
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hy
  have hu := Q.cube_near i ((norm_fst_le y).trans h₁.le)
  have hv := (norm_snd_le y).trans_lt h₂
  letI := fineMetric (i+1) (i+1) k
  have he := (Q.center_control hu m).2.inverse_size Q.d.window
    ((trimBox_strict Q.P.cutoff y.2).trans Q.P.top.room)
  apply he.trans_lt
  rw [trimBox_inside Q.P.cutoff (lt_min_iff.mp hv).1.le,mul_comm]
  exact (lt_div_iff₀ hd).mp (lt_min_iff.mp hv).2

variable {z : CubeData i k}

theorem inverse_equation (hx : ‖z.1‖ < Q.P.σ/2/12) (hw : ‖z.2‖ < Q.P.u/2) (m : ℕ) :
    ∀ᶠ p in 𝓝 z, Q.near (cubeInput i p.1) ∧
    Q.inverseEquation m i (p,Q.cubeShift m i p) = 0 := by
  filter_upwards [continuousAt_fst.norm.eventually (gt_mem_nhds hx),
    continuousAt_snd.norm.eventually (gt_mem_nhds hw)] with p hp ht
  have hu := Q.cube_near i (le_of_lt hp)
  exact ⟨hu,sub_eq_zero.mpr ((Q.forward_shift hu m p.2).trans
    (trimBox_inside Q.P.cutoff (le_of_lt ht)))⟩

theorem shift_selected (hx : ‖z.1‖ < Q.P.σ/2/12) (hw : ‖z.2‖ < Q.P.u/2) (m : ℕ) :
    Selected (Q.inverseEquation m i) (Q.cubeShift m i) z := by
  letI := fineMetric (i+1) (i+1) k
  right
  have h₀ : ‖Q.cubeShift m i z‖ < Q.d.domain :=
    (Q.shift_inside (Q.cube_near i hx.le) m z.2).trans (Q.inner_lt.trans Q.domain_lt)
  filter_upwards [continuousAt_fst.eventually (Q.inverse_equation hx hw m),
    continuousAt_snd.norm.eventually (gt_mem_nhds h₀)] with p hp ht
  intro he
  have hi := (Q.center_control hp.1 m).2.injective Q.d.window
  exact hi (mem_closedBall_zero_iff.mpr
    ((Q.shift_inside hp.1 m p.1.2).trans (Q.inner_lt.trans Q.domain_lt)).le)
    (mem_closedBall_zero_iff.mpr (le_of_lt ht))
    ((sub_eq_zero.mp hp.2).trans (sub_eq_zero.mp he).symm)

def shiftCost (n : ℕ) (A D : ℝ) :=
  implicitCost (AtBound.compCost n A (max 1 1) + 1) 1 (2*D) n

theorem shift_derivative (hx : ‖z.1‖ < Q.P.σ/2/12) (hw : ‖z.2‖ < Q.P.u/2)
    (h₁ : ‖z‖ ≤ 1) (h₂ : ‖Q.cubeShift m i z‖ ≤ 1)
    (hf : AtBound (n+1) (Q.cubeForward m i) (z.1,Q.cubeShift m i z) C) :
    AtBound (n+1) (Q.cubeShift m i) z (shiftCost (n+1) C Q.d.inverse) := by
  letI := fineMetric (i+1) (i+1) k
  let v := Q.cubeShift m i z
  let M := Q.cubeJacobian m i (z.1,v)
  let T := (Matrix.toLin' M⁻¹).toContinuousLinearMap
  have hu := Q.cube_near i hx.le
  have hv : ‖v‖ < Q.d.domain :=
    (Q.shift_inside hu m z.2).trans (Q.inner_lt.trans Q.domain_lt)
  have hp : AtBound (n+1) (Q.inverseEquation m i) (z,v)
      (AtBound.compCost (n+1) C (max 1 1) + 1) := by
    have hh : ‖(z,v)‖ ≤ 1 := norm_prod_le_iff.mpr ⟨h₁,h₂⟩
    have hid := AtBound.unitBall hh (n+1)
    exact (AtBound.comp (f := fun q => (q.1.1,q.2)) (x := (z,v)) hf
      (hid.fst.fst.prod hid.snd)).sub hid.fst.snd
  have hd (w : CubeSlice i k) :
      alongGraph (Q.inverseEquation m i) (Q.cubeShift m i) z (0,w) = M *ᵥ w := by
    have ht := (hp.smooth.differentiableAt (by simp)).hasFDerivAt.comp v
      ((hasFDerivAt_const z v).prodMk (hasFDerivAt_id v))
    have ha := (hf.smooth.differentiableAt (by simp)).hasFDerivAt.comp v
      ((hasFDerivAt_const z.1 v).prodMk (hasFDerivAt_id v))
    have hb := ha.sub_const z.2
    have he := DFunLike.congr_fun (ht.unique hb) w
    exact he.trans ((DFunLike.congr_fun ha.fderiv w).symm.trans
      (jacobian_apply (Q.forward m (cubeInput i z.1)) v w).symm)
  obtain ⟨ha,hb,hc,_⟩ := (Q.center_control hu m).2.inverse_rows Q.d.window hv.le
  have hT : ‖T‖ ≤ 2*Q.d.inverse := T.opNorm_le_bound (mul_pos zero_lt_two Q.d.inverse_pos).le
    (hc.sup_bound Q.d.decay.le (mul_pos zero_lt_two Q.d.inverse_pos).le)
  refine selected_bound (T := T) hp ((Q.inverse_equation hx hw m).mono fun _ h => h.2)
    (Q.shift_selected hx hw m) ?_ ?_ hT h₁ h₂
  · intro w
    rw [hd]
    change M⁻¹ *ᵥ M *ᵥ w = w
    rw [Matrix.mulVec_mulVec,show M⁻¹ * M = 1 from hb,Matrix.one_mulVec]
  intro w
  rw [hd]
  change M *ᵥ M⁻¹ *ᵥ w = w
  rw [Matrix.mulVec_mulVec,show M * M⁻¹ = 1 from ha,Matrix.one_mulVec]

theorem displaced_shift (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i p, ‖p‖ < s → AtBound n (Q.cubeShift m i) p (u i) := by
  obtain ⟨a,ha,u,hu,hp⟩ := Q.displaced_forward hA (n+1)
  obtain ⟨b,hb,hd⟩ := Q.shift_small (lt_min ha zero_lt_one)
  have h₁ := Subexponential.const zero_le_one
  have hc := ((hu.compose (h₁.max h₁) (n+1)).add h₁).implicitCost h₁
    (Subexponential.const (mul_pos zero_lt_two Q.d.inverse_pos).le) (n+1)
  refine ⟨min (min a b) (min (Q.P.σ/2/12) (min (Q.P.u/2) 1)),
    lt_min (lt_min ha hb) (lt_min Q.small_cube (lt_min (half_pos Q.P.cutoff) zero_lt_one)),
    _,hc,fun m i p h => ?_⟩
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp (lt_min_iff.mp h).1
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp (lt_min_iff.mp h).2
  obtain ⟨h₆,h₀⟩ := lt_min_iff.mp h₅
  obtain ⟨hv,hv'⟩ := lt_min_iff.mp (hd m i p h₃)
  have hg : ‖(p.1,Q.cubeShift m i p)‖ < a := by
    rw [Prod.norm_def]
    exact max_lt ((norm_fst_le p).trans_lt h₂) hv
  exact (Q.shift_derivative ((norm_fst_le p).trans_lt h₄)
    ((norm_snd_le p).trans_lt h₆) h₀.le hv'.le (hp m i _ hg)).lower (Nat.le_succ _)

theorem shift_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s → AtBound n (Q.cubeShift m i) (x,0) (u i) := by
  obtain ⟨s,hs,u,hu,h⟩ := Q.displaced_shift hA n
  exact ⟨s,hs,u,hu,fun m i x hx => h m i (x,0) (by
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact hx)⟩

def cubeArgument (m i : ℕ) (p : CubeData i k) := Q.input m (cubeInput i p.1) p.2

def cubeFree (m i : ℕ) (p : CubeData i k) := Q.free m (cubeInput i p.1) p.2

theorem argument_small (ha : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ ∀ m i y, ‖y‖ < r → ‖(y.1,Q.cubeArgument m i y)‖ < s := by
  obtain ⟨a,h₁,_,hh⟩ := Q.shifted_ball ha
  obtain ⟨b,h₂,hb⟩ := Q.shift_small (half_pos ha)
  refine ⟨min a b,lt_min h₁ h₂,fun m i y hy => ?_⟩
  obtain ⟨ha',hb'⟩ := lt_min_iff.mp hy
  exact hh i m y.1 ((norm_fst_le y).trans_lt ha') _ (hb m i y hb')

theorem displaced_argument (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i p, ‖p‖ < s → AtBound n (Q.cubeArgument m i) p (u i) := by
  obtain ⟨a,ha,u,hu,hc⟩ := Q.center_derivatives hA n
  obtain ⟨b,hb,v,hv,hd⟩ := Q.displaced_shift hA n
  refine ⟨min a (min b 1),by positivity,_,
    (hu.compose (Subexponential.const zero_le_one) n).add hv,fun m i p hx => ?_⟩
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp hx
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₁
  exact (AtBound.comp (f := Prod.fst) (x := p) (hc m i p.1 ((norm_fst_le p).trans_lt h₀))
    (AtBound.unitBall h₃.le n).fst).add (hd m i p h₂)

theorem argument_derivatives (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s → AtBound n (Q.cubeArgument m i) (x,0) (u i) := by
  obtain ⟨s,hs,u,hu,h⟩ := Q.displaced_argument hA n
  exact ⟨s,hs,u,hu,fun m i x hx => h m i (x,0) (by
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact hx)⟩

theorem displaced_argument_graph (hA : A.Regular) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i p, ‖p‖ < s →
      let F := fun y : CubeData i k => (y.1,Q.cubeArgument m i y)
      ‖F p‖ < r ∧ AtBound n F p (u i) := by
  obtain ⟨a,ha,hc⟩ := Q.argument_small hr
  obtain ⟨b,hb,v,hv,hd⟩ := Q.displaced_argument hA n
  refine ⟨min a (min b 1),by positivity,_,
    (Subexponential.const zero_le_one).max hv,fun m i p hp => ?_⟩
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp hp
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₁
  exact ⟨hc m i p h₀,(AtBound.unitBall h₃.le n).fst.prod (hd m i p h₂)⟩

theorem argument_graph (hA : A.Regular) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s →
      let F := fun y : CubeData i k => (y.1,Q.cubeArgument m i y)
      ‖F (x,0)‖ < r ∧ AtBound n F (x,0) (u i) := by
  obtain ⟨s,hs,u,hu,h⟩ := Q.displaced_argument_graph hA n hr
  exact ⟨s,hs,u,hu,fun m i x hx => h m i (x,0) (by
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact hx)⟩

theorem displaced_free_graph (hA : A.Regular) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i p, ‖p‖ < s →
      let F := fun y : CubeData i k => (y.1,Q.cubeFree m i y)
      ‖F p‖ < r ∧ AtBound n F p (u i) := by
  obtain ⟨a,ha,hs⟩ := Q.solve_small hr
  obtain ⟨b,hb,v,hv,hd⟩ := Q.solve_bound n
  obtain ⟨s,ht,u,hu,hf⟩ := Q.displaced_argument_graph hA n (lt_min hr (lt_min ha hb))
  refine ⟨s,ht,_,hu.max (hv.compose hu n),fun m i p hx => ?_⟩
  obtain ⟨hz,hg⟩ := hf m i p hx
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp hz
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₁
  refine ⟨?_,hg.fst.prod (AtBound.comp (f := fun y => (y.1,Q.cubeArgument m i y))
    (x := p) (hd i _ h₃) hg)⟩
  rw [Prod.norm_def]
  let q := (p.1,Q.cubeArgument m i p)
  exact max_lt ((norm_fst_le q).trans_lt h₀) (hs i q h₂)

theorem free_graph (hA : A.Regular) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i x, ‖x‖ < s →
      let F := fun y : CubeData i k => (y.1,Q.cubeFree m i y)
      ‖F (x,0)‖ < r ∧ AtBound n F (x,0) (u i) := by
  obtain ⟨s,hs,u,hu,h⟩ := Q.displaced_free_graph hA n hr
  exact ⟨s,hs,u,hu,fun m i x hx => h m i (x,0) (by
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact hx)⟩

end KS.Tile.ShellChart
