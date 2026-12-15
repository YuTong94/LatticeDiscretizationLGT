import KSRefinement.RatioClassical

/-!
# The Hessians on a common ball around each stationary point

Translation by the same slice vector cancels from the displacement.
The direct change of the Hessian is estimated at one of the points,
then a third derivative estimate moves the point.
-/
noncomputable section
namespace KS.Smooth
open Flat
open scoped Matrix

theorem vertical_sub {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [DecidableEq I] {x : E × (I → ℝ)} {F G : E × (I → ℝ) → ℝ}
    (hd : ContDiffAt ℝ 2 (fun y => F y - G y) x) (hg : ContDiffAt ℝ 2 G x) :
    verticalHessian F x - verticalHessian G x =
      verticalHessian (fun y => F y - G y) x := by
  have h₁ : ContDiffAt ℝ 2 (fun z => F (x.1,z) - G (x.1,z)) x.2 :=
    hd.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have h₂ : ContDiffAt ℝ 2 (fun z => G (x.1,z)) x.2 :=
    hg.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have hh := hessian_add h₁ h₂
  simp only [sub_add_cancel] at hh
  exact sub_eq_iff_eq_add.mpr hh

end KS.Smooth

namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

theorem shifted_ball {a : ℝ} (ha : 0 < a) :
    ∃ s : ℝ, 0 < s ∧ s ≤ Q.P.σ/2/12 ∧ ∀ i m x, ‖x‖ < s →
      ∀ v : CubeSlice i k, ‖v‖ < a/2 → ‖(x,Q.cubeCenter m i x + v)‖ < a := by
  obtain ⟨s,hs,hh,hy⟩ := Q.small_center_graph (half_pos ha)
  refine ⟨s,hs,hh,fun i m x hx v hv => ?_⟩
  have he := hy m i x hx
  have h₁ := (norm_fst_le _).trans_lt he
  have h₂ := (norm_snd_le _).trans_lt he
  rw [Prod.norm_def]
  exact max_lt (h₁.trans (half_lt_self ha)) ((norm_add_le ..).trans_lt
    ((add_lt_add h₂ hv).trans_eq (add_halves a)))

theorem shifted_hessian (hA : A.Regular) (h : A.ComparedAt p) :
    ∃ s r : ℝ, 0 < s ∧ 0 < r ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n x, ‖x‖ < s → ∀ v : CubeSlice i k, ‖v‖ < r → ∀ a b,
      ‖hessian (Q.energy (j+S.k*n) (cubeInput i x)) (Q.cubeCenter (j+S.k*n) i x + v) a b -
        hessian (Q.energy (l+S.k*n) (cubeInput i x)) (Q.cubeCenter (l+S.k*n) i x + v) a b‖ ≤
        u i * ((S.s:ℝ)^(-p))^n := by
  obtain ⟨a,ha,u,hu,h₁⟩ := Q.energy_comparison h 2
  obtain ⟨b,hb,v,hv,h₂⟩ := Q.cube_energy hA 3
  obtain ⟨c,hc,w,hw,h₃⟩ := Q.center_comparison h
  obtain ⟨s,hs,_,hh⟩ := Q.shifted_ball (lt_min ha hb)
  refine ⟨_,_,lt_min hc hs,half_pos (lt_min ha hb),_,hu.add (hv.mul hw),?_⟩
  intro i j l n x hx z hz a' b'
  obtain ⟨hc',hs'⟩ := lt_min_iff.mp hx
  let I := j+S.k*n
  let J := l+S.k*n
  let y := (x,Q.cubeCenter I i x + z)
  let y' := (x,Q.cubeCenter J i x + z)
  let f := Q.cubeEnergy I i
  let g := Q.cubeEnergy J i
  have hy := lt_min_iff.mp (hh i I x hs' z hz)
  have ht := lt_min_iff.mp (hh i J x hs' z hz)
  have h₀ := h₁ i j l n y hy.1
  have hd := ((AtBound.hessian (n := 0) h₀).entry a' b').value
  have hg : ContDiffAt ℝ 2 g y := (h₂ J i y hy.2).smooth.of_le (by exact_mod_cast (by decide : (2 : ℕ) ≤ 3))
  have hf : ContDiffAt ℝ 2 (fun w => f w - g w) y := by simpa using h₀.smooth
  rw [← vertical_sub hf hg,Matrix.sub_apply] at hd
  have h₄ : ‖verticalHessian g y a' b' - verticalHessian g y' a' b'‖ ≤ v i * ‖y-y'‖ :=
    AtBound.ball_change (f := fun p => verticalHessian g p a' b')
      (fun p hp => ((h₂ J i p hp).hessian (n := 1)).entry a' b') hy.2 ht.2
  have he : ‖y-y'‖ = ‖Q.cubeCenter I i x - Q.cubeCenter J i x‖ := by
    unfold y y'
    rw [norm_vertical,add_sub_add_right_eq_sub]
  rw [he] at h₄
  rw [add_mul (u i),mul_assoc (v i)]
  exact (norm_sub_le_norm_sub_add_norm_sub (verticalHessian f y a' b')
    (verticalHessian g y a' b') (verticalHessian g y' a' b')).trans
      (add_le_add hd (h₄.trans (mul_le_mul_of_nonneg_left (h₃ i j l n x hc') (hv.nonneg i))))

end KS.Tile.ShellChart
