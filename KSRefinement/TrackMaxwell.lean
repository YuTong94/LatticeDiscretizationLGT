import KSRefinement.TrackFirstOrder

/-!
# The linearized boundary problem

The two adjoint curl differences have opposite orientations. A
solution of the pinned linear problem gives the derivative of both
the solved velocity and the position.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

variable {p : Data N} {e : Link N} {j : Fin 3} {n : ℕ}
  {F K : Data N → ℝ}
open Hamiltonian

omit [NeZero N] in
theorem linearForce_zero (Q : Motion N) (x : Vertex N) :
    linearForce Q (x,0) = linearCurl Q x - linearCurl Q (x-axis 1) := by
  have hr : across (x,0) = 1 := rfl
  simp only [linearForce,linearStaple,up₁,up₂,up₃,low₁,low₂,low₃,hr,linearCurl,sub_add_cancel]
  abel

omit [NeZero N] in
theorem linearForce_one (Q : Motion N) (x : Vertex N) :
    linearForce Q (x,1) = linearCurl Q (x-axis 0) - linearCurl Q x := by
  have hr : across (x,1) = 0 := rfl
  simp only [linearForce,linearStaple,up₁,up₂,up₃,low₁,low₂,low₃,hr,linearCurl,sub_add_cancel]
  abel

omit [NeZero N] in
theorem accel_rate {q : ℝ → Motion N} (hq : ∀ e, LinearAt (fun t => q t e) 1 (Q e))
    (h : ∀ e, star (Q e) = -Q e) (s : ℝ) (P : Motion N) (e : Link N) :
    LinearAt (fun t : ℝ => acceleration s (q t) (t • P) e) 0 (s^2 • linearForce Q e) := by
  have hv := LinearAt.line (P e)
  have ha := ((hv.mul hv.adj).mul (hq e)).scale (-1)
  have hb := (force_rate hq h e).scale (s^2)
  have ht := ha.sub hb
  simp only [star_zero,mul_zero,zero_mul,add_zero,smul_zero,sub_zero,smul_neg,zero_sub,neg_neg] at ht
  exact ht

def Varies (u : ℝ → Frame N) (X : Frame N) :=
  ∀ e, LinearAt (fun t => u t e) 1 (X e)

variable {u w : ℝ → Frame N}

omit [NeZero N] in
theorem Varies.derivative (hu : Varies u X) : HasDerivAt u X 0 :=
  hasDerivAt_pi.mpr fun e => (hu e).rate

omit [NeZero N] in
theorem Varies.value (hu : Varies u X) : u 0 = 1 :=
  funext fun e => (hu e).value

omit [NeZero N] in
theorem Varies.location (hu : Varies u X) (P : Motion N) (e : Link N) :
    LinearAt (fun t : ℝ => position (u t) (t • P) e) 1 (position X P e) := by
  have h := ((hu e).map flat).add ((LinearAt.line (P e)).map J)
  rw [map_zero,add_zero] at h
  exact h

structure Maxwell (s : ℝ) (X Y : Frame N) (P : Motion N) : Prop where
  skew : ∀ e, star (position X P e) = -position X P e
  equation : ∀ e, flat (Y e-X e) + pin (s^2 • linearForce (position X P) e) = P e

omit [NeZero N] in
theorem Maxwell.update_rate (h : Maxwell s X Y P) (hu : Varies u X) (hw : Varies w Y) :
    HasDerivAt (fun t : ℝ => update ((u t,w t,s),t • P)) P 0 := by
  rw [hasDerivAt_pi]
  intro e
  simp only [update,step,rhs,Pi.add_apply,fix_eq,green_eq,Pi.sub_apply]
  have ha := ((hw e).sub (hu e)).map flat
  have hb := (accel_rate (hu.location P) h.skew s P e).map pin
  exact (ha.add hb).rate.congr_deriv (h.equation e)

theorem Maxwell.rates (h : Maxwell s X Y P) (hs : |s| < radius)
    (hu : Varies u X) (hw : Varies w Y) :
    LinearAt (fun t => run (u t,w t,s)) 0 P ∧
    LinearAt (fun t => move (u t,w t,s)) 1 (position X P) := by
  have he : run (u 0,w 0,s) = 0 := by rw [hu.value,hw.value,constant_run hs]
  have hf : HasDerivAt (fun t => (u t,w t,s)) (X,Y,0) 0 :=
    hu.derivative.prodMk (hw.derivative.prodMk (hasDerivAt_const _ _))
  have hg : Within (u 0,w 0,s) := by
    rw [hu.value,hw.value]
    exact ⟨by norm_num,by norm_num,hs.trans (by norm_num [radius])⟩
  have hd := tangent_test hg he hf (h.update_rate hu hw)
  refine ⟨⟨he,hd⟩,?_,?_⟩
  · change position (u 0) (run (u 0,w 0,s)) = 1
    rw [he,hu.value,position,map_zero,add_zero]
    rfl
  exact (fix.hasFDerivAt.comp_hasDerivAt _ hu.derivative).add
    (integral.hasFDerivAt.comp_hasDerivAt _ hd)

end KS.Microscopic.Path
