import KSRefinement.TrackSlabJets

/-!
# Differentiating the path equation at the constant field

A candidate velocity variation can be checked in one update. The
linearized map in the unknown has norm at most one half, so this
test determines the derivative of the selected velocity.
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

theorem constant_solves (s : ℝ) :
    Solves (1 : Frame N) 1 s 0 := by
  have hq : position (1 : Frame N) 0 = 1 := by
    rw [position,map_zero,add_zero]
    rfl
  have hz : staple (1 : Motion N) = 1+1 := by
    ext e t : 2
    simp [staple]
  refine ⟨by norm_num,?_⟩
  have hs : star (1 : Motion N) = 1 := star_one (Motion N)
  have h0 (t : ℝ) : t • (0 : Motion N) = 0 := by ext e u : 2; simp
  simp only [step,rhs,hq,acceleration,force,projection,hz,sub_self,star_add,
    mul_one,one_mul,zero_mul,hs,h0,map_zero,add_zero]

theorem constant_run (hs : |s| < radius) :
    run ((1,1,s) : Data N) = 0 := by
  have hw : Window (1 : Frame N) 1 s :=
    ⟨by norm_num,by norm_num,hs.trans (by norm_num [radius])⟩
  exact hw.solves.unique (constant_solves s) hw

theorem Within.unique_tangent (hp : Within p) {d : Data N}
    (ha : fderiv ℝ Path.update (p,run p) (d,P) = P)
    (hb : fderiv ℝ Path.update (p,run p) (d,R) = R) : P = R := by
  let L := (fderiv ℝ Path.update (p,run p)).comp (ContinuousLinearMap.inr ℝ (Data N) (Motion N))
  have hd := ((hp.update 1).smooth.differentiableAt (by norm_num)).hasFDerivAt
  have hh : HasFDerivAt (fun v => Path.update (p,v)) L (run p) :=
    hd.comp _ ((hasFDerivAt_const p _).prodMk (hasFDerivAt_id _))
  have hl : ‖L‖ ≤ 1/2 := by
    refine hh.le_of_lip' (by norm_num) ?_
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hp.small)] with v hv
    exact step_sub hp.base.le p.2.1 hp.time.le hv.le hp.small.le
  have he : L (P-R) = P-R := by
    change fderiv ℝ Path.update (p,run p) (0,P-R) = _
    rw [show (0,P-R) = (d,P)-(d,R) by simp, map_sub,ha,hb]
  have hi := (L.le_opNorm (P-R)).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  rw [he] at hi
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [hi,norm_nonneg (P-R)]))

theorem tangent_test {f : ℝ → Data N} {d : Data N}
    (hp : Within (f 0)) (hz : run (f 0) = 0) (hf : HasDerivAt f d 0)
    (he : HasDerivAt (fun t => update (f t,t • P)) P 0) :
    HasDerivAt (fun t => run (f t)) P 0 := by
  have hd := ((hp.update 1).smooth.differentiableAt (by norm_num)).hasFDerivAt
  have hr := ((hp.run_jet 1).smooth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) hf
  have hh := hd.comp_hasDerivAt (0:ℝ) (hf.prodMk hr)
  have hk : HasDerivAt (fun t : ℝ => t • P) P 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const P
  have h₁ := (show update ∘ (fun t => (f t,(run ∘ f) t)) =ᶠ[𝓝 (0:ℝ)] run ∘ f from
    (hf.continuousAt.tendsto.eventually hp.eventually).mono fun _ h =>
      (Window.solves h).equation)
  have h₂ : HasFDerivAt update (fderiv ℝ Path.update (f 0,run (f 0))) (f 0,(0:ℝ) • P) := by
    rwa [show (0:ℝ) • P = 0 from zero_smul ℝ P,← hz]
  have he' := h₂.comp_hasDerivAt (0:ℝ) (hf.prodMk hk)
  have hu := hp.unique_tangent ((hh.congr_of_eventuallyEq h₁.symm).unique hr) (he'.unique he)
  rw [← hu]
  exact hr

end KS.Microscopic.Path
