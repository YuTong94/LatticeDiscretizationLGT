import KSRefinement.TrackMaxwell

/-!
# Second order energy from the first variation of the links

For a unit path the plaquette defect is one half the squared chord
between its two oriented two-link paths. The limit only involves the
derivative of that chord and of the velocity.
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

def chord (Q : Motion N) (z : Vertex N) := (face Q z).1 - (face Q z).2

omit [NeZero N] in
theorem unit_chord (hu : Unit Q) (z : Vertex N) :
    dot (chord Q z) (chord Q z) = (2:ℝ) • square Q z := by
  apply ContinuousMap.ext
  intro t
  have h₁ : ‖(face Q z).1 t‖ = 1 := by
    rw [face,ContinuousMap.mul_apply,norm_mul,hu,hu,one_mul]
  have h₂ : ‖(face Q z).2 t‖ = 1 := by
    rw [face,ContinuousMap.mul_apply,norm_mul,hu,hu,one_mul]
  rw [dot_eq,chord,ContinuousMap.sub_apply,real_inner_self_eq_norm_sq,norm_sub_sq_real,
    h₁,h₂,ContinuousMap.smul_apply,square,ContinuousMap.sub_apply,flat_at,dot_eq,smul_eq_mul]
  ring

theorem LinearAt.link {q : ℝ → Motion N} (h : LinearAt q Q P) (e : Link N) :
    LinearAt (fun t => q t e) (Q e) (P e) := h.map (ContinuousLinearMap.proj e)

theorem LinearAt.chord {q : ℝ → Motion N} (h : LinearAt q 1 Q) (z : Vertex N) :
    LinearAt (fun t => Path.chord (q t) z) 0 (linearCurl Q z) := by
  have ha := (h.link (z,0)).mul_one (h.link (z+axis 0,1))
  have hb := (h.link (z,1)).mul_one (h.link (z+axis 1,0))
  have hd := ha.sub hb
  rw [sub_self] at hd
  exact hd

def lengthSquare (f : Track Quat) := mean (dot f f)

theorem lengthSquare_continuous : Continuous lengthSquare := by
  unfold lengthSquare
  simp only [dot_rep]
  exact mean.continuous.comp (realCurve.continuous.comp (continuous_id.mul starCurve.continuous))

theorem lengthSquare_scale (f : Track Quat) (t : ℝ) :
    lengthSquare (t⁻¹ • f) = lengthSquare f / t^2 := by
  simp only [lengthSquare,dot_rep,map_smul,mul_smul_comm,smul_mul_assoc,smul_eq_mul]
  rw [div_eq_mul_inv,← inv_pow]
  ring

theorem LinearAt.energy {f : ℝ → Track Quat} {v : Track Quat} (h : LinearAt f 0 v) :
    Tendsto (fun t => lengthSquare (f t) / t^2) (𝓝[≠] 0) (𝓝 (lengthSquare v)) := by
  have ht : Tendsto (fun t : ℝ => t⁻¹ • f t) (𝓝[≠] 0) (𝓝 v) := by
    simpa only [zero_add,h.value,sub_zero] using h.rate.tendsto_slope_zero
  simpa only [Function.comp_def,lengthSquare_scale] using
    (lengthSquare_continuous.tendsto v).comp ht

def linearAction (c : ℝ) (Q P : Motion N) (z : Vertex N) :=
  2/c * (∑ j : Fin 2, lengthSquare (P (z,j))) + 2*c * lengthSquare (linearCurl Q z)

theorem linear_limit {f : ℝ → Data N}
    (hv : LinearAt (fun t => run (f t)) 0 P) (hq : LinearAt (fun t => move (f t)) 1 Q)
    (hu : ∀ᶠ t in 𝓝 (0:ℝ), Unit (move (f t))) (c : ℝ) (z : Vertex N) :
    Tendsto (fun t => siteAction c N z (f t) / t^2) (𝓝[≠] 0) (𝓝 (linearAction c Q P z)) := by
  have he := (tendsto_finset_sum univ (fun j _ => (hv.link (z,j)).energy)).const_mul (2/c)
  have hm := (hq.chord z).energy.const_mul (2*c)
  refine (he.add hm).congr' ?_
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds] with t ht
  rw [← sum_div,siteAction,siteMagnetic,faceMean]
  simp only [lengthSquare,kineticLink,unit_chord ht,map_smul,smul_eq_mul]
  ring

end KS.Microscopic.Path
