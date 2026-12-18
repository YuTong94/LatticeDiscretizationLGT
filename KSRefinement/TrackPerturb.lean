import KSRefinement.TrackLocal

/-!
# Uniform bounds on short affine variations at two marked sites
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Filter Topology Set Real Finset Metric Function Decay Smooth
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N M : ℕ} [NeZero N] [NeZero M] {x z : Vertex N} {y w : Vertex M}
  {p : Data N} {q : Data M} {R r s t A B C D η θ β : ℝ} {n k : ℕ}
  {e l : Link N} {i : Fin 2} {j : Fin 3}
variable {a b : Plane}
variable {F G : SiteFn}
variable {v : Data N} {u : Data M}

def vary (p v : Data N) (t : ℝ) := p+t • v

section
omit [NeZero N] [NeZero M]

theorem NearField.vary {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : Link N → E} {g g' : Link M → E}
    (h : NearField x y R D f g) (h' : NearField x y R D f' g') (ht : |t| ≤ 1) :
    NearField x y R (2*D) (f + t • f') (g + t • g') := by
  intro a ha i
  simp only [Pi.add_apply,Pi.smul_apply,add_sub_add_comm,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,two_mul]
  exact add_le_add (h _ ha _) ((mul_le_of_le_one_left (norm_nonneg _) ht).trans (h' _ ha _))

theorem NearData.vary (h : NearData x y R D p q) (h' : NearData x y R D v u) (ht : |t| ≤ 1) :
    NearData x y R (2*D) (Path.vary p v t) (Path.vary q u t) :=
  ⟨h.initial.vary h'.initial ht,h.final.vary h'.final ht,
    by simp only [Path.vary,Prod.snd_add,Prod.smul_snd,h.time,h'.time]⟩

theorem NearData.shrink (h : NearData x y R D p q) (hr : r ≤ R) (hd : D ≤ C) :
    NearData x y r C p q :=
  ⟨fun a ha i => (h.initial a (ha.trans hr) i).trans hd,
   fun a ha i => (h.final a (ha.trans hr) i).trans hd,h.time⟩

theorem Match.near (h : Match x y R p q) (hd : 0 ≤ D) : NearData x y R D p q :=
  ⟨fun a ha i => by rw [h.initial a ha i,sub_self,norm_zero]; exact hd,
    fun a ha i => by rw [h.final a ha i,sub_self,norm_zero]; exact hd,h.time⟩

end

theorem vary_jet (hp : Zone r p) (hv : ‖v‖ ≤ 2) (ht : ‖t‖ < 1) (n : ℕ) :
    AtBound n (vary p v) t (2 + 2^n * 1 * 2) := by
  have hi : AtBound n id t 1 := (AtBound.identity ht.le n).mono (max_self _).le
  exact (AtBound.const hp.within.bound).add (hi.scale (AtBound.const hv))

theorem vary_le (p : Data N) (hv : ‖v‖ ≤ 2) (ht : ‖t‖ < D/2) :
    ‖vary p v t - p‖ < D := by
  rw [vary,add_sub_cancel_left,norm_smul]
  exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_lt (by linarith)

theorem vary_deriv {H : Data N → ℝ} (hd : DifferentiableAt ℝ H p) (v : Data N) :
    HasDerivAt (fun t => H (vary p v t)) (fderiv ℝ H p v) 0 := by
  have he : vary p v 0 = p := by simp [vary]
  have hv : HasDerivAt (vary p v) v 0 := by
    have hh := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
    rw [one_smul] at hh
    exact hh
  have hi := (show DifferentiableAt ℝ H (vary p v 0) by rwa [he]).hasFDerivAt.comp_hasDerivAt
    0 hv
  rw [he] at hi
  exact hi

theorem delta_deriv {H : Data N → ℝ} {K : Data M → ℝ} (hd : DifferentiableAt ℝ H p)
    (hd' : DifferentiableAt ℝ K q) (v : Data N) (u : Data M) :
    fixedDir (fun t => H (vary p v t) - K (vary q u t)) 1 0 =
      fderiv ℝ H p v - fderiv ℝ K q u := by
  rw [fixedDir,fderiv_eq_smul_deriv,one_smul,((vary_deriv hd v).fun_sub (vary_deriv hd' u)).deriv]

theorem perturb_radius (hr : Room r) (hs : Room s) (hrs : r < s) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (N : ℕ) [NeZero N] (p v : Data N) (t : ℝ),
      Zone r p → ‖v‖ ≤ 2 → ‖t‖ < δ → Zone s (vary p v t) := by
  obtain ⟨δ,hδ,h⟩ := margin hr hs hrs
  exact ⟨min (δ/2) 1,by positivity,min_le_right ..,fun _ _ p _ _ hp hv ht =>
    h _ _ _ hp (vary_le p hv (ht.trans_le (min_le_left ..)))⟩

end KS.Microscopic.Path
