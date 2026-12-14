import KSRefinement.HeatContraction
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# The generator at positive times and at zero

Approximate the right hand side (1 + H)f uniformly by finite combinations.
The elliptic maximum principle controls the preimages, so Hf is approximated
as well. The contraction estimate gives uniform convergence in time of the
evolutions of both sequences.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Real Set Topology Filter

variable {N : ℕ} [NeZero N] {G a t : ℝ} {hG : 0 < G} (B : Family N hG a)
  {f h : CF N}

theorem approximate (hf : Graph G a f h) :
    ∃ p q : ℕ → CF N, (∀ n, B.ClassicalPair (p n) (q n)) ∧
      Tendsto p atTop (𝓝 f) ∧ Tendsto q atTop (𝓝 h) := by
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp (B.dense (f+h))
  choose p q hp he using fun n => B.band_solve (hg n)
  have h₁ : Tendsto p atTop (𝓝 f) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
    rw [dist_eq_norm,← he] at hn
    rw [dist_eq_norm]
    refine (((hp n).graph.sub hf).shift_norm hG).trans_lt ?_
    rwa [show p n - f + (q n - h) = p n + q n - (f+h) by abel]
  refine ⟨p,q,hp,h₁,?_⟩
  have heq : (fun n => g n - p n) = q := by
    funext n
    rw [← he,add_sub_cancel_left]
  simpa only [heq,add_sub_cancel_left] using ht.sub h₁

theorem derivative (hf : Graph G a f h) (U : Config N) (ht : 0 < t) :
    HasDerivAt (fun s => B.S s f U) (-B.S t h U) t := by
  obtain ⟨p,q,hpq,hp,hq⟩ := B.approximate hf
  have hu : TendstoUniformlyOn (fun n s => -B.S s (q n) U)
      (fun s => -B.S s h U) atTop (Ioi 0) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hq ε hε] with n hn s hs
    rw [dist_neg_neg]
    exact (B.point_dist_le (le_of_lt hs) _ _ _).trans_lt ((dist_comm _ _).trans_lt hn)
  refine hasDerivAt_of_tendstoUniformlyOn (f := fun n s => B.S s (p n) U)
    isOpen_Ioi hu (Eventually.of_forall fun n s hs => (hpq n).solution.time s hs U) ?_ ht
  intro s _
  exact (((B.S s).continuous.eval (continuous_const (y := U))).tendsto f).comp hp

theorem generator (hf : Graph G a f h) (U : Config N) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => B.S s f U) (-B.S t h U) (Ici 0) t := by
  rcases ht.eq_or_lt with rfl|ht
  · refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun s hs => (B.derivative hf U hs).differentiableAt.differentiableWithinAt)
      (((B.continuous_eval f U) 0 left_mem_Ici).mono Ioi_subset_Ici_self)
      self_mem_nhdsWithin ?_
    have hl := ((B.continuous_eval h U 0 left_mem_Ici).mono Ioi_subset_Ici_self).neg
    exact Tendsto.congr' (eventually_mem_nhdsWithin.mono fun _ hs =>
      (B.derivative hf U hs).deriv.symm) hl
  exact (B.derivative hf U ht).hasDerivWithinAt

end KS.Hamiltonian.Poly.Family
