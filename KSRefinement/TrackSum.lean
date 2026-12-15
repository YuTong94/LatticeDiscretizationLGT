import KSRefinement.TrackDistant

/-!
# Period-independent derivative estimates for sums of local functions

The norm of a single terminal column is controlled by the sum of
exponentially small responses. This remains true for any finite
number of further derivatives in the product norm.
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
variable {v : Quat}

def growth (η : ℝ) := (2 / (1 - exp (-(η/3))))^3

def pointIndex (x : Vertex N) : TorusIndex 1 N N _root_.Unit := ⟨0,x.1,x.2,()⟩

omit [NeZero N] in
theorem point_dist (x z : Vertex N) : dist (pointIndex x) (pointIndex z) = span x z := by
  change max (cyclic (0:ZMod 1) 0) (max (cyclic x.1 z.1) (cyclic x.2 z.2)) = _
  rw [cyclic_self,← span_eq,span_comm z x,max_eq_right (span_nonneg _ _)]

theorem growth_sum (hη : 0 < η) (x : Vertex N) :
    ∑ z, exp (-η * span x z) ≤ growth η := by
  have hi : Injective (pointIndex (N := N)) := by
    intro z w he
    exact Prod.ext (congrArg TorusIndex.second he) (congrArg TorusIndex.third he)
  have hh := sum_injection_le pointIndex hi
    (fun z => exp (-η * dist (pointIndex x) z)) (fun _ => (exp_pos _).le)
  simpa only [point_dist,Fintype.card_unit,Nat.cast_one,mul_one,growth] using
    hh.trans (torus_sum hη (pointIndex x))

theorem growth_weighted (hη : 0 < η) (hc : 0 ≤ C) (x : Vertex N) :
    ∑ z, C * exp (-η * span z x) ≤ C * growth η := by
  rw [← mul_sum]
  simp_rw [show ∀ z, span z x = span x z from fun z => span_comm z x]
  exact mul_le_mul_of_nonneg_left (growth_sum hη x) hc

def sumSites (F : SiteFn) (N : ℕ) [NeZero N] (p : Data N) := ∑ x, F N x p

theorem RegularSites.sum (h : RegularSites F) (N : ℕ) [NeZero N] : Good (sumSites F N) :=
  Good.sum fun x _ => h N x

theorem RegularSites.response (h : RegularSites F) (hp : Safe p) (e : Link N) (v : Quat) :
    fixedDir (sumSites F N) (atLink e v) p = ∑ x, Response F N x e v p := by
  unfold sumSites fixedDir
  rw [fderiv_sum (fun x _ => (h N x).diff hp),ContinuousLinearMap.sum_apply]
  rfl

theorem Local.columns (h : Local F) (hg : RegularSites F) (hr : Room r) (n : ℕ) :
    ∃ C, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (p : Data N), Zone r p →
      ∀ e, AtBound n (column (sumSites F N) e) p C := by
  obtain ⟨η,A,hη,ha,hf⟩ := h.far_jet hr n
  refine ⟨max 1 (A*growth η),le_max_left ..,?_⟩
  intro N _ p hp e
  have hs : ContDiffAt ℝ (n+1) (sumSites F N) p := by
    simpa only [Nat.cast_succ] using hg.sum N hp.safe (n+1)
  refine column_jet hs fun v hv => ?_
  have hj := AtBound.sum (u := fun x => Response F N x e v) (s := univ)
    (a := fun x => A * exp (-η * span x e.1)) (fun x _ => hf N p hp x e v hv)
  refine (hj.mono ((growth_weighted hη (zero_le_one.trans ha) _).trans (le_max_right ..))).congr ?_
  filter_upwards [hp.safe.eventually] with y hy
  exact hg.response hy _ _

theorem Local.core_columns (h : Local F) (hg : RegularSites F) :
    ∃ C, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N], Columns (sumSites F N) C := by
  obtain ⟨C,hc,hh⟩ := h.columns hg (r := 1/1024) ⟨by norm_num,by norm_num⟩ 1
  exact ⟨C,hc,fun N _ p hp e => hh N p hp.zone e⟩

end KS.Microscopic.Path
