import KSRefinement.SlabMinimum

/-!
# The quadratic path, its physical endpoints and the volume normalization
-/

noncomputable section
namespace KS.SlabTime
open Cover (Site Edge step)
open Fiber (Alias Dir)
open MeasureTheory

variable {N : ℕ} {c : ℝ} {a : Edge} {V : Velocity}

def initial (N : ℕ) (c : ℝ) (a : Edge) (x : Site) (i : Dir) :=
  (N:ℝ) * Slab.physical N c (x,i) a

def terminal (N : ℕ) (c : ℝ) (a : Edge) (x : Site) (i : Dir) :=
  initial N c a (step x 0) i - (initial N c a (step x i) 0 - initial N c a x 0)

def linkPath (d : ℝ) (v : Curve) : Curve := constant d + J v

def path (N : ℕ) (c : ℝ) (a : Edge) (V : Velocity) : Velocity := fun x =>
  (linkPath (initial N c a x 1) (V x).1,linkPath (initial N c a x 2) (V x).2)

theorem path_start (N : ℕ) (c : ℝ) (a : Edge) (V : Velocity) (x : Site) :
    (path N c a V x).1 0 = initial N c a x 1 ∧
    (path N c a V x).2 0 = initial N c a x 2 := by
  simp [path,linkPath]

theorem terminal_eq (N : ℕ) (c : ℝ) (a : Edge) (x : Site) (i : Dir) :
    initial N c a x i + face N c a x 0 i = terminal N c a x i := by
  simp only [face,terminal,initial,Slab.increment]
  ring

theorem path_end (hv : feasible N c a V) (x : Site) :
    (path N c a V x).1 1 = terminal N c a x 1 ∧
    (path N c a V x).2 1 = terminal N c a x 2 := by
  change initial N c a x 1 + mean (V x).1 = _ ∧ initial N c a x 2 + mean (V x).2 = _
  rw [(hv.2 x).1,(hv.2 x).2,terminal_eq,terminal_eq]
  exact ⟨rfl,rfl⟩

theorem linkPath_deriv (d : ℝ) (v : Curve) (t : Time) :
    HasDerivWithinAt (extend (linkPath d v)) (v t) (Set.Icc (0:ℝ) 1) t := by
  have hh := (integral_deriv v t).const_add d
  rw [extend_mem] at hh
  refine hh.hasDerivWithinAt.congr (fun y hy => ?_) ?_
  · exact congrArg (d+·) (integral_J v hy)
  exact congrArg (d+·) (integral_J v t.property)

theorem path_curl (N : ℕ) (c : ℝ) (a : Edge) (V : Velocity) :
    curl (path N c a V) = field (base N c a) V := by
  funext x
  ext t
  simp only [curl,path,linkPath,field,base,integrate,Pi.add_apply,face,Slab.increment,initial,
    map_sub,ContinuousMap.sub_apply,ContinuousMap.add_apply,constant_apply]
  ring

theorem rooted_sum (hc : Short c) (hN : 0 < N) (a : Edge) :
    HasSum (fun z => rooted N c z a a)
      (action c (electric N c a) (spatial N c a) / (N:ℝ)^3) := by
  have hs : HasSum (fun x => density N c x a a) (action c (electric N c a) (spatial N c a)) := by
    simp only [diagonal]
    exact action_sum _ (square_electric hc hN a) (square_spatial hc hN a)
  have hh : HasSum (fun z => ∑ u : Alias N, density N c (site z u) a a)
      (action c (electric N c a) (spatial N c a)) :=
    ((siteEquiv hN).hasSum_iff.mpr hs).prod_fiberwise fun _ => hasSum_fintype _
  exact hh.div_const _

theorem path_minimum (hc : Short c) (hN : 0 < N) (a : Edge) (hv : feasible N c a V) :
    (∑' z, rooted N c z a a) ≤ action c V (curl (path N c a V)) / (N:ℝ)^3 ∧
    ((∑' z, rooted N c z a a) = action c V (curl (path N c a V)) / (N:ℝ)^3 ↔
      V = electric N c a) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [(rooted_sum hc hN a).tsum_eq,path_curl,div_left_inj' (by positivity)]
  refine ⟨div_le_div_of_nonneg_right (minimum hc hN a hv) (by positivity),?_⟩
  exact ⟨fun he => unique hc hN a hv he.ge,fun he => by rw [he]; rfl⟩

end KS.SlabTime
