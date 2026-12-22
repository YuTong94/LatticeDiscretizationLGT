import KSRefinement.BinaryGrid

/-!
# Gauge covariance on the finite periodic grids

The gauge supplied by quotient equivalence must itself be periodic.
We construct it inductively, including all wraps in the frame paths.
-/

noncomputable section
namespace KS
open Cover Axial Binary Trial
open Wilson (Gauge)

namespace Grid
variable {N T : ℕ}

abbrev Frames (N T : ℕ) := ZMod T → Gauge N

def extend (g : Frames N T) : Frame :=
  fun z => g (project N T z).1 (project N T z).2

def restrict (N T : ℕ) (g : Frame) : Frames N T :=
  fun t x => g (site (t,x))

def Period (N T : ℕ) (g : Frame) := ∀ x y, project N T x = project N T y → g x = g y

theorem extend_period (g : Frames N T) : Period N T (extend g) := by
  intro x y h
  rw [extend,extend,h]

theorem extend_restrict [NeZero N] [NeZero T] {g : Frame} (h : Period N T g) :
    extend (restrict N T g) = g :=
  funext fun z => h _ _ (project_site (project N T z))

theorem lift_gauge (g : Frames N T) (U : SpaceTime N T) :
    lift (spacetimeGauge g U) = Axial.gauge (extend g) (lift U) := by
  funext e
  rcases e with ⟨x,i⟩
  simp only [Axial.gauge,extend,lift,project_step]
  generalize project N T x = p
  rcases p with ⟨t,y⟩
  fin_cases i <;> simp [spacetimeGauge,oriented,direction,Wilson.gauge,Wilson.axis]
  exact congrArg (g (t + 1)) (add_zero y).symm

theorem same_scale {x y : Site} (h : project N T x = project N T y) (s : ℕ) :
    project (N*s) (T*s) (s • x) = project (N*s) (T*s) (s • y) := by
  have hh := project_smul (v := x-y) (N := N) (T := T) (by rw [project_sub,h,sub_self]) s
  rwa [smul_sub,project_sub,sub_eq_zero] at hh

theorem Period.pull {g : Frame} (h : Period (N*2) (T*2) g) : Period N T (Binary.pull g) :=
  fun _ _ he => h _ _ (same_scale he 2)

theorem Repeats.frame {U : Links} (h : Repeats (N*2) (T*2) U) :
    Period N T (Binary.frame U) := by
  intro x y he
  have hv := h.translate (project_smul (v := x-y) (N := N) (T := T)
    (by rw [project_sub,he,sub_self]) 2)
  have hh := translate_connector (x-y) y U
  rw [hv,sub_add_cancel] at hh
  exact congrArg Block.raw hh.symm

theorem Repeats.quotient {k : ℕ} {U : Links} (h : Repeats (N*2^k) (T*2^k) U) :
    ∃ g, Period N T g ∧ centered^[k] U = Axial.gauge g (raw^[k] U) := by
  induction k generalizing N T with
  | zero =>
    refine ⟨1,fun _ _ _ => rfl,?_⟩
    funext e
    simp [Axial.gauge]
  | succ k ih =>
    rw [pow_succ',← mul_assoc,← mul_assoc] at h
    obtain ⟨g,hg,hh⟩ := ih h
    have hp := (h.iterate translate_centered).frame
    refine ⟨(Binary.frame (centered^[k] U))⁻¹ * pull g,?_,?_⟩
    · intro x y he
      simp only [Pi.mul_apply,Pi.inv_apply,hp x y he,hg.pull x y he]
    rw [Function.iterate_succ_apply',centered_raw,← gauge_mul,Function.iterate_succ_apply',
      ← raw_gauge,← hh]

end Grid
namespace Binary
open Grid
variable {N T n i : ℕ} [NeZero N] [NeZero T]

theorem pull_apply (k : ℕ) (g : Frame) (x : Site) : pull^[k] g x = g ((2^k:ℕ) • x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply',pull,ih,pow_succ,mul_smul]

def lower (N T n i : ℕ) (g : Frames (N*2^n) (T*2^n)) : Frames (N*2^i) (T*2^i) :=
  Grid.restrict _ _ (pull^[n-i] (extend g))

theorem endpoint_gauge (hi : i ≤ n) (g : Frames (N*2^n) (T*2^n)) (U : States N T n) :
    endpoint N T n i (spacetimeGauge g U) =
      spacetimeGauge (lower N T n i g) (endpoint N T n i U) := by
  have hp : Period (N*2^i) (T*2^i) (pull^[n-i] (extend g)) := by
    intro x y he
    rw [pull_apply,pull_apply]
    have hh := same_scale he (2^(n-i))
    rw [mul_assoc,mul_assoc,← pow_add,Nat.add_sub_of_le hi] at hh
    exact extend_period g _ _ hh
  apply lift_injective
  rw [lift_endpoint hi,lift_gauge,raw_iterate,lift_gauge,lift_endpoint hi,lower,extend_restrict hp]

def alternate (N T n i : ℕ) (U : States N T n) : States N T i :=
  Grid.sample _ _ (centered^[n-i] (Grid.lift U))

theorem endpoint_quotient (hi : i ≤ n) (U : States N T n) :
    ∃ g, alternate N T n i U = spacetimeGauge g (endpoint N T n i U) := by
  have h : Repeats (N*2^i*2^(n-i)) (T*2^i*2^(n-i)) (lift U) := by
    rw [mul_assoc,mul_assoc,← pow_add,Nat.add_sub_of_le hi]
    exact repeats U
  obtain ⟨g,hg,he⟩ := h.quotient
  refine ⟨Grid.restrict _ _ g,lift_injective ?_⟩
  rw [alternate,lift_sample (h.iterate translate_centered),he,lift_gauge,extend_restrict hg,
    lift_endpoint hi]

theorem observable_endpoint (hi : i ≤ n) (U : States N T n)
    (Φ : Wilson.Flow (N*2^i)) (hΦ : Wilson.Equivariant Φ)
    (loops : List (Wilson.Loop (N*2^i))) :
    Wilson.observable Φ loops (slice (alternate N T n i U)) =
      Wilson.observable Φ loops (slice (endpoint N T n i U)) := by
  obtain ⟨g,hg⟩ := endpoint_quotient hi U
  rw [hg]
  exact Wilson.observable_gauge Φ hΦ loops (g 0) _

end Binary
end KS
