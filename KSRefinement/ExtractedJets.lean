import KSRefinement.ProbeEvaluation

/-!
# The one-step output exists as a bounded family of Taylor arrays

The target exponential weight is variable. It can be chosen uniformly
in the microscopic ratio, strictly below the rate for the limiting
derivatives. The schedule used by the input does not change.
-/
noncomputable section
namespace KS.Axial
open Cover Rooted

def Canonical {n : ℕ} (v : Coeff Component n) : Prop :=
  Symmetric v ∧ ∀ (z : Fin n → Component) (j : Fin n), onTree (z j).1 → v z = 0

end KS.Axial

namespace KS.Tile.ShellChart
open Axial Cover Trial Block Rooted Iteration Envelope Decay Smooth Finset Filter Topology
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m l : ℕ} {s μ : ℝ}
  {Q : ShellChart A k} {Y : Q.Assignment} {a : KernelCost} {u : ℕ → ℝ} {v : Jets}

def Assignment.taylorForm (Y : Q.Assignment) (m : ℕ) (d : Degree 5) : Form LogField d.k :=
  (d.k.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ d.k (Y.backgroundRoot m d.ell) 0

def Assignment.Represents (Y : Q.Assignment) (hμ : 0 < μ) (m : ℕ) (v : Jets) : Prop :=
  ∀ d : Degree 5, ∀ x : LogField, LocalField x →
    Y.taylorForm m d (fun _ => x) = form hμ 0 Cover.radius d.k (v d) (fun _ => x)

theorem Assignment.represents_iff :
    Y.Represents S.positive m v ↔ Y.Identifies m v := Iff.rfl

def Assignment.TaylorDecay (Y : Q.Assignment) (a : KernelCost) : Prop :=
  ∀ m d, ProbeDecay a (Y.taylorForm m d)

theorem CoverControl.taylor_decay (H : CoverControl Y) (hs : 0 < s) (hu : Subexponential u)
    (hb : PeriodicBounds Y 14 s u) : ∃ a, Y.TaylorDecay a := by
  obtain ⟨a,ha⟩ := H.leg_decay hs hu hb
  refine ⟨a,fun m d z => ?_⟩
  have := d.budget
  have := d.minDeg
  have h : 1 ≤ (d.k.factorial:ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  rw [Assignment.taylorForm,ContinuousMultilinearMap.smul_apply,smul_eq_mul,abs_mul,
    abs_of_pos (by positivity : 0 < (d.k.factorial:ℝ)⁻¹)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ h)).trans
    (ha m d.ell (mem_range.mpr (by omega)) d.k (by omega) z)

namespace Assignment.TaylorDecay

def extract (h : Y.TaylorDecay a) (hm : μ < a.rate) (m : ℕ) : Jets :=
  fun d => (h m d).symm.array hm

theorem canonical (h : Y.TaylorDecay a) (hm : μ < a.rate) (m : ℕ) (d : Degree 5) :
    Axial.Canonical (h.extract hm m d) :=
  ⟨(h m d).symm.symmetric hm (symmetrize_symm _),(h m d).symm.no_tree hm⟩

theorem norm_le (h : Y.TaylorDecay a) (hm : μ < a.rate) (m : ℕ) (d : Degree 5) :
    ‖h.extract hm m d‖ ≤ tupleCost a μ d.k := (h m d).symm.norm_le hm

theorem represents (h : Y.TaylorDecay a) (hm : μ < a.rate) (hμ : 0 < μ) (m : ℕ) :
    Y.Represents hμ m (h.extract hm m) := fun d _ hx => ((h m d).diagonal hm hμ hx).symm

end Assignment.TaylorDecay

theorem CoverControl.periodic_test (H : CoverControl Y) (hs : 0 < s) (hu : Subexponential u)
    (hb : PeriodicBounds Y 14 s u) {hμ : 0 < μ} (hv : Y.Represents hμ m v)
    (d : Degree 5) {x : LogField} (hx : LocalField x) :
    Tendsto (fun i => (d.k.factorial:ℝ)⁻¹ *
      iteratedFDeriv ℝ d.k (Y.approximant m d.ell i) 0 (fun _ => x)) atTop
      (𝓝 (form hμ 0 Cover.radius d.k (v d) (fun _ => x))) := by
  have := d.budget
  have := d.minDeg
  have hd := H.derivative_limit hs hu hb m (l := d.ell) (mem_range.mpr (by omega)) d.k
    (by omega)
  rw [← hv d x hx]
  exact (hd.eval_const (fun _ => x)).const_mul (d.k.factorial:ℝ)⁻¹

theorem stationary_decay (Q : ShellChart A k) (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ a, Q.stationaryAssignment.TaylorDecay a := by
  obtain ⟨H⟩ := Q.stationary_control hA ha
  obtain ⟨_,hs,_,hu,h⟩ := Q.periodic_derivatives hA 14
  exact H.taylor_decay hs hu h

end KS.Tile.ShellChart
