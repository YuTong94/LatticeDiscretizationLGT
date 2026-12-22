import KSRefinement.RealTime.Columns
import KSRefinement.GibbsTrace

/-!
# The physical trace as a matrix coefficient on square-summable columns

The partition function is formed in the physical space. Each insertion
acts by left multiplication. The vacuum has column j equal to the j-th
energy vector times the square root of its Gibbs probability.
-/
noncomputable section
namespace KS.RealTime
open Real ComplexConjugate
open scoped InnerProductSpace

structure Ensemble (α E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  H : Diagonal E ℕ
  β : ℝ
  pos : 0 < β
  nonneg : ∀ i, 0 ≤ H.energy i
  finite : ∀ t : ℝ, 0 < t → Summable fun i => exp (-t*H.energy i)
  A : α → E →L[ℂ] E
  contract : ∀ a x, ‖A a x‖ ≤ ‖x‖
  symmetric : ∀ a x y, ⟪A a x,y⟫_ℂ = ⟪x,A a y⟫_ℂ

namespace Ensemble
variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (M : Ensemble α E)

def weight (i : ℕ) := exp (-M.β * M.H.energy i)
def Z := ∑' i, M.weight i

theorem gibbs_sum : Summable M.weight := M.finite _ M.pos

theorem Z_pos : 0 < M.Z := M.gibbs_sum.tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

def amp (s : ℝ) (i : ℕ) := exp (-(M.β/2-s)*M.H.energy i) / √M.Z

theorem amp_mul (s t : ℝ) (i : ℕ) :
    M.amp s i * M.amp t i = exp (-(M.β-s-t)*M.H.energy i) / M.Z := by
  rw [amp,amp,div_mul_div_comm,Real.mul_self_sqrt M.Z_pos.le,← Real.exp_add]
  congr 2
  ring

theorem amp_summable {s : ℝ} (hs : 2*s < M.β) : Summable fun i => (M.amp s i)^2 := by
  simp_rw [sq,M.amp_mul]
  exact (M.finite _ (show 0 < M.β - s - s by linarith)).div_const _

def vacuum : Columns E :=
  ⟨fun i => (M.amp 0 i : ℂ) • M.H.b i, Columns.mem _ (by
    simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      M.H.b.orthonormal.norm_eq_one,mul_one] using
      M.amp_summable (s := 0) (by simpa using M.pos))⟩

def timed (p : α × ℝ) := M.H.U (-p.2) * M.A p.1 * M.H.U p.2

def product (l : List (α × ℝ)) := (l.map M.timed).prod

variable [CompleteSpace E]

def system : System α where
  H := Columns E
  L := M.H.liouville
  Ω := M.vacuum
  stationary t := lp.ext (funext fun i => M.H.eigen_column t M.vacuum i (M.amp 0 i) rfl)
  A a := Columns.left (M.A a)
  contract a := Columns.left_le (M.contract a)
  symmetric a := Columns.left_symmetric (M.symmetric a)

theorem timed_column (p : α × ℝ) (x : Columns E) (i : ℕ) :
    (show Columns E from M.system.timed p x) i = M.timed p (x i) := by
  change (M.H.liouville.U (-p.2) (Columns.left (M.A p.1) (M.H.liouville.U p.2 x))) i =
    M.H.U (-p.2) (M.A p.1 (M.H.U p.2 (x i)))
  rw [M.H.U_column,Columns.left_apply,M.H.U_column,map_smul,map_smul,smul_smul,
    ← phase_add,neg_neg]
  simp [phase,imaginary]

theorem product_column (l : List (α × ℝ)) (x : Columns E) (i : ℕ) :
    (show Columns E from M.system.product l x) i = M.product l (x i) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (show Columns E from M.system.timed p (M.system.product l x)) i =
      M.timed p (M.product l (x i))
    exact (M.timed_column p (M.system.product l x) i).trans (congrArg (M.timed p) ih)

theorem spectral (l : List (α × ℝ)) :
    M.system.correlation l =
      (∑' i, (M.weight i : ℂ) * ⟪M.H.b i,M.product l (M.H.b i)⟫_ℂ) / (M.Z:ℂ) := by
  change ⟪M.vacuum,(show Columns E from M.system.product l M.vacuum)⟫_ℂ = _
  rw [lp.inner_eq_tsum,← tsum_div_const]
  apply tsum_congr
  intro i
  rw [M.product_column]
  change ⟪(M.amp 0 i:ℂ) • M.H.b i,M.product l ((M.amp 0 i:ℂ) • M.H.b i)⟫_ℂ = _
  rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,
    ← Complex.ofReal_mul,M.amp_mul,sub_zero,sub_zero,Complex.ofReal_div,weight]
  ring

theorem trace (l : List (α × ℝ)) (b d : HilbertBasis ℕ ℂ E) :
    let G := Gibbs.operator M.H.b M.weight
    (∑' i, ⟪b i,G (M.product l (b i))⟫_ℂ) / (∑' i, ⟪d i,G (d i)⟫_ℂ) =
      M.system.correlation l := by
  intro G
  have hw : ∀ i, 0 ≤ M.weight i := fun _ => (exp_pos _).le
  have h := Gibbs.trace_mul M.H.b hw M.gibbs_sum (M.product l) b
  change HasSum (fun i => ⟪b i,G (M.product l (b i))⟫_ℂ) _ at h
  rw [h.tsum_eq,(Gibbs.trace _ hw M.gibbs_sum d).tsum_eq,M.spectral]
  rfl

end Ensemble
end KS.RealTime
