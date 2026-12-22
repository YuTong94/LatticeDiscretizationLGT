import KSRefinement.RealTime.Spacing
import KSRefinement.RealTime.PathTrace

/-!
# The Euclidean trace formula for the full time circle

There is no parity condition on the number of time cells. Each entry of
the list carries the number of time steps *before* that insertion. Taking
the first number to be zero puts the first observable at the origin.
-/
noncomputable section
namespace KS.RealTime
open MeasureTheory Wilson Hamiltonian Real Function
open scoped InnerProductSpace
variable {α : Type} {N T : ℕ} [NeZero N] [NeZero T]

namespace Arc

theorem marks_delay {X I : Type} (f : α → X → ℝ) (p : Code α) (k : ℕ)
    (e : ℕ → I) (x : I → X) :
    marks f (delay k p) e x = marks f p (fun i => e (i+k)) x := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    change 1 * marks f (delay k p) (next e) x = _
    rw [one_mul,ih]
    rfl

variable (M : Model N) (γ : α → Rectangle) (n : ℕ)

theorem marks_shift (l : EndList α) (k : ℕ) (x : Trial.States N T n) :
    marks (loop M γ n) (delay k (encode 1 0 l)) (plus (T*2^n)) x.1 =
      (samples M γ n T 1).test [] l (shift k x) := by
  let F := samples M γ n T 1
  let e := fun i => plus (T*2^n) (i+k)
  have he := eval_encode (fun _ _ => 1) (loop M γ n) 1 0 l x.1 F (shift k x) 1 0 e
    (by intro a i; simp [e,plus,F,samples,readAt,shift,add_comm])
  rw [marks_delay]
  simpa only [marks,line,Finset.prod_const_one,mul_one,Samples.test,Samples.side,one_mul]
    using he

theorem code_trace (p : Code α) (he : edges p = T*2^n+1) :
    let P := ensemble M γ n
    let d := (M.lattice T).laws n
    Gibbs.HasTrace (P.path (dt M T n) p)
      ((∫ x, marks (loop M γ n) p (plus (T*2^n)) x.1 ∂d.μ : ℝ) * (P.Z : ℂ)) := by
  intro P d
  let := Parseval.spatial_left (N*2^n)
  let := Parseval.spatial_right (N*2^n)
  let : IsProbabilityMeasure (spatialHaar (N*2^n)) := Projection.config_probability _
  let t := dt M T n
  have ht := dt_pos M T n
  let K := Projection.projectedKernel d.kernel
  have hk : StepKernel (M.spectrum n) K t :=
    projected_step (M.spectrum n) (M.heat n) ht
  have hl := projected_step (M.spectrum n) (M.heat n) (half_pos ht)
  have hZ : P.Z = (slabPartition (T*2^n) d.kernel).toReal := (M.partition T n).1.tsum_eq
  have hne := P.Z_pos.ne'
  have hc : Continuous (marks (loop M γ n) p (plus (T*2^n))) :=
    eval_cont (K := fun _ _ => 1) continuous_const (loop_cont M γ n) _ _
  rw [projection d _ hc,← hZ,← Complex.ofReal_mul,div_mul_cancel₀ _ hne]
  obtain ⟨q,r,hq,rfl⟩ := split_code p he
  erw [closed_path (μ := spatialHaar (N*2^n)) hk.cont (loop_cont M γ n) q r hq]
  exact closed_trace M γ n hk hl ht q r

end Arc

variable (M : Model N) (γ : α → Rectangle) (T n : ℕ) [NeZero T]

/-- Ordered heat product with the remaining time in front, as in (2). -/
def euclideanOperator (l : EndList α) : M.Space n →L[ℂ] M.Space n :=
  let P := ensemble M γ n
  P.heat (M.β - steps l * dt M T n) * P.chain (dt M T n) l

theorem euclidean_trace (l : EndList α) (hl : steps l ≤ T*2^n) :
    Gibbs.HasTrace (euclideanOperator M γ T n l)
      (((samples M γ n T 1).expect ((M.lattice T).laws n).μ [] l : ℂ) *
        ((ensemble M γ n).Z : ℂ)) := by
  let P := ensemble M γ n
  let k := T*2^n - steps l
  have hq : Arc.edges (Arc.delay k (Arc.encode 1 0 l)) = T*2^n + 1 := by
    rw [Arc.edges_delay,Arc.edges_encode,mul_one]
    unfold k
    omega
  have h := Arc.code_trace M γ n _ hq
  have ht := (dt_pos M T n).le
  have he : k * dt M T n = M.β - steps l * dt M T n := by
    unfold k
    rw [Nat.cast_sub hl,sub_mul]
    exact congrArg (· - steps l * dt M T n) (mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr (NeZero.ne (T*2^n))))
  have hz : P.heat 0 = 1 := ContinuousLinearMap.ext P.heat_zero
  dsimp only at h
  simp_rw [Arc.marks_shift,shift_integral _ _ ((samples M γ n T 1).test_meas [] l)] at h
  rw [P.path_delay ht,P.path_encode ht,he,Nat.cast_zero,zero_mul,hz,mul_one,Nat.cast_one,one_mul] at h
  exact h

/-- Equation (2), allowing repeated slices and total elapsed time exactly β. -/
theorem euclidean_formula (l : EndList α) (hl : steps l ≤ T*2^n) (b d : Basis M n) :
    (↑(∫ x, (samples M γ n T 1).side 1 l 0 x ∂((M.lattice T).laws n).μ) : ℂ) =
      (∑' i, ⟪b i,euclideanOperator M γ T n l (b i)⟫_ℂ) /
        (∑' i, ⟪d i,M.gibbsOperator n (d i)⟫_ℂ) := by
  have hd : HasSum (denominator M n d) ((ensemble M γ n).Z : ℂ) := M.gibbs_trace n d
  have hn : ((ensemble M γ n).Z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ensemble M γ n).Z_pos.ne'
  rw [(euclidean_trace M γ T n l hl b).tsum_eq,show (∑' i, ⟪d i,M.gibbsOperator n (d i)⟫_ℂ) =
    _ from hd.tsum_eq,mul_div_cancel_right₀ _ hn]
  simp [Samples.expect,Samples.test,Samples.side]

end KS.RealTime
