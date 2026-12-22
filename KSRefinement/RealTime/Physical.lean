import KSRefinement.RealTime.EuclideanWords
import KSRefinement.Identification
import KSRefinement.WilsonLoopOperators

/-!
# Real-time observables of the original SU(2) model

The only parameters at a single cutoff are the project's Model, the
initial rectangles (with their positive flow times), and the cutoff
level. Real times are separate from the flow times.
-/
noncomputable section
namespace KS.RealTime
open Real Wilson MeasureTheory Hamiltonian Hamiltonian.Poly
open scoped InnerProductSpace
variable {N : ℕ} [NeZero N] {G a : ℝ}

theorem energy_nonneg (B : Spectrum N G a) (hG : 0 < G) (i : ℕ) : 0 ≤ B.energy i := by
  let v := B.vector i
  have he := B.physical_eigen hG i
  rw [physicalOp,Realization.graph] at he
  have h : (model N hG a).R ((B.energy i:ℂ) • v.val + v.val) = v.val :=
    congrArg Subtype.val he
  have hp := (model N hG a).R_pos ((B.energy i:ℂ) • v.val + v.val)
  have hv : ‖v.val‖ = 1 := B.basis.orthonormal.norm_eq_one _
  rw [h,inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hv] at hp
  simpa using hp

theorem multiplier_contract (B : Spectrum N G a) (F : Insertion N) (x : B.sector) :
    ‖F.multiplier B x‖ ≤ ‖x‖ := by
  change ‖(F.multiplier B x).val‖ ≤ ‖x.val‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [F.multiplier_apply B x] with U h
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (F.unit _)

theorem multiplier_symmetric (B : Spectrum N G a) (F : Insertion N) (x y : B.sector) :
    ⟪F.multiplier B x,y⟫_ℂ = ⟪x,F.multiplier B y⟫_ℂ := by
  rw [Submodule.coe_inner,Submodule.coe_inner,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [F.multiplier_apply B x,F.multiplier_apply B y] with U hx hy
  rw [hx,hy,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

variable {α : Type} (M : Model N) (γ : α → Rectangle) (n : ℕ)

def energy : Diagonal (M.Space n) ℕ := ⟨(M.spectrum n).basis,(M.spectrum n).energy⟩

def ensemble : Ensemble α (M.Space n) where
  H := energy M n
  β := M.β
  pos := M.beta_pos
  nonneg := energy_nonneg _ M.coupling_pos
  finite _ ht :=
    ((M.heat n).factorization (M.spectrum n) 1 ht).heatDiagonal.diagonal.partition.summable
  A a := M.insertionOperator [γ a] n
  contract _ := multiplier_contract _ _
  symmetric _ := multiplier_symmetric _ _

def physical : System α :=
  letI : CompleteSpace (M.Space n) := (M.spectrum n).basis.repr.toIsometryEquiv.completeSpace
  (ensemble M γ n).system

abbrev Basis := HilbertBasis ℕ ℂ (M.Space n)

/-- exp(i t H) A exp(-i t H) on the physical Hilbert space. -/
def heisenberg (p : α × ℝ) : M.Space n →L[ℂ] M.Space n :=
  (energy M n).U (-p.2) * M.insertionOperator [γ p.1] n * (energy M n).U p.2

def numerator (l : List (α × ℝ)) (b : Basis M n) (i : ℕ) : ℂ :=
  ⟪b i,M.gibbsOperator n ((l.map (heisenberg M γ n)).prod (b i))⟫_ℂ

def denominator (b : Basis M n) (i : ℕ) : ℂ :=
  ⟪b i,M.gibbsOperator n (b i)⟫_ℂ

def thermal (l : List (α × ℝ)) (b d : Basis M n) :=
  (∑' i, numerator M γ n l b i) / (∑' i, denominator M n d i)

theorem trace_exists (l : List (α × ℝ)) :
    Nonempty (Basis M n) ∧ ∃ X Z : ℂ, 0 < Z.re ∧ Z.im = 0 ∧
      ∀ b : Basis M n, HasSum (numerator M γ n l b) X ∧ HasSum (denominator M n b) Z := by
  let A := (l.map (heisenberg M γ n)).prod
  let P := ensemble M γ n
  refine ⟨⟨P.H.b⟩,(∑' i, (P.weight i:ℂ) * ⟪P.H.b i,A (P.H.b i)⟫_ℂ),(P.Z : ℂ),P.Z_pos,rfl,fun b => ⟨?_,M.gibbs_trace n b⟩⟩
  exact Gibbs.trace_mul P.H.b (fun _ => (exp_pos _).le) P.gibbs_sum A b

theorem thermal_eq (l : List (α × ℝ)) (b d : Basis M n) :
    thermal M γ n l b d = (physical M γ n).correlation l := by
  let : CompleteSpace (M.Space n) := (M.spectrum n).basis.repr.toIsometryEquiv.completeSpace
  exact (ensemble M γ n).trace l b d

/-- Equation (10) for an arbitrary nonempty physical product. Successive
entries of the list contribute the signed differences t₁-t₂, t₂-t₃, ... -/
theorem thermal_gaps (a : α) (t : ℝ) (l : List (α × ℝ)) (b d : Basis M n) :
    let S := physical M γ n
    thermal M γ n ((a,t)::l) b d = ⟪S.Ω,S.A a (S.gapVector t l)⟫_ℂ := by
  rw [thermal_eq,System.correlation_gaps]

end KS.RealTime
