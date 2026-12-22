import KSRefinement.RealTime.TerminalKernel

/-!
# Physical columns of a weighted path with an arbitrary positive terminal time
-/
noncomputable section
namespace KS.RealTime
open MeasureTheory Wilson Hamiltonian Real Function
open scoped InnerProductSpace

variable {α : Type} {N : ℕ} [NeZero N] (M : Model N) (γ : α → Rectangle) (n : ℕ)

def loop (a : α) := M.insertion [γ a] n

theorem loop_cont (a : α) : Continuous (loop M γ n a) := by
  let ℓ := Rectangle.onMesh N n (γ a)
  have hc : Continuous (M.flow n ℓ.time) :=
    (Energy.exists_continuous_flow _ (show 0 < M.a₀/2^n from
      div_pos M.spacing_pos (by positivity))).choose_spec.2 _
  exact ((Quaternion.continuous_re.comp (continuous_holonomy ℓ.path)).comp hc).mul
    (continuous_const (y := (1:ℝ)))

def samples (T : ℕ) [NeZero T] (b : ℕ) : Samples α (SpaceTime (N*2^n) (T*2^n)) where
  read := readAt (loop M γ n) b
  meas a _ := (loop_cont M γ n a).measurable.comp ((measurable_pi_apply _).comp measurable_fst)
  unit a _ _ := (M.loop [γ a] n).unit _

namespace Arc
variable {t u : ℝ} {K L : SlabKernel (N*2^n)}

theorem path_columns (hk : StepKernel (M.spectrum n) K t)
    (hl : StepKernel (M.spectrum n) L u) (ht : 0 < t) (hu : 0 < u) (p : Code α) :
    let P := ensemble M γ n
    KernelColumns (M.spectrum n) (extendKernel (spatialHaar _) K (loop M γ n) L p)
      (fun i => P.path t p (P.heat u (P.H.b i))) := by
  let : IsProbabilityMeasure (spatialHaar (N*2^n)) := Projection.config_probability _
  intro P
  induction p with
  | nil =>
    refine ⟨hl.toRowKernel,fun i => ?_,?_⟩
    · have hx : Represents (M.spectrum n) ((M.spectrum n).basis i)
          ((M.spectrum n).ψ i) := (M.spectrum n).representative i
      exact hl.acts hx ((M.spectrum n).regular i) (P.heat_acts hu.le _)
    have hs := P.finite (2*u) (by positivity)
    refine hs.congr fun i => ?_
    change _ = ‖P.heat u (P.H.b i)‖^2
    rw [P.heat_eigen hu.le,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      P.H.b.orthonormal.norm_eq_one,mul_one,sq_abs,sq,← exp_add]
    congr 1
    ring
  | cons a p ih =>
    let Q := extendKernel (spatialHaar _) K (loop M γ n) L p
    let x := fun i => P.path t p (P.heat u (P.H.b i))
    have hc := extend_cont (μ := spatialHaar _) hk.cont (loop_cont M γ n) hl.cont (a::p)
    cases a with
    | none =>
      refine ⟨⟨hc,fun U g V => by simp only [extendKernel,Kernel.comp,ih.invariant]⟩,
        fun i => ?_,?_⟩
      · have hi := ((M.spectrum n).regular i).integrable_of_hasCompactSupport
          (μ := spatialHaar _) (HasCompactSupport.of_compactSpace _)
        have he : applyK (Kernel.comp (spatialHaar _) K Q) ((M.spectrum n).ψ i) =
            applyK K (applyK Q ((M.spectrum n).ψ i)) :=
          funext (Kernel.comp_action hk.cont ih.cont hi)
        rw [extendKernel,he]
        exact hk.acts (ih.action i) (applyK_cont ih.cont ((M.spectrum n).regular i))
          (P.heat_acts ht.le (x i))
      exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun i => pow_le_pow_left₀ (norm_nonneg _) (P.heat_le t (x i)) 2) ih.finite
    | some a =>
      refine ⟨⟨hc,fun U g V => by simp only [extendKernel,ih.invariant]⟩,
        fun i => ?_,?_⟩
      · have he : applyK (extendKernel (spatialHaar _) K (loop M γ n) L (some a::p))
            ((M.spectrum n).ψ i) =
            fun U => (loop M γ n a U : ℂ) * applyK Q ((M.spectrum n).ψ i) U := by
          funext U
          simp only [Q,extendKernel,applyK,Complex.ofReal_mul,mul_assoc,integral_const_mul]
        rw [he]
        exact (ih.action i).insert (M.loop [γ a] n)
      exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun i => pow_le_pow_left₀ (norm_nonneg _) (P.contract a (x i)) 2) ih.finite

end Arc
end KS.RealTime
