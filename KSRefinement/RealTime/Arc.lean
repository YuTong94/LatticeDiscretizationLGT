import KSRefinement.KernelCycle
import KSRefinement.RealTime.System

/-!
# Weighted half-circles

A list of optional labels codes an arc. A label inserts a multiplier at
the current vertex, and a blank advances one edge. The terminal edge
always remains, so the resulting operator has a continuous kernel.
-/
noncomputable section
namespace KS.RealTime.Arc
open MeasureTheory Function
variable {α X I : Type}

abbrev Code (α : Type) := List (Option α)

def edges : Code α → ℕ
  | [] => 1
  | none::p => edges p + 1
  | some _::p => edges p

theorem positive (p : Code α) : 0 < edges p := by
  induction p with
  | nil => exact Nat.one_pos
  | cons a p ih => cases a <;> simp [edges,ih]

def next (e : ℕ → I) := fun i => e (i+1)

def eval (K : X → X → ℝ) (f : α → X → ℝ) : Code α → (ℕ → I) → (I → X) → ℝ
  | [], e, x => K (x (e 0)) (x (e 1))
  | none::p, e, x => K (x (e 0)) (x (e 1)) * eval K f p (next e) x
  | some a::p, e, x => f a (x (e 0)) * eval K f p e x

theorem congr {K : X → X → ℝ} {f : α → X → ℝ} (p : Code α) (e : ℕ → I)
    {x y : I → X} (he : ∀ i ≤ edges p, x (e i) = y (e i)) :
    eval K f p e x = eval K f p e y := by
  induction p generalizing e with
  | nil => rw [eval,eval,he 0 (by simp [edges]),he 1 (by simp [edges])]
  | cons a p ih =>
    cases a with
    | none =>
      rw [eval,eval,he 0 (by omega),he 1 (positive _),ih (next e) (fun i hi =>
        he (i+1) (Nat.succ_le_succ hi))]
    | some a => rw [eval,eval,he 0 (by omega),ih e he]

variable [MeasurableSpace X] (μ : Measure X) (K : X → X → ℝ) (f : α → X → ℝ)

/-- Apply a code to a specified terminal kernel. -/
def extendKernel (L : X → X → ℝ) : Code α → X → X → ℝ
  | [] => L
  | none :: p => Kernel.comp μ K (extendKernel L p)
  | some a :: p => fun x y => f a x * extendKernel L p x y

def kernel := extendKernel μ K f K

variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [BorelSpace X] [IsProbabilityMeasure μ] {μ K f}
  (hk : Continuous (uncurry K)) (hf : ∀ a, Continuous (f a))

include hk hf

omit [MeasurableSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] hf in
theorem edge_cont (i j : I) : Continuous (fun x : I → X => K (x i) (x j)) :=
  hk.comp (show Continuous (fun x : I → X => (x i,x j)) from
    (continuous_apply i).prodMk (continuous_apply j))

omit [MeasurableSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem eval_cont (p : Code α) (e : ℕ → I) : Continuous (eval K f p e) := by
  induction p generalizing e with
  | nil => exact edge_cont hk (e 0) (e 1)
  | cons a p ih =>
    cases a with
    | none => exact (edge_cont hk (e 0) (e 1)).mul (ih _)
    | some a => exact ((hf a).comp (continuous_apply _)).mul (ih _)

theorem extend_cont {L : X → X → ℝ} (hl : Continuous (uncurry L)) (p : Code α) :
    Continuous (uncurry (extendKernel μ K f L p)) := by
  induction p with
  | nil => exact hl
  | cons a p ih =>
    cases a with
    | none => exact Kernel.continuous_comp hk ih
    | some a => exact ((hf a).comp continuous_fst).mul ih

theorem kernel_cont (p : Code α) : Continuous (uncurry (kernel μ K f p)) :=
  extend_cont hk hf hk p

variable [Group X] [MeasurableMul₂ X] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  [Fintype I] [DecidableEq I]

def Outside (g : (I → X) → ℝ) (e : ℕ → I) (n : ℕ) :=
  ∀ i, 0 < i → i < n → ∀ x y, g (update x (e i) y) = g x

/-- An arc may be closed. Only interior vertices must be distinct from the
rest of the arc. -/
def Interior (e : ℕ → I) (n : ℕ) :=
  ∀ i, 0 < i → i < n → ∀ j ≤ n, e j = e i → j = i

/-- Integrate all interior vertices, leaving both endpoints in the
original product space. An arbitrary continuous factor outside the arc
may be carried along. -/
theorem collapse (p : Code α) (e : ℕ → I) {g : (I → X) → ℝ}
    (hg : Continuous g) (ho : Outside g e (edges p))
    (he : Interior e (edges p)) :
    (∫ x, eval K f p e x * g x ∂Measure.pi fun _ : I => μ) =
      ∫ x, kernel μ K f p (x (e 0)) (x (e (edges p))) * g x ∂Measure.pi fun _ : I => μ := by
  induction p generalizing e g with
  | nil => rfl
  | cons a p ih =>
    have h0 (i : ℕ) (hi : 0 < i) (hi' : i < edges (a::p)) : e 0 ≠ e i :=
      fun h => hi.ne (he i hi hi' 0 (Nat.zero_le _) h)
    cases a with
    | some a =>
      let g' := fun x => f a (x (e 0)) * g x
      have hout : Outside g' e (edges p) := by
        intro i hi hi' x y
        simp only [g',ho i hi hi' x y,update_of_ne (h0 i hi hi')]
      have h := ih e (g := g') (((hf a).comp (continuous_apply _)).mul hg) hout he
      simpa only [eval,kernel,extendKernel,edges,g',mul_assoc,mul_left_comm,mul_comm] using h
    | none =>
      let g' := fun x => K (x (e 0)) (x (e 1)) * g x
      have hg' : Continuous g' :=
        (edge_cont hk (e 0) (e 1)).mul hg
      have hout : Outside g' (next e) (edges p) := by
        intro i hi hi' x y
        have h1 : e 1 ≠ e (i+1) := fun h =>
          (show 1 ≠ i+1 by omega) (he _ (Nat.succ_pos _) (Nat.succ_lt_succ hi') 1 (positive _) h)
        have hu : i+1 < edges (none::p) := Nat.succ_lt_succ hi'
        simp only [g',next,ho _ (Nat.succ_pos _) hu x y,update_of_ne h1,
          update_of_ne (h0 _ (Nat.succ_pos _) hu)]
      have hinj : Interior (next e) (edges p) :=
        fun i _ hi j hj h => Nat.succ.inj
          (he (i+1) (Nat.succ_pos _) (Nat.succ_lt_succ hi) (j+1) (Nat.succ_le_succ hj) h)
      let F := fun x : I → X => kernel μ K f p (x (e 1)) (x (e (edges p+1))) * g' x
      have hc : Continuous F := (edge_cont (kernel_cont (μ := μ) hk hf p) (e 1) (e (edges p+1))).mul hg'
      have hF : ∃ C, ∀ x, ‖F x‖ ≤ C := by
        obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
        exact ⟨C,fun x => hC x (Set.mem_univ _)⟩
      have hp : 1 < edges (none::p) := Nat.succ_lt_succ (positive p)
      have hn : e (edges p+1) ≠ e 1 := fun h => hp.ne' (he 1 Nat.one_pos hp _ le_rfl h)
      refine Eq.trans ?_ ((ih _ hg' hout hinj).trans ((Kernel.resample (μ := μ) (e 1)
        F hc.measurable hF).trans ?_))
      · apply integral_congr_ae
        exact ae_of_all _ fun x => by simp only [eval,g']; ring
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      simp only [F,g',update_self,update_of_ne hn,update_of_ne (h0 1 Nat.one_pos hp),
        ho 1 Nat.one_pos hp x,edges,kernel,extendKernel,Kernel.comp]
      rw [← integral_mul_const]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring

end KS.RealTime.Arc
