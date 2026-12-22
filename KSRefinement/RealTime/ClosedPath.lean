import KSRefinement.RealTime.Encode

/-!
# A whole Euclidean circle with a multiplier at the closing vertex

The path is encoded by blanks (one time step) and labels (an insertion).
Split the code at its final blank. Every remaining label is read at
the starting point, with the operator order retained in the code.
-/
noncomputable section
namespace KS.RealTime.Arc
open MeasureTheory Function
variable {α X I : Type} {T : ℕ} [NeZero T]

/-- Split off the last edge of any nonempty walk. -/
theorem split_code (q : Code α) (h : edges q = T+1) :
    ∃ (p : Code α) (r : List α), edges p = T ∧ q = p ++ none :: r.map some := by
  have ht := NeZero.pos T
  have he (l : Code α) (hl : edges l = 1) : ∃ r : List α, l = r.map some := by
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons a l ih =>
      cases a with
      | none => have := positive l; rw [edges] at hl; omega
      | some a =>
        obtain ⟨r,hr⟩ := ih hl
        exact ⟨a::r,by simp [hr]⟩
  induction q generalizing T with
  | nil => rw [edges] at h; omega
  | cons a q ih =>
    cases a with
    | some a =>
      obtain ⟨p,r,hp,hr⟩ := ih h ht
      exact ⟨some a :: p,r,hp,by rw [hr]; rfl⟩
    | none =>
      rw [edges,Nat.succ_inj] at h
      by_cases hu : T = 1
      · obtain ⟨r,hr⟩ := he q (h.trans hu)
        exact ⟨[],r,hu.symm,by rw [hr]; rfl⟩
      let : NeZero (T-1) := ⟨by omega⟩
      obtain ⟨p,r,hp,hr⟩ := ih (T := T-1) (by omega) (by omega)
      exact ⟨none :: p,r,by rw [edges,hp]; omega,by rw [hr]; rfl⟩

def marks (f : α → X → ℝ) (p : Code α) := eval (I := I) (fun _ _ => 1) f p
def finalMarks (f : α → X → ℝ) (r : List α) (x : X) := (r.map fun a => f a x).prod

theorem final_eval (f : α → X → ℝ) (r : List α) (e : ℕ → I) (x : I → X) :
    marks f (r.map some) e x = finalMarks f r (x (e 0)) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    simp only [marks,eval,List.map_cons,finalMarks,List.prod_cons] at ih ⊢
    rw [ih]

theorem marks_split (K : X → X → ℝ) (f : α → X → ℝ) (p : Code α) (r : List α)
    (e : ℕ → I) (x : I → X) :
    marks f (p ++ none :: r.map some) e x * line K (edges p) e x =
      eval K f p e x * finalMarks f r (x (e (edges p))) := by
  unfold marks
  induction p generalizing e with
  | nil =>
    rw [List.nil_append,eval,eval,one_mul,show eval (fun _ _ => 1) f (r.map some) (next e) x = _
      from final_eval f r (next e) x]
    simp [edges,line,next,mul_comm]
  | cons a p ih =>
    rw [List.cons_append]
    cases a with
    | some a => rw [eval,eval,edges,mul_assoc,ih,mul_assoc]
    | none =>
      rw [eval,eval,one_mul,edges,line_succ,mul_left_comm,ih,← mul_assoc]
      rfl

variable [MeasurableSpace X] {μ : Measure X} {K : X → X → ℝ} {f : α → X → ℝ}
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [BorelSpace X] [IsProbabilityMeasure μ] [Group X] [MeasurableMul₂ X]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

theorem closed_path (hk : Continuous (uncurry K)) (hf : ∀ a, Continuous (f a))
    (p : Code α) (r : List α) (hp : edges p = T) :
    (∫ x, marks f (p ++ none :: r.map some) (plus T) x *
      ∏ j : ZMod T, K (x j) (x (j+1)) ∂Measure.pi fun _ : ZMod T => μ) =
    ∫ u, kernel μ K f p u u * finalMarks f r u ∂μ := by
  have hsep : Interior (plus T) (edges p) := by
    rw [hp]
    intro i hi hi' j hj he
    have hz := congrArg ZMod.val he
    rcases hj.eq_or_lt with rfl|hj
    · simp only [plus,ZMod.natCast_self,ZMod.val_zero,ZMod.val_natCast_of_lt hi'] at hz
      omega
    simpa only [plus,ZMod.val_natCast_of_lt hi',ZMod.val_natCast_of_lt hj] using hz
  have h₀ : plus T 0 = 0 := by simp [plus]
  have h₁ : plus T (edges p) = 0 := by rw [hp,plus,ZMod.natCast_self]
  let g := fun x : ZMod T → X => finalMarks f r (x 0)
  have hc : Continuous (finalMarks f r) := by
    induction r with
    | nil => exact continuous_const
    | cons a r ih => exact (hf a).mul ih
  have hg : Continuous g := hc.comp (continuous_apply _)
  have ho : Outside g (plus T) (edges p) := by
    intro i hi hi' x y
    have h : 0 ≠ plus T i := h₀ ▸
      (fun h => hi.ne (hsep i hi hi' 0 (Nat.zero_le _) h) : plus T 0 ≠ plus T i)
    simp only [g,update_of_ne h]
  refine Eq.trans ?_ ((collapse (μ := μ) hk hf p _ hg ho hsep).trans ?_)
  · apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only
    have he : line K (edges p) (plus T) x = ∏ j : ZMod T, K (x j) (x (j+1)) :=
      by rw [hp,line_plus]
    rw [← he,marks_split,h₁]
  rw [h₀,h₁]
  let G := fun u => kernel μ K f p u u * finalMarks f r u
  have hG : Continuous G := ((kernel_cont hk hf p).comp (continuous_id.prodMk continuous_id)).mul hc
  have hv : Continuous (fun x : ZMod T → X => G (x 0)) := hG.comp (continuous_apply _)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  simpa only [update_self,integral_const,probReal_univ,one_smul] using
    Kernel.resample (μ := μ) (0 : ZMod T) (fun x => G (x 0)) hv.measurable
      ⟨C,fun x => hC x (Set.mem_univ _)⟩

end KS.RealTime.Arc
