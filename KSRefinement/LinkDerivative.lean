import KSRefinement.Words

/-!
# Link differentiability of the polynomial core

The derivative of a letter either vanishes or changes its direction. Thus
there is no increase in the length of a word. The one-parameter group law
moves the derivative from the origin to every point on the orbit.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Real
open scoped RealInnerProductSpace

variable {N : ℕ}

theorem circle_add (j : Fin 3) (s t : ℝ) : circle j (s+t) = circle j s * circle j t := by
  unfold circle
  rw [add_div,cos_add,sin_add,add_mul,mul_add,mul_add]
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    axisQ_sq,smul_smul,smul_neg,sub_smul,add_smul, @mul_comm ℝ _]
  abel

theorem turn_add (e : Link N) (j : Fin 3) (s t : ℝ) (U : Config N) :
    turn e j (s+t) U = turn e j s (turn e j t U) := by
  have h : (⟨circle j (s+t),circle_unit _ _⟩ : SU2) =
      (⟨circle j s,circle_unit _ _⟩ : SU2) * ⟨circle j t,circle_unit _ _⟩ :=
    Subtype.ext (circle_add j s t)
  funext x i
  by_cases he : (x,i) = e <;> simp only [turn,he,h,mul_assoc,if_true,if_false]

def Diff (f : Wave N) : Prop :=
  ∀ (e : Link N) (j : Fin 3) U, DifferentiableAt ℝ (fun t => f (turn e j t U)) 0

variable {f g : Wave N}

namespace Diff

theorem at_zero (hf : Diff f) (e : Link N) (j : Fin 3) U :
    HasDerivAt (fun t => f (turn e j t U)) (D e j f U) 0 :=
  (hf e j U).hasDerivAt

theorem at_time (hf : Diff f) (e : Link N) (j : Fin 3) (U : Config N) (t : ℝ) :
    HasDerivAt (fun s => f (turn e j s U)) (D e j f (turn e j t U)) t := by
  have h := (hasDerivAt_id t).sub_const t
  simp only [id_eq, sub_self] at h
  have he : HasDerivAt (fun s => f (turn e j s (turn e j t U)))
      (D e j f (turn e j t U)) (t-t) := by rw [sub_self]; exact hf.at_zero _ _ _
  simpa only [Function.comp_def, ← turn_add, sub_add_cancel, one_smul] using he.scomp (h := fun s => s - t) t h

theorem const (c : ℂ) : Diff (fun _ : Config N => c) :=
  fun _ _ _ => differentiableAt_const _

theorem add (hf : Diff f) (hg : Diff g) : Diff (f+g) :=
  fun e j U => (hf e j U).add (hg e j U)

theorem mul (hf : Diff f) (hg : Diff g) : Diff (f*g) :=
  fun e j U => (hf e j U).mul (hg e j U)

theorem smul (hf : Diff f) (c : ℂ) : Diff (c • f) :=
  fun e j U => (hf e j U).const_mul c

theorem add_rule (hf : Diff f) (hg : Diff g) (e : Link N) (j : Fin 3) :
    D e j (f+g) = D e j f + D e j g := by
  funext U
  exact ((hf.at_zero e j U).add (hg.at_zero e j U)).deriv

theorem product (hf : Diff f) (hg : Diff g) (e : Link N) (j : Fin 3) :
    D e j (f*g) = D e j f * g + f * D e j g := by
  funext U
  have h := ((hf.at_zero e j U).mul (hg.at_zero e j U)).deriv
  rw [turn_zero] at h
  exact h

theorem scale (hf : Diff f) (c : ℂ) (e : Link N) (j : Fin 3) :
    D e j (c • f) = c • D e j f := by
  funext U
  exact ((hf.at_zero e j U).const_mul c).deriv

end Diff

theorem D_const (c : ℂ) (e : Link N) (j : Fin 3) : D e j (fun _ => c) = 0 := by
  funext U
  exact (hasDerivAt_const (0:ℝ) c).deriv

def spin (j : Fin 3) := (1/2:ℝ) • axisQ j

theorem spin_pair (q v w : Q) : ⟪v,q*w⟫ = ⟪star q * v,w⟫ := by
  rw [Quaternion.inner_def,Quaternion.inner_def,star_mul, mul_assoc,
    re_comm (star _),mul_assoc]

theorem DX (e : Link N) (j : Fin 3) (l : Letter N) (U : Config N) :
    HasDerivAt (fun t => X l (turn e j t U))
      (if l.1 = e then X (e,star (spin j) * l.2) U else 0) 0 := by
  rcases l with ⟨k,v⟩
  by_cases h : k = e
  · subst k
    let L : Q →L[ℝ] ℝ := innerSL ℝ v
    have hv := L.hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((circle_deriv j).mul_const (U e.1 e.2 : Q))
    have hw := hv.ofReal_comp
    simp only [L, Function.comp_def, innerSL_apply] at hw
    simp only [X,turn,Prod.mk.eta, if_true]
    unfold spin
    rw [← spin_pair]
    exact hw
  · simp only [X,turn,Prod.mk.eta,h,if_false]
    exact hasDerivAt_const _ _

theorem diff_X (l : Letter N) : Diff (X l) :=
  fun e j U => (DX e j l U).differentiableAt

theorem D_X (e : Link N) (j : Fin 3) (l : Letter N) :
    D e j (X l) = if l.1 = e then X (e,star (spin j) * l.2) else 0 := by
  funext U
  rw [ite_apply]
  exact (DX e j l U).deriv

theorem diff_mon (w : Word N) : Diff (mon w) := by
  induction w with
  | nil => exact Diff.const _
  | cons l w ih => exact (diff_X l).mul ih

theorem diff {d : ℕ} (hf : f ∈ space N d) : Diff f := by
  induction hf using induction with
  | word w _ => exact diff_mon w
  | zero => exact Diff.const _
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact a.smul c

theorem D_mon (e : Link N) (j : Fin 3) (w : Word N) :
    D e j (mon w) ∈ space N w.length := by
  induction w with
  | nil =>
    change D e j (fun _ => 1) ∈ _
    rw [D_const]
    exact (space _ _).zero_mem
  | cons l w ih =>
    rw [mon,(diff_X l).product (diff_mon w),List.length_cons,add_comm w.length]
    apply (space _ _).add_mem
    · apply mul_mem _ (mon_mem le_rfl)
      rw [D_X]
      split
      · exact X_mem _
      exact (space _ _).zero_mem
    exact mul_mem (X_mem _) ih

theorem D_mem {d : ℕ} (hf : f ∈ space N d) (e : Link N) (j : Fin 3) :
    D e j f ∈ space N d := by
  induction hf using induction with
  | word w hw => exact mono hw (D_mon e j w)
  | zero =>
    change D e j (fun _ => 0) ∈ _
    rw [D_const]
    exact (space _ _).zero_mem
  | add f g hf hg a b =>
    rw [(diff hf).add_rule (diff hg)]
    exact (space _ _).add_mem a b
  | smul c f hf a =>
    rw [(diff hf).scale]
    exact (space _ _).smul_mem _ a

theorem domain {d : ℕ} (hf : f ∈ space N d) : Domain f :=
  fun e j U => ⟨diff hf e j U, diff (D_mem hf e j) e j U⟩

end KS.Hamiltonian.Poly
