import KSRefinement.TreeTensors
import KSRefinement.LinkDerivative
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Differentiating the infinite expansion in rooted logarithms

The uniform majorant for a derivative uses the original weighted ℓ¹
array, with no preliminary truncation of long paths. Differentiation
along one link may therefore be iterated to any prescribed order.
-/

noncomputable section
namespace KS.Axial
open Cover Wilson Hamiltonian Rooted Cluster
open scoped Classical

theorem turn_add (e : Component) (s t : ℝ) (U : Links) :
    turn e (s+t) U = turn e s (turn e t U) := by
  have h : (⟨circle e.2 (s+t),circle_unit _ _⟩ : SU2) =
      (⟨circle e.2 s,circle_unit _ _⟩ : SU2) * ⟨circle e.2 t,circle_unit _ _⟩ :=
    Subtype.ext (Poly.circle_add _ s t)
  funext x
  by_cases he : x = e.1 <;> simp only [turn,he,h,mul_assoc,if_true,if_false]

theorem iter_snoc (f : Links → ℝ) (l : List Component) (e : Component) :
    iter (l++[e]) f = D e (iter l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => exact ih _

theorem Jet.next {f : Links → ℝ} {A a : ℝ} {n : ℕ} (hf : Jet n f A a)
    (l : List Component) (h : l.length < n) (e : Component) (U : Links) :
    HasDerivAt (fun t => iter l f (turn e t U)) (iter (l++[e]) f U) 0 := by
  induction l generalizing f n A with
  | nil =>
    cases n with
    | zero => omega
    | succ n => exact hf.derivative e U
  | cons i l ih =>
    cases n with
    | zero => omega
    | succ n => exact ih (hf.2 i).2 (by simpa using h)

theorem Jet.next_at {f : Links → ℝ} {A a : ℝ} {n : ℕ} (hf : Jet n f A a)
    (l : List Component) (h : l.length < n) (e : Component) (U : Links) (t : ℝ) :
    HasDerivAt (fun s => iter l f (turn e s U)) (iter (l++[e]) f (turn e t U)) t := by
  have hh : HasDerivAt (fun s => iter l f (turn e s (turn e t U)))
      (iter (l++[e]) f (turn e t U)) (t-t) := by
    rw [sub_self]
    exact hf.next l h e _
  simpa only [Function.comp_def,← turn_add,sub_add_cancel,id_eq,mul_one,one_mul] using
    hh.comp (h := fun s => s-t) t ((hasDerivAt_id t).sub_const t)

variable {k : ℕ} {μ : ℝ}

def summand (μ : ℝ) (v : Coeff Component k) (z : Site) (l : List Component)
    (U : Links) (x : Tuple k) :=
  v x * (weight μ rangeOf x)⁻¹ * iter l (monomial z x) U

theorem majorant (hm : 0 < μ) (v : Coeff Component k) (l : List Component) :
    ∃ b : Tuple k → ℝ, Summable b ∧ ∀ z U x, ‖summand μ v z l U x‖ ≤ b x := by
  obtain ⟨B,hb,h⟩ := terms_bound l.length k
  refine ⟨fun x => |v x| * (B * allowance hm l.length),
    (summable_array v).mul_right _,fun z U x => ?_⟩
  let y := rooted ((z,0),0) l.get
  have he : orderOf y = l := List.ofFn_get l
  have h₁ := h U x y
  rw [terms,he] at h₁
  rw [summand,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr (weight_pos _ _ _)),
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [inv_mul_le_iff₀ (weight_pos _ _ _)]
  exact h₁.trans ((mul_le_mul_of_nonneg_left (allowance_bound hm _ _) hb).trans_eq
    (by rw [weight]; ring))

theorem summable (hm : 0 < μ) (v : Coeff Component k) (z : Site) (l : List Component)
    (U : Links) : Summable (summand μ v z l U) := by
  obtain ⟨b,hb,h⟩ := majorant hm v l
  exact Summable.of_norm_bounded b hb (h z U)

def series (μ : ℝ) (v : Coeff Component k) (z : Site) (l : List Component) (U : Links) :=
  ∑' x, summand μ v z l U x

theorem series_deriv (hm : 0 < μ) (v : Coeff Component k) (z : Site) (l : List Component)
    (e : Component) (U : Links) :
    HasDerivAt (fun t => series μ v z l (turn e t U)) (series μ v z (l++[e]) U) 0 := by
  obtain ⟨b,hb,h⟩ := majorant hm v (l++[e])
  obtain ⟨A,_,hA⟩ := monomial_uniform (l.length+1) k
  have hh (x : Tuple k) (t : ℝ) :
      HasDerivAt (fun s => summand μ v z l (turn e s U) x)
        (summand μ v z (l++[e]) (turn e t U) x) t :=
    ((hA z x).next_at l (Nat.lt_succ_self _) e U t).const_mul _
  have hs := hasDerivAt_tsum (g := fun x s => summand μ v z l (turn e s U) x)
    (g' := fun x s => summand μ v z (l++[e]) (turn e s U) x)
    (y₀ := 0) hb hh (fun x s => h z (turn e s U) x) (summable hm v z l (turn e 0 U)) 0
  rw [turn_zero] at hs
  exact hs

def density (μ : ℝ) (v : Coeff Component k) (z : Site) := series μ v z []

theorem derivative (hm : 0 < μ) (v : Coeff Component k) (z : Site) (l : List Component) :
    iter l (density μ v z) = series μ v z l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    rw [iter_snoc,ih]
    exact funext fun U => (series_deriv hm v z l e U).deriv

theorem tensor_eq {s n : ℕ} (hm : 0 < μ) (hs : 4 < (s:ℝ)) (U : Links)
    (v : Coeff Component k) (y : Slots n → Component) :
    (differentiate hm hs k n U v).val y = iter (orderOf y) (density μ v (rootOf y)) U := by
  rw [derivative hm]
  exact (derivative_sum hm hs U v y).tsum_eq.symm

end KS.Axial
