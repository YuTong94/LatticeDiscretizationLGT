import KSRefinement.LinkCasimir

/-!
# The leading term of the electric energy

On a monomial involving the same link r times the Casimir has leading
coefficient r(r+2)/4. Every other term has lower degree. Consequently
the energy associated with a new degree d is at least Gd/8 and at
most Gd(d+2)/8. No independence of the coordinate monomials is used.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy
open scoped RealInnerProductSpace

variable {N : ℕ}

def hits (e : Link N) : Word N → ℕ
  | [] => 0
  | k::w => hits e w + if k.1 = e then 1 else 0

theorem hits_le (e : Link N) (w : Word N) : hits e w ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons k w ih =>
    rw [hits,List.length_cons]
    split <;> omega

theorem hits_sum [NeZero N] (w : Word N) : ∑ e, hits e w = w.length := by
  induction w with
  | nil => simp [hits]
  | cons l w ih => simp [hits,Finset.sum_add_distrib,ih]

def weight (r : ℕ) : ℝ := (r:ℝ) * (r+2) / 4

private theorem pair_lower (e : Link N) (v : Q) (w : Word N) :
    pair e (X (e,v)) (mon w) + ((hits e w : ℂ)/4) • (X (e,v) * mon w)
      ∈ space N w.length := by
  induction w with
  | nil =>
    have hz (j : Fin 3) : D e j 1 = 0 := D_const 1 _ _
    simp [mon,pair,hz,hits]
  | cons k w ih =>
    rw [List.length_cons,mon,pair_mul _ _ (diff_X _) (diff_mon _), hits]
    have h := mul_mem (X_mem k) ih
    rw [add_comm 1] at h
    by_cases he : k.1 = e
    · rw [ite_eq_left he,pair_X,ite_eq_left ⟨rfl,he⟩]
      have hc := (space N (w.length+1)).smul_mem ((⟪v,k.2⟫ : ℂ)/4)
        (mon_mem (w := w) (Nat.le_succ _))
      convert (space N (w.length+1)).add_mem hc h using 1
      funext U
      simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
        Nat.cast_add,Nat.cast_one]
      ring
    · rw [ite_eq_right he,pair_X,ite_eq_right (fun h => he h.2)]
      convert h using 1
      funext U
      simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,add_zero]
      ring

theorem link_lower (e : Link N) (w : Word N) :
    casimir e (mon w) - (weight (hits e w) : ℂ) • mon w ∈ space N (w.length - 1) := by
  have h1 : casimir e 1 = 0 := casimir_const e 1
  induction w with
  | nil => simp [mon,h1,hits,weight]
  | cons l w ih =>
    have h : X l * (casimir e (mon w) - (weight (hits e w) : ℂ) • mon w) ∈
        space N w.length := by
      cases w with
      | nil => simp [mon,h1,hits,weight]
      | cons k w =>
        have he := mul_mem (X_mem l) ih
        simpa only [List.length_cons,Nat.add_sub_cancel,add_comm 1] using he
    rw [List.length_cons,Nat.add_sub_cancel,mon,casimir_mul (X_mem _) (mon_mem le_rfl),
      casimir_X,hits]
    rcases l with ⟨k,v⟩
    by_cases hk : k = e
    · subst k
      simp only [ite_true]
      have hp := (space N w.length).smul_mem (2:ℂ) (pair_lower e v w)
      convert (space N w.length).sub_mem h hp using 1
      funext U
      simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,weight]
      push_cast
      ring
    · have hzero : pair e (X (k,v)) (mon w) = 0 := by simp [pair,D_X,hk]
      simp only [hk, ite_false, hzero, smul_zero, zero_mul, zero_add, add_zero, sub_zero]
      rwa [mul_sub, mul_smul_comm] at h

variable [NeZero N]

def electric (G : ℝ) (f : Wave N) : Wave N := ((G / 2 : ℝ) : ℂ) • ∑ e, casimir e f

def cost (G : ℝ) (w : Word N) := G / 2 * ∑ e, weight (hits e w)

theorem electric_apply (G : ℝ) (f : Wave N) (U : Config N) :
    electric G f U = (G/2 : ℝ) • ∑ e, casimir e f U := by
  simp [electric,Complex.real_smul]

theorem electric_mem {f : Wave N} {n : ℕ} (hf : f ∈ space N n) (G : ℝ) :
    electric G f ∈ space N n :=
  (space N n).smul_mem _ ((space N n).sum_mem fun e _ => casimir_mem hf e)

theorem electric_add {f g : Wave N} {m n : ℕ} (hf : f ∈ space N m) (hg : g ∈ space N n)
    (G : ℝ) : electric G (f+g) = electric G f + electric G g := by
  simp only [electric,casimir_add hf hg,Finset.sum_add_distrib,smul_add]

theorem electric_smul {f : Wave N} {n : ℕ} (hf : f ∈ space N n) (a : ℂ) (G : ℝ) :
    electric G (a • f) = a • electric G f := by
  simp only [electric,casimir_smul hf,← Finset.smul_sum]
  exact smul_comm _ _ _

theorem electric_const (G : ℝ) (a : ℂ) : electric G (fun _ : Config N => a) = 0 := by
  simp [electric,casimir_const]

theorem leading (G : ℝ) (w : Word N) :
    electric G (mon w) - (cost G w : ℂ) • mon w ∈ space N (w.length-1) := by
  have hs : (∑ e, (casimir e (mon w) - (weight (hits e w) : ℂ) • mon w)) ∈
      space N (w.length-1) := (space N _).sum_mem fun e _ => link_lower e w
  have h := (space N (w.length-1)).smul_mem ((G/2 : ℝ) : ℂ) hs
  simpa only [electric,cost,Complex.ofReal_mul,Complex.ofReal_sum,
    Finset.sum_sub_distrib, ← Finset.sum_smul,smul_sub,smul_smul] using h

theorem cost_bounds {G : ℝ} (hG : 0 < G) (w : Word N) :
    G/8 * w.length ≤ cost G w ∧ cost G w ≤ G/8 * w.length * (w.length + (2:ℝ)) := by
  have hs : ∑ e, (hits e w : ℝ) = w.length := by exact_mod_cast hits_sum w
  have hl : ∑ e, (hits e w : ℝ)/4 ≤ ∑ e, weight (hits e w) := by
    apply Finset.sum_le_sum
    intro e _
    unfold weight
    nlinarith [Nat.cast_nonneg (α := ℝ) (hits e w)]
  have hu : ∑ e, weight (hits e w) ≤
      ∑ e, (hits e w : ℝ) * (w.length + (2:ℝ)) / 4 := by
    apply Finset.sum_le_sum
    intro e _
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (Nat.cast_le.mpr (hits_le e w)) _) (by positivity)) (by norm_num)
  rw [← Finset.sum_div,hs] at hl
  rw [← Finset.sum_div, ← Finset.sum_mul,hs] at hu
  unfold cost
  constructor
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hl (by positivity))
  · exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ G/2)).trans_eq (by ring)

theorem electric_rotate {d : ℕ} {f : Wave N} (hf : f ∈ space N d)
    (L R : Config N) (G : ℝ) :
    electric G (f ∘ rotate L R) = electric G f ∘ rotate L R := by
  induction hf using induction with
  | word w hw =>
    rw [← mon_twist]
    funext U
    simp only [electric_apply,casimir_rotate,Function.comp_apply]
  | zero =>
    have h : electric G (0 : Wave N) = 0 := electric_const G 0
    change electric G 0 = _
    rw [h]
    rfl
  | add f g hf hg a b =>
    change electric G (f ∘ rotate L R + g ∘ rotate L R) = _
    rw [electric_add (rotate_mem hf _ _) (rotate_mem hg _ _),a,b,electric_add hf hg]
    rfl
  | smul c f hf a =>
    change electric G (c • (f ∘ rotate L R)) = _
    rw [electric_smul (rotate_mem hf _ _),a,electric_smul hf]
    rfl

end KS.Hamiltonian.Poly
