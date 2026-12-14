import KSRefinement.GroupEquations

/-!
# The averaged linear block in physical units

Two independent offsets give the centered tent. The third offset
implements the extra average along the link direction.
-/

noncomputable section
namespace KS.Block
open Fiber Real Finset
open Cover (Site Edge anchor step)

abbrev Sample (P : ℕ) := Alias P × Alias P × Fin P

def offset {P : ℕ} (i : Dir) (s : Sample P) : Site :=
  anchor s.1 + (-anchor s.2.1) + Pi.single i (s.2.2.val:ℤ)

def sample {P : ℕ} (a : Edge) (s : Sample P) : Edge :=
  (P • a.1 + offset a.2 s,a.2)

def mean (P : ℕ) {𝕂 : Type} [RCLike 𝕂] (v : Sample P → 𝕂) :=
  (∑ s, v s) / (P:𝕂)^7

def block (P : ℕ) {𝕂 : Type} [RCLike 𝕂] (v : Edge → 𝕂) (a : Edge) : 𝕂 :=
  mean P fun s => v (sample a s)

variable {P : ℕ} {𝕂 : Type} [RCLike 𝕂]

theorem sample_card (P : ℕ) : Fintype.card (Sample P) = P^7 := by
  simp only [Sample,Alias,Fintype.card_prod,Fintype.card_fun,Dir,Fintype.card_fin]
  ring

theorem mean_norm (hP : 0 < P) {v : Sample P → 𝕂} {D : ℝ} (hv : ∀ s, ‖v s‖ ≤ D) :
    ‖mean P v‖ ≤ D := by
  have hp : 0 < (P:ℝ) := by exact_mod_cast hP
  rw [mean,norm_div,norm_pow,RCLike.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun s _ => hv s)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,sample_card,Nat.cast_pow,mul_comm]

theorem mean_real (v : Sample P → ℝ) : ((mean P v : ℝ):ℂ) = mean P (fun s => (v s:ℂ)) := by
  simp [mean]

theorem mean_sub (v w : Sample P → 𝕂) :
    mean P (fun s => v s - w s) = mean P v - mean P w := by
  simp only [mean,sum_sub_distrib,sub_div]

theorem mean_mul (v : Sample P → 𝕂) (a : 𝕂) :
    mean P (fun s => v s * a) = mean P v * a := by
  rw [mean,mean,← sum_mul,div_mul_eq_mul_div]

theorem mean_sum {ι : Type} (t : Finset ι) (f : ι → Sample P → 𝕂) :
    mean P (fun s => ∑ j ∈ t, f j s) = ∑ j ∈ t, mean P (f j) := by
  unfold mean
  rw [sum_comm,Finset.sum_div]

theorem mean_hasSum {ι : Type} {f : Sample P → ι → 𝕂} {g : Sample P → 𝕂}
    (h : ∀ s, HasSum (f s) (g s)) : HasSum (fun i => mean P (fun s => f s i)) (mean P g) :=
  (hasSum_sum (s := univ) (fun s _ => h s)).div_const _

theorem block_real (P : ℕ) (v : Edge → ℝ) (a : Edge) :
    ((block P v a : ℝ):ℂ) = block P (fun e => (v e:ℂ)) a := mean_real _

theorem block_norm (hP : 0 < P) {v : Edge → 𝕂} {a : Edge} {D : ℝ}
    (hv : ∀ s : Sample P, ‖v (sample a s)‖ ≤ D) : ‖block P v a‖ ≤ D := mean_norm hP hv

theorem block_sum {ι : Type} (P : ℕ) (a : Edge) (t : Finset ι) (f : ι → Edge → 𝕂) :
    block P (fun e => ∑ j ∈ t, f j e) a = ∑ j ∈ t, block P (f j) a :=
  mean_sum t fun i s => f i (sample a s)

theorem block_mul (P : ℕ) (a : Edge) (v : Edge → 𝕂) (x : 𝕂) :
    block P (fun e => v e * x) a = block P v a * x := mean_mul _ x

theorem block_hasSum {ι : Type} (P : ℕ) (a : Edge) {f : Edge → ι → 𝕂} {g : Edge → 𝕂}
    (h : ∀ e, HasSum (f e) (g e)) :
    HasSum (fun i => block P (fun e => f e i) a) (block P g a) :=
  mean_hasSum (fun s => h (sample a s))

theorem sample_translate (y : Site) (a : Edge) (s : Sample P) :
    sample (Cover.shift y a) s = Cover.shift (P • y) (sample a s) := by
  rcases a with ⟨x,i⟩
  simp only [Cover.shift_apply,sample,smul_add,add_assoc]

theorem sample_move (x y : Site) (i : Dir) (s : Sample P) :
    sample (x+y,i) s = ((sample (x,i) s).1 + P • y,i) := by
  simp only [sample,smul_add,add_right_comm]

end KS.Block
