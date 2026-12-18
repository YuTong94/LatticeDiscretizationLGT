import KSRefinement.RealTime.Ensemble
import KSRefinement.RealTime.Reflection

/-!
# Euclidean words as physical heat operators

Here the domain condition in the transfer theorem is discharged directly.
For a word of duration s the right-hand heat time is β/2 - s. Strict
positivity of this time gives summability, without a Schatten inequality.
-/
noncomputable section
namespace KS.RealTime
open Real ComplexConjugate
open scoped InnerProductSpace

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def steps : EndList α → ℕ
  | [] => 0
  | (_,j)::l => j + steps l

theorem Short.duration {l : EndList α} {D δ : ℝ} (h : Short δ D l) :
    (steps l : ℝ)*δ ≤ l.length*(2*D) := by
  induction l with
  | nil => simp [steps]
  | cons p l ih =>
    rw [steps,Nat.cast_add,add_mul,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_ * (2*D))]
    exact add_le_add (h p (by simp)) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

namespace Ensemble
variable (M : Ensemble α E) {δ : ℝ}

def heat (t : ℝ) : E →L[ℂ] E :=
  M.H.op (max t 0:ℝ) (fun i => by
    rw [phase_norm,Complex.ofReal_re,exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) (M.nonneg _))

theorem heat_acts {t : ℝ} (ht : 0 ≤ t) (x : E) : M.H.Acts t x (M.heat t x) := by
  unfold heat
  simp only [max_eq_left ht]
  generalize_proofs h
  exact (M.H.contraction h x).1

theorem heat_le (t : ℝ) (x : E) : ‖M.heat t x‖ ≤ ‖x‖ := by
  unfold heat
  generalize_proofs h
  exact (M.H.contraction h x).2

theorem heat_zero (x : E) : M.heat 0 x = x := by
  have h := M.heat_acts (t := 0) le_rfl x
  rw [Complex.ofReal_zero] at h
  exact h.eq.symm.trans (M.H.zero x).eq

theorem heat_inner (x y : E) {t : ℝ} (ht : 0 ≤ t) :
    ⟪M.heat t x,y⟫_ℂ = ⟪x,M.heat t y⟫_ℂ := by
  have h := (M.heat_acts ht x).inner (v := y) (by
    rw [Complex.conj_ofReal]; exact (M.heat_acts ht y).move)
  rwa [Complex.conj_ofReal,(M.heat_acts ht y).eq] at h

def chain (δ : ℝ) : EndList α → E →L[ℂ] E
  | [] => 1
  | (a,j)::l => M.heat (j*δ) * M.A a * chain δ l

theorem chain_le (δ : ℝ) (l : EndList α) (v : E) : ‖M.chain δ l v‖ ≤ ‖v‖ := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    exact (M.heat_le (p.2*δ) (M.A p.1 (M.chain δ l v))).trans
      ((M.contract _ _).trans ih)

def raw (δ : ℝ) (l : EndList α) (i : ℕ) :=
  (M.amp (steps l*δ) i:ℂ) • M.chain δ l (M.H.b i)

theorem raw_mem (l : EndList α) (hs : 2*((steps l:ℝ)*δ) < M.β) :
    Memℓp (M.raw δ l) 2 := by
  apply Columns.mem
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (M.amp_summable hs)
  intro i
  rw [raw,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _)
    ((M.chain_le _ _ _).trans_eq (M.H.b.orthonormal.norm_eq_one i)))

variable [CompleteSpace E]

theorem raw_next {l : EndList α} {a : α} {j : ℕ} (hδ : 0 ≤ δ)
    {x y : Columns E} (hx : ∀ i, x i = M.raw δ l i) (hy : ∀ i, y i = M.raw δ ((a,j)::l) i) :
    M.H.liouville.Acts (j*δ:ℝ) (Columns.left (M.A a) x) y := by
  rintro ⟨k,i⟩
  rw [M.H.entry,M.H.entry,hy,Columns.left_apply,hx,raw,raw,chain]
  change ⟪M.H.b k, (M.amp _ i : ℂ) • M.heat (j*δ) (M.A a (M.chain δ l (M.H.b i)))⟫_ℂ =
    phase (j*δ:ℝ) (M.H.energy k-M.H.energy i) * _
  rw [inner_smul_right,M.heat_acts (show 0 ≤ (j:ℝ)*δ by positivity) _ k,
    map_smul,inner_smul_right,amp,amp,steps,Nat.cast_add,phase,phase]
  simp only [Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_sub,Complex.ofReal_add]
  rw [div_mul_eq_mul_div,← mul_assoc,← Complex.exp_add,
    div_mul_eq_mul_div,← mul_div_assoc,← mul_assoc,← Complex.exp_add]
  ring_nf

theorem vec_raw (hδ : 0 ≤ δ) (l : EndList α) (hs : 2*((steps l:ℝ)*δ) < M.β) (i : ℕ) :
    (show Columns E from M.system.vec δ l) i = M.raw δ l i := by
  induction l generalizing i with
  | nil =>
    simp only [raw,steps,Nat.cast_zero,zero_mul]
    rfl
  | cons p l ih =>
    let x : Columns E := M.system.vec δ l
    let y : Columns E := ⟨_,M.raw_mem _ hs⟩
    have hlt : 2*((steps l:ℝ)*δ) < M.β := by
      rw [steps,Nat.cast_add,add_mul] at hs
      linarith only [hs,mul_nonneg (Nat.cast_nonneg p.2) hδ]
    have h := M.raw_next (l := l) (x := x) (y := y) (a := p.1) (j := p.2) hδ (ih hlt) (fun _ => rfl)
    exact congrArg (fun v : Columns E => v i) h.eq

theorem vec_acts (hδ : 0 ≤ δ) (l : EndList α) (a : α) (j : ℕ)
    (hs : 2*((steps ((a,j)::l):ℝ)*δ) < M.β) :
    M.system.L.Acts (j*δ:ℝ) (M.system.A a (M.system.vec δ l))
      (M.system.vec δ ((a,j)::l)) := by
  have hlt : 2*((steps l:ℝ)*δ) < M.β := by
    rw [steps,Nat.cast_add,add_mul] at hs
    linarith only [hs,mul_nonneg (Nat.cast_nonneg j) hδ]
  exact M.raw_next hδ (M.vec_raw hδ l hlt) (M.vec_raw hδ _ hs)

theorem pair_sum (hδ : 0 ≤ δ) (l r : EndList α) (hl : 2*((steps l:ℝ)*δ) < M.β)
    (hr : 2*((steps r:ℝ)*δ) < M.β) :
    M.system.pair δ l r = (∑' i, (exp (-(M.β-steps l*δ-steps r*δ)*M.H.energy i):ℂ) *
      ⟪M.chain δ l (M.H.b i),M.chain δ r (M.H.b i)⟫_ℂ) / (M.Z:ℂ) := by
  change ⟪(show Columns E from M.system.vec δ l),(show Columns E from M.system.vec δ r)⟫_ℂ = _
  rw [lp.inner_eq_tsum,← tsum_div_const]
  apply tsum_congr
  intro i
  rw [M.vec_raw hδ l hl,M.vec_raw hδ r hr,raw,raw,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,M.amp_mul,Complex.ofReal_div]
  ring

end Ensemble
end KS.RealTime
