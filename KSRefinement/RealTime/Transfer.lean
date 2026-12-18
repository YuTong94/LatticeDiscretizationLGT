import KSRefinement.RealTime.HalfCircle

/-!
# Exact Euclidean products for the physical lattice

This is the multi-slice transfer formula, in the form obtained by
cutting at a central gap and reading the two arms in opposite orders.
No cutoff on representation labels or energy is used.
-/
noncomputable section
namespace KS.RealTime
open MeasureTheory Wilson Hamiltonian Real Function
open scoped InnerProductSpace

variable {α : Type} {N T : ℕ} [NeZero N] [NeZero T] (M : Model N) (γ : α → Rectangle) (n : ℕ)

private theorem split_exp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B : E →L[ℂ] E) (v : E) (s t u e : ℝ) (h : s+t = u) :
    (exp (-u*e):ℂ) * ⟪A v,B v⟫_ℂ =
      ⟪A ((exp (-s*e):ℂ) • v),B ((exp (-t*e):ℂ) • v)⟫_ℂ := by
  rw [map_smul,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    ← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,← h,neg_add,add_mul]

theorem transfer_pair {t : ℝ} {b h : ℕ} (ht : t = M.β / (T*2^n:ℕ))
    (hh : T*2^n = h+h) {l r : EndList α}
    (hl : 2*((steps l:ℝ)*(b*t)) < M.β) (hr : 2*((steps r:ℝ)*(b*t)) < M.β) :
    (physical M γ n).pair (b*t) l r =
      ((samples M γ n T b).expect ((M.lattice T).laws n).μ l r : ℂ) := by
  let : CompleteSpace (M.Space n) := (M.spectrum n).basis.repr.toIsometryEquiv.completeSpace
  let d := (M.lattice T).laws n
  let K := Projection.projectedKernel d.kernel
  have hpos : 0 < t := ht.symm ▸ div_pos M.beta_pos (Nat.cast_pos.mpr (NeZero.pos _))
  have he : (h+h:ℝ)*t = M.β := by
    have hne : ((T*2^n:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    rw [ht,← Nat.cast_add,← hh,mul_div_cancel₀ _ hne]
  have hk : StepKernel (M.spectrum n) K t := by
    rw [ht]
    exact projected_step (M.spectrum n) (M.heat n) (ht ▸ hpos)
  have tail (w : EndList α) (hw : 2*((steps w:ℝ)*(b*t)) < M.β) :
      ∃ i, steps w*b+(i+1) = h ∧ (i+1:ℝ)*t = M.β/2-steps w*(b*t) := by
    have h₁ : steps w*b < h := by
      have h₂ : ((steps w*b:ℕ):ℝ)*t < h*t := by
        rw [Nat.cast_mul]
        linarith only [he,hw]
      exact_mod_cast (lt_of_mul_lt_mul_right h₂ hpos.le)
    refine ⟨h-steps w*b-1,by omega,?_⟩
    have hz : (steps w:ℝ)*b + (↑(h-steps w*b-1)+1:ℝ) = h := by
      exact_mod_cast (show steps w*b+(h-steps w*b-1+1) = h by omega)
    linarith only [he,congrArg (· * t) hz]
  obtain ⟨i,hi,hi'⟩ := tail l hl
  obtain ⟨j,hj,hj'⟩ := tail r hr
  have hcut := Arc.cut (F := samples M γ n T b) (b := b) rfl d (loop_cont M γ n)
    hk.symm hh hi hj
  have hcol := column_pair (Arc.half_columns M γ n hk hpos b i l)
    (Arc.half_columns M γ n hk hpos b j r)
  have hZ : (ensemble M γ n).Z = (slabPartition (T*2^n) d.kernel).toReal :=
    (M.partition T n).1.tsum_eq
  change (ensemble M γ n).system.pair _ _ _ = _
  rw [hcut,(ensemble M γ n).pair_sum (by positivity) l r hl hr,hZ,Complex.ofReal_div]
  congr 1
  refine Eq.trans ?_ hcol
  apply tsum_congr
  intro k
  exact split_exp _ _ _ _ _ _ _ (show ((i:ℝ)+1)*t + ((j:ℝ)+1)*t =
      M.β - steps l*(b*t) - steps r*(b*t) by linarith only [hi',hj'])

theorem transfer (T : ℕ) [NeZero T] {b h m : ℕ} (hh : T*2^n = h+h)
    {D δ : ℝ} (hs : 0 < D) (hd : 2*(m*(2*D)) < M.β)
    (hδ : δ = b*(M.β/(T*2^n:ℕ))) :
    Transfer (physical M γ n) (samples M γ n T b) ((M.lattice T).laws n).μ m D δ := by
  let : CompleteSpace (M.Space n) := (M.spectrum n).basis.repr.toIsometryEquiv.completeSpace
  have hu (l : EndList α) (hl : Short δ D l) (hm : l.length ≤ m) :
      2*((steps l:ℝ)*δ) < M.β := by
    have he := hl.duration.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm)
      (show 0 ≤ 2*D by positivity))
    linarith only [he,hd]
  constructor
  · intro l a j hl hm hj
    have hpos : 0 ≤ δ := by rw [hδ]; have := M.beta_pos; positivity
    exact (ensemble M γ n).vec_acts hpos l a j (hu _ (hl.cons hj a) hm)
  intro l r hl hr h₁ h₂
  have hx := hu l hl h₁
  have hy := hu r hr h₂
  rw [hδ] at hx hy ⊢
  exact transfer_pair M γ n rfl hh hx hy

end KS.RealTime
