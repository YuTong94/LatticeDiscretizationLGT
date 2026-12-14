import KSRefinement.PlaquetteCost

/-!
# A polynomial lower bound for a chordal ball in SU(2)

Partition the surrounding quaternion cube into cells. Representatives
of the occupied cells give a covering by translates, so only Haar
invariance is needed. The exponent four suffices for normalization.
-/

noncomputable section
namespace KS.Trial
open Wilson Axial MeasureTheory Set

def ball (r : ℝ) := {q : SU2 | gap q ≤ r}

theorem measurable_ball (r : ℝ) : MeasurableSet (ball r) :=
  (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet

def entry (p : SU2) : Fin 4 → ℝ := ![(p:Q).re,(p:Q).imI,(p:Q).imJ,(p:Q).imK]

theorem entry_le (p : SU2) (i : Fin 4) : |entry p i| ≤ 1 := by
  have h := normSq_eq_one p
  rw [Quaternion.normSq_def'] at h
  rw [abs_le]
  have h0 : entry p 0 = (p:Q).re := rfl
  have h1 : entry p 1 = (p:Q).imI := rfl
  have h2 : entry p 2 = (p:Q).imJ := rfl
  have h3 : entry p 3 = (p:Q).imK := rfl
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    simp only [h0,h1,h2,h3] <;> constructor <;>
    nlinarith only [h,sq_nonneg (p:Q).re,sq_nonneg (p:Q).imI,sq_nonneg (p:Q).imJ,
      sq_nonneg (p:Q).imK]

variable {n : ℕ}

def cell (n : ℕ) (p : SU2) (i : Fin 4) : Fin (2*n+1) :=
  ⟨⌊(entry p i+1)*n⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp (entry_le p i)).2])
      (Nat.cast_nonneg _)))⟩

theorem cell_entry (hn : 0 < n) (p q : SU2) (h : cell n p = cell n q) (i : Fin 4) :
    entry p i - entry q i ≤ 1 / n := by
  have hi : ⌊(entry p i+1)*n⌋₊ = ⌊(entry q i+1)*n⌋₊ := congrArg Fin.val (congrFun h i)
  have hp := Nat.lt_floor_add_one ((entry p i+1)*n)
  rw [hi] at hp
  have hq := Nat.floor_le (mul_nonneg (by linarith only [(abs_le.mp (entry_le q i)).1] :
    0 ≤ entry q i+1) (Nat.cast_nonneg (α := ℝ) n))
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]
  linarith only [hp,hq]

theorem cell_gap (hn : 0 < n) (p q : SU2) (h : cell n p = cell n q) :
    gap (q⁻¹*p) ≤ 2 / n := by
  have hh (i : Fin 4) : (entry p i - entry q i)^2 ≤ (1/(n:ℝ))^2 :=
    sq_le_sq.mpr ((abs_sub_le_iff.mpr ⟨cell_entry hn p q h i,cell_entry hn q p h.symm i⟩).trans
      (le_abs_self _))
  have hconj : gap (q⁻¹*p) = gap (p*q⁻¹) := by
    rw [← gap_conj q (q⁻¹*p),mul_inv_cancel_left]
  rw [hconj,gap_ratio]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def',Quaternion.sub_re,
    Quaternion.sub_imI,Quaternion.sub_imJ,Quaternion.sub_imK]
  have h0 : ((p:Q).re - (q:Q).re)^2 ≤ (1/(n:ℝ))^2 := hh 0
  have h1 : ((p:Q).imI - (q:Q).imI)^2 ≤ (1/(n:ℝ))^2 := hh 1
  have h2 : ((p:Q).imJ - (q:Q).imJ)^2 ≤ (1/(n:ℝ))^2 := hh 2
  have h3 : ((p:Q).imK - (q:Q).imK)^2 ≤ (1/(n:ℝ))^2 := hh 3
  rw [show (2/(n:ℝ))^2 = 4*(1/(n:ℝ))^2 by ring]
  linarith only [h0,h1,h2,h3]

theorem link_volume (hn : 0 < n) : ((2*(n:ℝ)+1)^4)⁻¹ ≤ linkHaar.real (ball (2/n)) := by
  let center := Function.invFun (cell n)
  let f := fun i => (fun p => (center i)⁻¹ * p) ⁻¹' ball (2/n)
  have hd : (univ : Set SU2) ⊆ ⋃ i, f i := by
    intro p _
    exact mem_iUnion.mpr ⟨cell n p,cell_gap hn p (center (cell n p))
      Function.apply_invFun_apply.symm⟩
  have h := (measureReal_mono (μ := linkHaar) hd).trans (measureReal_iUnion_fintype_le f)
  have he (i) : linkHaar.real (f i) = linkHaar.real (ball (2/n)) :=
    congrArg ENNReal.toReal (measure_preimage_mul _ _ _)
  simp only [he,measureReal_univ_eq_one,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
    Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  rwa [mul_comm]

end KS.Trial
