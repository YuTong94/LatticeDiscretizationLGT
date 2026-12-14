import KSRefinement.CompactLift

/-!
# Cancellation of the four taps of the binary straight rule
-/
noncomputable section
namespace KS.Flat
open Cover Finset
open Block (Offset weight)
open Binary (base)

def slot (i t : Fin 3) : Offset := ![(t,1,1),(1,t,1),(1,1,t)] i

theorem slot_inj (i : Fin 3) : Function.Injective (slot i) := by
  intro x y h
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg (fun p => p.2.1) h
  exact congrArg (fun p => p.2.2) h

theorem slot_weight (i t : Fin 3) : weight (slot i t) = Block.tent t / 4 := by
  fin_cases i <;> fin_cases t <;> norm_num [slot,weight,Block.tent]

theorem slot_prev (i : Fin 3) (z : Site) :
    base z (slot i 0) = prev (2 • z) i := by
  have he : ∀ i : Fin 3, Binary.offset (slot i 0) = -(Pi.single i 1 : Site) := by decide
  rw [base,he,prev,sub_eq_add_neg]

theorem slot_mid (i : Fin 3) (z : Site) :
    base z (slot i 1) = 2 • z := by
  have he : ∀ i : Fin 3, slot i 1 = Block.center := by decide
  rw [base,he,Binary.offset_center,add_zero]

theorem slot_next (i : Fin 3) (z : Site) :
    base z (slot i 2) = step (2 • z) i := by
  have he : ∀ i : Fin 3, Binary.offset (slot i 2) = (Pi.single i 1 : Site) := by decide
  rw [base,he,step]

theorem line_slot {z : Site} {b : Offset} {i : Fin 3} (h : lineSite (base z b) i) :
    ∃ t, slot i t = b := by
  have he : ∀ i : Fin 3, ∀ b : Offset,
      (∀ j, j ≠ i → Binary.offset b j % 2 = 0) → ∃ t, slot i t = b := by decide
  apply he
  intro j hj
  have ht := h j hj
  rw [base,Pi.add_apply] at ht
  have := even_site z j
  omega

theorem only_axis (z : Site) (i : Fin 3) (f : Offset → ℝ)
    (hf : ∀ b, ¬lineSite (base z b) i → f b = 0) :
    ∑ b, f b = ∑ t, f (slot i t) := by
  rw [← sum_image (slot_inj i).injOn]
  symm
  refine sum_subset (subset_univ _) fun b _ hb => hf b ?_
  intro he
  obtain ⟨t,rfl⟩ := line_slot he
  exact hb (mem_image_of_mem _ (mem_univ _))

theorem straight_pulse (A : Cochain) : straight (pulse A) = A := by
  funext e
  rcases e with ⟨z,i⟩
  simp only [straight]
  rw [only_axis z i _ (by intro b h; rw [pulse_off h,mul_zero])]
  simp only [Fin.sum_univ_three,slot_weight,slot_prev,slot_mid,slot_next,
    step_prev,double_step,one_before,pulse_even,pulse_odd,prev_step]
  norm_num [Block.tent,show (2:Fin 3) ≠ 1 by decide]
  ring

end KS.Flat
