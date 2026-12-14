import KSRefinement.FlatTrees

/-!
# Translation laws of the constraint and its finite lift
-/
noncomputable section
namespace KS.Flat
open Cover Cube

variable {s : ℕ}

theorem cell_add (hs : 0 < s) (z x : Site) : cell s (s • z + x) = z + cell s x := by
  funext i
  change (s • z i + x i) / (s:ℤ) = z i + x i / (s:ℤ)
  rw [nsmul_eq_mul,add_comm,Int.add_mul_ediv_left _ _ (by omega),add_comm]

theorem offset_add (s : ℕ) (z x : Site) : offset s (s • z + x) = offset s x := by
  funext i
  change (s • z i + x i) % (s:ℤ) = x i % (s:ℤ)
  rw [nsmul_eq_mul,add_comm,Int.add_mul_emod_self_left]

theorem origin_shift (hs : 0 < s) (z x : Site) :
    origin s (s • z+x) = s • z + origin s x := by
  rw [origin,origin,cell_add hs,smul_add]

theorem potential_shift (hs : 0 < s) (z : Site) (A : Cochain) (x : Site) :
    potential s (move (s • z) A) x = potential s A (s • z + x) := by
  simp only [potential,transport,move_add,offset_add,origin_shift hs]

theorem fix_shift (hs : 0 < s) (z : Site) (A : Cochain) :
    fix s (move (s • z) A) = move (s • z) (fix s A) := by
  funext e
  rcases e with ⟨x,i⟩
  rw [move_apply]
  simp only [fix,Pi.sub_apply,move_apply,grad,potential_shift hs,shift_step]

theorem mean_shift (z : Site) (A : Cochain) (x : Site) :
    mean (move (2 • z) A) x = mean A (z+x) := by
  simp only [mean,transport,move_add,smul_add]

theorem straight_shift (z : Site) (A : Cochain) (x : Site) (i : Fin 3) :
    straight (move (2 • z) A) (x,i) = straight A (z+x,i) := by
  simp only [straight,move_apply,Binary.base,shift_step,smul_add,add_assoc]

theorem raw_shift (z : Site) (A : Cochain) : raw (move (2 • z) A) = move z (raw A) := by
  funext e
  rcases e with ⟨x,i⟩
  rw [move_apply,raw_apply,raw_apply,mean_shift,straight_shift,mean_shift,shift_step]

theorem pulse_shift (z : Site) (A : Cochain) : pulse (move z A) = move (2 • z) (pulse A) := by
  funext e
  rcases e with ⟨x,i⟩
  have he (j : Fin 3) : (2 • z+x) j % 2 = x j % 2 := by
    change ((2:ℕ) • z j + x j) % 2 = _
    rw [two_smul]
    omega
  have hp (y : Site) : z + prev y i = prev (z + y) i := (add_sub_assoc _ _ _).symm
  rw [move_apply]
  simp only [pulse,lineSite,he,cell_add (by decide : 0 < 2),move_apply]
  split_ifs <;> first | rw [hp] | rw [shift_step] | rfl

theorem correction_shift (z : Site) (A : Cochain) (x : Site) :
    correction (move z A) x = correction A (2 • z+x) := by
  rw [correction,correction,pulse_shift,mean_shift,cell_add (by decide)]

theorem rise_shift (z : Site) (A : Cochain) : rise (move z A) = move (2 • z) (rise A) := by
  funext e
  rcases e with ⟨x,i⟩
  rw [move_apply]
  simp only [rise,Pi.add_apply,pulse_shift,move_apply,grad,correction_shift,shift_step]

theorem raw_group_shift (k : ℕ) (z : Site) (A : Cochain) :
    raw^[k] (move ((2^k:ℕ) • z) A) = move z (raw^[k] A) := by
  induction k generalizing A with
  | zero => rw [pow_zero,one_smul]; rfl
  | succ k ih =>
    rw [pow_succ',mul_smul,Function.iterate_succ_apply,raw_shift,ih,Function.iterate_succ_apply]

theorem rise_group_shift (k : ℕ) (z : Site) (A : Cochain) :
    rise^[k] (move z A) = move ((2^k:ℕ) • z) (rise^[k] A) := by
  induction k with
  | zero => rw [pow_zero,one_smul]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,rise_shift,pow_succ',mul_smul,
      Function.iterate_succ_apply']

theorem section_shift (k : ℕ) (z : Site) (A : Cochain) :
    sectionMap k (move z A) = move ((2^k:ℕ) • z) (sectionMap k A) := by
  rw [sectionMap,sectionMap,rise_group_shift,fix_shift (by positivity)]

end KS.Flat
