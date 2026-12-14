import KSRefinement.BinaryBlock

/-!
# Finite range and translation of the dyadic map

The radius is measured in fine grid steps on the unwrapped lattice.
The translation vector of the fine field must be scaled with the
chosen origin of the coarse grid.
-/

noncomputable section
namespace KS.Binary
open Cover Axial
open Block (Offset)

theorem offset_le (b : Offset) : size (offset b) ≤ 1 := by
  have h (i : Fin 3) : (delta i).natAbs ≤ 1 := by unfold delta; omega
  exact point_le (h b.1) (h b.2.1) (h b.2.2)

theorem unit_le (i : Fin 3) : size (Pi.single i 1) ≤ 1 := by
  apply Finset.sup_le
  intro j _
  change ((Pi.single i (1:ℤ) : Site) j).natAbs ≤ 1
  simp only [Pi.single_apply]
  split <;> norm_num

theorem twice_le (z : Site) (i : Fin 3) : size (2 • step z i - 2 • z) ≤ 2 := by
  rw [step,smul_add,add_sub_cancel_left]
  exact (Block.size_smul 2 _).trans (Nat.mul_le_mul_left _ (unit_le i))

theorem connector_reach (z : Site) (b : Offset) :
    Within (2 • z) 1 (fun U => connector U z b) :=
  (path_reach (2 • z) (offset b)).mono (offset_le b)

theorem move_reach {E : Type} {f : Links → E} {z y : Site} {r s t : ℕ}
    (h : Within y r f) (hy : size (y-z) ≤ s) (ht : r+s ≤ t) : Within z t f := by
  intro U V huv
  apply h U V
  intro e he
  apply huv e
  rw [show e.1-z = (e.1-y)+(y-z) by abel]
  exact (size_add _ _).trans ((Nat.add_le_add he hy).trans ht)

theorem base_le (z : Site) (b : Offset) : size (base z b - 2 • z) ≤ 1 := by
  rw [base,add_sub_cancel_left]
  exact offset_le b

theorem next_le (z : Site) (i : Fin 3) (b : Offset) :
    size (step (base z b) i - 2 • z) ≤ 2 := by
  rw [base,← shift_step,add_sub_cancel_left]
  exact (step_size _ _).trans (Nat.add_le_add_right (offset_le b) 1)

theorem words_reach (e : Edge) (b : Offset) : Within (2 • e.1) 3 (fun U => words U e b) := by
  intro U V h
  have h₀ : connector U e.1 b = connector V e.1 b :=
    (connector_reach e.1 b).mono (by decide : 1 ≤ 3) U V h
  have h₁ : first U e b = first V e b := h (base e.1 b,e.2)
    ((base_le e.1 b).trans (by decide))
  have h₂ : second U e b = second V e b := h (step (base e.1 b) e.2,e.2)
    ((next_le e.1 e.2 b).trans (by decide))
  have h₃ : connector U (step e.1 e.2) b = connector V (step e.1 e.2) b :=
    move_reach (connector_reach _ b) (twice_le e.1 e.2) le_rfl U V h
  change words U e b = words V e b
  rw [words,words,h₀,h₁,h₂,h₃]

theorem raw_reach (e : Edge) : Within (2 • e.1) 3 (fun U => raw U e) :=
  fun U V h => congrArg Block.raw (funext fun b => words_reach e b U V h)

theorem frame_reach (z : Site) : Within (2 • z) 1 (fun U => frame U z) :=
  fun U V h => congrArg Block.raw (funext fun b => connector_reach z b U V h)

theorem centered_reach (e : Edge) : Within (2 • e.1) 3 (fun U => centered U e) := by
  intro U V h
  have h₀ : frame U e.1 = frame V e.1 := (frame_reach e.1).mono (by decide : 1 ≤ 3) U V h
  have h₁ : raw U e = raw V e := raw_reach e U V h
  have h₂ : frame U (step e.1 e.2) = frame V (step e.1 e.2) :=
    move_reach (frame_reach _) (twice_le e.1 e.2) le_rfl U V h
  simp only [centered_raw,Axial.gauge,Pi.inv_apply,h₀,h₁,h₂]

theorem iterate_reach {F : Links → Links} (hf : ∀ e : Edge, Within (2 • e.1) 3 (fun U => F U e))
    (k : ℕ) (e : Edge) : Within ((2^k:ℕ) • e.1) (3*(2^k-1)) (fun U => F^[k] U e) := by
  induction k generalizing e with
  | zero =>
    intro U V h
    exact h e (by simp only [pow_zero,one_smul,sub_self,mul_zero]; exact le_of_eq rfl)
  | succ k ih =>
    intro U V h
    simp only [Function.iterate_succ_apply']
    apply hf e
    intro a ha
    have hd : size ((2^k:ℕ) • a.1 - (2^(k+1):ℕ) • e.1) ≤ 2^k * 3 := by
      rw [pow_succ,mul_smul,← smul_sub]
      exact (Block.size_smul _ _).trans (Nat.mul_le_mul_left _ ha)
    apply move_reach (ih a) hd _ U V h
    have : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ]
    omega

def translate (z : Site) (U : Links) : Links := fun e => U (shift z e)

theorem translate_path (v z x : Site) (U : Links) :
    Axial.path z (translate v U) x = Axial.path (v+z) U x := by
  simp only [Axial.path,translate,shift_apply,add_assoc]

theorem translate_connector (v z : Site) (U : Links) :
    connector (translate (2 • v) U) z = connector U (v+z) := by
  funext b
  rw [connector,translate_path,connector,smul_add]

theorem translate_raw (v : Site) (U : Links) :
    raw (translate (2 • v) U) = translate v (raw U) := by
  funext e
  change raw _ e = raw U (shift v e)
  rcases e with ⟨x,i⟩
  apply congrArg Block.raw
  funext b
  simp only [words,translate_connector,shift_apply,← shift_step]
  simp only [first,second,translate,shift_apply,← shift_step,base,smul_add,add_assoc]

theorem translate_centered (v : Site) (U : Links) :
    centered (translate (2 • v) U) = translate v (centered U) := by
  funext e
  change centered _ e = centered U (shift v e)
  rcases e with ⟨x,i⟩
  simp only [centered_raw,Axial.gauge,Pi.inv_apply,frame,translate_connector,translate_raw,
    translate,shift_apply,← shift_step]

theorem translate_iterate {F : Links → Links}
    (hf : ∀ v U, F (translate (2 • v) U) = translate v (F U)) (k : ℕ) (v : Site) (U : Links) :
    F^[k] (translate ((2^k:ℕ) • v) U) = translate v (F^[k] U) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ,mul_smul,Function.iterate_succ_apply',ih,hf,
      Function.iterate_succ_apply']

end KS.Binary
