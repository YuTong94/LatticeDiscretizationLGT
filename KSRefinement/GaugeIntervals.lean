import KSRefinement.GaugeCell

/-!
# An integer subdivision of a periodic line

Cut every ℓ units until the final interval, which absorbs the remainder.
The offset is zero precisely at a cut. All formulas are periodic, even
when the last interval crosses the chosen origin of the torus.
-/
noncomputable section
namespace KS.Gauge

structure Row where
  ℓ : ℤ
  P : ℤ
  lo : 2 ≤ ℓ
  fits : ℓ ≤ P

namespace Row
variable (r : Row) (x : ℤ)

def last := r.P - r.P % r.ℓ - r.ℓ

def start := min (x % r.P - x % r.P % r.ℓ) r.last

def offset := x % r.P - r.start x

def width := if r.start x = r.last then r.P - r.last else r.ℓ

def span := if r.offset x = 0 then 0 else r.width x

theorem pos : 0 < r.ℓ := by have := r.lo; omega

theorem period : 0 < r.P := r.pos.trans_le r.fits

theorem last_dvd : r.ℓ ∣ r.last := dvd_sub (Int.dvd_self_sub_of_emod_eq rfl) (dvd_refl _)

theorem last_bounds : r.ℓ ≤ r.P - r.last ∧ r.P - r.last ≤ 2*r.ℓ ∧ 0 ≤ r.last := by
  have h₁ := Int.emod_nonneg r.P r.pos.ne'
  have h₂ := Int.emod_lt_of_pos r.P r.pos
  have h₃ := r.fits
  have h₄ : r.ℓ ≤ r.P - r.P%r.ℓ :=
    Int.le_of_dvd (by omega) (Int.dvd_self_sub_of_emod_eq rfl)
  unfold last
  omega

theorem start_dvd : r.ℓ ∣ r.start x := by
  rw [start,min_def]
  split
  · exact Int.dvd_self_sub_of_emod_eq rfl
  exact r.last_dvd

theorem start_bounds : 0 ≤ r.start x ∧ r.start x ≤ r.last ∧ r.start x ≤ x % r.P := by
  have h₀ := r.last_bounds.2.2
  have h₁ := Int.emod_nonneg x r.period.ne'
  have h₂ := Int.emod_nonneg (x%r.P) r.pos.ne'
  have h₃ : x%r.P%r.ℓ ≤ x%r.P := by
    by_cases h : x%r.P < r.ℓ
    · rw [Int.emod_eq_of_lt h₁ h]
    exact le_trans (Int.emod_lt_of_pos _ r.pos).le (not_lt.mp h)
  unfold start
  omega

theorem width_bounds : r.ℓ ≤ r.width x ∧ r.width x ≤ 2*r.ℓ := by
  have h := r.last_bounds
  have h' := r.lo
  unfold width
  split <;> omega

theorem ends : r.start x + r.width x ≤ r.P ∧
    (r.start x + r.width x = r.P ∨ r.start x + r.width x ≤ r.last) := by
  have h := r.last_bounds
  have h' := r.start_bounds x
  unfold width
  split
  · omega
  have := Int.le_of_dvd (show 0 < r.last - r.start x by omega)
    (dvd_sub r.last_dvd (r.start_dvd x))
  have := r.lo
  omega

theorem offset_bounds : 0 ≤ r.offset x ∧ r.offset x < r.width x := by
  have h := r.start_bounds x
  have h₁ := Int.emod_lt_of_pos x r.period
  have h₂ := Int.emod_lt_of_pos (x % r.P) r.pos
  unfold offset width
  split
  · omega
  unfold start at *
  omega

theorem mod_eq {y : ℤ} (h : r.P ∣ x-y) :
    r.offset x = r.offset y ∧ r.span x = r.span y := by
  have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  simp [span,offset,width,start,he]

private theorem starts {y a : ℤ} (h : y%r.P = a) (hl : r.ℓ ∣ a) (hu : a ≤ r.last) :
    r.offset y = 0 := by
  rw [offset,start,h,Int.emod_eq_zero_of_dvd hl,sub_zero,min_eq_left hu,sub_self]

theorem move {i : ℤ} (hi : 0 ≤ i) (hu : i < r.width x) :
    r.offset (x - r.offset x + i) = i ∧ r.width (x - r.offset x + i) = r.width x := by
  have h := r.start_bounds x
  have h' := r.ends x
  have he : (x - r.offset x + i) % r.P = r.start x + i := by
    rw [← Int.emod_add_emod,← Int.emod_sub_emod,Int.emod_add_emod,offset,
      sub_sub_cancel,Int.emod_eq_of_lt (by omega) (by omega)]
  have hf : r.start (x - r.offset x + i) = r.start x := by
    rw [start,he,Int.add_emod,Int.emod_eq_zero_of_dvd (r.start_dvd x),zero_add,Int.emod_emod]
    by_cases hp : r.start x = r.last
    · have hd : i%r.ℓ ≤ i := by
        by_cases hi' : i < r.ℓ
        · rw [Int.emod_eq_of_lt hi hi']
        exact le_trans (Int.emod_lt_of_pos _ r.pos).le (not_lt.mp hi')
      omega
    rw [width,ite_eq_right hp] at hu
    rw [Int.emod_eq_of_lt hi hu]
    omega
  constructor
  · rw [offset,he,hf,add_sub_cancel_left]
  simp only [width,hf]

theorem move_end : r.offset (x - r.offset x + r.width x) = 0 := by
  have h := r.start_bounds x
  have h₀ := r.width_bounds x
  have hp := r.lo
  have he : (x - r.offset x + r.width x) % r.P = (r.start x + r.width x) % r.P := by
    rw [← Int.emod_add_emod,← Int.emod_sub_emod,Int.emod_add_emod,offset,sub_sub_cancel]
  rcases (r.ends x).2 with hh|hh
  · rw [hh,Int.emod_self] at he
    exact r.starts he (dvd_zero _) r.last_bounds.2.2
  have h₁ := r.last_bounds
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ r.start x + r.width x)
    (by omega : r.start x + r.width x < r.P)] at he
  have h₂ : r.width x = r.ℓ := by
    unfold width at *
    split <;> omega
  exact r.starts he (dvd_add (r.start_dvd x) (by rw [h₂])) hh

theorem separated (h : r.offset x = 0) : r.offset (x+1) ≠ 0 := by
  have hw := r.width_bounds x
  have := r.lo
  have he := (r.move x (i := 1) zero_le_one (by omega)).1
  rw [h,sub_zero] at he
  omega


theorem position : (r.span x = 0 ∧ r.offset x = 0) ∨
    (r.ℓ ≤ r.span x ∧ r.span x ≤ 2*r.ℓ ∧ 0 < r.offset x ∧ r.offset x < r.span x) := by
  have h := r.offset_bounds x
  have hw := r.width_bounds x
  unfold span
  split <;> omega

theorem on_side {i : ℤ} (hl : 0 ≤ i) (hu : i ≤ r.span x) :
    let y := x - r.offset x + i
    r.span y = 0 ∧ r.offset y = 0 ∧ (i = 0 ∨ i = r.span x) ∨
      r.span y = r.span x ∧ r.offset y = i ∧ 0 < i ∧ i < r.span x := by
  dsimp only
  by_cases h : r.offset x = 0
  · rw [span,ite_eq_left h] at hu
    rw [h,le_antisymm hu hl,sub_zero,add_zero]
    exact Or.inl ⟨by rw [span,ite_eq_left h],h,Or.inl rfl⟩
  rw [span,ite_eq_right h] at hu
  rw [show r.span x = r.width x by rw [span,ite_eq_right h]]
  rcases hu.eq_or_lt with he|he
  · subst i
    exact Or.inl ⟨by rw [span,ite_eq_left (r.move_end x)],r.move_end x,Or.inr rfl⟩
  obtain ⟨ho,hw⟩ := r.move x hl he
  by_cases hi : i = 0
  · exact Or.inl ⟨by rw [span,ite_eq_left (ho.trans hi)],ho.trans hi,Or.inl hi⟩
  exact Or.inr ⟨by rw [span,ho,ite_eq_right hi,hw],ho,lt_of_le_of_ne hl (Ne.symm hi),he⟩

end Row
end KS.Gauge
