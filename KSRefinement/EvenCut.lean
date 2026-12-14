import KSRefinement.TorusCongruence

/-!
# Alternating halves of a periodic row with 2p tiles

Only the edges crossing the chosen cut or its opposite cut change
sides. In either case the reflection exchanges their two endpoints
modulo the period. The half length p can be odd.
-/

noncomputable section
namespace KS.EvenCut

def half (p t : ℤ) := decide (t % (2*p) < p)

variable {p : ℤ}

theorem congr {x y : ℤ} (h : 2*p ∣ x-y) : half p x = half p y := by
  have he : y % (2*p) = x % (2*p) := Int.modEq_iff_dvd.mpr h
  simp only [half,he]

theorem reflect_mod (hp : 0 < p) (x : ℤ) :
    (-1-x) % (2*p) = 2*p - 1 - x % (2*p) := by
  have hn := Int.emod_nonneg x (by omega : 2*p ≠ 0)
  have hl := Int.emod_lt_of_pos x (by omega : 0 < 2*p)
  have h : x ≡ x % (2*p) [ZMOD 2*p] := (Int.emod_emod _ _).symm
  have e : -1-x ≡ 2*p-1-x%(2*p) [ZMOD 2*p] := by
    rw [Int.modEq_iff_dvd,show 2*p-1-x%(2*p)-(-1-x) = 2*p-(x%(2*p)-x) by ring]
    exact dvd_sub (dvd_refl _) (Int.modEq_iff_dvd.mp h)
  exact (show (-1-x) % (2*p) = _ from e).trans (Int.emod_eq_of_lt (by omega) (by omega))

theorem reflect (hp : 0 < p) (x : ℤ) : half p (-1-x) = !half p x := by
  rw [half,half,reflect_mod hp]
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem crosses (hp : 0 < p) (x : ℤ) (h : half p x ≠ half p (x+1)) :
    2*p ∣ 2*(x+1) := by
  have hx : x ≡ x % (2*p) [ZMOD 2*p] := (Int.emod_emod _ _).symm
  have hn := Int.emod_nonneg x (by omega : 2*p ≠ 0)
  have hl := Int.emod_lt_of_pos x (by omega : 0 < 2*p)
  have hr : x % (2*p) + 1 = 2*p ∨ x % (2*p) + 1 = p := by
    by_contra! he
    have eq : (x+1) % (2*p) = x % (2*p)+1 :=
      (show (x+1)%(2*p) = _ from hx.add_right 1).trans (Int.emod_eq_of_lt (by omega) (by omega))
    rw [half,half,eq] at h
    rw [ne_eq,Bool.eq_iff_iff] at h
    simp only [decide_eq_true_eq] at h
    omega
  apply Int.modEq_zero_iff_dvd.mp
  refine ((hx.add_right 1).mul_left 2).trans ?_
  rcases hr with he|he
  · rw [he,Int.modEq_zero_iff_dvd]
    exact dvd_mul_left _ _
  rw [he,Int.modEq_zero_iff_dvd]

theorem adjacent (hp : 0 < p) : half p (-1) ≠ half p 0 := by
  have h := reflect hp 0
  rw [sub_zero] at h
  rw [h]
  simp

end KS.EvenCut
